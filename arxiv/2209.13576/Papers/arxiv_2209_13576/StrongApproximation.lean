module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13576.MetricalProps
import Mathlib.Analysis.Fourier.AddCircleMulti
import TauCeti.Analysis.Fourier.Monomial

/-!
# Strong Approximation Implies Levitan Normality and Almost Periodicity (`Proposition 2.11`)

Non-vacuous Bochner precompactness and Bohr-neighborhood comparison theorems corresponding to all
four branches of Proposition 2.11 (`main.tex:435–489`) of B. Chaouchi, M. Kostić,
and D. Velinov (`arXiv:2209.13576v1`).

## Main declarations

- `uniformlyEquicontinuous_of_isMultiPeriodic_compact`: any continuous multi-periodic function on
  `ℝ^n × X` is uniformly equicontinuous in `t` on any subset `B ⊆ X` with compact closure.
- `isLevitanNormal_of_uniformShiftApprox`: `Proposition 2.11(i)`, trigonometric-polynomial branch
  under translation-uniform approximation (`Eq. (2.4)`).
- `isLevitanNormal_of_uniformShiftApprox_multiPeriodic`: `Proposition 2.11(i)`, multi-periodic
  branch on `ℝ^n` under translation-uniform approximation.
- `isLevitanAlmostPeriodic_of_uniformShiftApprox`: `Proposition 2.11(ii)`, trigonometric-polynomial
  branch on `Λ = Λ' = ℝ^n` via Bohr neighborhoods.
- `isLevitanAlmostPeriodic_of_uniformShiftApprox_multiPeriodic`: `Proposition 2.11(ii)`,
  multi-periodic branch on `Λ = Λ' = ℝ^n`.

## Source correspondence

- `main.tex` lines 435–489 (Proposition 2.11).

## Formalization Notes

- In Proposition 2.11, literal condition `(e)` (`main.tex:447–451`) collapses every
  `P_K` to the zero pseudometric whenever `Λ'' ≠ {0}`, and Part `(ii)` fails for general nonempty
  `Λ' ⊆ Λ''` (see `README.md#formalization-notes` and `Papers/arxiv_2209_13576/Errata.lean`);
  all four branches are proved here under non-vacuous translation-uniform approximation
  (`Eq. (2.4)`), with `Λ = Λ' = ℝ^n` in Part `(ii)` (and `Λ = ℝ^n` in the multi-periodic branch
  of Part `(i)`).
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section StrongApproximationHelpers

private lemma inv_nat_succ_lt' {ε : ℝ} (hε : 0 < ε) {m₀ m : ℕ} (hm₀ : 1 / ε < m₀) (hm : m₀ ≤ m) :
    1 / ((m : ℝ) + 1) < ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hm_pos]; have h1 := (div_lt_iff₀ hε).mp hm₀
  have h2 : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm; nlinarith

private lemma exists_nnreal_phi_lt' {φ : ℝ≥0 → ℝ≥0} (hcont : ContinuousAt φ 0) (h0 : φ 0 = 0)
    {r : ℝ} (hr : 0 < r) : ∃ δ : ℝ≥0, 0 < δ ∧ (φ δ : ℝ) < r := by
  have hev : ∀ᶠ x : ℝ≥0 in 𝓝 (0 : ℝ≥0), φ x ∈ Iio ⟨r, hr.le⟩ :=
    hcont.eventually (Iio_mem_nhds (by change (φ 0 : ℝ) < r; rw [h0]; simpa))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ₀, hδ₀, hball⟩
  refine ⟨⟨δ₀ / 2, (half_pos hδ₀).le⟩, by exact_mod_cast half_pos hδ₀, ?_⟩
  have hlt : dist (⟨δ₀ / 2, (half_pos hδ₀).le⟩ : ℝ≥0) 0 < δ₀ := by
    change |(δ₀ / 2 : ℝ) - 0| < δ₀
    rw [sub_zero, abs_of_pos (half_pos hδ₀)]; linarith
  exact hball hlt

private noncomputable def torusProj' {n m : ℕ} (freqs : Fin m → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin m) :=
  fun j ↦ ((inner ℝ (freqs j) t / (2 * Real.pi) : ℝ) : UnitAddCircle)

private lemma fourier_one_torusProj' {n m : ℕ} (freqs : Fin m → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (fourier 1 (torusProj' freqs t j) : ℂ) =
      Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) := by
  rw [torusProj', fourier_coe_apply]; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by norm_cast; positivity
  push_cast; field_simp [hpi]

private lemma pseudonorm_congr' {α : Type*} (P : NonnegPseudometricSpace α) {f g : α → ℝ≥0}
    (h : f = g) (hf : f ∈ P.carrier) (hg : g ∈ P.carrier) :
    pseudonorm P f hf = pseudonorm P g hg := by subst h; rfl

private lemma phi_zero_pseudonorm_eq_zero {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y]
    {Λ K : Set (EuclideanSpace ℝ (Fin n))} {hK : IsCompactInter Λ K} {φ : ℝ≥0 → ℝ≥0}
    {𝔽 : CompactWeightFamily Λ} {P : CompactMetricFamily Λ} {B₀ : Set X}
    {seq : ℕ → EuclideanSpace ℝ (Fin n) → X → Y} {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hB₀ : B₀.Nonempty) (hφ_mono : Monotone φ) (hC3 : SatisfiesC3 (P K hK))
    (happ : ApproximatesOnCompact Λ φ 𝔽 P B₀ K hK seq F) :
    ∃ hz : (fun t : ↥(K ∩ Λ) ↦ 𝔽 K hK t * φ 0) ∈ (P K hK).carrier,
      pseudonorm (P K hK) (fun t ↦ 𝔽 K hK t * φ 0) hz = 0 := by
  rcases hB₀ with ⟨x₀, hx₀⟩; rcases approximatesOnCompact_iff.mp happ with ⟨hmem, hlim⟩
  rcases satisfiesC3_iff.mp hC3 with ⟨fP, hfP, hc3⟩
  have hdom : ∀ k, (fun t : ↥(K ∩ Λ) ↦ 𝔽 K hK t * φ 0) ≤
      (1 : ℝ≥0) • (weightedPhiDiff φ (𝔽 K hK) (seq k · x₀) (F · x₀) + 0 + 0) := fun k t ↦ by
    simp only [Pi.smul_apply, add_zero, one_smul, weightedPhiDiff_apply]
    exact mul_le_mul' le_rfl (hφ_mono zero_le)
  rcases hc3 (hmem 0 x₀) (P K hK).zero_mem (P K hK).zero_mem zero_lt_one (hdom 0) with ⟨hz, _⟩
  refine ⟨hz, le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) (pseudonorm_nonneg _ _ _)⟩
  have h2fP : 0 < 2 * fP := by positivity
  rcases (tendsto_supPseudonormOn_zero_iff.mp hlim) (r / (2 * fP)) (div_pos hr h2fP) with ⟨k, hk⟩
  rcases hc3 (hmem k x₀) (P K hK).zero_mem (P K hK).zero_mem zero_lt_one (hdom k) with ⟨hzk, hle_k⟩
  rw [pseudonorm_congr' (P K hK) rfl hz hzk, zero_add]
  rw [pseudonorm_zero, add_zero, add_zero] at hle_k
  have hmul := mul_le_mul_of_nonneg_left (hk k le_rfl x₀ hx₀).le h2fP.le
  have heq : 2 * fP * (r / (2 * fP)) = r := mul_div_cancel₀ r h2fP.ne'
  refine hle_k.trans ?_; norm_num at hmul ⊢; linarith

private lemma exists_trigPoly_shift_subseq_cauchy {n m : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {B : Set X}
    (freqs : Fin m → EuclideanSpace ℝ (Fin n)) (cs : Fin m → C(X, Y))
    (hbdd : ∀ j, Bornology.IsBounded (cs j '' B)) (b : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ m₂ ≥ m₀,
      ∀ (t : EuclideanSpace ℝ (Fin n)), ∀ x ∈ B,
        ‖(∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) (t + b (sub m₁)) : ℂ)) • cs j x) -
          (∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) (t + b (sub m₂)) : ℂ)) • cs j x)‖ ≤
          δ := by
  have hM : ∀ j : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B, ‖cs j x‖ ≤ M := fun j ↦ by
    rcases (hbdd j).subset_closedBall 0 with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦
      (mem_closedBall_zero_iff.mp (hM ⟨x, hx, rfl⟩)).trans (le_max_left _ _)⟩
  choose M hM_nonneg hM_le using hM
  let u : ℕ → UnitAddTorus (Fin m) := fun k ↦ torusProj' freqs (b k)
  rcases isCompact_univ.tendsto_subseq (fun k ↦ mem_univ (u k)) with ⟨u₀, _, sub, hsub, hutend⟩
  let zMap : UnitAddTorus (Fin m) → Fin m → ℂ := fun w j ↦ (fourier 1 (w j) : ℂ)
  have hz_cont : Continuous zMap := by fun_prop
  have hzcauchy := ((hz_cont.tendsto u₀).comp hutend).cauchySeq
  refine ⟨sub, hsub, fun δ hδ ↦ ?_⟩
  let S : ℝ := (∑ j : Fin m, M j) + 1
  have hS_pos : 0 < S := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hM_nonneg j]
  rcases Metric.cauchySeq_iff.mp hzcauchy (δ / S) (div_pos hδ hS_pos) with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m₁ hm₁ m₂ hm₂ t x hx ↦ ?_⟩
  have hdist := hm₀ m₁ hm₁ m₂ hm₂; rw [dist_eq_norm] at hdist; rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin m,
      ‖Complex.exp (Complex.I * (inner ℝ (freqs j) (t + b (sub m₁)) : ℂ)) • cs j x -
        Complex.exp (Complex.I * (inner ℝ (freqs j) (t + b (sub m₂)) : ℂ)) • cs j x‖ ≤
        (δ / S) * M j := fun j ↦ by
    have hsplit_exp : ∀ τ : EuclideanSpace ℝ (Fin n),
        Complex.exp (Complex.I * (inner ℝ (freqs j) (t + τ) : ℂ)) =
          fourier 1 (torusProj' freqs t j) * fourier 1 (torusProj' freqs τ j) := fun τ ↦ by
      rw [fourier_one_torusProj', fourier_one_torusProj', ← Complex.exp_add]
      congr 1; simp [inner_add_right, mul_add]
    rw [hsplit_exp, hsplit_exp, mul_smul, mul_smul, ← smul_sub, norm_smul, fourier_apply,
      Circle.norm_coe, one_mul, ← sub_smul, norm_smul]
    have hj_lt : ‖zMap (u (sub m₁)) j - zMap (u (sub m₂)) j‖ ≤ δ / S :=
      (norm_le_pi_norm (zMap (u (sub m₁)) - zMap (u (sub m₂))) j).trans hdist.le
    exact mul_le_mul hj_lt (hM_le j x hx) (norm_nonneg _) (div_pos hδ hS_pos).le
  refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ hS_pos).le).trans_eq
    (div_mul_cancel₀ δ hS_pos.ne')

private lemma class_diff_pseudonorm_small {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y]
    {Λ K : Set (EuclideanSpace ℝ (Fin n))} {hK : IsCompactInter Λ K}
    {φ : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ} {P : CompactMetricFamily Λ}
    {QClass : (EuclideanSpace ℝ (Fin n) → X → Y) → Prop}
    (hφ_mono : Monotone φ) (hφ_cont : ContinuousAt φ 0) (hC3 : SatisfiesC3 (P K hK))
    (hz : ∃ h0 : (fun t : ↥(K ∩ Λ) ↦ 𝔽 K hK t * φ 0) ∈ (P K hK).carrier,
      pseudonorm (P K hK) (fun t ↦ 𝔽 K hK t * φ 0) h0 = 0)
    (hc : ∀ (Q : EuclideanSpace ℝ (Fin n) → X → Y), QClass Q → ∀ x,
      weightedPhiDiff φ (𝔽 K hK) (Q · x) 0 ∈ (P K hK).carrier)
    (hd : ∃ gK : ℝ, 0 < gK ∧ ∀ (Q : EuclideanSpace ℝ (Fin n) → X → Y) (hQ : QClass Q)
      (x : X), ENNReal.ofReal (pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (Q · x) 0)
        (hc Q hQ x)) ≤ ENNReal.ofReal gK * ⨆ t : ↥(K ∩ Λ), (φ ‖Q t.1 x‖₊ : ℝ≥0∞))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (Q : EuclideanSpace ℝ (Fin n) → X → Y) (hQ : QClass Q) (x : X),
      (∀ t ∈ K ∩ Λ, ‖Q t x‖₊ ≤ δ) →
        pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (Q · x) 0) (hc Q hQ x) < η := by
  rcases hd with ⟨gK, hgK, hgd⟩
  by_cases hφ0 : φ 0 = 0
  · rcases exists_nnreal_phi_lt' hφ_cont hφ0 (div_pos hη hgK) with ⟨δ, hδ, hφδ_lt⟩
    refine ⟨δ, hδ, fun Q hQ x hQb ↦ ?_⟩
    have hsup_le : (⨆ t : ↥(K ∩ Λ), (φ ‖Q t.1 x‖₊ : ℝ≥0∞)) ≤ ENNReal.ofReal (φ δ : ℝ) := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact iSup_le fun t ↦ ENNReal.coe_le_coe.mpr (hφ_mono (hQb t.1 t.2))
    have hprod_le : ENNReal.ofReal (pseudonorm (P K hK) _ (hc Q hQ x)) ≤
        ENNReal.ofReal (gK * (φ δ : ℝ)) :=
      (hgd Q hQ x).trans ((ENNReal.ofReal_mul hgK.le).symm ▸
        mul_le_mul_of_nonneg_left hsup_le zero_le)
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hprod_le).trans_lt
      ((lt_div_iff₀' hgK).mp hφδ_lt)
  · rcases hz with ⟨h0, h0_eq⟩; rcases satisfiesC3_iff.mp hC3 with ⟨fP, _, hc3⟩
    refine ⟨1, zero_lt_one, fun Q hQ x hQb ↦ ?_⟩
    have hc_pos : 0 < φ 1 / φ 0 := div_pos
      (pos_iff_ne_zero.mpr fun h1 ↦ hφ0 (le_antisymm ((hφ_mono zero_le_one).trans_eq h1) zero_le))
      (pos_iff_ne_zero.mpr hφ0)
    have hdom : weightedPhiDiff φ (𝔽 K hK) (Q · x) 0 ≤
        (φ 1 / φ 0) • ((fun t : ↥(K ∩ Λ) ↦ 𝔽 K hK t * φ 0) + 0 + 0) := fun t ↦ by
      simp only [weightedPhiDiff_apply, Pi.smul_apply, add_zero, smul_eq_mul]
      calc
        𝔽 K hK t * φ ‖Q t.1 x - 0‖₊ ≤ 𝔽 K hK t * φ 1 := by
          rw [sub_zero]; exact mul_le_mul' le_rfl (hφ_mono (hQb t.1 t.2))
        _ = (φ 1 / φ 0) * (𝔽 K hK t * φ 0) := by
          rw [← mul_assoc, mul_comm (φ 1 / φ 0) (𝔽 K hK t), mul_assoc, div_mul_cancel₀ _ hφ0]
    rcases hc3 h0 (P K hK).zero_mem (P K hK).zero_mem hc_pos hdom with ⟨hw, hw_le⟩
    rw [pseudonorm_congr' (P K hK) rfl (hc Q hQ x) hw]
    rw [h0_eq, pseudonorm_zero, add_zero, add_zero, mul_zero] at hw_le; exact hw_le.trans_lt hη

private lemma periodic_add_zsmul {n : ℕ} {X Y : Type*}
    {Q : EuclideanSpace ℝ (Fin n) → X → Y} {v : EuclideanSpace ℝ (Fin n)}
    (hper : ∀ t x, Q (t + v) x = Q t x) :
    ∀ (z : ℤ) (t : EuclideanSpace ℝ (Fin n)) (x : X), Q (t + (z : ℝ) • v) x = Q t x := by
  have hsub : ∀ t x, Q (t - v) x = Q t x := fun t x ↦ by
    have h := hper (t - v) x; rw [sub_add_cancel] at h; exact h.symm
  intro z
  induction z using Int.induction_on with
  | zero => intro t x; simp
  | succ k ih =>
    intro t x
    rw [Int.cast_add, Int.cast_one, add_smul, one_smul, ← add_assoc, hper, ih]
  | pred k ih =>
    intro t x
    rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, ← add_sub_assoc, hsub, ih]

private lemma multiPeriodic_add_coord_sum {n : ℕ} {X Y : Type*}
    {Q : EuclideanSpace ℝ (Fin n) → X → Y} {ω : Fin n → ℝ}
    (hper : ∀ j t x, Q (t + ω j • EuclideanSpace.single j (1 : ℝ)) x = Q t x)
    (m : Fin n → ℤ) (s : Finset (Fin n)) :
    ∀ (t : EuclideanSpace ℝ (Fin n)) (x : X),
      Q (t + ∑ j ∈ s, ((m j : ℝ) * ω j) • EuclideanSpace.single j (1 : ℝ)) x = Q t x := by
  classical
  induction s using Finset.induction_on with
  | empty => intro t x; simp
  | @insert a s ha ih =>
    intro t x
    rw [Finset.sum_insert ha, ← add_assoc, ih, mul_smul,
      periodic_add_zsmul (hper a) (m a) t x]

private lemma norm_sub_coord_floor_le {n : ℕ} (ω : Fin n → ℝ) (hω : ∀ j, ω j ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖u - ∑ j : Fin n, ((⌊u j / ω j⌋ : ℝ) * ω j) • EuclideanSpace.single j (1 : ℝ)‖ ≤
      ∑ j : Fin n, |ω j| := by
  let r : EuclideanSpace ℝ (Fin n) :=
    u - ∑ j : Fin n, ((⌊u j / ω j⌋ : ℝ) * ω j) • EuclideanSpace.single j (1 : ℝ)
  have hsum : ‖r‖ ≤ ∑ j : Fin n, ‖r j‖ := by
    conv_lhs => rw [show r = ∑ j : Fin n, r j • EuclideanSpace.single j (1 : ℝ) by
      ext i; simp [Pi.single_apply]]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j, mul_one]
  refine hsum.trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hsumj : (∑ i : Fin n, ((⌊u i / ω i⌋ : ℝ) * ω i) • EuclideanSpace.single i (1 : ℝ)) j =
      (⌊u j / ω j⌋ : ℝ) * ω j := by
    simp [Pi.single_apply]
  have hrj : r j = Int.fract (u j / ω j) * ω j := by
    change u j - (∑ i : Fin n, ((⌊u i / ω i⌋ : ℝ) * ω i) • EuclideanSpace.single i (1 : ℝ)) j = _
    rw [hsumj, Int.fract]; field_simp [hω j]
  rw [hrj, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

private lemma isMultiPeriodic_univ_shift_sub_shift {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] {Q : EuclideanSpace ℝ (Fin n) → X → Y}
    (hQ : IsMultiPeriodic univ Q) (τ₁ τ₂ : EuclideanSpace ℝ (Fin n)) :
    IsMultiPeriodic univ (fun t x ↦ Q (t + τ₁) x - Q (t + τ₂) x) := by
  rcases isCoordRhoPeriodic_iff.mp (isMultiPeriodic_iff.mp hQ) with ⟨ω, hω_per⟩
  rcases isCoordOmegaRhoPeriodic_iff.mp hω_per with ⟨hω, _, hcont, hper⟩
  refine isMultiPeriodic_iff.mpr (isCoordRhoPeriodic_iff.mpr ⟨ω,
    isCoordOmegaRhoPeriodic_iff.mpr ⟨hω, fun _ ↦ by simp, ?_, ?_⟩⟩)
  · have hQcont : Continuous (Function.uncurry Q) := continuousOn_univ.mp (by simpa using hcont)
    have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × X ↦ Q (p.1 + τ₁) p.2) :=
      hQcont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × X ↦ Q (p.1 + τ₂) p.2) :=
      hQcont.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    exact (h1.sub h2).continuousOn
  · intro j t _ x
    have h1 : Q (t + ω j • EuclideanSpace.single j (1 : ℝ) + τ₁) x = Q (t + τ₁) x := by
      rw [add_right_comm]; simpa [relImage_def, idRel_def] using hper j (t + τ₁) (mem_univ _) x
    have h2 : Q (t + ω j • EuclideanSpace.single j (1 : ℝ) + τ₂) x = Q (t + τ₂) x := by
      rw [add_right_comm]; simpa [relImage_def, idRel_def] using hper j (t + τ₂) (mem_univ _) x
    simp [relImage_def, idRel_def, h1, h2]

private lemma exists_multiPeriodic_shift_subseq_cauchy {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] {B : Set X}
    {Q : EuclideanSpace ℝ (Fin n) → X → Y} (hQ : IsMultiPeriodic univ Q)
    (hequi : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ t₁ t₂ : EuclideanSpace ℝ (Fin n),
      ‖t₁ - t₂‖ < r → ∀ x ∈ B, ‖Q t₁ x - Q t₂ x‖ ≤ δ)
    (b : ℕ → EuclideanSpace ℝ (Fin n)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ δ : ℝ, 0 < δ → ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ m₂ ≥ m₀,
      ∀ (t : EuclideanSpace ℝ (Fin n)), ∀ x ∈ B,
        ‖Q (t + b (sub m₁)) x - Q (t + b (sub m₂)) x‖ ≤ δ := by
  rcases isCoordRhoPeriodic_iff.mp (isMultiPeriodic_iff.mp hQ) with ⟨ω, hω_per⟩
  rcases isCoordOmegaRhoPeriodic_iff.mp hω_per with ⟨hω, _, _, hper⟩
  have hper' : ∀ j t x, Q (t + ω j • EuclideanSpace.single j (1 : ℝ)) x = Q t x :=
    fun j t x ↦ by simpa [relImage_def, idRel_def] using hper j t (mem_univ _) x
  let m : ℕ → Fin n → ℤ := fun k j ↦ ⌊b k j / ω j⌋
  let shift : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ ∑ j : Fin n, ((m k j : ℝ) * ω j) • EuclideanSpace.single j (1 : ℝ)
  let r : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ b k - shift k
  have hr_mem : ∀ k, r k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (∑ j : Fin n, |ω j|) :=
    fun k ↦ mem_closedBall_zero_iff.mpr (norm_sub_coord_floor_le ω hω (b k))
  rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (∑ j : Fin n, |ω j|)).tendsto_subseq
      hr_mem with ⟨r₀, _, sub, hsub, hrtend⟩
  have hrcauchy := hrtend.cauchySeq
  refine ⟨sub, hsub, fun δ hδ ↦ ?_⟩
  rcases hequi δ hδ with ⟨ρ, hρ, hρ_le⟩
  rcases Metric.cauchySeq_iff.mp hrcauchy ρ hρ with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m₁ hm₁ m₂ hm₂ t x hx ↦ ?_⟩
  have hQ_eq : ∀ k, Q (t + b k) x = Q (t + r k) x := fun k ↦ by
    have hbk : t + b k = (t + r k) + shift k := by simp [r, add_assoc]
    rw [hbk]; exact multiPeriodic_add_coord_sum hper' (m k) Finset.univ (t + r k) x
  rw [hQ_eq (sub m₁), hQ_eq (sub m₂)]
  have hdist : ‖(t + r (sub m₁)) - (t + r (sub m₂))‖ < ρ := by
    rw [add_sub_add_left_eq_sub, ← dist_eq_norm]; exact hm₀ m₁ hm₁ m₂ hm₂
  exact hρ_le _ _ hdist x hx

end StrongApproximationHelpers

section Proposition211

/-- Any continuous multi-periodic function on `ℝ^n × X` is uniformly equicontinuous in `t` on any
subset `B ⊆ X` with compact closure. -/
theorem uniformlyEquicontinuous_of_isMultiPeriodic_compact {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] {B : Set X}
    {Q : EuclideanSpace ℝ (Fin n) → X → Y} (hQ : IsMultiPeriodic univ Q)
    (hB : IsCompact (closure B)) :
    ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ t₁ t₂ : EuclideanSpace ℝ (Fin n),
      ‖t₁ - t₂‖ < r → ∀ x ∈ B, ‖Q t₁ x - Q t₂ x‖ ≤ δ := by
  classical
  rcases isCoordRhoPeriodic_iff.mp (isMultiPeriodic_iff.mp hQ) with ⟨ω, hω_per⟩
  rcases isCoordOmegaRhoPeriodic_iff.mp hω_per with ⟨hω, _, hcont, hper⟩
  have hper' : ∀ j t x, Q (t + ω j • EuclideanSpace.single j (1 : ℝ)) x = Q t x :=
    fun j t x ↦ by simpa [relImage_def, idRel_def] using hper j t (mem_univ _) x
  have hQcont : Continuous (Function.uncurry Q) := continuousOn_univ.mp (by simpa using hcont)
  let R : ℝ := (∑ j : Fin n, |ω j|) + 1
  let K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  intro δ hδ
  have htube : ∀ x ∈ closure B, ∃ r > 0, ∃ U ∈ 𝓝 x, ∀ t₁ ∈ K, ∀ t₂, ‖t₁ - t₂‖ < r →
      ∀ y ∈ U, ‖Q t₁ y - Q t₂ y‖ < δ := fun x hx ↦ by
    have hloc : ∀ t ∈ K, ∃ ρ > 0, ∃ V ∈ 𝓝 x, ∀ t' ∈ Metric.ball t ρ, ∀ y ∈ V,
        ‖Q t' y - Q t x‖ < δ / 2 := fun t _ ↦ by
      have hnhds := (hQcont.continuousAt (x := (t, x))).eventually
        (Metric.ball_mem_nhds (Q t x) (half_pos hδ))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
      rcases hnhds with ⟨p, hp, q, hq, hpq⟩
      rcases Metric.mem_nhds_iff.mp hp with ⟨ρ, hρ, hball⟩
      exact ⟨ρ, hρ, {y | q y}, hq, fun t' ht' y hy ↦ by
        simpa [Function.uncurry, dist_eq_norm] using hpq (hball ht') hy⟩
    choose ρ hρ V hV hball using hloc
    rcases hK.elim_nhds_subcover (fun t ↦ if ht : t ∈ K then Metric.ball t (ρ t ht / 2) else ∅)
        (fun t ht ↦ by simp [ht, Metric.ball_mem_nhds t (half_pos (hρ t ht))]) with ⟨s, hsK, hcov⟩
    let U : Set X := ⋂ t ∈ s, if ht : t ∈ K then V t ht else univ
    have hU : U ∈ 𝓝 x := (Filter.biInter_mem s.finite_toSet).mpr fun t ht ↦ by
      simp [hsK t ht, hV t (hsK t ht)]
    let r₀ : ℝ := s.inf' (by
      by_contra hempty
      have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := mem_closedBall_self (by positivity)
      have hmem := hcov h0; simp [Finset.not_nonempty_iff_eq_empty.mp hempty] at hmem)
      (fun t ↦ if ht : t ∈ K then ρ t ht / 2 else 1)
    have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun t ht ↦ by
      simp [hsK t ht, half_pos (hρ t (hsK t ht))]
    refine ⟨r₀, hr₀, U, hU, fun t₁ ht₁ t₂ ht₁₂ y hy ↦ ?_⟩
    rcases mem_iUnion₂.mp (hcov ht₁) with ⟨t, hts, ht₁_ball⟩
    have htK : t ∈ K := hsK t hts
    simp only [htK, ↓reduceDIte, Metric.mem_ball, dist_eq_norm] at ht₁_ball
    have hr_le : r₀ ≤ ρ t htK / 2 := by
      have hle := Finset.inf'_le (f := fun t ↦ if ht : t ∈ K then ρ t ht / 2 else 1) hts
      simpa [htK] using hle
    have ht₁_in : t₁ ∈ Metric.ball t (ρ t htK) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    have ht₂_in : t₂ ∈ Metric.ball t (ρ t htK) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have htri : ‖t₂ - t‖ ≤ ‖t₁ - t₂‖ + ‖t₁ - t‖ := by
        rw [norm_sub_rev t₁ t₂]; simpa using norm_add_le (t₂ - t₁) (t₁ - t)
      linarith
    have hyV : y ∈ V t htK := by
      have hmem := mem_iInter₂.mp hy t hts; simpa [htK] using hmem
    have h1 := hball t htK t₁ ht₁_in y hyV
    have h2 := hball t htK t₂ ht₂_in y hyV
    have htri : ‖Q t₁ y - Q t₂ y‖ ≤ ‖Q t₁ y - Q t x‖ + ‖Q t₂ y - Q t x‖ := by
      rw [norm_sub_rev (Q t₂ y) (Q t x)]
      simpa using norm_add_le (Q t₁ y - Q t x) (Q t x - Q t₂ y)
    linarith
  choose rx hrx Ux hUx hUball using htube
  rcases hB.elim_nhds_subcover (fun x ↦ if hx : x ∈ closure B then Ux x hx else ∅)
      (fun x hx ↦ by simp [hx, hUx x hx]) with ⟨s, hsB, hcovB⟩
  by_cases hBempty : B = ∅
  · exact ⟨1, zero_lt_one, fun _ _ _ _ hx ↦ (hBempty ▸ hx).elim⟩
  have hs_ne : s.Nonempty := by
    rcases Set.nonempty_iff_ne_empty.mpr hBempty with ⟨x₀, hx₀⟩
    rcases mem_iUnion₂.mp (hcovB (subset_closure hx₀)) with ⟨x, hxs, _⟩
    exact ⟨x, hxs⟩
  let r : ℝ := min 1 (s.inf' hs_ne fun x ↦ if hx : x ∈ closure B then rx x hx else 1)
  have hr : 0 < r := lt_min zero_lt_one ((Finset.lt_inf'_iff hs_ne).mpr fun x hx ↦ by
    simp [hsB x hx, hrx x (hsB x hx)])
  refine ⟨r, hr, fun t₁ t₂ ht₁₂ y hy ↦ ?_⟩
  rcases mem_iUnion₂.mp (hcovB (subset_closure hy)) with ⟨x, hxs, hyU⟩
  have hxB : x ∈ closure B := hsB x hxs
  simp only [hxB, ↓reduceDIte] at hyU
  let m : Fin n → ℤ := fun j ↦ ⌊t₁ j / ω j⌋
  let sh : EuclideanSpace ℝ (Fin n) :=
    ∑ j : Fin n, ((m j : ℝ) * ω j) • EuclideanSpace.single j (1 : ℝ)
  have ht₁'_mem : t₁ - sh ∈ K := by
    rw [mem_closedBall_zero_iff]
    exact (norm_sub_coord_floor_le ω hω t₁).trans (by linarith)
  have hQ1 : Q t₁ y = Q (t₁ - sh) y := by
    conv_lhs => rw [show t₁ = (t₁ - sh) + sh by simp]
    exact multiPeriodic_add_coord_sum hper' m Finset.univ (t₁ - sh) y
  have hQ2 : Q t₂ y = Q (t₂ - sh) y := by
    conv_lhs => rw [show t₂ = (t₂ - sh) + sh by simp]
    exact multiPeriodic_add_coord_sum hper' m Finset.univ (t₂ - sh) y
  rw [hQ1, hQ2]
  have hrx_le : r ≤ rx x hxB :=
    (min_le_right _ _).trans <|
      (Finset.inf'_le (f := fun x ↦ if hx : x ∈ closure B then rx x hx else 1) hxs).trans_eq
        (by simp [hxB])
  have hdist : ‖(t₁ - sh) - (t₂ - sh)‖ < rx x hxB := by
    rw [sub_sub_sub_cancel_right]; exact ht₁₂.trans_le hrx_le
  exact (hUball x hxB (t₁ - sh) ht₁'_mem (t₂ - sh) hdist y hyU).le

/-- Non-vacuous 3-term Bochner precompactness deduction of `IsLevitanNormal` under conditions
`(a)`–`(d)` and translation-uniform trigonometric-polynomial approximation with `B`-bounded
coefficients (`Proposition 2.11(i)`, trigonometric-polynomial branch). -/
theorem isLevitanNormal_of_uniformShiftApprox {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Λ : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ≥0 → ℝ≥0}
    {R : Set (ℕ → EuclideanSpace ℝ (Fin n))} {ℬ : Set (Set X)}
    {𝔽 : CompactWeightFamily Λ} {P : CompactMetricFamily Λ}
    {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hℬ : ∃ B ∈ ℬ, B.Nonempty) (hR : ∀ b ∈ R, ∀ k, b k ∈ lambdaShift Λ)
    (hφ_mono : Monotone φ) (hφ_cont : ContinuousAt φ 0)
    (hφ_add : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : ∀ K (hK : IsCompactInter Λ K), SatisfiesC3 (P K hK))
    (hc : ∀ K (hK : IsCompactInter Λ K) (Q : EuclideanSpace ℝ (Fin n) → X → Y),
      IsTrigPoly Λ Q → ∀ x, weightedPhiDiff φ (𝔽 K hK) (Q · x) 0 ∈ (P K hK).carrier)
    (hd : ∀ K (hK : IsCompactInter Λ K), ∃ gK : ℝ, 0 < gK ∧
      ∀ (Q : EuclideanSpace ℝ (Fin n) → X → Y) (hQ : IsTrigPoly Λ Q) (x : X),
        ENNReal.ofReal (pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (Q · x) 0)
          (hc K hK Q hQ x)) ≤ ENNReal.ofReal gK * ⨆ t : ↥(K ∩ Λ), (φ ‖Q t.1 x‖₊ : ℝ≥0∞))
    (happ : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter Λ K), ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (freqs : Fin m → EuclideanSpace ℝ (Fin n)) (cs : Fin m → C(X, Y)),
        (∀ j, Bornology.IsBounded (cs j '' B)) ∧
        ∃ hmem : ∀ τ ∈ lambdaShift Λ, ∀ x, weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) (t + τ) : ℂ)) • cs j x)
            (fun t ↦ F (t + τ) x) ∈ (P K hK).carrier,
          ∀ τ (hτ : τ ∈ lambdaShift Λ), supPseudonormOn (P K hK) B
            (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
              (fun t ↦ ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) (t + τ) : ℂ)) • cs j x)
              (fun t ↦ F (t + τ) x))
            (fun x _ ↦ hmem τ hτ x) < ENNReal.ofReal ε) :
    IsLevitanNormal Λ φ R ℬ 𝔽 P F := by
  rcases hφ_add with ⟨c, _, hc_add⟩; refine isLevitanNormal_iff.mpr fun B hB K hK b hb ↦ ?_
  have hz : ∃ h0 : (fun t : ↥(K ∩ Λ) ↦ 𝔽 K hK t * φ 0) ∈ (P K hK).carrier,
      pseudonorm (P K hK) (fun t ↦ 𝔽 K hK t * φ 0) h0 = 0 := by
    rcases hℬ with ⟨B₀, hB₀, hB₀_ne⟩
    choose m₀ f₀ c₀ _ hm₀ hlt₀ using fun k : ℕ ↦
      happ B₀ hB₀ K hK (1 / ((k : ℝ) + 1)) (by positivity)
    have happ₀ : ApproximatesOnCompact Λ φ 𝔽 P B₀ K hK
        (fun k t x ↦ ∑ j, Complex.exp (Complex.I * (inner ℝ (f₀ k j) (t + 0) : ℂ)) • c₀ k j x)
        (fun t x ↦ F (t + 0) x) :=
      approximatesOnCompact_iff.mpr ⟨fun k ↦ hm₀ k 0 (zero_mem_lambdaShift Λ),
        tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
          exact ⟨k₀, fun k hk x hx ↦
            (le_of_supPseudonormOn_lt_ofReal (hlt₀ k 0 (zero_mem_lambdaShift Λ)) hx).trans
              (inv_nat_succ_lt' hε hk₀ hk)⟩⟩
    exact phi_zero_pseudonorm_eq_zero hB₀_ne hφ_mono (hC3 K hK) happ₀
  choose mk freqsk csk hbddk hmemk hltk using fun j : ℕ ↦
    happ B hB K hK (1 / ((j : ℝ) + 1)) (by positivity)
  let Pk : ℕ → EuclideanSpace ℝ (Fin n) → X → Y := fun j t x ↦
    ∑ i, Complex.exp (Complex.I * (inner ℝ (freqsk j i) t : ℂ)) • csk j i x
  have hPk_trig : ∀ j, IsTrigPoly Λ (Pk j) := fun j ↦
    isTrigPoly_iff.mpr ⟨mk j, freqsk j, csk j, fun _ _ _ ↦ rfl⟩
  let Rsh : Set (ℕ → EuclideanSpace ℝ (Fin n)) := {seq | ∀ i, seq i ∈ lambdaShift Λ}
  refine cauchySubseq_of_uniform_shift (R := Rsh) (Fs := Pk)
    (fun _ hseq s _ i ↦ hseq (s i)) (hR b hb) hφ_mono hc_add (hC3 K hK) ?_
    (fun j k x ↦ hmemk j (b k) (hR b hb k) x) ?_
  · intro j seq hseq
    rcases exists_trigPoly_shift_subseq_cauchy (freqsk j) (csk j) (hbddk j) seq
      with ⟨s, hs, hcauchy⟩
    refine ⟨s, hs, fun η hη ↦ ?_⟩
    rcases class_diff_pseudonorm_small hφ_mono hφ_cont (hC3 K hK) hz (hc K hK) (hd K hK)
      (half_pos hη) with ⟨δ, hδ, hδ_small⟩
    rcases hcauchy (δ : ℝ) (NNReal.coe_pos.mpr hδ) with ⟨M₀, hM₀⟩
    refine ⟨M₀, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    let D : EuclideanSpace ℝ (Fin n) → X → Y :=
      fun t x ↦ Pk j (t + seq (s k₁)) x - Pk j (t + seq (s k₂)) x
    have hD_trig : IsTrigPoly Λ D :=
      ((hPk_trig j).shift (hseq (s k₁))).sub ((hPk_trig j).shift (hseq (s k₂)))
    have hD_eq : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Pk j (t + (seq ∘ s) k₁) x)
        (fun t ↦ Pk j (t + (seq ∘ s) k₂) x) = weightedPhiDiff φ (𝔽 K hK) (D · x) 0 := fun x ↦ by
      ext t; simp [D]
    refine ⟨fun x ↦ (hD_eq x).symm ▸ hc K hK D hD_trig x,
      supPseudonormOn_lt_ofReal_of_le (half_pos hη).le (half_lt_self hη) fun x hx ↦ ?_⟩
    rw [pseudonorm_congr' (P K hK) (hD_eq x) _ (hc K hK D hD_trig x)]
    exact (hδ_small D hD_trig x fun t _ ↦ NNReal.coe_le_coe.mp (hM₀ k₁ hk₁ k₂ hk₂ t x hx)).le
  · rw [ENNReal.tendsto_nhds_zero]; intro r hr
    by_cases htop : r = ⊤
    · subst htop; exact Eventually.of_forall fun _ ↦ le_top
    · have hr' : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
      obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / r.toReal)
      filter_upwards [Ici_mem_atTop j₀] with j hj
      exact (iSup_le fun k ↦ (hltk j (b k) (hR b hb k)).le).trans
        ((ENNReal.ofReal_le_ofReal (inv_nat_succ_lt' hr' hj₀ hj).le).trans_eq
          (ENNReal.ofReal_toReal htop))

/-- Non-vacuous Bochner precompactness deduction of `IsLevitanNormal` on `ℝ^n` under conditions
`(a)`–`(d)` and translation-uniform approximation by multi-periodic functions that are uniformly
equicontinuous in `t` on `B` (`Proposition 2.11(i)`, multi-periodic branch). -/
theorem isLevitanNormal_of_uniformShiftApprox_multiPeriodic {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y]
    {φ : ℝ≥0 → ℝ≥0} {R : Set (ℕ → EuclideanSpace ℝ (Fin n))} {ℬ : Set (Set X)}
    {𝔽 : CompactWeightFamily (univ : Set (EuclideanSpace ℝ (Fin n)))}
    {P : CompactMetricFamily (univ : Set (EuclideanSpace ℝ (Fin n)))}
    {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hℬ : ∃ B ∈ ℬ, B.Nonempty) (hφ_mono : Monotone φ) (hφ_cont : ContinuousAt φ 0)
    (hφ_add : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : ∀ K (hK : IsCompactInter univ K), SatisfiesC3 (P K hK))
    (hc : ∀ K (hK : IsCompactInter univ K) (Q : EuclideanSpace ℝ (Fin n) → X → Y),
      IsMultiPeriodic univ Q → ∀ x, weightedPhiDiff φ (𝔽 K hK) (Q · x) 0 ∈ (P K hK).carrier)
    (hd : ∀ K (hK : IsCompactInter univ K), ∃ gK : ℝ, 0 < gK ∧
      ∀ (Q : EuclideanSpace ℝ (Fin n) → X → Y) (hQ : IsMultiPeriodic univ Q) (x : X),
        ENNReal.ofReal (pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (Q · x) 0)
          (hc K hK Q hQ x)) ≤ ENNReal.ofReal gK * ⨆ t : ↥(K ∩ univ), (φ ‖Q t.1 x‖₊ : ℝ≥0∞))
    (happ : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter univ K), ∀ ε : ℝ, 0 < ε →
      ∃ Q : EuclideanSpace ℝ (Fin n) → X → Y, IsMultiPeriodic univ Q ∧
        (∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ t₁ t₂ : EuclideanSpace ℝ (Fin n),
          ‖t₁ - t₂‖ < r → ∀ x ∈ B, ‖Q t₁ x - Q t₂ x‖ ≤ δ) ∧
        ∃ hmem : ∀ (τ : EuclideanSpace ℝ (Fin n)), ∀ x, weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ Q (t + τ) x) (fun t ↦ F (t + τ) x) ∈ (P K hK).carrier,
          ∀ τ : EuclideanSpace ℝ (Fin n), supPseudonormOn (P K hK) B
            (fun x ↦ weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Q (t + τ) x) (fun t ↦ F (t + τ) x))
            (fun x _ ↦ hmem τ x) < ENNReal.ofReal ε) :
    IsLevitanNormal univ φ R ℬ 𝔽 P F := by
  rcases hφ_add with ⟨c, _, hc_add⟩; refine isLevitanNormal_iff.mpr fun B hB K hK b _ ↦ ?_
  have hz : ∃ h0 : (fun t : ↥(K ∩ univ) ↦ 𝔽 K hK t * φ 0) ∈ (P K hK).carrier,
      pseudonorm (P K hK) (fun t ↦ 𝔽 K hK t * φ 0) h0 = 0 := by
    rcases hℬ with ⟨B₀, hB₀, hB₀_ne⟩
    choose Q₀ _ _ hm₀ hlt₀ using fun k : ℕ ↦
      happ B₀ hB₀ K hK (1 / ((k : ℝ) + 1)) (by positivity)
    have happ₀ : ApproximatesOnCompact univ φ 𝔽 P B₀ K hK
        (fun k t x ↦ Q₀ k (t + 0) x) (fun t x ↦ F (t + 0) x) :=
      approximatesOnCompact_iff.mpr ⟨fun k ↦ hm₀ k 0,
        tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
          exact ⟨k₀, fun k hk x hx ↦
            (le_of_supPseudonormOn_lt_ofReal (hlt₀ k 0) hx).trans
              (inv_nat_succ_lt' hε hk₀ hk)⟩⟩
    exact phi_zero_pseudonorm_eq_zero hB₀_ne hφ_mono (hC3 K hK) happ₀
  choose Qk hQk hequik hmemk hltk using fun j : ℕ ↦
    happ B hB K hK (1 / ((j : ℝ) + 1)) (by positivity)
  refine cauchySubseq_of_uniform_shift (R := univ) (Fs := Qk)
    (fun _ _ _ _ ↦ trivial) trivial hφ_mono hc_add (hC3 K hK) ?_
    (fun j k x ↦ hmemk j (b k) x) ?_
  · intro j seq _
    rcases exists_multiPeriodic_shift_subseq_cauchy (hQk j) (hequik j) seq
      with ⟨s, hs, hcauchy⟩
    refine ⟨s, hs, fun η hη ↦ ?_⟩
    rcases class_diff_pseudonorm_small hφ_mono hφ_cont (hC3 K hK) hz (hc K hK) (hd K hK)
      (half_pos hη) with ⟨δ, hδ, hδ_small⟩
    rcases hcauchy (δ : ℝ) (NNReal.coe_pos.mpr hδ) with ⟨M₀, hM₀⟩
    refine ⟨M₀, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    let D : EuclideanSpace ℝ (Fin n) → X → Y :=
      fun t x ↦ Qk j (t + seq (s k₁)) x - Qk j (t + seq (s k₂)) x
    have hD_mp : IsMultiPeriodic univ D :=
      isMultiPeriodic_univ_shift_sub_shift (hQk j) (seq (s k₁)) (seq (s k₂))
    have hD_eq : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Qk j (t + (seq ∘ s) k₁) x)
        (fun t ↦ Qk j (t + (seq ∘ s) k₂) x) = weightedPhiDiff φ (𝔽 K hK) (D · x) 0 := fun x ↦ by
      ext t; simp [D]
    refine ⟨fun x ↦ (hD_eq x).symm ▸ hc K hK D hD_mp x,
      supPseudonormOn_lt_ofReal_of_le (half_pos hη).le (half_lt_self hη) fun x hx ↦ ?_⟩
    rw [pseudonorm_congr' (P K hK) (hD_eq x) _ (hc K hK D hD_mp x)]
    exact (hδ_small D hD_mp x fun t _ ↦ NNReal.coe_le_coe.mp (hM₀ k₁ hk₁ k₂ hk₂ t x hx)).le
  · rw [ENNReal.tendsto_nhds_zero]; intro r hr
    by_cases htop : r = ⊤
    · subst htop; exact Eventually.of_forall fun _ ↦ le_top
    · have hr' : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
      obtain ⟨j₀, hj₀⟩ := exists_nat_gt (1 / r.toReal)
      filter_upwards [Ici_mem_atTop j₀] with j hj
      exact (iSup_le fun k ↦ (hltk j (b k)).le).trans
        ((ENNReal.ofReal_le_ofReal (inv_nat_succ_lt' hr' hj₀ hj).le).trans_eq
          (ENNReal.ofReal_toReal htop))

/-- Non-vacuous Bohr-neighborhood deduction of `IsLevitanAlmostPeriodic` on `Λ = Λ' = ℝ^n` under
conditions `(a)`–`(d)` and translation-uniform trigonometric-polynomial approximation with
`B`-bounded coefficients (`Proposition 2.11(ii)`, trigonometric-polynomial branch). -/
theorem isLevitanAlmostPeriodic_of_uniformShiftApprox {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {φ : ℝ≥0 → ℝ≥0} {ℬ : Set (Set X)}
    {𝔽 : CompactWeightFamily (univ : Set (EuclideanSpace ℝ (Fin n)))}
    {P : CompactMetricFamily (univ : Set (EuclideanSpace ℝ (Fin n)))}
    {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hℬ : ∃ B ∈ ℬ, B.Nonempty) (hφ_mono : Monotone φ) (hφ_cont : ContinuousAt φ 0)
    (hφ_add : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : ∀ K (hK : IsCompactInter univ K), SatisfiesC3 (P K hK))
    (hc : ∀ K (hK : IsCompactInter univ K) (Q : EuclideanSpace ℝ (Fin n) → X → Y),
      IsTrigPoly univ Q → ∀ x, weightedPhiDiff φ (𝔽 K hK) (Q · x) 0 ∈ (P K hK).carrier)
    (hd : ∀ K (hK : IsCompactInter univ K), ∃ gK : ℝ, 0 < gK ∧
      ∀ (Q : EuclideanSpace ℝ (Fin n) → X → Y) (hQ : IsTrigPoly univ Q) (x : X),
        ENNReal.ofReal (pseudonorm (P K hK) (weightedPhiDiff φ (𝔽 K hK) (Q · x) 0)
          (hc K hK Q hQ x)) ≤ ENNReal.ofReal gK * ⨆ t : ↥(K ∩ univ), (φ ‖Q t.1 x‖₊ : ℝ≥0∞))
    (happ : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter univ K), ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (freqs : Fin m → EuclideanSpace ℝ (Fin n)) (cs : Fin m → C(X, Y)),
        (∀ j, Bornology.IsBounded (cs j '' B)) ∧
        ∃ hmem : ∀ (τ : EuclideanSpace ℝ (Fin n)), ∀ x, weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) (t + τ) : ℂ)) • cs j x)
            (fun t ↦ F (t + τ) x) ∈ (P K hK).carrier,
          ∀ τ : EuclideanSpace ℝ (Fin n), supPseudonormOn (P K hK) B
            (fun x ↦ weightedPhiDiff φ (𝔽 K hK)
              (fun t ↦ ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) (t + τ) : ℂ)) • cs j x)
              (fun t ↦ F (t + τ) x))
            (fun x _ ↦ hmem τ x) < ENNReal.ofReal ε) :
    IsLevitanAlmostPeriodic univ univ φ 𝔽 ℬ (idRel Y) P F := by
  classical
  rcases hφ_add with ⟨c, hc_pos, hc_add⟩
  refine isLevitanAlmostPeriodic_iff.mpr fun B hB ε hε K hK ↦ ?_
  have hz : ∃ h0 : (fun t : ↥(K ∩ univ) ↦ 𝔽 K hK t * φ 0) ∈ (P K hK).carrier,
      pseudonorm (P K hK) (fun t ↦ 𝔽 K hK t * φ 0) h0 = 0 := by
    rcases hℬ with ⟨B₀, hB₀, hB₀_ne⟩
    choose m₀ f₀ c₀ _ hm₀ hlt₀ using fun k : ℕ ↦
      happ B₀ hB₀ K hK (1 / ((k : ℝ) + 1)) (by positivity)
    have happ₀ : ApproximatesOnCompact univ φ 𝔽 P B₀ K hK
        (fun k t x ↦ ∑ j, Complex.exp (Complex.I * (inner ℝ (f₀ k j) (t + 0) : ℂ)) • c₀ k j x)
        (fun t x ↦ F (t + 0) x) :=
      approximatesOnCompact_iff.mpr ⟨fun k ↦ hm₀ k 0,
        tendsto_supPseudonormOn_zero_iff.mpr fun ε' hε' ↦ by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε')
          exact ⟨k₀, fun k hk x hx ↦
            (le_of_supPseudonormOn_lt_ofReal (hlt₀ k 0) hx).trans
              (inv_nat_succ_lt' hε' hk₀ hk)⟩⟩
    exact phi_zero_pseudonorm_eq_zero hB₀_ne hφ_mono (hC3 K hK) happ₀
  rcases satisfiesC3_iff.mp (hC3 K hK) with ⟨fP, hfP, hc3⟩
  let c' : ℝ≥0 := max (c * c) c
  have hc'_pos : 0 < c' := lt_of_lt_of_le hc_pos (le_max_right _ _)
  have hC_pos : 0 < fP * (1 + (c' : ℝ)) := mul_pos hfP (by positivity)
  let η : ℝ := ε / (4 * (fP * (1 + (c' : ℝ))))
  have hη : 0 < η := div_pos hε (by positivity)
  rcases happ B hB K hK η hη with ⟨m, freqs, cs, hbdd, hmem, hlt⟩
  let Q : EuclideanSpace ℝ (Fin n) → X → Y := fun t x ↦
    ∑ j, Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) • cs j x
  have hQ_trig : IsTrigPoly univ Q := isTrigPoly_iff.mpr ⟨m, freqs, cs, fun _ _ _ ↦ rfl⟩
  rcases class_diff_pseudonorm_small hφ_mono hφ_cont (hC3 K hK) hz (hc K hK) (hd K hK) hη
    with ⟨δ, hδ, hδ_small⟩
  have hM : ∀ j : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B, ‖cs j x‖ ≤ M := fun j ↦ by
    rcases (hbdd j).subset_closedBall 0 with ⟨M, hM⟩
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦
      (mem_closedBall_zero_iff.mp (hM ⟨x, hx, rfl⟩)).trans (le_max_left _ _)⟩
  choose M hM_nonneg hM_le using hM
  let S : ℝ := (∑ j : Fin m, M j) + 1
  have hS_pos : 0 < S := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hM_nonneg j]
  let η₀ : ℝ := (δ : ℝ) / S
  have hη₀ : 0 < η₀ := div_pos (NNReal.coe_pos.mpr hδ) hS_pos
  rcases AlmostPeriodic.isRelativelyDenseEuclid_iff.mp
      (AlmostPeriodic.isRelativelyDenseEuclid_bohrNeighborhood
        (Finset.image freqs Finset.univ) hη₀) with ⟨l, hl, hdense⟩
  refine ⟨l, hl, fun t₀ _ ↦ ?_⟩
  rcases hdense t₀ with ⟨τ, hτ_bohr, hτ_ball⟩
  refine ⟨τ, ⟨hτ_ball, mem_univ τ⟩, F, fun _ _ _ _ ↦ by simp [idRel_def], ?_⟩
  let D : EuclideanSpace ℝ (Fin n) → X → Y := fun t x ↦ Q (t + τ) x - Q t x
  have hD_trig : IsTrigPoly univ D := (hQ_trig.shift (by simp [lambdaShift_def])).sub hQ_trig
  have hD_small : ∀ (t : EuclideanSpace ℝ (Fin n)), ∀ x ∈ B, ‖D t x‖₊ ≤ δ := fun t x hx ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    have hD_eq : D t x = ∑ j : Fin m,
        (Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ (freqs j) τ : ℂ)) - 1)) • cs j x := by
      simp only [D, Q, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring_nf
    rw [hD_eq]
    have hterm : ∀ j : Fin m,
        ‖(Complex.exp (Complex.I * (inner ℝ (freqs j) t : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ (freqs j) τ : ℂ)) - 1)) • cs j x‖ ≤
          η₀ * M j := fun j ↦ by
      rw [norm_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      have hbohr_j := (AlmostPeriodic.mem_bohrNeighborhood_iff.mp hτ_bohr) (freqs j)
        (Finset.mem_image_of_mem freqs (Finset.mem_univ j))
      exact mul_le_mul hbohr_j.le (hM_le j x hx) (norm_nonneg _) hη₀.le
    refine (norm_sum_le Finset.univ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (by linarith) hη₀.le).trans_eq
      (div_mul_cancel₀ (δ : ℝ) hS_pos.ne')
  have hdom : ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (F · x) ≤
      c' • (weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Q (t + τ) x) (fun t ↦ F (t + τ) x) +
        weightedPhiDiff φ (𝔽 K hK) (D · x) 0 +
        weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Q (t + 0) x) (fun t ↦ F (t + 0) x)) :=
    fun x _ t ↦ by
      have htri : ‖F (t.1 + τ) x - F t.1 x‖₊ ≤
          (‖Q (t.1 + τ) x - F (t.1 + τ) x‖₊ + ‖D t.1 x - 0‖₊) +
            ‖Q (t.1 + 0) x - F (t.1 + 0) x‖₊ := by
        have hrev : ‖Q (t.1 + τ) x - F (t.1 + τ) x‖₊ = ‖F (t.1 + τ) x - Q (t.1 + τ) x‖₊ :=
          NNReal.eq (norm_sub_rev _ _)
        rw [hrev, sub_zero, add_zero]
        calc
          ‖F (t.1 + τ) x - F t.1 x‖₊ =
              ‖((F (t.1 + τ) x - Q (t.1 + τ) x) + D t.1 x) + (Q t.1 x - F t.1 x)‖₊ := by
            congr 1; simp [D]
          _ ≤ ‖(F (t.1 + τ) x - Q (t.1 + τ) x) + D t.1 x‖₊ + ‖Q t.1 x - F t.1 x‖₊ :=
            nnNorm_add_le _ _
          _ ≤ (‖F (t.1 + τ) x - Q (t.1 + τ) x‖₊ + ‖D t.1 x‖₊) + ‖Q t.1 x - F t.1 x‖₊ :=
            add_le_add (nnNorm_add_le _ _) le_rfl
      have hphi3 : ∀ a b d : ℝ≥0, φ ((a + b) + d) ≤ c' * (φ a + φ b + φ d) := fun a b d ↦ by
        calc
          φ ((a + b) + d) ≤ c * (φ (a + b) + φ d) := hc_add (a + b) d
          _ ≤ c * (c * (φ a + φ b) + φ d) :=
            mul_le_mul' le_rfl (add_le_add (hc_add a b) le_rfl)
          _ = (c * c) * (φ a + φ b) + c * φ d := by ring
          _ ≤ c' * (φ a + φ b) + c' * φ d :=
            add_le_add (mul_le_mul' (le_max_left _ _) le_rfl)
              (mul_le_mul' (le_max_right _ _) le_rfl)
          _ = c' * (φ a + φ b + φ d) := by ring
      simp only [weightedPhiDiff_apply, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul]
      exact (mul_le_mul' le_rfl ((hφ_mono htri).trans (hphi3 _ _ _))).trans_eq (by ring)
  choose hw hw_le using fun x (hx : x ∈ B) ↦
    hc3 (hmem τ x) (hc K hK D hD_trig x) (hmem 0 x) hc'_pos (hdom x hx)
  refine ⟨hw, (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦ ?_⟩
  have hp1 : pseudonorm (P K hK) _ (hmem τ x) ≤ η :=
    (le_of_supPseudonormOn_lt_ofReal (hlt τ) hx).le
  have hp2 : pseudonorm (P K hK) _ (hc K hK D hD_trig x) ≤ η :=
    (hδ_small D hD_trig x fun t _ ↦ hD_small t x hx).le
  have hp3 : pseudonorm (P K hK) _ (hmem 0 x) ≤ η :=
    (le_of_supPseudonormOn_lt_ofReal (hlt 0) hx).le
  have hsum : pseudonorm (P K hK) _ (hmem τ x) + pseudonorm (P K hK) _ (hc K hK D hD_trig x) +
      pseudonorm (P K hK) _ (hmem 0 x) ≤ 3 * η := by linarith
  have hbound : fP * (1 + (c' : ℝ)) * (3 * η) ≤ ε := by
    have heq : fP * (1 + (c' : ℝ)) * (3 * η) = 3 * ε / 4 := by
      simp only [η]; field_simp [hC_pos.ne']
    linarith
  exact (hw_le x hx).trans ((mul_le_mul_of_nonneg_left hsum hC_pos.le).trans hbound)

/-- Non-vacuous deduction of `IsLevitanAlmostPeriodic` on `Λ = Λ' = ℝ^n` under `(a)`–`(b)` and
translation-uniform multi-periodic approximation (`Proposition 2.11(ii)`, multi-periodic branch). -/
theorem isLevitanAlmostPeriodic_of_uniformShiftApprox_multiPeriodic {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [NormedAddCommGroup Y]
    {φ : ℝ≥0 → ℝ≥0} {ℬ : Set (Set X)}
    {𝔽 : CompactWeightFamily (univ : Set (EuclideanSpace ℝ (Fin n)))}
    {P : CompactMetricFamily (univ : Set (EuclideanSpace ℝ (Fin n)))}
    {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hφ_mono : Monotone φ) (hφ_add : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y, φ (x + y) ≤ c * (φ x + φ y))
    (hC3 : ∀ K (hK : IsCompactInter univ K), SatisfiesC3 (P K hK))
    (happ : ∀ B ∈ ℬ, ∀ K (hK : IsCompactInter univ K), ∀ ε : ℝ, 0 < ε →
      ∃ Q : EuclideanSpace ℝ (Fin n) → X → Y, IsMultiPeriodic univ Q ∧
        ∃ hmem : ∀ (τ : EuclideanSpace ℝ (Fin n)), ∀ x, weightedPhiDiff φ (𝔽 K hK)
            (fun t ↦ Q (t + τ) x) (fun t ↦ F (t + τ) x) ∈ (P K hK).carrier,
          ∀ τ : EuclideanSpace ℝ (Fin n), supPseudonormOn (P K hK) B
            (fun x ↦ weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Q (t + τ) x) (fun t ↦ F (t + τ) x))
            (fun x _ ↦ hmem τ x) < ENNReal.ofReal ε) :
    IsLevitanAlmostPeriodic univ univ φ 𝔽 ℬ (idRel Y) P F := by
  rcases hφ_add with ⟨c, hc_pos, hc_add⟩
  refine isLevitanAlmostPeriodic_iff.mpr fun B hB ε hε K hK ↦ ?_
  rcases satisfiesC3_iff.mp (hC3 K hK) with ⟨fP, hfP, hc3⟩
  have hC_pos : 0 < fP * (1 + (c : ℝ)) := mul_pos hfP (by positivity)
  let η : ℝ := ε / (4 * (fP * (1 + (c : ℝ))))
  have hη : 0 < η := div_pos hε (by positivity)
  rcases happ B hB K hK η hη with ⟨Q, hQ, hmem, hlt⟩
  rcases isCoordRhoPeriodic_iff.mp (isMultiPeriodic_iff.mp hQ) with ⟨ω, hω_per⟩
  rcases isCoordOmegaRhoPeriodic_iff.mp hω_per with ⟨hω, _, _, hper⟩
  have hper' : ∀ j t x, Q (t + ω j • EuclideanSpace.single j (1 : ℝ)) x = Q t x :=
    fun j t x ↦ by simpa [relImage_def, idRel_def] using hper j t (mem_univ _) x
  let l : ℝ := (∑ j : Fin n, |ω j|) + 1
  have hl : 0 < l := by
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (ω j)]
  refine ⟨l, hl, fun t₀ _ ↦ ?_⟩
  let m : Fin n → ℤ := fun j ↦ ⌊t₀ j / ω j⌋
  let τ : EuclideanSpace ℝ (Fin n) :=
    ∑ j : Fin n, ((m j : ℝ) * ω j) • EuclideanSpace.single j (1 : ℝ)
  have hτ_ball : τ ∈ Metric.closedBall t₀ l := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact (norm_sub_coord_floor_le ω hω t₀).trans (by linarith)
  refine ⟨τ, ⟨hτ_ball, mem_univ τ⟩, F, fun _ _ _ _ ↦ by simp [idRel_def], ?_⟩
  have hQτ : ∀ t x, Q (t + τ) x = Q t x := fun t x ↦
    multiPeriodic_add_coord_sum hper' m Finset.univ t x
  have hdom : ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (F · x) ≤
      c • (weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Q (t + τ) x) (fun t ↦ F (t + τ) x) + 0 +
        weightedPhiDiff φ (𝔽 K hK) (fun t ↦ Q (t + 0) x) (fun t ↦ F (t + 0) x)) :=
    fun x _ t ↦ by
      have htri : ‖F (t.1 + τ) x - F t.1 x‖₊ ≤
          ‖Q (t.1 + τ) x - F (t.1 + τ) x‖₊ + ‖Q (t.1 + 0) x - F (t.1 + 0) x‖₊ := by
        have hrev : ‖Q (t.1 + τ) x - F (t.1 + τ) x‖₊ = ‖F (t.1 + τ) x - Q (t.1 + τ) x‖₊ :=
          NNReal.eq (norm_sub_rev _ _)
        rw [hrev, hQτ t.1 x, add_zero]
        simpa using nnNorm_add_le (F (t.1 + τ) x - Q t.1 x) (Q t.1 x - F t.1 x)
      simp only [weightedPhiDiff_apply, Pi.smul_apply, Pi.add_apply, add_zero, smul_eq_mul]
      exact (mul_le_mul' le_rfl ((hφ_mono htri).trans (hc_add _ _))).trans_eq (by
        simp only [add_zero]; ring)
  choose hw hw_le using fun x (hx : x ∈ B) ↦
    hc3 (hmem τ x) (P K hK).zero_mem (hmem 0 x) hc_pos (hdom x hx)
  refine ⟨hw, (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦ ?_⟩
  have hp1 : pseudonorm (P K hK) _ (hmem τ x) ≤ η :=
    (le_of_supPseudonormOn_lt_ofReal (hlt τ) hx).le
  have hp3 : pseudonorm (P K hK) _ (hmem 0 x) ≤ η :=
    (le_of_supPseudonormOn_lt_ofReal (hlt 0) hx).le
  have hsum : pseudonorm (P K hK) _ (hmem τ x) + pseudonorm (P K hK) 0 (P K hK).zero_mem +
      pseudonorm (P K hK) _ (hmem 0 x) ≤ 2 * η := by rw [pseudonorm_zero]; linarith
  have hbound : fP * (1 + (c : ℝ)) * (2 * η) ≤ ε := by
    have heq : fP * (1 + (c : ℝ)) * (2 * η) = ε / 2 := by
      simp only [η]; field_simp [hC_pos.ne']; ring
    linarith
  exact (hw_le x hx).trans ((mul_le_mul_of_nonneg_left hsum hC_pos.le).trans hbound)

end Proposition211

end Papers.arxiv_2209_13576
