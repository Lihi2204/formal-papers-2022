module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.MFARRFrame

/-!
# Convergence of MFA-RR (Theorem 2, Corollary 1, and FedCluster Comparison)

Frame-constant decaying stepsize schedule, single-frame expected norm contraction (`eqn29`–`eqn31`),
inductive `O(1 / (l + γ))` frame-boundary convergence (`eqn32`–`eqn45`), Theorem 2 (`thm2`,
`eqn46`–`eqn51`), full-gradient specialization Corollary 1 (`corr1`), and the strong-convexity
FedCluster `O(1 / T ^ (1/4))` rate comparison Remark (`samplepaper.tex:372-395`) for Bhuyan,
Moharir, and Joshi (`arXiv:2207.04330v6`, Section 4 and Appendix A.3), formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04330.mfaRRFrameStepsize`, `Papers.arxiv_2207_04330.mfaRRY`,
  `Papers.arxiv_2207_04330.mfaRRZ`, `Papers.arxiv_2207_04330.mfaRRPhi`:
  frame-constant stepsize `α_l = β / (l + γ)` and convergence constants `Y`, `Z`, `ϕ` (`thm2`).
* `Papers.arxiv_2207_04330.mfaRR_frame_norm_sub_le`,
  `Papers.arxiv_2207_04330.mfaRRFrameSeq_norm_sub_le`:
  single-frame contraction (`eqn29`–`eqn31`) and inductive `O(1 / (l + γ))` frame-start bound.
* `Papers.arxiv_2207_04330.thm2_per_model`, `Papers.arxiv_2207_04330.thm2`,
  `Papers.arxiv_2207_04330.corr1`:
  `O(1 / (t / M + γ))` convergence rate of `Δ_{MFA-RR}^(m)(t)` (`samplepaper.tex:346-357`) and
  its full-gradient specialization (`samplepaper.tex:364-370`).
* `Papers.arxiv_2207_04330.norm_grad_ge_mu_mul_norm_sub_of_strongConvexOn`,
  `Papers.arxiv_2207_04330.fedCluster_remark_rate`:
  strong-convexity gradient growth and FedCluster `O(1 / T ^ (1/4))` rate comparison.

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 4 (`thm2`, `corr1`, Remark line 372) and
  Appendix A.3 (`eqn29`–`eqn51`, line 955).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### Stepsize schedule and Theorem 2 constants -/

section Constants

/-- Frame-constant decaying stepsize `α_l = β / (l + γ)` for MFA-RR (`thm2`). -/
def mfaRRFrameStepsize (β γ : ℝ) (l : ℕ) : ℝ := β / ((l : ℝ) + γ)

/-- Definitional expansion of `mfaRRFrameStepsize`. -/
theorem mfaRRFrameStepsize_def (β γ : ℝ) (l : ℕ) :
    mfaRRFrameStepsize β γ l = β / ((l : ℝ) + γ) := by rfl

/-- Evaluation of `mfaRRFrameStepsize`. -/
@[simp, grind =]
theorem mfaRRFrameStepsize_apply (β γ : ℝ) (l : ℕ) :
    mfaRRFrameStepsize β γ l = β / ((l : ℝ) + γ) := by rfl

/-- Positivity of `mfaRRFrameStepsize β γ l` for `1 ≤ l` when `1 / μ < β` and `β * L - 1 < γ`. -/
theorem mfaRRFrameStepsize_pos {μ L β γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) {l : ℕ} (hl : 1 ≤ l) :
    0 < mfaRRFrameStepsize β γ l := by
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hμ) hβ
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hβL : 0 < β * L := mul_pos hβpos hL
  rw [mfaRRFrameStepsize_apply]
  exact div_pos hβpos (by linarith)

/-- Stepsize bound `mfaRRFrameStepsize β γ l ≤ 1 / L` for `1 ≤ l` when `1 / μ < β` and
`β * L - 1 < γ`. -/
theorem mfaRRFrameStepsize_le_inv_L {μ L β γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) {l : ℕ} (hl : 1 ≤ l) :
    mfaRRFrameStepsize β γ l ≤ 1 / L := by
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hμ) hβ
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hβL : 0 < β * L := mul_pos hβpos hL
  have hden : 0 < (l : ℝ) + γ := by linarith
  rw [mfaRRFrameStepsize_apply, div_le_div_iff₀ hden hL]
  linarith

/-- Multi-model frame drift constant `Y = L * G * E ^ 2 * (M - 1) / (2 * M)` (`thm2`). -/
def mfaRRY (L G : ℝ) (M E : ℕ) : ℝ :=
  L * G * (E : ℝ) ^ 2 * ((M : ℝ) - 1) / (2 * M)

/-- Definitional expansion of `mfaRRY`. -/
theorem mfaRRY_def (L G : ℝ) (M E : ℕ) :
    mfaRRY L G M E = L * G * (E : ℝ) ^ 2 * ((M : ℝ) - 1) / (2 * M) := by rfl

/-- Evaluation of `mfaRRY`. -/
@[simp, grind =]
theorem mfaRRY_apply (L G : ℝ) (M E : ℕ) :
    mfaRRY L G M E = L * G * (E : ℝ) ^ 2 * ((M : ℝ) - 1) / (2 * M) := by rfl

/-- Local-step drift constant `Z = L * G * E * (E - 1)` (`thm2`). -/
def mfaRRZ (L G : ℝ) (E : ℕ) : ℝ := L * G * (E : ℝ) * ((E : ℝ) - 1)

/-- Definitional expansion of `mfaRRZ`. -/
theorem mfaRRZ_def (L G : ℝ) (E : ℕ) :
    mfaRRZ L G E = L * G * (E : ℝ) * ((E : ℝ) - 1) := by rfl

/-- Evaluation of `mfaRRZ`. -/
@[simp, grind =]
theorem mfaRRZ_apply (L G : ℝ) (E : ℕ) :
    mfaRRZ L G E = L * G * (E : ℝ) * ((E : ℝ) - 1) := by rfl

/-- Asymptotic convergence numerator `ϕ` in Theorem 2 (`samplepaper.tex:356`). -/
def mfaRRPhi (β μ L γ G V initErr : ℝ) (M E : ℕ) : ℝ :=
  β * E * G * ((M : ℝ) - 1) / M +
    max (β ^ 2 * (mfaRRY L G M E + mfaRRZ L G E + V) / (β * μ - 1)) ((1 + γ) * initErr)

/-- Definitional expansion of `mfaRRPhi`. -/
theorem mfaRRPhi_def (β μ L γ G V initErr : ℝ) (M E : ℕ) :
    mfaRRPhi β μ L γ G V initErr M E =
      β * E * G * ((M : ℝ) - 1) / M +
        max (β ^ 2 * (mfaRRY L G M E + mfaRRZ L G E + V) / (β * μ - 1))
          ((1 + γ) * initErr) := by rfl

/-- Evaluation of `mfaRRPhi`. -/
@[simp, grind =]
theorem mfaRRPhi_apply (β μ L γ G V initErr : ℝ) (M E : ℕ) :
    mfaRRPhi β μ L γ G V initErr M E =
      β * E * G * ((M : ℝ) - 1) / M +
        max (β ^ 2 * (mfaRRY L G M E + mfaRRZ L G E + V) / (β * μ - 1))
          ((1 + γ) * initErr) := by rfl

end Constants

/-! ### Single-frame contraction and inductive frame-boundary bound -/

section FrameConvergence

private lemma integrable_rrTraj_prefix {M K calN : ℕ} (E : ℕ) {sRound : ℕ → ℕ}
    (hsN : ∀ t : ℕ, sRound t ≤ calN) (l : ℕ)
    (φ : (Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1)) → ℝ) :
    Integrable (fun ω : RRTraj M K calN E sRound ↦ φ (fun j ↦ ω j.1))
      (rrTrajMeasure M K calN E sRound) := by
  have : ∀ j : ℕ, IsProbabilityMeasure
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound j)) :=
    fun j ↦ isProbabilityMeasure_rrFrameMeasure fun i ↦ by
      rw [frameBatchSizes_def]; exact hsN (j * M + i.1 + 1)
  have : IsProbabilityMeasure (rrTrajMeasure M K calN E sRound) :=
    isProbabilityMeasure_rrTrajMeasure hsN
  let X : RRTraj M K calN E sRound →
      Π j : Fin l, RRFrameOutcome M K calN E (frameBatchSizes M sRound j.1) :=
    fun ω j ↦ ω j.1
  have hX_meas : Measurable X := Measurable.of_eval fun j ↦ measurable_pi_apply j.1
  refine Integrable.of_bound
    ((measurable_of_countable φ).comp hX_meas).aestronglyMeasurable (∑ x, |φ x|) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (φ x)) (Finset.mem_univ (X ω))

private lemma integrable_mfaRRFrameSeq_sub_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M K calN : ℕ} (E : ℕ) {sRound : ℕ → ℕ}
    (hsN : ∀ t : ℕ, sRound t ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H)
    (α : ℕ → ℝ) (w₀ : Fin M → H) (l : ℕ) (m : Fin M) (wStar : H) :
    Integrable (fun ω : RRTraj M K calN E sRound ↦
        ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar‖)
      (rrTrajMeasure M K calN E sRound) := by
  simpa only [mfaRRFrameSeq_def] using integrable_rrTraj_prefix E hsN l
    (fun x ↦ ‖mfaRRFramePrefixSeq gradSample α w₀ l x m - wStar‖)

private lemma pow_le_self_of_nonneg_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → x ^ n ≤ x
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      rw [pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hx0 _) hx1).trans
        (pow_le_self_of_nonneg_of_le_one hx0 hx1 (n + 1) (by omega))

private lemma frame_noise_coeff_le {M E calN sMin : ℕ} (hM : 1 ≤ M) (hE : 1 ≤ E)
    {β₁ β₂ G : Fin M → ℝ} (m : Fin M) (hβ₂ : 1 ≤ β₂ m) (hG_nn : 0 ≤ G m)
    {αVal V : ℝ} (hα : 0 ≤ αVal) (hV : 0 ≤ V)
    (hSamp : let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      ((calN : ℝ) - sMin) / calN ≤ αVal * (V / (2 * E * Real.sqrt
        (Finset.univ.sup' hne β₁ + Finset.univ.sup' hne β₂ * (Finset.univ.sup' hne G) ^ 2)))) :
    let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    2 * (E : ℝ) * (((calN : ℝ) - sMin) / calN) *
        Real.sqrt (Finset.univ.sup' hne β₁ + Finset.univ.sup' hne β₂ * (G m) ^ 2) ≤
      αVal * V := by
  intro hne
  let β₁Max := Finset.univ.sup' hne β₁
  let β₂Max := Finset.univ.sup' hne β₂
  let GMax := Finset.univ.sup' hne G
  have hG_le : G m ≤ GMax := Finset.le_sup' G (Finset.mem_univ m)
  have hG_sq : (G m) ^ 2 ≤ GMax ^ 2 := (sq_le_sq₀ hG_nn (hG_nn.trans hG_le)).mpr hG_le
  have hβ₂_pos : 0 < β₂Max :=
    lt_of_lt_of_le zero_lt_one (hβ₂.trans (Finset.le_sup' β₂ (Finset.mem_univ m)))
  have hsqrt_le : Real.sqrt (β₁Max + β₂Max * (G m) ^ 2) ≤
      Real.sqrt (β₁Max + β₂Max * GMax ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left hG_sq hβ₂_pos.le))
  let SMax := Real.sqrt (β₁Max + β₂Max * GMax ^ 2)
  rcases (Real.sqrt_nonneg (β₁Max + β₂Max * GMax ^ 2)).eq_or_lt with hS0 | hSpos
  · have hSm0 : Real.sqrt (β₁Max + β₂Max * (G m) ^ 2) = 0 :=
      le_antisymm (hsqrt_le.trans hS0.symm.le) (Real.sqrt_nonneg _)
    rw [hSm0, mul_zero]; exact mul_nonneg hα hV
  · have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
    calc
      2 * (E : ℝ) * (((calN : ℝ) - sMin) / calN) * Real.sqrt (β₁Max + β₂Max * (G m) ^ 2)
        ≤ 2 * (E : ℝ) * (αVal * (V / (2 * E * SMax))) * SMax :=
            mul_le_mul (mul_le_mul_of_nonneg_left hSamp (by positivity)) hsqrt_le
              (Real.sqrt_nonneg _) (by positivity)
      _ = αVal * V := by
            have h2E : (2 : ℝ) * E ≠ 0 := by positivity
            have hSne : SMax ≠ 0 := hSpos.ne'
            field_simp [h2E, hSne]

/-- Single-frame expected distance contraction (`eqn29`–`eqn31`):
`E[‖w_1^{l+1} - w_*‖] ≤ (1 - α_{l+1} * μ) * E[‖w_1^l - w_*‖] + α_{l+1} ^ 2 * (Y + Z + V)`. -/
theorem mfaRR_frame_norm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H]
    {M K calN E sCent : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hsCent1 : 1 ≤ sCent) (hsCentN : sCent ≤ calN)
    {sRound : ℕ → ℕ} (hs1 : ∀ t : ℕ, 1 ≤ sRound t) (hsN : ∀ t : ℕ, sRound t ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
      (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) (w₀ : Fin M → H) (m : Fin M) (l : ℕ)
    {G : Fin M → ℝ}
    (hGlocal : ∀ (ω : RRTraj M K calN E sRound)
      (f : RRFrameOutcome M K calN E (frameBatchSizes M sRound l))
      (j : Fin M) (k : Fin (M * K)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (frameBatchSizes M sRound l j) (G m)
          (rrFrameLocalIter gradSample (mfaRRFrameStepsize β γ (l + 1)) f
            (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω) m j k q.1))
    (hGcent : ∀ (ω : RRTraj M K calN E sRound) (q : Fin E) (k : Fin (M * K)),
      HasBoundedStochGradAt gradSample m k sCent (G m)
        (centralizedGDIter gradSample m (mfaRRFrameStepsize β γ (l + 1))
          (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω m) q.1))
    {V : ℝ} (hV : 0 ≤ V)
    (hSamp : ∀ i : Fin M,
      let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      ((calN : ℝ) - sRound (l * M + i.1 + 1)) / calN ≤ mfaRRFrameStepsize β γ (l + 1) *
        (V / (2 * E * Real.sqrt
          (Finset.univ.sup' hne β₁ + Finset.univ.sup' hne β₂ * (Finset.univ.sup' hne G) ^ 2)))) :
    let α := mfaRRFrameStepsize β γ
    let P := rrTrajMeasure M K calN E sRound
    let wStar := globalMinimizer fSample m
    ∫ ω : RRTraj M K calN E sRound, ‖mfaRRFrameSeq gradSample α w₀ (l + 1) ω m - wStar‖ ∂P ≤
      (1 - α (l + 1) * μ) *
          ∫ ω : RRTraj M K calN E sRound, ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar‖ ∂P +
        α (l + 1) ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E + V) := by
  intro α P wStar
  have hsFrameN : ∀ j : ℕ, ∀ i : Fin M, frameBatchSizes M sRound j i ≤ calN := fun j i ↦ by
    rw [frameBatchSizes_def]; exact hsN (j * M + i.1 + 1)
  have : ∀ j : ℕ, IsProbabilityMeasure
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound j)) :=
    fun j ↦ isProbabilityMeasure_rrFrameMeasure (hsFrameN j)
  have : IsProbabilityMeasure P := isProbabilityMeasure_rrTrajMeasure hsN
  have hN1 : 1 ≤ M * K := Nat.mul_pos hM hK
  have hμL : μ ≤ L :=
    (hconv.strongConvexOn m ⟨0, hN1⟩).le_of_hasLipschitzGrad (hsmooth.hasLipschitzGrad m ⟨0, hN1⟩)
  have hα_pos : 0 < α (l + 1) :=
    mfaRRFrameStepsize_pos hconv.pos hsmooth.pos hβ hγ (Nat.succ_pos l)
  have hα_le : α (l + 1) ≤ 1 / L :=
    mfaRRFrameStepsize_le_inv_L hconv.pos hsmooth.pos hβ hγ (Nat.succ_pos l)
  have h1αμ_nn : 0 ≤ 1 - α (l + 1) * μ := by
    have h1 : α (l + 1) * μ ≤ (1 / L) * μ := mul_le_mul_of_nonneg_right hα_le hconv.pos.le
    rw [one_div_mul_eq_div] at h1
    exact sub_nonneg.mpr (h1.trans ((div_le_one hsmooth.pos).mpr hμL))
  have h1αμ_le : 1 - α (l + 1) * μ ≤ 1 := by linarith [mul_pos hα_pos hconv.pos]
  let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let μFrame := rrFrameMeasure M K calN E (frameBatchSizes M sRound l)
  obtain ⟨ω₀⟩ : Nonempty (RRTraj M K calN E sRound) :=
    ⟨fun j ↦ Classical.choice (nonempty_rrFrameOutcome (hsFrameN j))⟩
  have hG_nn : 0 ≤ G m := (hGcent ω₀ ⟨0, hE⟩ ⟨0, hN1⟩).nonneg
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne (frameBatchSizes M sRound l)
  let sMin : ℕ := Finset.univ.inf' hne (frameBatchSizes M sRound l)
  have hsMin_ge : 1 ≤ sMin := by
    change 1 ≤ Finset.univ.inf' hne (frameBatchSizes M sRound l)
    rw [hi₀, frameBatchSizes_def]; exact hs1 (l * M + i₀.1 + 1)
  have hsFrame_bds : ∀ i : Fin M, sMin ≤ frameBatchSizes M sRound l i ∧
      frameBatchSizes M sRound l i ≤ calN :=
    fun i ↦ ⟨Finset.inf'_le (frameBatchSizes M sRound l) (Finset.mem_univ i), hsFrameN l i⟩
  have hnoise_coeff := frame_noise_coeff_le hM hE m (hper.coeff_bounds m).2 hG_nn hα_pos.le hV
    (by
      change ((calN : ℝ) - (Finset.univ.inf' hne (frameBatchSizes M sRound l) : ℕ)) / calN ≤ _
      rw [hi₀, frameBatchSizes_def]; exact hSamp i₀)
  have hpt : ∀ ω : RRTraj M K calN E sRound,
      (∫ o : RRFrameOutcome M K calN E (frameBatchSizes M sRound l),
        ‖mfaRRSubroundSeq gradSample (α (l + 1)) o (mfaRRFrameSeq gradSample α w₀ l ω) M m -
          wStar‖ ∂μFrame) ≤
      (1 - α (l + 1) * μ) * ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar‖ +
        α (l + 1) ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E + V) := by
    intro ω
    let wInit := mfaRRFrameSeq gradSample α w₀ l ω
    have hframe := integral_mfaRRSubroundSeq_frame_norm_sub_le (E := E) (hsFrameN l)
      gradSample hα_pos.le wInit m wStar
    have hlem2 := lemma2_centralized_gd_contraction hN1 hconv hsmooth hα_pos.le hα_le m
      (wInit m) E
    have hpow : (1 - α (l + 1) * μ) ^ E * ‖wInit m - wStar‖ ≤
        (1 - α (l + 1) * μ) * ‖wInit m - wStar‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_self_of_nonneg_of_le_one h1αμ_nn h1αμ_le E hE) (norm_nonneg _)
    have hlem3 := lemma3_drift_bound hM hK hE hsCent1 hsCentN (hsFrameN l)
      hsmooth hα_pos.le wInit m G (hGlocal ω) (hGcent ω)
    have hlem4 := lemma4_noise_bound_max hM hK hE hsMin_ge hsFrame_bds hper (α (l + 1)) wInit m
      (hGlocal ω)
    have hd_mul : α (l + 1) * ∫ o, ‖rrFrameDriftErr gradSample (α (l + 1)) o wInit m‖ ∂μFrame ≤
        α (l + 1) ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E) := by
      refine (mul_le_mul_of_nonneg_left hlem3 hα_pos.le).trans_eq ?_
      rw [mfaRRY_apply, mfaRRZ_apply]; ring
    have hn_mul : α (l + 1) * ∫ o, ‖rrFrameNoiseErr gradSample (α (l + 1)) o wInit m‖ ∂μFrame ≤
        α (l + 1) ^ 2 * V :=
      (mul_le_mul_of_nonneg_left (hlem4.trans hnoise_coeff) hα_pos.le).trans_eq (by ring)
    linarith
  let fStep : (Fin M → H) → RRFrameOutcome M K calN E (frameBatchSizes M sRound l) → ℝ :=
    fun wInit o ↦ ‖mfaRRSubroundSeq gradSample (α (l + 1)) o wInit M m - wStar‖
  have hfub := integral_rrTrajMeasure_frame hsN gradSample α w₀ l fStep
  have hlhs : ∫ ω, ‖mfaRRFrameSeq gradSample α w₀ (l + 1) ω m - wStar‖ ∂P =
      ∫ ω, (∫ o, fStep (mfaRRFrameSeq gradSample α w₀ l ω) o ∂μFrame) ∂P := by
    rw [← hfub]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp only [fStep,
      mfaRRFrameSeq_succ])
  have hint_l : Integrable (fun ω : RRTraj M K calN E sRound ↦
      ∫ o, fStep (mfaRRFrameSeq gradSample α w₀ l ω) o ∂μFrame) P := by
    simpa only [mfaRRFrameSeq_def] using integrable_rrTraj_prefix E hsN l
      (fun x ↦ ∫ o, fStep (mfaRRFramePrefixSeq gradSample α w₀ l x) o ∂μFrame)
  have hint_norm := integrable_mfaRRFrameSeq_sub_norm E hsN gradSample α w₀ l m wStar
  have hint_r : Integrable (fun ω : RRTraj M K calN E sRound ↦
      (1 - α (l + 1) * μ) * ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar‖ +
        α (l + 1) ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E + V)) P :=
    (hint_norm.const_mul _).add (integrable_const _)
  have hmono := integral_mono hint_l hint_r hpt
  rw [integral_add (hint_norm.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  exact hlhs.trans_le hmono

private lemma frame_rec_alg {β μ u ν C : ℝ} (hu_pos : 0 < u) (hν_nn : 0 ≤ ν)
    (hνC : β ^ 2 * C ≤ (β * μ - 1) * ν) (h1 : 0 ≤ 1 - (β / u) * μ)
    {E_l : ℝ} (ih : E_l ≤ ν / u) :
    (1 - (β / u) * μ) * E_l + (β / u) ^ 2 * C ≤ ν / (u + 1) := by
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hu1 : 0 < u + 1 := by linarith
  have hstep_ih : (1 - (β / u) * μ) * E_l + (β / u) ^ 2 * C ≤
      (1 - (β / u) * μ) * (ν / u) + (β / u) ^ 2 * C := by
    linarith [mul_le_mul_of_nonneg_left ih h1]
  have halg : (1 - (β / u) * μ) * (ν / u) + (β / u) ^ 2 * C =
      (u - 1) * ν / u ^ 2 - ((β * μ - 1) * ν - β ^ 2 * C) / u ^ 2 := by
    field_simp [hu_ne]; ring
  have hdrop : 0 ≤ ((β * μ - 1) * ν - β ^ 2 * C) / u ^ 2 :=
    div_nonneg (sub_nonneg.mpr hνC) (sq_nonneg u)
  have hfrac : (u - 1) * ν / u ^ 2 ≤ ν / (u + 1) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hu_pos) hu1]; nlinarith
  linarith

/-- Inductive frame-start convergence bound (`eqn32`–`eqn45`):
`E[‖mfaRRFrameSeq ... l ω m - wStar‖] ≤ ν_RR / ((l + 1 : ℝ) + γ)` for all `l : ℕ`. -/
theorem mfaRRFrameSeq_norm_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H]
    {M K calN E sCent : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hsCent1 : 1 ≤ sCent) (hsCentN : sCent ≤ calN)
    {sRound : ℕ → ℕ} (hs1 : ∀ t : ℕ, 1 ≤ sRound t) (hsN : ∀ t : ℕ, sRound t ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
      (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) (w₀ : Fin M → H) (m : Fin M)
    {G : Fin M → ℝ}
    (hGlocal : ∀ (l : ℕ) (ω : RRTraj M K calN E sRound)
      (f : RRFrameOutcome M K calN E (frameBatchSizes M sRound l))
      (j : Fin M) (k : Fin (M * K)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (frameBatchSizes M sRound l j) (G m)
          (rrFrameLocalIter gradSample (mfaRRFrameStepsize β γ (l + 1)) f
            (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω) m j k q.1))
    (hGcent : ∀ (l : ℕ) (ω : RRTraj M K calN E sRound) (q : Fin E) (k : Fin (M * K)),
      HasBoundedStochGradAt gradSample m k sCent (G m)
        (centralizedGDIter gradSample m (mfaRRFrameStepsize β γ (l + 1))
          (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω m) q.1))
    {V : ℝ} (hV : 0 ≤ V)
    (hSamp : ∀ t : ℕ, 1 ≤ t →
      let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      ((calN : ℝ) - sRound t) / calN ≤ mfaRRFrameStepsize β γ ((t - 1) / M + 1) *
        (V / (2 * E * Real.sqrt
          (Finset.univ.sup' hne β₁ + Finset.univ.sup' hne β₂ * (Finset.univ.sup' hne G) ^ 2)))) :
    let α := mfaRRFrameStepsize β γ
    let P := rrTrajMeasure M K calN E sRound
    let wStar := globalMinimizer fSample m
    let initErr := ∫ ω : RRTraj M K calN E sRound, ‖mfaRRFrameSeq gradSample α w₀ 0 ω m - wStar‖ ∂P
    let ν := max (β ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E + V) / (β * μ - 1))
      ((1 + γ) * initErr)
    ∀ l : ℕ, ∫ ω : RRTraj M K calN E sRound, ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar‖ ∂P ≤
      ν / ((l + 1 : ℝ) + γ) := by
  intro α P wStar initErr ν l
  have hN1 : 1 ≤ M * K := Nat.mul_pos hM hK
  have hμL : μ ≤ L :=
    (hconv.strongConvexOn m ⟨0, hN1⟩).le_of_hasLipschitzGrad (hsmooth.hasLipschitzGrad m ⟨0, hN1⟩)
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hconv.pos) hβ
  have hβμ : 0 < β * μ - 1 := by have := (div_lt_iff₀ hconv.pos).mp hβ; linarith
  have h1γ : 0 < 1 + γ := by have : 0 < β * L := mul_pos hβpos hsmooth.pos; linarith
  have hν_nn : 0 ≤ ν :=
    le_max_of_le_right (mul_nonneg h1γ.le (integral_nonneg fun _ ↦ norm_nonneg _))
  have hν_left : β ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E + V) ≤ (β * μ - 1) * ν :=
    ((div_le_iff₀ hβμ).mp (le_max_left _ _)).trans_eq (mul_comm _ _)
  have hν_right : (1 + γ) * initErr ≤ ν := le_max_right _ _
  induction l with
  | zero =>
      simp only [CharP.cast_eq_zero, zero_add]
      exact (le_div_iff₀ h1γ).mpr (by linarith [hν_right])
  | succ l ih =>
      have hSamp_l : ∀ i : Fin M,
          let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
          ((calN : ℝ) - sRound (l * M + i.1 + 1)) / calN ≤
            α (l + 1) * (V / (2 * E * Real.sqrt
              (Finset.univ.sup' hne β₁ +
                Finset.univ.sup' hne β₂ * (Finset.univ.sup' hne G) ^ 2))) := by
        intro i
        have ht1 : 1 ≤ l * M + i.1 + 1 := by omega
        have hdiv : (l * M + i.1 + 1 - 1) / M + 1 = l + 1 := by
          rw [Nat.add_sub_cancel, Nat.mul_comm l M, Nat.mul_add_div hM, Nat.div_eq_of_lt i.isLt,
            add_zero]
        simpa only [α, hdiv] using hSamp (l * M + i.1 + 1) ht1
      have hstep := mfaRR_frame_norm_sub_le hM hK hE hsCent1 hsCentN hs1 hsN hconv hsmooth
        hper hβ hγ w₀ m l (hGlocal l) (hGcent l) hV hSamp_l
      let u : ℝ := (l + 1 : ℝ) + γ
      have hu_pos : 0 < u := by
        have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
        dsimp only [u]; linarith
      have hα_eq : α (l + 1) = β / u := by
        dsimp only [α]; rw [mfaRRFrameStepsize_apply]; push_cast; rfl
      have hα_le : α (l + 1) ≤ 1 / L :=
        mfaRRFrameStepsize_le_inv_L hconv.pos hsmooth.pos hβ hγ (Nat.succ_pos l)
      have h1αμ_nn : 0 ≤ 1 - (β / u) * μ := by
        rw [← hα_eq]
        have h1 : α (l + 1) * μ ≤ (1 / L) * μ := mul_le_mul_of_nonneg_right hα_le hconv.pos.le
        rw [one_div_mul_eq_div] at h1
        exact sub_nonneg.mpr (h1.trans ((div_le_one hsmooth.pos).mpr hμL))
      have halg := frame_rec_alg hu_pos hν_nn hν_left h1αμ_nn (by simpa [u] using ih)
      rw [← hα_eq] at halg
      have hu_succ : ((l + 1 : ℕ) + 1 : ℝ) + γ = u + 1 := by dsimp only [u]; push_cast; ring
      rw [hu_succ]
      exact hstep.trans halg

end FrameConvergence

/-! ### Theorem 2, Corollary 1, and FedCluster Comparison Remark -/

section Theorem2

private lemma mfaRR_round_disp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M K calN E : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {sRound : ℕ → ℕ} (hsN : ∀ r : ℕ, sRound r ≤ calN)
    (gradSample : Fin M → Fin (M * K) → Fin calN → H → H) {α : ℕ → ℝ} {t : ℕ}
    (hα : 0 ≤ α ((t - 1) / M + 1)) (w₀ : Fin M → H) (m : Fin M) {G : Fin M → ℝ}
    (hG_nn : 0 ≤ G m)
    (hGlocal : ∀ (ω : RRTraj M K calN E sRound)
      (f : RRFrameOutcome M K calN E (frameBatchSizes M sRound ((t - 1) / M)))
      (j : Fin M) (k : Fin (M * K)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (frameBatchSizes M sRound ((t - 1) / M) j) (G m)
          (rrFrameLocalIter gradSample (α ((t - 1) / M + 1)) f
            (mfaRRFrameSeq gradSample α w₀ ((t - 1) / M) ω) m j k q.1)) :
    let l := (t - 1) / M
    let P := rrTrajMeasure M K calN E sRound
    ∫ ω : RRTraj M K calN E sRound,
        ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖ ∂P ≤
      α (l + 1) * ((M : ℝ) - 1) * E * G m / M := by
  intro l P
  have hsFrameN : ∀ r : Fin M, frameBatchSizes M sRound l r ≤ calN := fun r ↦ by
    rw [frameBatchSizes_def]; exact hsN (l * M + r.1 + 1)
  have : ∀ j : ℕ, IsProbabilityMeasure
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound j)) :=
    fun j ↦ isProbabilityMeasure_rrFrameMeasure fun r ↦ by
      rw [frameBatchSizes_def]; exact hsN (j * M + r.1 + 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_rrTrajMeasure hsN
  let i : ℕ := (t - 1) % M
  have hi_lt : i < M := Nat.mod_lt _ hM
  let μFrame := rrFrameMeasure M K calN E (frameBatchSizes M sRound l)
  let fDisp : (Fin M → H) → RRFrameOutcome M K calN E (frameBatchSizes M sRound l) → ℝ :=
    fun wInit o ↦ ‖mfaRRSubroundSeq gradSample (α (l + 1)) o wInit 0 m -
      mfaRRSubroundSeq gradSample (α (l + 1)) o wInit i m‖
  have hfub := integral_rrTrajMeasure_frame hsN gradSample α w₀ l fDisp
  have hlhs : ∫ ω, ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖ ∂P =
      ∫ ω, (∫ o, fDisp (mfaRRFrameSeq gradSample α w₀ l ω) o ∂μFrame) ∂P := by
    rw [← hfub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h0 : mfaRRFrameSeq gradSample α w₀ l ω m =
        mfaRRSubroundSeq gradSample (α (l + 1)) (ω l) (mfaRRFrameSeq gradSample α w₀ l ω) 0 m :=
      (congrFun (mfaRRSubroundSeq_zero gradSample (α (l + 1)) (ω l)
        (mfaRRFrameSeq gradSample α w₀ l ω)) m).symm
    dsimp only [fDisp]
    rw [mfaRRWeight_def, ← h0, norm_sub_rev]
  have hpt : ∀ ω : RRTraj M K calN E sRound,
      (∫ o, fDisp (mfaRRFrameSeq gradSample α w₀ l ω) o ∂μFrame) ≤
        α (l + 1) * (i : ℝ) * E * G m / M := fun ω ↦
    rrFrame_subround_disp_le hM hK hsFrameN gradSample hα
      (mfaRRFrameSeq gradSample α w₀ l ω) m G (hGlocal ω) hi_lt.le
  have hint : Integrable (fun ω : RRTraj M K calN E sRound ↦
      ∫ o, fDisp (mfaRRFrameSeq gradSample α w₀ l ω) o ∂μFrame) P := by
    simpa only [mfaRRFrameSeq_def] using integrable_rrTraj_prefix E hsN l
      (fun x ↦ ∫ o, fDisp (mfaRRFramePrefixSeq gradSample α w₀ l x) o ∂μFrame)
  have hint_bd : (∫ ω : RRTraj M K calN E sRound,
      ∫ o : RRFrameOutcome M K calN E (frameBatchSizes M sRound l),
        fDisp (mfaRRFrameSeq gradSample α w₀ l ω) o ∂μFrame ∂P) ≤
      α (l + 1) * (i : ℝ) * E * G m / M :=
    (integral_mono hint (integrable_const _) hpt).trans_eq (by simp)
  have hi_le : (i : ℝ) ≤ (M : ℝ) - 1 := by
    have : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi_lt
    linarith
  rw [hlhs]
  refine hint_bd.trans ?_
  gcongr

/-- Per-model form of **Theorem 2 (`thm2`, `samplepaper.tex:346-357`, `eqn46`–`eqn51`)** for
MFA-RR with decaying frame-constant stepsize `α_l = β / (l + γ)`. -/
theorem thm2_per_model {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H]
    {M K calN E sCent : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hsCent1 : 1 ≤ sCent) (hsCentN : sCent ≤ calN)
    {sRound : ℕ → ℕ} (hs1 : ∀ t : ℕ, 1 ≤ sRound t) (hsN : ∀ t : ℕ, sRound t ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
      (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) (w₀ : Fin M → H) (m : Fin M)
    {G : Fin M → ℝ}
    (hGlocal : ∀ (l : ℕ) (ω : RRTraj M K calN E sRound)
      (f : RRFrameOutcome M K calN E (frameBatchSizes M sRound l))
      (j : Fin M) (k : Fin (M * K)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (frameBatchSizes M sRound l j) (G m)
          (rrFrameLocalIter gradSample (mfaRRFrameStepsize β γ (l + 1)) f
            (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω) m j k q.1))
    (hGcent : ∀ (l : ℕ) (ω : RRTraj M K calN E sRound) (q : Fin E) (k : Fin (M * K)),
      HasBoundedStochGradAt gradSample m k sCent (G m)
        (centralizedGDIter gradSample m (mfaRRFrameStepsize β γ (l + 1))
          (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω m) q.1))
    {V : ℝ} (hV : 0 ≤ V)
    (hSamp : ∀ t : ℕ, 1 ≤ t →
      let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      ((calN : ℝ) - sRound t) / calN ≤ mfaRRFrameStepsize β γ ((t - 1) / M + 1) *
        (V / (2 * E * Real.sqrt
          (Finset.univ.sup' hne β₁ + Finset.univ.sup' hne β₂ * (Finset.univ.sup' hne G) ^ 2))))
    {t : ℕ} (ht : 1 ≤ t) :
    let α := mfaRRFrameStepsize β γ
    let P := rrTrajMeasure M K calN E sRound
    let wStar := globalMinimizer fSample
    perfMetric P (mfaRRWeight gradSample α w₀) wStar m t ≤
      mfaRRPhi β μ L γ (G m) V (perfMetric P (mfaRRWeight gradSample α w₀) wStar m 1) M E /
        ((t : ℝ) / M + γ) := by
  intro α P wStar
  have : ∀ j : ℕ, IsProbabilityMeasure
      (rrFrameMeasure M K calN E (frameBatchSizes M sRound j)) :=
    fun j ↦ isProbabilityMeasure_rrFrameMeasure fun r ↦ by
      rw [frameBatchSizes_def]; exact hsN (j * M + r.1 + 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_rrTrajMeasure hsN
  have hN1 : 1 ≤ M * K := Nat.mul_pos hM hK
  have hμL : μ ≤ L :=
    (hconv.strongConvexOn m ⟨0, hN1⟩).le_of_hasLipschitzGrad (hsmooth.hasLipschitzGrad m ⟨0, hN1⟩)
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hconv.pos) hβ
  have hγpos : 0 < γ := by
    have h1 : 1 < β * μ := (div_lt_iff₀ hconv.pos).mp hβ
    have h2 : β * μ ≤ β * L := mul_le_mul_of_nonneg_left hμL hβpos.le
    linarith
  let l : ℕ := (t - 1) / M
  have hα_pos : 0 < α (l + 1) :=
    mfaRRFrameStepsize_pos hconv.pos hsmooth.pos hβ hγ (Nat.succ_pos l)
  obtain ⟨ω₀⟩ : Nonempty (RRTraj M K calN E sRound) :=
    ⟨fun j ↦ Classical.choice (nonempty_rrFrameOutcome fun r ↦ by
      rw [frameBatchSizes_def]; exact hsN (j * M + r.1 + 1))⟩
  have hG_nn : 0 ≤ G m := (hGcent l ω₀ ⟨0, hE⟩ ⟨0, hN1⟩).nonneg
  let initErr := perfMetric P (mfaRRWeight gradSample α w₀) wStar m 1
  have hinit_nn : 0 ≤ initErr := by
    dsimp only [initErr]; rw [perfMetric_def]; exact integral_nonneg fun _ ↦ norm_nonneg _
  let ν := max (β ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E + V) / (β * μ - 1))
    ((1 + γ) * initErr)
  have hν_nn : 0 ≤ ν := le_max_of_le_right (mul_nonneg (by positivity) hinit_nn)
  have hinit_eq : ∫ ω : RRTraj M K calN E sRound,
      ‖mfaRRFrameSeq gradSample α w₀ 0 ω m - wStar m‖ ∂P = initErr := by
    dsimp only [initErr]; rw [perfMetric_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [mfaRRFrameSeq_zero, mfaRRWeight_one]
  have hframe_bd : ∫ ω : RRTraj M K calN E sRound,
      ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar m‖ ∂P ≤ ν / ((l + 1 : ℝ) + γ) := by
    have h := mfaRRFrameSeq_norm_sub_le hM hK hE hsCent1 hsCentN hs1 hsN hconv hsmooth hper hβ hγ
      w₀ m hGlocal hGcent hV hSamp l
    rwa [hinit_eq] at h
  have hdisp_bd : ∫ ω : RRTraj M K calN E sRound,
      ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖ ∂P ≤
      (β * E * G m * ((M : ℝ) - 1) / M) / ((l + 1 : ℝ) + γ) := by
    have hd := mfaRR_round_disp_le hM hK hsN gradSample hα_pos.le w₀ m hG_nn (hGlocal l)
    refine hd.trans_eq ?_
    dsimp only [α]; rw [mfaRRFrameStepsize_apply]; push_cast; ring
  have hint_w : Integrable (fun ω : RRTraj M K calN E sRound ↦
      ‖mfaRRWeight gradSample α w₀ t ω m - wStar m‖) P := by
    dsimp only [α, P, wStar, l]
    simpa only [mfaRRWeight_def, mfaRRFrameSeq_def, Fin.val_castSucc] using
      integrable_rrTraj_prefix E hsN ((t - 1) / M + 1) fun x ↦
        ‖mfaRRSubroundSeq gradSample (mfaRRFrameStepsize β γ ((t - 1) / M + 1))
          (x ⟨(t - 1) / M, Nat.lt_succ_self ((t - 1) / M)⟩)
          (mfaRRFramePrefixSeq gradSample (mfaRRFrameStepsize β γ) w₀ ((t - 1) / M)
            (fun j ↦ x j.castSucc)) ((t - 1) % M) m -
          globalMinimizer fSample m‖
  have hint_disp : Integrable (fun ω : RRTraj M K calN E sRound ↦
      ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖) P := by
    dsimp only [α, P, wStar, l]
    simpa only [mfaRRWeight_def, mfaRRFrameSeq_def, Fin.val_castSucc] using
      integrable_rrTraj_prefix E hsN ((t - 1) / M + 1) fun x ↦
        ‖mfaRRSubroundSeq gradSample (mfaRRFrameStepsize β γ ((t - 1) / M + 1))
          (x ⟨(t - 1) / M, Nat.lt_succ_self ((t - 1) / M)⟩)
          (mfaRRFramePrefixSeq gradSample (mfaRRFrameStepsize β γ) w₀ ((t - 1) / M)
            (fun j ↦ x j.castSucc)) ((t - 1) % M) m -
          mfaRRFramePrefixSeq gradSample (mfaRRFrameStepsize β γ) w₀ ((t - 1) / M)
            (fun j ↦ x j.castSucc) m‖
  have hint_frame := integrable_mfaRRFrameSeq_sub_norm E hsN gradSample α w₀ l m (wStar m)
  have htri : ∀ ω : RRTraj M K calN E sRound,
      ‖mfaRRWeight gradSample α w₀ t ω m - wStar m‖ ≤
        ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖ +
          ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar m‖ := fun ω ↦ by
    have hsplit : mfaRRWeight gradSample α w₀ t ω m - wStar m =
        (mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m) +
          (mfaRRFrameSeq gradSample α w₀ l ω m - wStar m) := by abel
    rw [hsplit]; exact norm_add_le _ _
  have hsum_bd : perfMetric P (mfaRRWeight gradSample α w₀) wStar m t ≤
      mfaRRPhi β μ L γ (G m) V initErr M E / ((l + 1 : ℝ) + γ) := by
    rw [perfMetric_def]
    calc
      ∫ ω, ‖mfaRRWeight gradSample α w₀ t ω m - wStar m‖ ∂P
        ≤ ∫ ω, ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖ +
            ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar m‖ ∂P :=
            integral_mono hint_w (hint_disp.add hint_frame) htri
      _ = (∫ ω, ‖mfaRRWeight gradSample α w₀ t ω m - mfaRRFrameSeq gradSample α w₀ l ω m‖ ∂P) +
            ∫ ω, ‖mfaRRFrameSeq gradSample α w₀ l ω m - wStar m‖ ∂P :=
            integral_add hint_disp hint_frame
      _ ≤ (β * E * G m * ((M : ℝ) - 1) / M) / ((l + 1 : ℝ) + γ) + ν / ((l + 1 : ℝ) + γ) :=
            add_le_add hdisp_bd hframe_bd
      _ = mfaRRPhi β μ L γ (G m) V initErr M E / ((l + 1 : ℝ) + γ) := by
            rw [mfaRRPhi_apply, add_div]
  have ht_div_le : (t : ℝ) / M ≤ (l + 1 : ℝ) := by
    have hdivmod : M * l + (t - 1) % M = t - 1 := Nat.div_add_mod (t - 1) M
    have hmul : M * (l + 1) = M * l + M := Nat.mul_succ M l
    have hmod : (t - 1) % M < M := Nat.mod_lt _ hM
    have ht_le : t ≤ M * (l + 1) := by omega
    have htR : (t : ℝ) ≤ (M : ℝ) * ((l : ℝ) + 1) := by exact_mod_cast ht_le
    exact (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr (by linarith)
  have ht_den_pos : 0 < (t : ℝ) / M + γ := by
    have h1 : (0 : ℝ) < (t : ℝ) / M := div_pos (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hM)
    linarith
  have hphi_nn : 0 ≤ mfaRRPhi β μ L γ (G m) V initErr M E := by
    rw [mfaRRPhi_apply]
    have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hM)
    exact add_nonneg (by positivity) hν_nn
  exact hsum_bd.trans (div_le_div_of_nonneg_left hphi_nn ht_den_pos (by linarith))

/-- **Theorem 2 (`thm2`, `samplepaper.tex:346-357`, `eqn46`–`eqn51`):** under Assumptions 1–4,
stepsize `α_l = β / (l + γ)` with `β > 1 / μ` and `γ > β * L - 1`, and sample-size schedule
`(calN - sRound t) / calN ≤ α_{1 + ⌊(t-1)/M⌋} * (V / (2 * E * √(β₁Max + β₂Max * GMax ^ 2)))`,
for all `M ≥ 1`, `K ≥ 1`, `E ≥ 1`, and `t ≥ 1`,
`Δ_{MFA-RR}^(m)(t) ≤ ϕ / (t / M + γ)`. -/
theorem thm2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H]
    {M K calN E sCent : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E)
    (hsCent1 : 1 ≤ sCent) (hsCentN : sCent ≤ calN)
    {sRound : ℕ → ℕ} (hs1 : ∀ t : ℕ, 1 ≤ sRound t) (hsN : ∀ t : ℕ, sRound t ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
      (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) (w₀ : Fin M → H)
    {G : Fin M → ℝ}
    (hGlocal : ∀ (l : ℕ) (ω : RRTraj M K calN E sRound) (m : Fin M)
      (f : RRFrameOutcome M K calN E (frameBatchSizes M sRound l))
      (j : Fin M) (k : Fin (M * K)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (frameBatchSizes M sRound l j) (G m)
          (rrFrameLocalIter gradSample (mfaRRFrameStepsize β γ (l + 1)) f
            (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω) m j k q.1))
    (hGcent : ∀ (l : ℕ) (ω : RRTraj M K calN E sRound) (m : Fin M) (q : Fin E) (k : Fin (M * K)),
      HasBoundedStochGradAt gradSample m k sCent (G m)
        (centralizedGDIter gradSample m (mfaRRFrameStepsize β γ (l + 1))
          (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω m) q.1))
    {V : ℝ} (hV : 0 ≤ V)
    (hSamp : ∀ t : ℕ, 1 ≤ t →
      let hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      ((calN : ℝ) - sRound t) / calN ≤ mfaRRFrameStepsize β γ ((t - 1) / M + 1) *
        (V / (2 * E * Real.sqrt
          (Finset.univ.sup' hne β₁ + Finset.univ.sup' hne β₂ * (Finset.univ.sup' hne G) ^ 2))))
    (m : Fin M) {t : ℕ} (ht : 1 ≤ t) :
    let α := mfaRRFrameStepsize β γ
    let P := rrTrajMeasure M K calN E sRound
    let wStar := globalMinimizer fSample
    perfMetric P (mfaRRWeight gradSample α w₀) wStar m t ≤
      mfaRRPhi β μ L γ (G m) V (perfMetric P (mfaRRWeight gradSample α w₀) wStar m 1) M E /
        ((t : ℝ) / M + γ) :=
  thm2_per_model hM hK hE hsCent1 hsCentN hs1 hsN hconv hsmooth hper hβ hγ w₀ m
    (fun l ω ↦ hGlocal l ω m) (fun l ω ↦ hGcent l ω m) hV hSamp ht

/-- **Corollary 1 (`corr1`, `samplepaper.tex:364-370`):** full-gradient specialization of
Theorem 2 (`sRound := fun _ ↦ calN`, `V = 0`). -/
theorem corr1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Nontrivial H]
    {M K calN E : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hE : 1 ≤ E) (hcalN : 1 ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin (M * K) → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin (M * K) → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
      (hsmooth : HasLipschitzGradClients L fSample gradSample)
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {β γ : ℝ} (hβ : 1 / μ < β) (hγ : β * L - 1 < γ) (w₀ : Fin M → H)
    {G : Fin M → ℝ}
    (hGlocal : ∀ (l : ℕ) (ω : RRTraj M K calN E (fun _ ↦ calN)) (m : Fin M)
      (f : RRFrameOutcome M K calN E (frameBatchSizes M (fun _ ↦ calN) l))
      (j : Fin M) (k : Fin (M * K)), k ∈ mfaRRSubset f.perm j m → ∀ q : Fin E,
        HasBoundedStochGradAt gradSample m k (frameBatchSizes M (fun _ ↦ calN) l j) (G m)
          (rrFrameLocalIter gradSample (mfaRRFrameStepsize β γ (l + 1)) f
            (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω) m j k q.1))
    (hGcent : ∀ (l : ℕ) (ω : RRTraj M K calN E (fun _ ↦ calN)) (m : Fin M)
      (q : Fin E) (k : Fin (M * K)),
        HasBoundedStochGradAt gradSample m k calN (G m)
          (centralizedGDIter gradSample m (mfaRRFrameStepsize β γ (l + 1))
            (mfaRRFrameSeq gradSample (mfaRRFrameStepsize β γ) w₀ l ω m) q.1))
    (m : Fin M) {t : ℕ} (ht : 1 ≤ t) :
    let α := mfaRRFrameStepsize β γ
    let P := rrTrajMeasure M K calN E (fun _ ↦ calN)
    let wStar := globalMinimizer fSample
    perfMetric P (mfaRRWeight gradSample α w₀) wStar m t ≤
      (β * E * G m * ((M : ℝ) - 1) / M +
        max (β ^ 2 * (mfaRRY L (G m) M E + mfaRRZ L (G m) E) / (β * μ - 1))
          ((1 + γ) * perfMetric P (mfaRRWeight gradSample α w₀) wStar m 1)) /
        ((t : ℝ) / M + γ) := by
  have h := thm2_per_model hM hK hE hcalN le_rfl (fun _ ↦ hcalN) (fun _ ↦ le_rfl)
    hconv hsmooth hper hβ hγ w₀ m (fun l ω ↦ hGlocal l ω m) (fun l ω ↦ hGcent l ω m)
    le_rfl (fun r _ ↦ by simp) ht
  simpa only [mfaRRPhi_apply, add_zero] using h

end Theorem2

/-! ### Strong-convexity gradient growth and FedCluster comparison Remark -/

section FedClusterRemark

/-- First-order gradient growth for a differentiable `μ`-strongly convex function on `Set.univ`:
`μ * ‖x - xStar‖ ≤ ‖g x‖` at any global minimizer `xStar` (`samplepaper.tex:382`). -/
theorem norm_grad_ge_mu_mul_norm_sub_of_strongConvexOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {f : H → ℝ} {g : H → H}
    (hf : StrongConvexOn univ μ f) {x xStar : H}
    (hd : HasFDerivAt f (innerSL ℝ (g x)) x) (hmin : IsMinOn f univ xStar) :
    μ * ‖x - xStar‖ ≤ ‖g x‖ := by
  by_cases hxx : ‖x - xStar‖ = 0
  · rw [hxx, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxx)
    have h1 := hf.add_inner_add_half_le_of_hasFDerivAt hd xStar
    have h2 := hf.half_mul_norm_sub_sq_le_of_isMin hmin x
    rw [norm_sub_rev xStar x] at h1
    have hin : ⟪g x, x - xStar⟫ = -⟪g x, xStar - x⟫ := by
      rw [show x - xStar = -(xStar - x) by abel, inner_neg_right]
    have hsq : μ * ‖x - xStar‖ ^ 2 ≤ ‖g x‖ * ‖x - xStar‖ := by
      calc
        μ * ‖x - xStar‖ ^ 2
          = μ / 2 * ‖x - xStar‖ ^ 2 + μ / 2 * ‖x - xStar‖ ^ 2 := by ring
        _ ≤ ⟪g x, x - xStar⟫ := by linarith [hin]
        _ ≤ ‖g x‖ * ‖x - xStar‖ := real_inner_le_norm (g x) (x - xStar)
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) hpos

/-- **FedCluster Rate Comparison Remark (`samplepaper.tex:372-395`):** under `μ`-strong convexity
(`0 < μ`), an expected squared gradient bound `(1/T) ∑_{j < T} E‖∇F(w_{jM})‖^2 ≤ C / √T` yields
`(1/T) ∑_{j < T} E‖w_{jM} - w_*‖ ≤ √C / (μ * T ^ (1 / 4))` via Cauchy-Schwarz. -/
theorem fedCluster_remark_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : ℝ} (hμ : 0 < μ) {F : H → ℝ} {gradF : H → H}
    (hF : StrongConvexOn univ μ F) (hgrad : ∀ x : H, HasFDerivAt F (innerSL ℝ (gradF x)) x)
    {wStar : H} (hmin : IsMinOn F univ wStar) (w : ℕ → Ω → H) (M : ℕ) {T : ℕ} (hT : 1 ≤ T)
    {C : ℝ} (hC : 0 ≤ C)
    (hw_int : ∀ j ∈ Finset.range T, Integrable (fun ω ↦ ‖w (j * M) ω - wStar‖) P)
    (hw_sq_int : ∀ j ∈ Finset.range T, Integrable (fun ω ↦ ‖w (j * M) ω - wStar‖ ^ 2) P)
    (hgrad_sq_int : ∀ j ∈ Finset.range T, Integrable (fun ω ↦ ‖gradF (w (j * M) ω)‖ ^ 2) P)
    (hFed : (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, ∫ ω, ‖gradF (w (j * M) ω)‖ ^ 2 ∂P ≤
      C / Real.sqrt T) :
    (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, ∫ ω, ‖w (j * M) ω - wStar‖ ∂P ≤
      Real.sqrt C / (μ * (T : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hTne : (T : ℝ) ≠ 0 := hTpos.ne'
  have hpt : ∀ x : H, μ ^ 2 * ‖x - wStar‖ ^ 2 ≤ ‖gradF x‖ ^ 2 := fun x ↦ by
    have hg := norm_grad_ge_mu_mul_norm_sub_of_strongConvexOn hF (hgrad x) hmin
    have hsq := (sq_le_sq₀ (mul_nonneg hμ.le (norm_nonneg _)) (norm_nonneg _)).2 hg
    simpa [mul_pow] using hsq
  have hms_le : (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, ∫ ω, ‖w (j * M) ω - wStar‖ ^ 2 ∂P ≤
      C / (μ ^ 2 * Real.sqrt T) := by
    have hsum : μ ^ 2 * ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T,
          ∫ ω, ‖w (j * M) ω - wStar‖ ^ 2 ∂P) ≤
        (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, ∫ ω, ‖gradF (w (j * M) ω)‖ ^ 2 ∂P := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
      rw [← integral_const_mul]
      exact integral_mono ((hw_sq_int j hj).const_mul (μ ^ 2)) (hgrad_sq_int j hj)
        fun ω ↦ hpt (w (j * M) ω)
    have hcomb := hsum.trans hFed
    rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hμ) (Real.sqrt_pos.mpr hTpos))]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hTpos)] at hcomb
    linarith
  let c : ℕ → ℝ := fun j ↦ ∫ ω, ‖w (j * M) ω - wStar‖ ∂P
  have hc_sq : ∀ j ∈ Finset.range T, c j ^ 2 ≤ ∫ ω, ‖w (j * M) ω - wStar‖ ^ 2 ∂P := by
    intro j hj
    let f : Ω → ℝ := fun ω ↦ ‖w (j * M) ω - wStar‖
    have h1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * c j * f ω) P :=
      (hw_sq_int j hj).sub ((hw_int j hj).const_mul (2 * c j))
    have hvar : 0 ≤ ∫ ω, (f ω - c j) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω, (f ω - c j) ^ 2 = f ω ^ 2 - 2 * c j * f ω + c j ^ 2 := fun _ ↦ by ring
    simp_rw [hexp] at hvar
    rw [integral_add h1 (integrable_const (c j ^ 2)),
      integral_sub (hw_sq_int j hj) ((hw_int j hj).const_mul (2 * c j)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hvar
    change 0 ≤ (∫ ω, ‖w (j * M) ω - wStar‖ ^ 2 ∂P) - 2 * c j * c j + c j ^ 2 at hvar
    linarith
  have hcs_sum : ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, c j) ^ 2 ≤
      (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, c j ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ)) c
    simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    rw [mul_pow, inv_pow, inv_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hTpos)]
    calc
      (∑ j ∈ Finset.range T, c j) ^ 2 ≤ (T : ℝ) * ∑ j ∈ Finset.range T, c j ^ 2 := hcs
      _ = ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, c j ^ 2) * (T : ℝ) ^ 2 := by field_simp [hTne]
  have havg_sq : ((T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, c j) ^ 2 ≤ C / (μ ^ 2 * Real.sqrt T) :=
    hcs_sum.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hc_sq)
      (by positivity)).trans hms_le)
  have havg_nn : 0 ≤ (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, c j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt havg_sq
  rw [Real.sqrt_sq havg_nn, Real.sqrt_div hC,
    Real.sqrt_mul (sq_nonneg μ) (Real.sqrt T), Real.sqrt_sq hμ.le] at hsqrt
  have hrpow : Real.sqrt (Real.sqrt T) = (T : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]
    norm_num
  simpa only [c, hrpow] using hsqrt

end FedClusterRemark

end Papers.arxiv_2207_04330
