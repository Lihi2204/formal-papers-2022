module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v1),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2202_13733.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples to Source Step-Size Attenuation and Accuracy Thresholds

Compiling counterexamples on canonical finite-dimensional real Hilbert spaces verifying the
step-size attenuation and target-accuracy threshold discrepancies documented in
`README.md#formalization-notes` for `arXiv:2202.13733v1` under standard Lean axioms.

## Main declarations
- `counterexample_paperAlpha1_big_lr`: refutes the literal `paperAlpha1` upper bound and both
  large-step concentration inequalities on `EuclideanSpace ℝ (Fin 2)` at first-hitting step
  `t_b = 4`.
- `counterexample_paperAlpha1_main_thm`: refutes `paperBarAs` and the general early-stopping
  population-risk inequality under `paperAlpha1` on `EuclideanSpace ℝ (Fin 3)`.
- `counterexample_paperAlpha1_hilbert_norm_cor`: refutes the identity-covariance specialization
  `(34 / κ_T) * (R(θ_s) - R(νStar))` under `paperAlpha1` on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence
- `arXiv:2202.13733v1`, `main.tex` (`\label{thm:main_body}` line 323,
  `\label{cor:numerical_bound_hilbert_norm}` line 486); `sections/new_proof.tex` (Definition 9
  line 42, `\label{def:alpha_1}` lines 63–81, lines 88–104, lines 177–193).

## Formalization notes
1. **Small-step attenuation (`sections/new_proof.tex` line 42, `arXiv:2202.13733v1`)**:
   `paperBarAs` writes `1 - η_s σ_{n-2}`, omitting `|1 - η_s σ₀|`; when `η_s` is close to
   `2 / (σ₀ + σ_{n-1})`, `|1 - η_s σ₀| > 1 - η_s σ_{n-2}` (`counterexample_paperAlpha1_main_thm`).
2. **Accuracy threshold (`sections/new_proof.tex` `\label{def:alpha_1}`, `main.tex` lines 323 &
   486, `arXiv:2202.13733v1`)**: `paperAlpha1` uses prefactor `(1 / 2) σ_{n-1} ι_{n-1}²` and adds
   `1 / (1 - η_s σ_{n-1}) + 1 / (η_b σ₀ - 1)` inside `log` rather than scaling the exponents
   (`counterexample_paperAlpha1_big_lr`, `counterexample_paperAlpha1_main_thm`,
   `counterexample_paperAlpha1_hilbert_norm_cor`).
-/

public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2202_13733

section DiagonalOperators
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev TopSub (n : ℕ) : Submodule ℝ (Euc n) := ⊤
private abbrev IsSPDTop {n : ℕ} (A : Euc n →L[ℝ] Euc n) : Prop :=
  Optimization.IsSPD (Optimization.reducedOp A (TopSub n).subtypeL)
private noncomputable def diagCLM {n : ℕ} (d : Fin n → ℝ) : Euc n →L[ℝ] Euc n :=
  (Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap
private lemma diagCLM_apply {n : ℕ} (d : Fin n → ℝ) (v : Euc n) (i : Fin n) :
    diagCLM d v i = d i * v i := by
  simp [diagCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
private lemma opNormSq_diagCLM {n : ℕ} (d : Fin n → ℝ) (v : Euc n) :
    opNormSq (diagCLM d) v = ∑ i : Fin n, d i * (v i) ^ 2 := by
  rw [opNormSq_def, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (diagCLM d v) i * v i = d i * (v i) ^ 2; rw [diagCLM_apply]; ring
private lemma diagCLM_one (n : ℕ) :
    diagCLM (fun _ : Fin n ↦ (1 : ℝ)) = ContinuousLinearMap.id ℝ (Euc n) := by
  ext v i; simp [diagCLM_apply]
private lemma vec2_pos_strictAnti {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    (∀ i : Fin 2, 0 < (![a, b] i)) ∧ StrictAnti ![a, b] :=
  ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
   fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
private lemma vec3_pos_strictAnti {a b c : ℝ} (hc : 0 < c) (hcb : c < b) (hba : b < a) :
    (∀ i : Fin 3, 0 < (![a, b, c] i)) ∧ StrictAnti ![a, b, c] :=
  ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
   fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all; linarith⟩
private lemma isSPD_diagCLM {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    Optimization.IsSPD (diagCLM d) := by
  rw [Optimization.isSPD_def]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u w ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * (diagCLM d u) i = (diagCLM d w) i * u i; rw [diagCLM_apply, diagCLM_apply]; ring
  · rw [← opNormSq_def, opNormSq_diagCLM]
    obtain ⟨j, hj⟩ : ∃ j : Fin n, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv (by ext i; exact h i)
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ j, mul_pos (hd j) (sq_pos_of_ne_zero hj)⟩
private lemma isSPD_reducedOp_top {n : ℕ} {A : Euc n →L[ℝ] Euc n} (hA : Optimization.IsSPD A) :
    IsSPDTop A := Optimization.isSPD_reducedOp (fun _ _ h ↦ Subtype.ext h) hA
private lemma finrank_top_euclidean (n : ℕ) : Module.finrank ℝ (TopSub n) = n := by
  rw [finrank_top, finrank_euclideanSpace_fin]
private lemma gdIter_diagCLM_sub_apply {n : ℕ} (d : Fin n → ℝ) (θStar θ₀ : Euc n) (η : ℝ)
    (t : ℕ) (i : Fin n) :
    (gdIter (diagCLM d) θStar η θ₀ t - θStar) i = (1 - η * d i) ^ t * (θ₀ - θStar) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gdIter_succ, gdStep_sub, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      PiLp.sub_apply, PiLp.smul_apply, diagCLM_apply, smul_eq_mul, ih, pow_succ]; ring
private lemma opNormSq_diagCLM_gdIter_zero {n : ℕ} (d dT : Fin n → ℝ) (θ₀ : Euc n) (η : ℝ) (t : ℕ) :
    opNormSq (diagCLM d) (gdIter (diagCLM dT) 0 η θ₀ t - 0) =
      ∑ i : Fin n, d i * ((1 - η * dT i) ^ (2 * t) * (θ₀ i) ^ 2) := by
  rw [opNormSq_diagCLM]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gdIter_diagCLM_sub_apply, sub_zero, mul_pow, ← pow_mul']
private lemma ambientEigenvec_ne_zero {n : ℕ} (A : Euc n →L[ℝ] Euc n) (hA : IsSPDTop A)
    (hn : Module.finrank ℝ (TopSub n) = n) (i : Fin n) :
    ambientEigenvec A ⊤ hA hn i ≠ 0 := fun h0 ↦ by
  have hn1 := norm_ambientEigenvec A ⊤ hA hn i; rw [h0, norm_zero] at hn1; norm_num at hn1
private lemma diagCLM_eigen {n : ℕ} {d : Fin n → ℝ} (hStrict : StrictAnti d)
    (hD : IsSPDTop (diagCLM d)) (hn : Module.finrank ℝ (TopSub n) = n) :
    subspaceEigenvalues (diagCLM d) ⊤ hD hn = d ∧
      (∀ (v : Euc n) (i : Fin n), ⟪v, ambientEigenvec (diagCLM d) ⊤ hD hn i⟫_ℝ ^ 2 = (v i) ^ 2) ∧
      (∀ (v : Euc n) (i : Fin n), ⟪v, ambientEigenvec (diagCLM d) ⊤ hD hn i⟫_ℝ ≠ 0 ↔ v i ≠ 0) := by
  let σ := subspaceEigenvalues (diagCLM d) ⊤ hD hn; let e := ambientEigenvec (diagCLM d) ⊤ hD hn
  have heq (i k : Fin n) : (d k - σ i) * e i k = 0 := by
    have h := congr_arg (fun w : Euc n ↦ w k) (apply_ambientEigenvec hD (fun _ _ ↦ trivial) hn i)
    simp only [diagCLM_apply, PiLp.smul_apply, smul_eq_mul] at h; linarith
  have hex (i : Fin n) : ∃ j : Fin n, σ i = d j ∧ ∀ k : Fin n, k ≠ j → e i k = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, e i j ≠ 0 := by
      by_contra h; push Not at h
      exact ambientEigenvec_ne_zero (diagCLM d) hD hn i (by ext k; exact h k)
    have hdj : σ i = d j := by linarith [(mul_eq_zero.mp (heq i j)).resolve_right hj]
    exact ⟨j, hdj, fun k hkj ↦
      (mul_eq_zero.mp (heq i k)).resolve_left fun h0 ↦ hkj (hStrict.injective (by linarith))⟩
  choose g hg_eq hg_zero using hex
  have hesq_g (i : Fin n) : (e i (g i)) ^ 2 = 1 := by
    have hn1 : ‖e i‖ ^ 2 = 1 := by simp [e]
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (g i)] at hn1
    · simpa [Real.norm_eq_abs, sq_abs] using hn1
    · intro k _ hk; change ‖e i k‖ ^ 2 = 0; rw [hg_zero i k hk, norm_zero]; norm_num
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hene_g (i : Fin n) : e i (g i) ≠ 0 := fun h0 ↦ by
    have h := hesq_g i; rw [h0] at h; norm_num at h
  have hgmono : StrictMono g := fun i₁ i₂ hi ↦ by
    rcases lt_trichotomy (g i₁) (g i₂) with hlt | hgi | hgt
    · exact hlt
    · exfalso; have horth := (orthonormal_ambientEigenvec (diagCLM d) ⊤ hD hn).2 hi.ne
      dsimp only at horth
      rw [PiLp.inner_apply, Finset.sum_eq_single (g i₁)] at horth
      · simp only [RCLike.inner_apply, conj_trivial] at horth
        exact mul_ne_zero (by rw [hgi]; exact hene_g i₂) (hene_g i₁) horth
      · intro k _ hk; simp only [RCLike.inner_apply, conj_trivial]
        change e i₂ k * e i₁ k = 0; rw [hg_zero i₁ k hk, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · linarith [show σ i₁ < σ i₂ by rw [hg_eq i₁, hg_eq i₂]; exact hStrict hgt,
        subspaceEigenvalues_antitone (diagCLM d) ⊤ hD hn hi.le]
  have hrev : StrictMono (fun k : Fin n ↦ Fin.rev (g (Fin.rev k))) :=
    fun a b hab ↦ Fin.rev_lt_rev.mpr (hgmono (Fin.rev_lt_rev.mpr hab))
  have hgid (i : Fin n) : g i = i :=
    le_antisymm (Fin.rev_le_rev.mp (by simpa using hrev.id_le (Fin.rev i))) (hgmono.id_le i)
  have hinner (v : Euc n) (i : Fin n) : ⟪v, e i⟫_ℝ = e i i * v i := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [RCLike.inner_apply]
    · intro k _ hk; simp only [RCLike.inner_apply, conj_trivial]
      change e i k * v k = 0; rw [hg_zero i k (by rwa [hgid i]), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hesq_i (i : Fin n) : (e i i) ^ 2 = 1 := by have h := hesq_g i; rwa [hgid i] at h
  have hene_i (i : Fin n) : e i i ≠ 0 := by have h := hene_g i; rwa [hgid i] at h
  refine ⟨funext fun i ↦ (hg_eq i).trans (congr_arg d (hgid i)),
    fun v i ↦ by rw [hinner, mul_pow, hesq_i i, one_mul], fun v i ↦ ?_⟩
  rw [hinner, mul_ne_zero_iff]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hene_i i, hv⟩⟩
private lemma subspaceEigenvalues_id_eq {n : ℕ} (hId : IsSPDTop (ContinuousLinearMap.id ℝ (Euc n)))
    (hn : Module.finrank ℝ (TopSub n) = n) :
    subspaceEigenvalues (ContinuousLinearMap.id ℝ (Euc n)) ⊤ hId hn = fun _ ↦ 1 := funext fun i ↦ by
  have heig := apply_ambientEigenvec hId (fun _ _ ↦ trivial) hn i
  simp only [ContinuousLinearMap.id_apply] at heig
  have hsmul : (1 - subspaceEigenvalues _ ⊤ hId hn i) • ambientEigenvec _ ⊤ hId hn i = 0 := by
    rw [sub_smul, one_smul, ← heig, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right
    (ambientEigenvec_ne_zero _ hId hn i)) |>.symm
private lemma exists_gdIter_diagCLM_le {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (θStar θ₀ : Euc n) (η : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hη : ∀ i, (1 - η * d i) ^ 2 ≤ q) {α : ℝ} (hα : 0 < α) :
    ∃ Tm : ℕ, empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ Tm) ≤ α := by
  let C : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, d i * ((θ₀ - θStar) i) ^ 2
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C; rw [mul_zero] at ht
  obtain ⟨Tm, hTm⟩ := (ht.eventually (ge_mem_nhds hα)).exists; refine ⟨Tm, le_trans ?_ hTm⟩
  rw [empiricalQuadLoss_def, opNormSq_diagCLM]; dsimp only [C]; rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  rw [gdIter_diagCLM_sub_apply, mul_pow, pow_right_comm, ← mul_assoc,
    mul_right_comm (d i) (((1 - η * d i) ^ 2) ^ Tm)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (hη i) Tm)
    (mul_nonneg (hd i) (sq_nonneg _))
private lemma first_hitting_level_set {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {θStar θ₀ : Euc n} {η α : ℝ} (hinit : α < empiricalQuadLoss (diagCLM d) θStar θ₀)
    (hex : ∃ Tm, empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ Tm) ≤ α)
    (hhalf : ∀ i, (θ₀ - θStar) i ≠ 0 → 1 / 2 ≤ (1 - η * d i) ^ 2) :
    ∃ t : ℕ, α / 2 ≤ empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ t) ∧
      empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ t) ≤ α ∧
      (∀ s < t, α < empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ s)) ∧
      (∀ Tm, empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ Tm) ≤ α →
        t ≤ Tm) := by
  classical
  set t := Nat.find hex; have ht_le := Nat.find_spec hex
  have ht_min : ∀ s < t, α < empiricalQuadLoss (diagCLM d) θStar
      (gdIter (diagCLM d) θStar η θ₀ s) := fun s hs ↦ lt_of_not_ge (Nat.find_min hex hs)
  have ht_pos : 1 ≤ t := by
    by_contra h0; have htz : t = 0 := by omega
    have ht0 : empiricalQuadLoss (diagCLM d) θStar (gdIter (diagCLM d) θStar η θ₀ t) ≤ α := ht_le
    rw [htz, gdIter_zero] at ht0; linarith
  have hprev := ht_min (t - 1) (by omega)
  have hsum : (1 / 2 : ℝ) * ∑ i : Fin n, d i * ((gdIter (diagCLM d) θStar η θ₀ (t - 1) -
        θStar) i) ^ 2 ≤ ∑ i : Fin n, d i * ((gdIter (diagCLM d) θStar η θ₀ t - θStar) i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [gdIter_diagCLM_sub_apply, gdIter_diagCLM_sub_apply]; by_cases hi0 : (θ₀ - θStar) i = 0
    · simp [hi0]
    · conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ (1 - η * d i) (t - 1)]
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hhalf i hi0)
        (sq_nonneg ((1 - η * d i) ^ (t - 1) * (θ₀ - θStar) i))) (hd i)
      linarith [show d i * ((1 - η * d i) ^ 2 * ((1 - η * d i) ^ (t - 1) * (θ₀ - θStar) i) ^ 2) =
        d i * ((1 - η * d i) ^ (t - 1) * (1 - η * d i) * (θ₀ - θStar) i) ^ 2 by ring,
        show d i * (1 / 2 * ((1 - η * d i) ^ (t - 1) * (θ₀ - θStar) i) ^ 2) =
          1 / 2 * (d i * ((1 - η * d i) ^ (t - 1) * (θ₀ - θStar) i) ^ 2) by ring]
  rw [empiricalQuadLoss_def, opNormSq_diagCLM] at hprev
  exact ⟨t, by rw [empiricalQuadLoss_def, opNormSq_diagCLM]; linarith, ht_le, ht_min,
    fun Tm hTm ↦ Nat.find_min' hex hTm⟩
end DiagonalOperators

section PaperAlpha1Counterexamples
/-- On `EuclideanSpace ℝ (Fin 2)` with `H_n = ⊤`, diagonal SPD operators `T, U` with strictly
decreasing unit-leading spectra, step sizes `η_s, η_b` in `StepSizeRange` (`0 < 1 - η_s * σ₀`),
nonzero initialization components, and `0 < α < paperAlpha1` at first-hitting step `t_b = 4` refute
both the leading-mode `paperAlpha1` bound and both large-step concentration inequalities. -/
theorem counterexample_paperAlpha1_big_lr :
    ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 2)
      (θStar νStar θ₀ : EuclideanSpace ℝ (Fin 2)) (η_s η_b α : ℝ) (t_b : ℕ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let e := ambientEigenvec T ⊤ hT hn; let ι : Fin 2 → ℝ := fun i ↦ ⟪θ₀ - θStar, e i⟫_ℝ
      let θ_b := gdIter T θStar η_b θ₀ t_b; let μ : Fin 2 → ℝ := fun i ↦ ⟪θ_b - θStar, e i⟫_ℝ
      let κ_U := condNum (by decide) ς
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ ς 0 = 1 ∧ StepSizeRange (by decide) σ η_s η_b ∧ 0 < 1 - η_s * σ 0 ∧
      ι 0 ≠ 0 ∧ ι 1 ≠ 0 ∧ t_b = 4 ∧ 0 < α ∧
      α < paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      (1 / 2 : ℝ) * σ 0 * ι 0 ^ 2 * Real.exp (-Real.log ((‖θ₀ - θStar‖ ^ 2 / ι 0 ^ 2) *
          (4 * 2 * κ_U) + 1 / (η_b * σ 0 - 1)) /
        Real.log (attenuation η_b (σ 0) / barAb (by decide) σ η_b)) <
        paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b ≤ α ∧
      (∀ t < t_b, α < empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t)) ∧
      1 / (4 * 2 * κ_U) <
        (∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 0 < i.1), μ i ^ 2) / μ 0 ^ 2 ∧
      (1 / 2 : ℝ) * σ 0 * μ 0 ^ 2 < (2 / 5 : ℝ) * α := by
  let dT : Fin 2 → ℝ := ![1, 1 / 2]; let dU : Fin 2 → ℝ := ![1, 9 / 10]
  obtain ⟨hdT_pos, hdT_strict⟩ :=
    vec2_pos_strictAnti (a := 1) (b := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hdU_pos, hdU_strict⟩ :=
    vec2_pos_strictAnti (a := 1) (b := 9 / 10) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 2; obtain ⟨hσ, hι_sq, hι_ne⟩ := diagCLM_eigen hdT_strict hT hn
  have hς := (diagCLM_eigen hdU_strict hU hn).1
  let c0 : ℝ := 1 / 1000000; let θ₀ : Euc 2 := WithLp.toLp 2 ![c0, 1]
  let η_s : ℝ := 99 / 100; let η_b : ℝ := 9 / 5
  let θ_b := gdIter (diagCLM dT) 0 η_b θ₀ 4; let α : ℝ := empiricalQuadLoss (diagCLM dT) 0 θ_b
  refine ⟨diagCLM dT, diagCLM dU, hT, hU, hn, 0, 0, θ₀, η_s, η_b, α, 4, ?_⟩
  dsimp only; rw [hσ, hς]
  have hι0_sq : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn 0⟫_ℝ ^ 2 = c0 ^ 2 := by
    rw [hι_sq]; simp [θ₀]
  have hι1_sq : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn 1⟫_ℝ ^ 2 = 1 := by
    rw [hι_sq]; simp [θ₀]
  have hnormSq : ‖θ₀ - 0‖ ^ 2 = c0 ^ 2 + 1 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θ₀, c0]
  have hκU : condNum (by decide) dU = 10 / 9 := by rw [condNum_def]; norm_num [dU]
  have hbar : barAb (by decide) dT η_b = 1 / 10 := by
    rw [barAb_def, attenuation_def]; norm_num [dT, η_b]
  have hatt : attenuation η_b (dT 0) = 4 / 5 := by rw [attenuation_def]; norm_num [dT, η_b]
  have hLossIter (t : ℕ) : empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_b θ₀ t) =
      (1 / 2 : ℝ) * ((-4 / 5 : ℝ) ^ (2 * t) * c0 ^ 2 + (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (2 * t)) := by
    rw [empiricalQuadLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_two]
    simp only [dT, η_b, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hα_eq : α =
      (1 / 2 : ℝ) * ((-4 / 5 : ℝ) ^ (2 * 4) * c0 ^ 2 + (1 / 2 : ℝ) * (1 / 10 : ℝ) ^ (2 * 4)) :=
    hLossIter 4
  have hα_pos : 0 < α := by rw [hα_eq]; norm_num [c0]
  have hα_lt_exp : α < (1 / 4 : ℝ) * Real.exp (-16) := by
    have hexp16 : (1 / 3 : ℝ) ^ 16 < Real.exp (-16) := by
      rw [show (-16 : ℝ) = -((16 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul,
        ← inv_pow, one_div]
      exact pow_lt_pow_left₀ (inv_strictAnti₀ (Real.exp_pos 1) Real.exp_one_lt_three)
        (by positivity) (by decide)
    linarith [show α < (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ 16 by rw [hα_eq]; norm_num [c0]]
  have hpAlpha_gt : (1 / 4 : ℝ) * Real.exp (-16) < paperAlpha1 (by decide) dT
      (condNum (by decide) dU) η_s η_b
      (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2) := by
    rw [paperAlpha1_def, hκU, hnormSq, show condNum (by omega) dT = 2 by
      rw [condNum_def]; norm_num [dT]]
    simp only [show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl, show (⟨2 - 2, _⟩ : Fin 2) = 0 from rfl,
      hι0_sq, hι1_sq, hbar, hatt]
    set inside : ℝ := (c0 ^ 2 + 1) * max (16 * ((2 : ℕ) : ℝ) * (10 / 9)) (4 * 2) *
        max (1 / c0 ^ 2) (1 / 1) + 1 / (1 - η_s * dT 1) + 1 / (η_b * dT 0 - 1)
    have hlog_num : Real.log inside < 46 * Real.log 2 :=
      (Real.log_lt_log (by dsimp only [inside, c0]; norm_num [dT, η_s, η_b])
        (by dsimp only [inside, c0]; norm_num [dT, η_s, η_b] : inside < (2 : ℝ) ^ 46)).trans_eq
        (by rw [Real.log_pow]; norm_num)
    rw [show (1 - η_s * dT 1) / (1 - η_s * dT 0) = 101 / 2 by norm_num [dT, η_s],
      show ((4 / 5 : ℝ) / (1 / 10)) = (2 : ℝ) ^ 3 by norm_num,
      min_eq_right (Real.log_le_log (by norm_num) (by norm_num)), Real.log_pow,
      show ((3 : ℕ) : ℝ) = 3 by norm_num, show (1 / 2 : ℝ) * dT 1 * 1 = 1 / 4 by norm_num [dT]]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr ((lt_div_iff₀ (by positivity)).mpr (by linarith))) (by norm_num)
  have hα_lt_pAlpha := hα_lt_exp.trans hpAlpha_gt
  have hμ0_sq : ⟪θ_b - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn 0⟫_ℝ ^ 2 =
      ((-4 / 5 : ℝ) ^ 4 * c0) ^ 2 := by
    rw [hι_sq, gdIter_diagCLM_sub_apply]; simp [θ₀, dT, η_b]; ring
  have hμ1_sq : ⟪θ_b - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn 1⟫_ℝ ^ 2 =
      ((1 / 10 : ℝ) ^ 4) ^ 2 := by
    rw [hι_sq, gdIter_diagCLM_sub_apply]; simp [θ₀, dT, η_b]; ring
  refine ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, by norm_num [dT], by norm_num [dU],
    by rw [stepSizeRange_iff]; norm_num [dT, η_s, η_b], by norm_num [dT, η_s],
    (hι_ne _ 0).mpr (by norm_num [θ₀, c0]), (hι_ne _ 1).mpr (by norm_num [θ₀]),
    rfl, hα_pos, hα_lt_pAlpha, ?_, by linarith, le_rfl,
    fun t ht ↦ by rw [hα_eq, hLossIter t]; interval_cases t <;> norm_num [c0], ?_,
    by rw [hμ0_sq, hα_eq]; norm_num [dT, c0]⟩
  · conv_lhs => rw [hκU, hι0_sq, hnormSq, hbar, hatt]
    have hexp_le : Real.exp (-Real.log (((c0 ^ 2 + 1) / c0 ^ 2) * (4 * 2 * (10 / 9 : ℝ)) +
        1 / (η_b * dT 0 - 1)) / Real.log ((4 / 5 : ℝ) / (1 / 10))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.log_nonneg (by norm_num [dT, η_b, c0])))
        (Real.log_nonneg (by norm_num)))
    exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num [dT, c0])).trans_lt
      ((show _ < α by rw [hα_eq]; norm_num [dT, c0]).trans hα_lt_pAlpha)
  · rw [show Finset.univ.filter (fun i : Fin 2 ↦ 0 < i.1) = {1} by decide,
      Finset.sum_singleton, hμ1_sq, hμ0_sq, hκU]; norm_num [c0]

private noncomputable def spec3T : Fin 3 → ℝ := ![1, 1 / 2, 1 / 100]
@[simp] private lemma spec3T_zero : spec3T 0 = 1 := rfl
@[simp] private lemma spec3T_one : spec3T 1 = 1 / 2 := rfl
@[simp] private lemma spec3T_two : spec3T 2 = 1 / 100 := rfl
private lemma spec3T_pos_strictAnti : (∀ i, 0 < spec3T i) ∧ StrictAnti spec3T :=
  vec3_pos_strictAnti (by norm_num) (by norm_num) (by norm_num)

private lemma spec3T_paperAlpha1_bounds {κ_U η : ℝ} (hκU_le : κ_U ≤ 50 / 49)
    (hη_lo : 195 / 100 ≤ η) (hη_hi : η < 200 / 101) {ι : Fin 3 → ℝ}
    (hι0 : ι 0 ^ 2 = 100) (hι2 : ι 2 ^ 2 = 1) :
    (1 / 200 : ℝ) * Real.exp (-Real.log 40404 / Real.log (100 / 99)) ≤
        paperAlpha1 (by decide) spec3T κ_U η (199 / 100) ι 101 ∧
      paperAlpha1 (by decide) spec3T κ_U η (199 / 100) ι 101 < 1 / 200 := by
  rw [paperAlpha1_def]
  simp only [Fin.zero_eta, show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl,
    show (⟨3 - 2, _⟩ : Fin 3) = 1 from rfl, hι0, hι2]
  have hmax1 : max (16 * ((3 : ℕ) : ℝ) * κ_U) (4 * condNum (by omega) spec3T) = 400 := by
    rw [show condNum (by omega) spec3T = 100 by
      rw [condNum_def]; simp only [show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl]; norm_num,
      show (4 : ℝ) * 100 = 400 by norm_num]
    exact max_eq_right (by norm_num; linarith)
  have hbar : barAb (by decide) spec3T (199 / 100) = 9801 / 10000 := by
    rw [barAb_def, attenuation_def, attenuation_def]
    simp only [show (⟨1, _⟩ : Fin 3) = 1 from rfl, show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl]
    norm_num
  rw [hmax1, show max (1 / (100 : ℝ)) (1 / 1) = 1 by norm_num, hbar,
    show attenuation (199 / 100) (spec3T 0) = 99 / 100 by rw [attenuation_def]; norm_num,
    show ((99 / 100 : ℝ) / (9801 / 10000)) = 100 / 99 by norm_num,
    min_eq_right (Real.log_le_log (by norm_num) (by
      simp only [spec3T_one, spec3T_two]; rw [le_div_iff₀ (by linarith)]; linarith)),
    show (1 / 2 : ℝ) * spec3T 2 * 1 = 1 / 200 by norm_num]
  have h1sub : 99 / 101 ≤ 1 - η * spec3T 2 := by simp only [spec3T_two]; linarith
  have hrec1 : 1 / (1 - η * spec3T 2) ≤ 101 / 99 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hrec1_pos : 0 < 1 / (1 - η * spec3T 2) := div_pos one_pos (by linarith)
  have hrec2 : 1 / ((199 / 100 : ℝ) * spec3T 0 - 1) = 100 / 99 := by norm_num
  have hlog_den : 0 < Real.log (100 / 99) := Real.log_pos (by norm_num)
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (by linarith) (by linarith))) hlog_den.le)) (by norm_num),
    mul_lt_of_lt_one_right (by norm_num) (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_neg_of_pos (Real.log_pos (by linarith))) hlog_den))⟩

private def SmallLrFailProp (dU : Fin 3 → ℝ) (hT : IsSPDTop (diagCLM spec3T))
    (hn : Module.finrank ℝ (TopSub 3) = 3) (θ₀ : Euc 3) (η_s η_b α : ℝ) (t_s t_b : ℕ) : Prop :=
  let e := ambientEigenvec (diagCLM spec3T) ⊤ hT hn; let ι : Fin 3 → ℝ := fun i ↦ ⟪θ₀ - 0, e i⟫_ℝ
  let θ_s := gdIter (diagCLM spec3T) 0 η_s θ₀ t_s; let θ_b := gdIter (diagCLM spec3T) 0 η_b θ₀ t_b
  let κ_T := condNum (by decide) spec3T; let κ_U := condNum (by decide) dU
  StepSizeRange (by decide) spec3T η_s η_b ∧ 0 < 1 - η_s * spec3T 1 ∧ ι 0 ≠ 0 ∧ ι 2 ≠ 0 ∧
  paperBarAs (by decide) spec3T η_s < barAs (by decide) spec3T η_s ∧ 0 < α ∧
  α < paperAlpha1 (by decide) spec3T κ_U η_s η_b ι (‖θ₀ - 0‖ ^ 2) ∧
  populationLoss (diagCLM dU) 0 0 / α ≤ min (1 / 4) (κ_T / (72 * κ_U)) ∧
  α / 2 ≤ empiricalQuadLoss (diagCLM spec3T) 0 θ_s ∧
  empiricalQuadLoss (diagCLM spec3T) 0 θ_s ≤ α ∧
  (∀ t < t_s, α < empiricalQuadLoss (diagCLM spec3T) 0 (gdIter (diagCLM spec3T) 0 η_s θ₀ t)) ∧
  α / 2 ≤ empiricalQuadLoss (diagCLM spec3T) 0 θ_b ∧
  empiricalQuadLoss (diagCLM spec3T) 0 θ_b ≤ α ∧
  (∀ t < t_b, α < empiricalQuadLoss (diagCLM spec3T) 0 (gdIter (diagCLM spec3T) 0 η_b θ₀ t)) ∧
  34 * (κ_U / κ_T) * (populationLoss (diagCLM dU) 0 θ_s - populationLoss (diagCLM dU) 0 0) <
    populationLoss (diagCLM dU) 0 θ_b - populationLoss (diagCLM dU) 0 0

private lemma exists_paperAlpha1_small_lr_failure {dU : Fin 3 → ℝ}
    (hdU_pos : ∀ i, 0 < dU i) (hdU0 : dU 0 = 1) (hdU2 : 49 / 50 ≤ dU 2) (hdU2_le : dU 2 ≤ 1)
    (hT : IsSPDTop (diagCLM spec3T)) (hn : Module.finrank ℝ (TopSub 3) = 3) :
    ∃ θ₀ η_s η_b α t_s t_b, SmallLrFailProp dU hT hn θ₀ η_s η_b α t_s t_b := by
  obtain ⟨hdT_pos, hdT_strict⟩ := spec3T_pos_strictAnti
  obtain ⟨_, hι_sq, hι_ne⟩ := diagCLM_eigen hdT_strict hT hn
  have hκT : condNum (by decide) spec3T = 100 := by
    rw [condNum_def]; simp only [show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl]; norm_num
  have hκU_le : condNum (by decide) dU ≤ 50 / 49 := by
    rw [condNum_def]; simp only [Fin.zero_eta, show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl, hdU0]
    exact (div_le_iff₀ (hdU_pos 2)).mpr (by linarith)
  have hκU_pos : 0 < condNum (by decide) dU := by
    rw [condNum_def]; simp only [Fin.zero_eta, show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl, hdU0]
    exact div_pos one_pos (hdU_pos 2)
  let θ₀ : Euc 3 := WithLp.toLp 2 ![10, 0, 1]; let η_b : ℝ := 199 / 100
  have hhalf_3 (η : ℝ) (hlo : 195 / 100 ≤ η) (hhi : η ≤ 199 / 100) (i : Fin 3)
      (hi : (θ₀ - 0) i ≠ 0) : 1 / 2 ≤ (1 - η * spec3T i) ^ 2 := by
    refine le_trans (by norm_num : (1 / 2 : ℝ) ≤ (9 / 10) ^ 2) (sq_le_sq.mpr ?_)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]; fin_cases i
    · change 9 / 10 ≤ |1 - η * 1|; rw [abs_of_neg (by linarith)]; linarith
    · exact False.elim (hi (by simp [θ₀]))
    · change 9 / 10 ≤ |1 - η * (1 / 100)|; rw [abs_of_pos (by linarith)]; linarith
  have hnormSq : ‖θ₀ - 0‖ ^ 2 = 101 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [θ₀]; norm_num
  let α_min : ℝ := (1 / 200 : ℝ) * Real.exp (-Real.log 40404 / Real.log (100 / 99))
  have hLossIter (η : ℝ) (t : ℕ) : empiricalQuadLoss (diagCLM spec3T) 0
      (gdIter (diagCLM spec3T) 0 η θ₀ t) =
        (1 / 2 : ℝ) * (100 * (1 - η) ^ (2 * t) + (1 / 100 : ℝ) * (1 - η / 100) ^ (2 * t)) := by
    rw [empiricalQuadLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_three]
    simp only [spec3T_zero, spec3T_one, spec3T_two, θ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have hPopIter (η : ℝ) (t : ℕ) : populationLoss (diagCLM dU) 0
      (gdIter (diagCLM spec3T) 0 η θ₀ t) =
        (1 / 2 : ℝ) * (dU 0 * (100 * (1 - η) ^ (2 * t)) + dU 2 * (1 - η / 100) ^ (2 * t)) := by
    rw [populationLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_three]
    simp only [spec3T_zero, spec3T_one, spec3T_two, θ₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  let q9 : ℝ := (999 / 1000) ^ 2
  obtain ⟨T_max, hTmax⟩ : ∃ T_max : ℕ, 51 * q9 ^ T_max ≤ (99 / 100 : ℝ) * α_min := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := q9)
      (by norm_num [q9]) (by norm_num [q9])).const_mul 51
    rw [mul_zero] at ht; exact (ht.eventually (ge_mem_nhds (by positivity))).exists
  let ratioFn : ℝ → ℝ := fun η ↦ ((1 - η / 100) / (η - 1)) ^ (2 * T_max)
  have hcont : ContinuousAt ratioFn (200 / 101) :=
    ((continuousAt_const.sub (continuousAt_id.div_const 100)).div
      (continuousAt_id.sub continuousAt_const) (by norm_num)).pow (2 * T_max)
  have hval0 : ratioFn (200 / 101) < 2 := by
    simp only [ratioFn, show (1 - (200 / 101 : ℝ) / 100) / ((200 / 101 : ℝ) - 1) = 1 by norm_num,
      one_pow]; norm_num
  obtain ⟨ε, _, hε⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (gt_mem_nhds hval0))
  let η_s : ℝ := max (196 / 100) (200 / 101 - ε / 2)
  have hηs_lo : 195 / 100 ≤ η_s := le_trans (by norm_num) (le_max_left _ _)
  have hηs_hi : η_s < 200 / 101 := max_lt (by norm_num) (by linarith)
  have hηs_ge : 200 / 101 - ε / 2 ≤ η_s := le_max_right _ _
  have hηs_ratio : ratioFn η_s ≤ 2 :=
    (hε (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)).le
  let pAlpha := paperAlpha1 (by decide) spec3T (condNum (by decide) dU) η_s η_b
    (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM spec3T) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2)
  let α : ℝ := (99 / 100) * pAlpha
  have hpA : α_min ≤ pAlpha ∧ pAlpha < 1 / 200 := by
    dsimp only [pAlpha, η_b]; rw [hnormSq]
    exact spec3T_paperAlpha1_bounds hκU_le hηs_lo hηs_hi
      (by rw [hι_sq]; norm_num [θ₀]) (by rw [hι_sq]; norm_num [θ₀])
  have hα_pos : 0 < α := mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) hpA.1)
  have hPs_Tmax : empiricalQuadLoss (diagCLM spec3T) 0
      (gdIter (diagCLM spec3T) 0 η_s θ₀ T_max) ≤ α := by
    rw [hLossIter η_s T_max]
    have hp1 : (1 - η_s) ^ (2 * T_max) ≤ q9 ^ T_max := by
      rw [pow_mul]; refine pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr ?_) T_max
      rw [abs_of_neg (by linarith), abs_of_pos (by norm_num)]; linarith
    have hp2 : (1 - η_s / 100) ^ (2 * T_max) ≤ q9 ^ T_max := by
      rw [pow_mul]; refine pow_le_pow_left₀ (sq_nonneg _) (sq_le_sq.mpr ?_) T_max
      rw [abs_of_pos (by linarith), abs_of_pos (by norm_num)]; linarith
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp1 (by norm_num))
        (mul_le_mul_of_nonneg_left hp2 (by norm_num))) (by norm_num)).trans
      ((show _ ≤ 51 * q9 ^ T_max by
          rw [show (1 / 2 : ℝ) * (100 * q9 ^ T_max + (1 / 100 : ℝ) * q9 ^ T_max) =
            (10001 / 200 : ℝ) * q9 ^ T_max by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num)
            (pow_nonneg (by norm_num [q9]) T_max)).trans
        (hTmax.trans (mul_le_mul_of_nonneg_left hpA.1 (by norm_num))))
  have hinit_loss : α < empiricalQuadLoss (diagCLM spec3T) 0 θ₀ := by
    rw [← gdIter_zero (diagCLM spec3T) 0 η_s θ₀, hLossIter η_s 0]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hpA.2 (by norm_num)) (by norm_num)
  obtain ⟨t_s, hts1, hts2, hts3, hts_min'⟩ := first_hitting_level_set
    (fun i ↦ (hdT_pos i).le) hinit_loss ⟨T_max, hPs_Tmax⟩ (hhalf_3 η_s hηs_lo (by linarith))
  have hts_le_Tmax : t_s ≤ T_max := hts_min' T_max hPs_Tmax
  obtain ⟨t_b, htb1, htb2, htb3, _⟩ := first_hitting_level_set (fun i ↦ (hdT_pos i).le) hinit_loss
    (exists_gdIter_diagCLM_le (fun i ↦ (hdT_pos i).le) 0 θ₀ η_b (q := (99 / 100 : ℝ) ^ 2)
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num [η_b]) hα_pos)
    (hhalf_3 η_b (by norm_num [η_b]) le_rfl)
  have hPop_s : populationLoss (diagCLM dU) 0 (gdIter (diagCLM spec3T) 0 η_s θ₀ t_s) ≤
      (51 / 50) * α := by
    rw [hPopIter η_s t_s, hdU0]
    have hr_ts : ((1 - η_s / 100) / (η_s - 1)) ^ (2 * t_s) ≤ 2 :=
      (pow_le_pow_right₀ ((one_le_div (by linarith)).mpr (by linarith)) (by omega)).trans hηs_ratio
    rw [div_pow, div_le_iff₀ (pow_pos (by linarith) _),
      show (η_s - 1) ^ (2 * t_s) = (1 - η_s) ^ (2 * t_s) by rw [pow_mul, pow_mul]; congr 1; ring]
      at hr_ts
    have hemp_s := hts2; rw [hLossIter η_s t_s] at hemp_s
    linarith [mul_le_mul_of_nonneg_right hdU2_le (pow_nonneg (by linarith : 0 ≤ 1 - η_s / 100)
      (2 * t_s)), pow_nonneg (by linarith : 0 ≤ 1 - η_s / 100) (2 * t_s)]
  have hPop_b : (49 / 100) * α ≤
      populationLoss (diagCLM dU) 0 (gdIter (diagCLM spec3T) 0 η_b θ₀ t_b) := by
    rw [hPopIter η_b t_b, hdU0]; have hemp_b := htb1; rw [hLossIter η_b t_b] at hemp_b
    have hp1_nn : 0 ≤ (1 - η_b) ^ (2 * t_b) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    have hp2_nn : 0 ≤ (1 - η_b / 100) ^ (2 * t_b) := by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    linarith [mul_le_mul_of_nonneg_right hdU2 hp2_nn]
  refine ⟨θ₀, η_s, η_b, α, t_s, t_b, ?_⟩; unfold SmallLrFailProp; dsimp only
  refine ⟨?_, by simp only [spec3T_one]; linarith, (hι_ne _ 0).mpr (by norm_num [θ₀]),
    (hι_ne _ 2).mpr (by norm_num [θ₀]), ?_, hα_pos,
    mul_lt_of_lt_one_left (lt_of_lt_of_le (by positivity) hpA.1) (by norm_num), ?_,
    hts1, hts2, hts3, htb1, htb2, htb3, ?_⟩
  · rw [stepSizeRange_iff]
    simp only [Fin.zero_eta, show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl, spec3T_zero, spec3T_two]
    exact ⟨by linarith, by linarith, by norm_num [η_b], by norm_num [η_b]⟩
  · rw [paperBarAs_def, barAs_def, attenuation_def]
    simp only [Fin.zero_eta, show (⟨3 - 2, _⟩ : Fin 3) = 1 from rfl, spec3T_zero, spec3T_one,
      mul_one]
    exact lt_of_lt_of_le (by rw [abs_of_neg (by linarith)]; linarith) (le_max_left _ _)
  · rw [populationLoss_self, zero_div, hκT]; exact le_min (by norm_num) (by positivity)
  · rw [populationLoss_self, sub_zero, sub_zero, hκT]
    have hpop_s_nn := populationLoss_nonneg (isPositive_of_isSPD (isSPD_diagCLM hdU_pos)) 0
      (gdIter (diagCLM spec3T) 0 η_s θ₀ t_s)
    linarith [mul_le_mul (by linarith : 34 * (condNum (by decide) dU / 100) ≤
        34 * ((50 / 49 : ℝ) / 100)) hPop_s hpop_s_nn (by norm_num)]

/-- On `EuclideanSpace ℝ (Fin 3)` with `H_n = ⊤`, diagonal SPD operators `T, U` with strictly
decreasing unit-leading spectra, step sizes `η_s, η_b` in `StepSizeRange` (`0 < 1 - η_s * σ₁`),
nonzero `ι₀, ι₂`, target `0 < α < paperAlpha1`, and first-hitting times `t_s, t_b` satisfy
`paperBarAs < barAs` and `34 * (κ_U / κ_T) * (R(θ_s) - R(νStar)) < R(θ_b) - R(νStar)`. -/
theorem counterexample_paperAlpha1_main_thm :
    ∃ (T U : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 3)
      (θStar νStar θ₀ : EuclideanSpace ℝ (Fin 3)) (η_s η_b α : ℝ) (t_s t_b : ℕ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let e := ambientEigenvec T ⊤ hT hn; let ι : Fin 3 → ℝ := fun i ↦ ⟪θ₀ - θStar, e i⟫_ℝ
      let θ_s := gdIter T θStar η_s θ₀ t_s; let θ_b := gdIter T θStar η_b θ₀ t_b
      let κ_T := condNum (by decide) σ; let κ_U := condNum (by decide) ς
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ ς 0 = 1 ∧ StepSizeRange (by decide) σ η_s η_b ∧ 0 < 1 - η_s * σ 1 ∧
      ι 0 ≠ 0 ∧ ι 2 ≠ 0 ∧ paperBarAs (by decide) σ η_s < barAs (by decide) σ η_s ∧
      0 < α ∧ α < paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      populationLoss U νStar θStar / α ≤ min (1 / 4) (κ_T / (72 * κ_U)) ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_s ∧ empiricalQuadLoss T θStar θ_s ≤ α ∧
      (∀ t < t_s, α < empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t)) ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b ≤ α ∧
      (∀ t < t_b, α < empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t)) ∧
      34 * (κ_U / κ_T) * (populationLoss U νStar θ_s - populationLoss U νStar νStar) <
        populationLoss U νStar θ_b - populationLoss U νStar νStar := by
  let dU : Fin 3 → ℝ := ![1, 99 / 100, 49 / 50]
  obtain ⟨hdT_pos, hdT_strict⟩ := spec3T_pos_strictAnti
  obtain ⟨hdU_pos, hdU_strict⟩ := vec3_pos_strictAnti (a := 1) (b := 99 / 100) (c := 49 / 50)
    (by norm_num) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 3
  have hσ := (diagCLM_eigen hdT_strict hT hn).1; have hς := (diagCLM_eigen hdU_strict hU hn).1
  obtain ⟨θ₀, η_s, η_b, α, t_s, t_b, hStep, hlog, hι0, hι2, hbar, hα0, hαp, hmod,
      hts1, hts2, hts3, htb1, htb2, htb3, hfail⟩ :=
    exists_paperAlpha1_small_lr_failure hdU_pos (by norm_num [dU]) (by norm_num [dU])
      (by norm_num [dU]) hT hn
  refine ⟨diagCLM spec3T, diagCLM dU, hT, hU, hn, 0, 0, θ₀, η_s, η_b, α, t_s, t_b, ?_⟩
  dsimp only; rw [hσ, hς]
  exact ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, rfl, by norm_num [dU],
    hStep, hlog, hι0, hι2, hbar, hα0, hαp, hmod, hts1, hts2, hts3, htb1, htb2, htb3, hfail⟩

/-- On `EuclideanSpace ℝ (Fin 3)` with `H_n = ⊤` and `U = ContinuousLinearMap.id`, there exist a
diagonal SPD operator `T` with strictly decreasing unit-leading spectrum, step sizes `η_s, η_b` in
`StepSizeRange` (`0 < 1 - η_s * σ₁`), nonzero `ι₀, ι₂`, target `0 < α < paperAlpha1`, and
first-hitting times `t_s, t_b` with `(34 / κ_T) * (R(θ_s) - R(νStar)) < R(θ_b) - R(νStar)`. -/
theorem counterexample_paperAlpha1_hilbert_norm_cor :
    ∃ (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hId : Optimization.IsSPD (Optimization.reducedOp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 3)
      (θStar νStar θ₀ : EuclideanSpace ℝ (Fin 3)) (η_s η_b α : ℝ) (t_s t_b : ℕ),
      let σ := subspaceEigenvalues T ⊤ hT hn
      let ς := subspaceEigenvalues (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) ⊤ hId hn
      let e := ambientEigenvec T ⊤ hT hn; let ι : Fin 3 → ℝ := fun i ↦ ⟪θ₀ - θStar, e i⟫_ℝ
      let θ_s := gdIter T θStar η_s θ₀ t_s; let θ_b := gdIter T θStar η_b θ₀ t_b
      let κ_T := condNum (by decide) σ; let κ_U := condNum (by decide) ς
      Optimization.IsSPD T ∧ StrictAnti σ ∧ σ 0 = 1 ∧ κ_U = 1 ∧
      StepSizeRange (by decide) σ η_s η_b ∧ 0 < 1 - η_s * σ 1 ∧ ι 0 ≠ 0 ∧ ι 2 ≠ 0 ∧
      0 < α ∧ α < paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      populationLoss (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) νStar θStar / α ≤
        min (1 / 4) (κ_T / (72 * κ_U)) ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_s ∧ empiricalQuadLoss T θStar θ_s ≤ α ∧
      (∀ t < t_s, α < empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t)) ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b ≤ α ∧
      (∀ t < t_b, α < empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t)) ∧
      (34 / κ_T) *
          (populationLoss (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) νStar θ_s -
            populationLoss (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) νStar νStar) <
        populationLoss (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) νStar θ_b -
          populationLoss (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) νStar νStar := by
  let dOne : Fin 3 → ℝ := fun _ ↦ 1; obtain ⟨hdT_pos, hdT_strict⟩ := spec3T_pos_strictAnti
  have hT_spd := isSPD_diagCLM hdT_pos; have hT := isSPD_reducedOp_top hT_spd
  have hId := isSPD_reducedOp_top (Optimization.isSPD_id (H := Euc 3))
  have hn := finrank_top_euclidean 3
  have hσ := (diagCLM_eigen hdT_strict hT hn).1; have hς := subspaceEigenvalues_id_eq hId hn
  have hκU1 : condNum (by decide) dOne = 1 := by rw [condNum_def]; norm_num [dOne]
  obtain ⟨θ₀, η_s, η_b, α, t_s, t_b, hStep, hlog, hι0, hι2, _, hα0, hαp, hmod,
      hts1, hts2, hts3, htb1, htb2, htb3, hfail⟩ :=
    exists_paperAlpha1_small_lr_failure (dU := dOne) (fun _ ↦ one_pos) rfl
      (by norm_num [dOne]) le_rfl hT hn
  rw [diagCLM_one 3] at hmod hfail
  refine ⟨diagCLM spec3T, hT, hId, hn, 0, 0, θ₀, η_s, η_b, α, t_s, t_b, ?_⟩
  dsimp only; rw [hσ, hς]
  refine ⟨hT_spd, hdT_strict, rfl, hκU1, hStep, hlog, hι0, hι2, hα0, hαp, hmod,
    hts1, hts2, hts3, htb1, htb2, htb3, ?_⟩
  rw [hκU1, one_div, ← div_eq_mul_inv] at hfail; exact hfail
end PaperAlpha1Counterexamples

end Papers.arxiv_2202_13733
