module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v2),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2202_13733.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples to Euclidean Model, Complexity, Sketch, and Appendix Displays

Compiling counterexamples on canonical finite-dimensional Euclidean spaces (`EuclideanSpace ℝ`)
verifying the ridge-operator, iteration-complexity, proof-sketch, and appendix-display
discrepancies documented in `README.md#formalization-notes` for `arXiv:2202.13733v2` under
standard Lean axioms.

## Main declarations
- `counterexample_ridge_operator_factor`: refutes `(1 / n) (Xᵀ X + λ I_d)` scaling (`n = 2, d = 1`).
- `counterexample_sketch_level_set_displays`: refutes single-mode `[α / 2, α]` risk bounds.
- `counterexample_complexity_log_numerator`, `counterexample_complexity_log_lower_bound`:
  refute both upper- and lower-bound readings of `O(log(...))` for `t_s, t_b`.
- `counterexample_appendix_c_alpha_gt_two`, `counterexample_appendix_missing_condNum_factor`:
  exhibit `c_α = 3 > 2` and `c_α * R(θ_s) < R(θ_b)` on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence
- `arXiv:2202.13733v2`, `main.tex` (Example 1 line 71, `\label{lem:computational_complexity_ts_tb}`
  line 360, `\label{eq:sketch_proof_big_lr}` line 409, `\label{eq:sketch_proof_small_lr}` line 413);
  `sections/new_proof.tex` (Theorem 13 lines 253–266 and 353–357).

## Formalization notes
1. **Ridge operator scaling (`main.tex` Example 1 line 71, `arXiv:2202.13733v2`)**: `(1 / n)`
   scales `λ I_d` instead of leaving `λ I_d` unscaled in `(1 / n) Xᵀ X + λ I_d`.
2. **Complexity and sketch displays (`main.tex` Lemma 6 line 360, lines 409 & 413,
   `arXiv:2202.13733v2`)**: puts `log(...)` in the numerator of `O(·)`, drops factor `2` for `θ_b`,
   and inverts `ς_n / σ_n`.
3. **Appendix theorem displays (`sections/new_proof.tex` Theorem 13 lines 261 & 263,
   `arXiv:2202.13733v2`)**: omits `17 (κ_U / κ_T)` and writes `c_α ≤ 2` where `c_α = 3 > 2`.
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
private lemma vec2_pos_strictAnti (a b : ℝ) (hb : 0 < b) (hab : b < a) :
    (∀ i : Fin 2, 0 < (![a, b] i)) ∧ StrictAnti ![a, b] :=
  ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
   fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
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
    (hn : Module.finrank ℝ (TopSub n) = n) (i : Fin n) : ambientEigenvec A ⊤ hA hn i ≠ 0 :=
  fun h0 ↦ by have h := norm_ambientEigenvec A ⊤ hA hn i; rw [h0, norm_zero] at h; norm_num at h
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
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hene_g (i : Fin n) : e i (g i) ≠ 0 :=
    fun h0 ↦ by have h := hesq_g i; rw [h0] at h; norm_num at h
  have hgmono : StrictMono g := fun i₁ i₂ hi ↦ by
    rcases lt_trichotomy (g i₁) (g i₂) with hlt | hgi | hgt
    · exact hlt
    · exfalso; have horth := (orthonormal_ambientEigenvec (diagCLM d) ⊤ hD hn).2 hi.ne
      dsimp only at horth; rw [PiLp.inner_apply, Finset.sum_eq_single (g i₁)] at horth
      · simp only [RCLike.inner_apply, conj_trivial] at horth
        exact mul_ne_zero (by rw [hgi]; exact hene_g i₂) (hene_g i₁) horth
      · intro k _ hk; simp only [RCLike.inner_apply, conj_trivial]
        change e i₂ k * e i₁ k = 0; rw [hg_zero i₁ k hk, mul_zero]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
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
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hesq_i (i : Fin n) : (e i i) ^ 2 = 1 := by have h := hesq_g i; rwa [hgid i] at h
  have hene_i (i : Fin n) : e i i ≠ 0 := by have h := hene_g i; rwa [hgid i] at h
  exact ⟨funext fun i ↦ (hg_eq i).trans (congr_arg d (hgid i)),
    fun v i ↦ by rw [hinner, mul_pow, hesq_i i, one_mul],
    fun v i ↦ by rw [hinner, mul_ne_zero_iff]; exact ⟨fun h ↦ h.2, fun hv ↦ ⟨hene_i i, hv⟩⟩⟩
private lemma opNormSq_diagCLM_ambientEigenvec {n : ℕ} {d : Fin n → ℝ} (hStrict : StrictAnti d)
    (hD : IsSPDTop (diagCLM d)) (hn : Module.finrank ℝ (TopSub n) = n) (d' : Fin n → ℝ)
    (i : Fin n) : opNormSq (diagCLM d') (ambientEigenvec (diagCLM d) ⊤ hD hn i) = d' i := by
  have hsq := (diagCLM_eigen hStrict hD hn).2.1
  have horth := orthonormal_iff_ite.mp (orthonormal_ambientEigenvec (diagCLM d) ⊤ hD hn) i
  rw [opNormSq_diagCLM, Finset.sum_eq_single i]
  · simp [← hsq _ i]
  · intro j _ hj; simp [← hsq _ j, horth j, hj.symm]
  · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
private lemma paperAlpha1_pos_fin2 {σ : Fin 2 → ℝ} (hpos1 : 0 < σ 1) (κ_U η_s η_b : ℝ)
    {ι : Fin 2 → ℝ} (hι1 : ι 1 ≠ 0) (normSq : ℝ) :
    0 < paperAlpha1 (by decide) σ κ_U η_s η_b ι normSq := by
  rw [paperAlpha1_def]; simp only [show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl]
  exact mul_pos (mul_pos (mul_pos (by norm_num) hpos1) (sq_pos_of_ne_zero hι1)) (Real.exp_pos _)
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

section RidgeAndSketchCounterexamples
/-- For `n = 2`, `d = 1`, `X = 0`, `y = 0`, and `lam = 1`, `ridgeEmpiricalRisk X y lam θ =
(1 / 2) ‖θ‖ ^ 2` whereas `T_paper = (1 / 2) • (Xᵀ X + lam • id)` gives `(1 / 2) ⟪θ, T_paper θ⟫_ℝ =
(1 / 4) ‖θ‖ ^ 2`, disagreeing at every `θ ≠ 0` and for every `(θStar, cst)`. -/
theorem counterexample_ridge_operator_factor :
    let X : Matrix (Fin 2) (Fin 1) ℝ := 0; let y : Fin 2 → ℝ := 0; let lam : ℝ := 1
    let T_paper : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (1 / (2 : ℝ)) • ((Xᵀ * X).toEuclideanLin.toContinuousLinearMap +
        lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
    (∀ θ : EuclideanSpace ℝ (Fin 1), ridgeEmpiricalRisk X y lam θ = (1 / 2 : ℝ) * ‖θ‖ ^ 2 ∧
      (1 / 2 : ℝ) * ⟪θ, T_paper θ⟫_ℝ + 0 = (1 / 4 : ℝ) * ‖θ‖ ^ 2) ∧
    (∃ θ : EuclideanSpace ℝ (Fin 1), θ ≠ 0) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 1), θ ≠ 0 →
      (1 / 2 : ℝ) * ⟪θ, T_paper θ⟫_ℝ + 0 ≠ ridgeEmpiricalRisk X y lam θ) ∧
    ¬∃ (θStar : EuclideanSpace ℝ (Fin 1)) (cst : ℝ), ∀ θ : EuclideanSpace ℝ (Fin 1),
      ridgeEmpiricalRisk X y lam θ = empiricalLoss T_paper θStar cst θ := by
  intro X y lam T_paper; let e0 : Euc 1 := WithLp.toLp 2 ![1]
  have hT (v : Euc 1) : T_paper v = (1 / 2 : ℝ) • v := by simp [T_paper, X, lam]
  have hRisk (θ : Euc 1) : ridgeEmpiricalRisk X y lam θ = (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
    rw [ridgeEmpiricalRisk_def]; simp [X, y, lam]
  have hPaper (θ : Euc 1) : (1 / 2 : ℝ) * ⟪θ, T_paper θ⟫_ℝ + 0 = (1 / 4 : ℝ) * ‖θ‖ ^ 2 := by
    rw [hT, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have he0_sq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [e0]
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he0_sq; norm_num at he0_sq
  refine ⟨fun θ ↦ ⟨hRisk θ, hPaper θ⟩, ⟨e0, he0_ne⟩, fun θ hθ hEq ↦ ?_, ?_⟩
  · rw [hPaper θ, hRisk θ] at hEq; linarith [sq_pos_of_pos (norm_pos_iff.mpr hθ)]
  · rintro ⟨θStar, cst, hAll⟩; have h0 := hAll 0; have h1 := hAll e0; have h2 := hAll (-e0)
    rw [hRisk, norm_zero] at h0; rw [hRisk, he0_sq] at h1; rw [hRisk, norm_neg, he0_sq] at h2
    simp only [empiricalLoss_def, opNormSq_def, hT, inner_smul_right,
      real_inner_self_eq_norm_sq, zero_sub, norm_neg] at h0 h1 h2
    have hpar : ‖e0 - θStar‖ ^ 2 + ‖-e0 - θStar‖ ^ 2 = 2 + 2 * ‖θStar‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, PiLp.neg_apply,
        Real.norm_eq_abs, sq_abs, e0, Matrix.cons_val_zero]; ring
    linarith

/-- On `EuclideanSpace ℝ (Fin 2)` with `H_n = ⊤`, diagonal SPD operators `T = diag(1, 1 / 2)` and
`U = diag(1, 1 / 10)`, `θStar = νStar = 0`, and `α = 1`, single-mode vectors `θ_b = √2 • e₀` and
`θ_s = √2 • e₁` satisfy `[α / 2, α]` bounds while `(α / 2) * (ς₀ / σ₀) < R(θ_b)` (`1 / 2 < 1`)
and `R(θ_s) < α * (σ₁ / ς₁)` (`1 / 10 < 5`). -/
theorem counterexample_sketch_level_set_displays :
    ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ _) = 2)
      (θStar νStar θ_b θ_s : EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let e := ambientEigenvec T ⊤ hT hn
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ σ 1 = 1 / 2 ∧ ς 0 = 1 ∧ ς 1 = 1 / 10 ∧ θStar = 0 ∧ νStar = 0 ∧
      populationLoss U νStar θStar = 0 ∧ α = 1 ∧ 0 < α ∧ θ_b = √2 • e 0 ∧ θ_s = √2 • e 1 ∧
      ⟪θ_b - θStar, e 1⟫_ℝ = 0 ∧ ⟪θ_s - θStar, e 0⟫_ℝ = 0 ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b ≤ α ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_s ∧ empiricalQuadLoss T θStar θ_s ≤ α ∧
      (α / 2) * (ς 0 / σ 0) = 1 / 2 ∧ populationLoss U νStar θ_b = 1 ∧
      (α / 2) * (ς 0 / σ 0) < populationLoss U νStar θ_b ∧ populationLoss U νStar θ_s = 1 / 10 ∧
      α * (σ 1 / ς 1) = 5 ∧ populationLoss U νStar θ_s < α * (σ 1 / ς 1) := by
  let dT : Fin 2 → ℝ := ![1, 1 / 2]; let dU : Fin 2 → ℝ := ![1, 1 / 10]
  obtain ⟨hdT_pos, hdT_strict⟩ := vec2_pos_strictAnti 1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hdU_pos, hdU_strict⟩ := vec2_pos_strictAnti 1 (1 / 10) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 2; let e := ambientEigenvec (diagCLM dT) ⊤ hT hn
  have hσ := (diagCLM_eigen hdT_strict hT hn).1; have hς := (diagCLM_eigen hdU_strict hU hn).1
  have hsq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hemp (i : Fin 2) : empiricalQuadLoss (diagCLM dT) 0 (√2 • e i) = dT i := by
    rw [empiricalQuadLoss_def, sub_zero, opNormSq_smul, hsq2,
      opNormSq_diagCLM_ambientEigenvec hdT_strict hT hn dT i]; ring
  have hpop (i : Fin 2) : populationLoss (diagCLM dU) 0 (√2 • e i) = dU i := by
    rw [populationLoss_def, sub_zero, opNormSq_smul, hsq2,
      opNormSq_diagCLM_ambientEigenvec hdT_strict hT hn dU i]; ring
  have horth (i j : Fin 2) (hij : i ≠ j) : ⟪√2 • e i - 0, e j⟫_ℝ = 0 := by
    rw [sub_zero, inner_smul_left, conj_trivial,
      (orthonormal_ambientEigenvec (diagCLM dT) ⊤ hT hn).2 hij, mul_zero]
  refine ⟨diagCLM dT, diagCLM dU, hT, hU, hn, 0, 0, √2 • e 0, √2 • e 1, 1, ?_⟩
  dsimp only; rw [hσ, hς, hemp 0, hemp 1, hpop 0, hpop 1, populationLoss_self]
  exact ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, rfl, rfl, rfl, one_pos, rfl, rfl, horth 0 1 (by decide),
    horth 1 0 (by decide), by norm_num [dT], by norm_num [dT], by norm_num [dT], by norm_num [dT],
    by norm_num, by norm_num [dU], by norm_num [dU], by norm_num [dU], by norm_num,
    by norm_num [dU]⟩
end RidgeAndSketchCounterexamples

section ComplexityCounterexample
/-- For every `C > 0`, on `EuclideanSpace ℝ (Fin 2)` with `H_n = ⊤` there exist diagonal SPD
operators `T, U` (`σ₀ = 1 > σ₁ > 0`, `ς₀ = 1`), step sizes in `StepSizeRange` (`0 < 1 - η_s * σ₀`),
nonzero `ι₀, ι₁`, `0 < α ≤ min alpha1 paperAlpha1`, and first-hitting stopping steps `t_s, t_b ≥ 1`
with `θ_s` on `(α / 2, α)` where `C * Real.log ((1 - η_s * σ₁) / (1 - η_s * σ₀)) < (t_s : ℝ)` and
`C * Real.log (attenuation η_b (σ₀) / barAb _ σ η_b) < (t_b : ℝ)`. -/
theorem counterexample_complexity_log_numerator {C : ℝ} (hC : 0 < C) :
    ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ _) = 2)
      (θStar νStar θ₀ : EuclideanSpace ℝ (Fin 2)) (η_s η_b α : ℝ) (t_s t_b : ℕ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let e := ambientEigenvec T ⊤ hT hn; let ι : Fin 2 → ℝ := fun i ↦ ⟪θ₀ - θStar, e i⟫_ℝ
      let θ_s := gdIter T θStar η_s θ₀ t_s; let θ_b := gdIter T θStar η_b θ₀ t_b
      let κ_T := condNum (by decide) σ; let κ_U := condNum (by decide) ς
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ 0 < σ 1 ∧ σ 1 < σ 0 ∧ ς 0 = 1 ∧ StepSizeRange (by decide) σ η_s η_b ∧
      0 < 1 - η_s * σ 0 ∧ ι 0 ≠ 0 ∧ ι 1 ≠ 0 ∧ 0 < α ∧
      α ≤ alpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      α ≤ paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      populationLoss U νStar θStar / α ≤ min (1 / 4) (κ_T / (72 * κ_U)) ∧
      1 ≤ t_s ∧ α / 2 < empiricalQuadLoss T θStar θ_s ∧ empiricalQuadLoss T θStar θ_s < α ∧
      (∀ t < t_s, α < empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t)) ∧
      1 ≤ t_b ∧ α / 2 ≤ empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b ≤ α ∧
      (∀ t < t_b, α < empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t)) ∧
      0 < Real.log ((1 - η_s * σ 1) / (1 - η_s * σ 0)) ∧
      C * Real.log ((1 - η_s * σ 1) / (1 - η_s * σ 0)) < (t_s : ℝ) ∧
      0 < Real.log (attenuation η_b (σ 0) / barAb (by decide) σ η_b) ∧
      C * Real.log (attenuation η_b (σ 0) / barAb (by decide) σ η_b) < (t_b : ℝ) := by
  let δ : ℝ := min (1 / 20) (1 / (6 * C)); have hδ_le : δ ≤ 1 / 20 := min_le_left _ _
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hCδ : C * δ ≤ 1 / 6 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1 / 20) (1 / (6 * C))) hC.le
    rwa [show C * (1 / (6 * C)) = 1 / 6 by field_simp] at h
  let dT : Fin 2 → ℝ := ![1, 1 - δ]; let dU : Fin 2 → ℝ := ![1, 1 / 2]
  obtain ⟨hdT_pos, hdT_strict⟩ := vec2_pos_strictAnti 1 (1 - δ) (by linarith) (by linarith)
  obtain ⟨hdU_pos, hdU_strict⟩ := vec2_pos_strictAnti 1 (1 / 2) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 2; obtain ⟨hσ, _, hι_ne'⟩ := diagCLM_eigen hdT_strict hT hn
  have hς := (diagCLM_eigen hdU_strict hU hn).1
  let θ₀ : Euc 2 := WithLp.toLp 2 ![1, 1]; let η_s : ℝ := 1 / 4; let η_b : ℝ := 19 / 10
  have hι_ne (i : Fin 2) : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ ≠ 0 :=
    (hι_ne' (θ₀ - 0) i).mpr (by fin_cases i <;> simp [θ₀])
  let a1 := alpha1 (by decide) dT (condNum (by decide) dU) η_s η_b
    (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2)
  let pa1 := paperAlpha1 (by decide) dT (condNum (by decide) dU) η_s η_b
    (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2)
  let Ls : ℕ → ℝ := fun t ↦ empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_s θ₀ t)
  have hLs_eq (t : ℕ) : Ls t =
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ (2 * t) + (1 - δ) * (3 / 4 + δ / 4) ^ (2 * t)) := by
    dsimp only [Ls]; rw [empiricalQuadLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_two]
    simp only [dT, η_s, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hterm1_nn (t : ℕ) : 0 ≤ (1 - δ) * (3 / 4 + δ / 4) ^ (2 * t) :=
    mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
  have hLs_pos (t : ℕ) : 0 < Ls t := by
    rw [hLs_eq]; have h0 : 0 < (3 / 4 : ℝ) ^ (2 * t) := by positivity
    linarith [hterm1_nn t]
  have hLs_step (t : ℕ) : Ls (t + 1) ≤ (3 / 5 : ℝ) * Ls t := by
    rw [hLs_eq (t + 1), hLs_eq t, show 2 * (t + 1) = 2 * t + 2 by omega, pow_add, pow_add]
    have hp0 : 0 ≤ (3 / 4 : ℝ) ^ (2 * t) := by positivity
    nlinarith [hterm1_nn t, show (3 / 4 + δ / 4) ^ 2 ≤ 3 / 5 by nlinarith]
  have hLs_anti : Antitone Ls := antitone_nat_of_succ_le fun t ↦ by linarith [hLs_step t, hLs_pos t]
  have hηs_sq (i : Fin 2) : (1 - η_s * dT i) ^ 2 ≤ 3 / 5 := by
    fin_cases i
    · change (1 - (1 / 4 : ℝ) * 1) ^ 2 ≤ 3 / 5; norm_num
    · change (1 - (1 / 4 : ℝ) * (1 - δ)) ^ 2 ≤ 3 / 5; nlinarith
  have ha1_pos : 0 < a1 := alpha1_pos (by decide) hdT_pos _ η_s η_b (hι_ne 0) (hι_ne 1) _
  have hpa1_pos : 0 < pa1 := paperAlpha1_pos_fin2 (hdT_pos 1) _ η_s η_b (hι_ne 1) _
  obtain ⟨T0, hT0⟩ := exists_gdIter_diagCLM_le (fun i ↦ (hdT_pos i).le) 0 θ₀ η_s (q := 3 / 5)
    (by norm_num) (by norm_num) hηs_sq (mul_pos (by norm_num : (0 : ℝ) < 9 / 10)
      (lt_min ha1_pos hpa1_pos))
  let t_s : ℕ := max T0 1; let α : ℝ := (10 / 9 : ℝ) * Ls t_s
  have hts_pos : 1 ≤ t_s := le_max_right T0 1
  have hα_pos : 0 < α := mul_pos (by norm_num) (hLs_pos t_s)
  have hα_min : α ≤ min a1 pa1 := by
    have hle := (hLs_anti (le_max_left T0 1)).trans hT0; dsimp only [α]; linarith
  have hts_first (t : ℕ) (ht : t < t_s) : α < Ls t := by
    have hle : Ls (t_s - 1) ≤ Ls t := hLs_anti (by omega)
    have hst : Ls t_s ≤ (3 / 5 : ℝ) * Ls (t_s - 1) := by
      simpa [Nat.sub_add_cancel hts_pos] using hLs_step (t_s - 1)
    dsimp only [α]; linarith [hLs_pos t_s]
  have hinit_b : α < empiricalQuadLoss (diagCLM dT) 0 θ₀ := by simpa [Ls] using hts_first 0 hts_pos
  have hηb_bd (i : Fin 2) : 1 / 2 ≤ (1 - η_b * dT i) ^ 2 ∧ (1 - η_b * dT i) ^ 2 ≤ 81 / 100 := by
    fin_cases i
    · change 1 / 2 ≤ (1 - (19 / 10 : ℝ) * 1) ^ 2 ∧ (1 - (19 / 10 : ℝ) * 1) ^ 2 ≤ 81 / 100; norm_num
    · change 1 / 2 ≤ (1 - (19 / 10 : ℝ) * (1 - δ)) ^ 2 ∧
        (1 - (19 / 10 : ℝ) * (1 - δ)) ^ 2 ≤ 81 / 100; constructor <;> nlinarith
  obtain ⟨t_b, htb_half, htb_le, htb_min, _⟩ := first_hitting_level_set (fun i ↦ (hdT_pos i).le)
    hinit_b (exists_gdIter_diagCLM_le (fun i ↦ (hdT_pos i).le) 0 θ₀ η_b (q := 81 / 100)
      (by norm_num) (by norm_num) (fun i ↦ (hηb_bd i).2) hα_pos) (fun i _ ↦ (hηb_bd i).1)
  have htb_pos : 1 ≤ t_b := by
    by_contra h0; have htb0 : t_b = 0 := by omega
    rw [htb0, gdIter_zero] at htb_le; linarith
  have hrat_s : (1 - η_s * dT 1) / (1 - η_s * dT 0) = 1 + δ / 3 := by
    simp only [dT, η_s, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hlog_s_ub : C * Real.log ((1 - η_s * dT 1) / (1 - η_s * dT 0)) < (t_s : ℝ) := by
    rw [hrat_s]; have h1 : (1 : ℝ) ≤ (t_s : ℝ) := Nat.one_le_cast.mpr hts_pos
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ / 3)]
  have hrat_b_eq : attenuation η_b (dT 0) / barAb (by decide) dT η_b =
      (9 / 10 : ℝ) / (9 / 10 - (19 / 10) * δ) := by
    rw [barAb_def, max_self, attenuation_def, attenuation_def]
    simp only [show (⟨1, _⟩ : Fin 2) = 1 from rfl, dT, η_b, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [abs_of_neg (by norm_num), abs_of_neg (by linarith)]; ring_nf
  have hrat_b_gt : 1 < attenuation η_b (dT 0) / barAb (by decide) dT η_b := by
    rw [hrat_b_eq, one_lt_div (by linarith)]; linarith
  have hrat_b_le : attenuation η_b (dT 0) / barAb (by decide) dT η_b ≤ 1 + 3 * δ := by
    rw [hrat_b_eq, div_le_iff₀ (by linarith)]; nlinarith
  have hlog_b_ub :
      C * Real.log (attenuation η_b (dT 0) / barAb (by decide) dT η_b) < (t_b : ℝ) := by
    have h1 : (1 : ℝ) ≤ (t_b : ℝ) := Nat.one_le_cast.mpr htb_pos
    nlinarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hrat_b_gt), hrat_b_le]
  refine ⟨diagCLM dT, diagCLM dU, hT, hU, hn, 0, 0, θ₀, η_s, η_b, α, t_s, t_b, ?_⟩
  dsimp only; rw [hσ, hς]
  refine ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, rfl, hdT_pos 1,
    hdT_strict (by decide : (0 : Fin 2) < 1), rfl, ?_, by norm_num [η_s], hι_ne 0, hι_ne 1,
    hα_pos, hα_min.trans (min_le_left _ _), hα_min.trans (min_le_right _ _), ?_, hts_pos,
    by change α / 2 < Ls t_s; dsimp only [α]; linarith [hLs_pos t_s],
    by change Ls t_s < α; dsimp only [α]; linarith [hLs_pos t_s],
    hts_first, htb_pos, htb_half, htb_le, htb_min,
    by rw [hrat_s]; exact Real.log_pos (by linarith), hlog_s_ub, Real.log_pos hrat_b_gt, hlog_b_ub⟩
  · rw [stepSizeRange_iff]
    simp only [Fin.zero_eta, show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl, η_s, η_b,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by norm_num, (lt_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_iff₀ (by linarith)).mpr (by linarith), by norm_num⟩
  · rw [populationLoss_self, zero_div, condNum_def, condNum_def]
    exact le_min (by norm_num) (div_nonneg (div_nonneg (by norm_num) (hdT_pos _).le) (by norm_num))

private lemma exp_neg_div_mul_ge {a a₀ b b₀ d d₀ : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ a₀)
    (hb0 : 0 ≤ b) (hb : b ≤ b₀) (hd0 : 0 < d₀) (hd : d₀ ≤ d) :
    1 - a₀ * b₀ / d₀ ≤ Real.exp (-(a / d) * b) := by
  have hle : a / d * b ≤ a₀ * b₀ / d₀ := by
    rw [div_mul_eq_mul_div]; exact (div_le_div_iff₀ (hd0.trans_le hd) hd0).mpr
      (mul_le_mul (mul_le_mul ha hb hb0 (ha0.trans ha)) hd hd0.le
        (mul_nonneg (ha0.trans ha) (hb0.trans hb)))
  linarith [Real.add_one_le_exp (-(a / d) * b), show -(a / d) * b = -(a / d * b) by ring]

/-- For every `c > 0`, on `EuclideanSpace ℝ (Fin 2)` with `H_n = ⊤` there exist diagonal SPD
operators `T, U` (`σ₀ = 1 > σ₁ > 0`, `ς₀ = 1`), step sizes in `StepSizeRange` (`0 < 1 - η_s * σ₀`,
`0 < barAs`, `0 < barAb`), nonzero `ι₀, ι₁`, `0 < α ≤ min alpha1 paperAlpha1`, and first-hitting
stopping steps `t_s = 1, t_b = 1` in `(α / 2, α)` where
`(t_s : ℝ) < c * Real.log ((1 - η_s * σ₁) / (1 - η_s * σ₀))` and
`(t_b : ℝ) < c * Real.log (attenuation η_b (σ₀) / barAb _ σ η_b)`. -/
theorem counterexample_complexity_log_lower_bound {c : ℝ} (hc : 0 < c) :
    ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ _) = 2)
      (θStar νStar θ₀ : EuclideanSpace ℝ (Fin 2)) (η_s η_b α : ℝ) (t_s t_b : ℕ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let e := ambientEigenvec T ⊤ hT hn; let ι : Fin 2 → ℝ := fun i ↦ ⟪θ₀ - θStar, e i⟫_ℝ
      let θ_s := gdIter T θStar η_s θ₀ t_s; let θ_b := gdIter T θStar η_b θ₀ t_b
      let κ_T := condNum (by decide) σ; let κ_U := condNum (by decide) ς
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ 0 < σ 1 ∧ σ 1 < σ 0 ∧ ς 0 = 1 ∧ StepSizeRange (by decide) σ η_s η_b ∧
      0 < 1 - η_s * σ 0 ∧ 0 < barAs (by decide) σ η_s ∧ 0 < barAb (by decide) σ η_b ∧
      ι 0 ≠ 0 ∧ ι 1 ≠ 0 ∧ 0 < α ∧ α ≤ alpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      α ≤ paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      populationLoss U νStar θStar / α ≤ min (1 / 4) (κ_T / (72 * κ_U)) ∧
      1 ≤ t_s ∧ α / 2 < empiricalQuadLoss T θStar θ_s ∧ empiricalQuadLoss T θStar θ_s < α ∧
      (∀ t < t_s, α < empiricalQuadLoss T θStar (gdIter T θStar η_s θ₀ t)) ∧
      1 ≤ t_b ∧ α / 2 < empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b < α ∧
      (∀ t < t_b, α < empiricalQuadLoss T θStar (gdIter T θStar η_b θ₀ t)) ∧
      (t_s : ℝ) < c * Real.log ((1 - η_s * σ 1) / (1 - η_s * σ 0)) ∧
      (t_b : ℝ) < c * Real.log (attenuation η_b (σ 0) / barAb (by decide) σ η_b) := by
  let M : ℝ := max 40 (2 / c); have hM40 : 40 ≤ M := le_max_left _ _
  have hMc : 2 ≤ c * M := by
    have h := mul_le_mul_of_nonneg_left (le_max_right 40 (2 / c)) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at h
  let ε : ℝ := (1 / 4 : ℝ) * Real.exp (-M); have hε_pos : 0 < ε := by positivity
  have hexp_ε : Real.exp M * ε = 1 / 4 := by
    dsimp only [ε]; rw [Real.exp_neg, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos M).ne', mul_one]
  have hε_le : ε ≤ 1 / 100 := by
    have hinv : Real.exp (-M) ≤ 1 / 41 := by
      rw [Real.exp_neg, inv_eq_one_div]; exact (one_div_le_one_div (Real.exp_pos M)
        (by norm_num)).mpr (by linarith [Real.add_one_le_exp M])
    dsimp only [ε]; linarith
  let dT : Fin 2 → ℝ := ![1, 3 / 4]; let dU : Fin 2 → ℝ := ![1, 1 / 2]
  have hdT0 : dT 0 = 1 := rfl; have hdT1 : dT 1 = 3 / 4 := rfl
  obtain ⟨hdT_pos, hdT_strict⟩ := vec2_pos_strictAnti 1 (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨hdU_pos, hdU_strict⟩ := vec2_pos_strictAnti 1 (1 / 2) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 2; obtain ⟨hσ, hι_sq, hι_ne'⟩ := diagCLM_eigen hdT_strict hT hn
  have hς := (diagCLM_eigen hdU_strict hU hn).1
  let θ₀ : Euc 2 := WithLp.toLp 2 ![1, 2]; let η_s : ℝ := 1 - ε; let η_b : ℝ := 4 / 3 + ε
  let t_s : ℕ := 1; let t_b : ℕ := 1
  have hι_ne (i : Fin 2) : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ ≠ 0 :=
    (hι_ne' (θ₀ - 0) i).mpr (by fin_cases i <;> simp [θ₀])
  have hι0_sq : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn 0⟫_ℝ ^ 2 = 1 := by
    rw [hι_sq]; simp [θ₀]
  have hι1_sq : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn 1⟫_ℝ ^ 2 = 4 := by
    rw [hι_sq]; simp [θ₀]; norm_num
  have hnorm : ‖θ₀ - 0‖ ^ 2 = 5 := by
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θ₀]; norm_num
  have hκT : condNum (by decide) dT = 4 / 3 := by
    rw [condNum_def]; simp [show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl, hdT0, hdT1]
  have hκU : condNum (by decide) dU = 2 := by
    rw [condNum_def]; simp [show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl, dU]
  have h1s0 : 1 - η_s * dT 0 = ε := by rw [hdT0]; dsimp only [η_s]; ring
  have h1s1 : 1 - η_s * dT 1 = 1 / 4 + (3 / 4 : ℝ) * ε := by rw [hdT1]; dsimp only [η_s]; ring
  have h1b0 : η_b * dT 0 - 1 = 1 / 3 + ε := by rw [hdT0]; dsimp only [η_b]; ring
  have hbarAs : barAs (by decide) dT η_s = ε := by
    rw [barAs_def, max_self, attenuation_def, show dT ⟨0, _⟩ = dT 0 from rfl, h1s0,
      abs_of_pos hε_pos]
  have hbarAb : barAb (by decide) dT η_b = (3 / 4 : ℝ) * ε := by
    rw [barAb_def, max_self, attenuation_def, show dT ⟨1, _⟩ = dT 1 from rfl, hdT1]
    dsimp only [η_b]; rw [abs_of_neg (by linarith)]; ring
  have hatt_b0 : attenuation η_b (dT 0) = 1 / 3 + ε := by
    rw [attenuation_def, hdT0]; dsimp only [η_b]; rw [abs_of_neg (by linarith)]; ring
  have hlog_s : M < Real.log ((1 - η_s * dT 1) / (1 - η_s * dT 0)) :=
    (Real.log_exp M) ▸ Real.log_lt_log (Real.exp_pos M)
      (by rw [h1s1, h1s0, lt_div_iff₀ hε_pos]; linarith)
  have hlog_b : M < Real.log (attenuation η_b (dT 0) / barAb (by decide) dT η_b) :=
    (Real.log_exp M) ▸ Real.log_lt_log (Real.exp_pos M)
      (by rw [hatt_b0, hbarAb, lt_div_iff₀ (by positivity)]; linarith)
  have hlog80 : 0 ≤ Real.log 80 ∧ Real.log 80 ≤ 10 := ⟨Real.log_nonneg (by norm_num), by
    rw [show (80 : ℝ) = 4 * (4 * 5) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]⟩
  have hα_a1 : (1 / 10 : ℝ) ≤ alpha1 (by decide) dT (condNum (by decide) dU) η_s η_b
      (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2) := by
    rw [alpha1_def, le_min_iff, alpha1Big_def, alpha1Small_def]
    simp only [Fin.zero_eta, show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl, hι0_sq, hι1_sq, hnorm, hκU,
      hκT]; constructor
    · have hlog1 : 0 ≤ Real.log (1 / (η_b * dT 0 - 1)) ∧ Real.log (1 / (η_b * dT 0 - 1)) ≤ 2 := by
        rw [h1b0]; exact ⟨Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)),
          (Real.log_le_sub_one_of_pos (by positivity)).trans
            (by rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; linarith)⟩
      rw [show (5 : ℝ) / 1 * (4 * ((2 : ℕ) : ℝ) * 2) = 80 by norm_num]
      have hexp := exp_neg_div_mul_ge hlog1.1 hlog1.2 hlog80.1 hlog80.2
        (by norm_num : (0 : ℝ) < 40) (hM40.trans hlog_b.le)
      nth_rw 1 [hdT0]; linarith
    · have hlog2 : 0 ≤ Real.log (1 / (1 - η_s * dT 1)) ∧ Real.log (1 / (1 - η_s * dT 1)) ≤ 3 := by
        rw [h1s1]; exact ⟨Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith)),
          (Real.log_le_sub_one_of_pos (by positivity)).trans
            (by rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; linarith)⟩
      rw [show (5 : ℝ) / 4 * max (16 * ((2 : ℕ) : ℝ) * 2) (4 * (4 / 3)) = 80 by norm_num,
        hbarAs, ← h1s0]
      have hexp := exp_neg_div_mul_ge hlog2.1 hlog2.2 hlog80.1 hlog80.2
        (by norm_num : (0 : ℝ) < 40) (hM40.trans hlog_s.le)
      nth_rw 1 [hdT1]; linarith
  have hα_pa1 : (1 / 10 : ℝ) ≤ paperAlpha1 (by decide) dT (condNum (by decide) dU) η_s η_b
      (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2) := by
    rw [paperAlpha1_def]; simp only [show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl,
      show (⟨2 - 2, _⟩ : Fin 2) = 0 from rfl, hι0_sq, hι1_sq, hnorm, hκU, hκT]
    set arg := (5 : ℝ) * max (16 * ((2 : ℕ) : ℝ) * 2) (4 * (4 / 3)) * max (1 / 1) (1 / 4) +
      1 / (1 - η_s * dT 1) + 1 / (η_b * dT 0 - 1)
    have harg_bd : 1 ≤ arg ∧ arg ≤ 400 := by
      have h1 : 1 / (1 - η_s * dT 1) ≤ 4 := by
        rw [h1s1]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have h2 : 1 / (η_b * dT 0 - 1) ≤ 3 := by
        rw [h1b0]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have h1p : 0 ≤ 1 / (1 - η_s * dT 1) := by rw [h1s1]; positivity
      have h2p : 0 ≤ 1 / (η_b * dT 0 - 1) := by rw [h1b0]; positivity
      have h3 : (5 : ℝ) * max (16 * ((2 : ℕ) : ℝ) * 2) (4 * (4 / 3)) *
          max (1 / 1) (1 / 4) = 320 := by norm_num
      dsimp only [arg]; exact ⟨by linarith, by linarith⟩
    have hlog_arg : Real.log arg ≤ 21 := (Real.log_le_log (by linarith) harg_bd.2).trans (by
      rw [show (400 : ℝ) = 4 * (10 * 10) by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4),
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)])
    have hexp := exp_neg_div_mul_ge (Real.log_nonneg harg_bd.1) hlog_arg zero_le_one le_rfl
      (by norm_num : (0 : ℝ) < 40) (hM40.trans (lt_min hlog_s hlog_b).le)
    rw [mul_one, mul_one, ← neg_div] at hexp; nth_rw 1 [hdT1]; linarith
  have hLoss1 (η : ℝ) :
      empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η θ₀ 1) =
        (1 / 2 : ℝ) * ((1 - η) ^ 2 + 3 * (1 - (3 / 4) * η) ^ 2) := by
    rw [empiricalQuadLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_two]
    simp only [dT, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hLs1 :
      (1 / 10 : ℝ) / 2 < empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_s θ₀ t_s) ∧
        empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_s θ₀ t_s) < 1 / 10 := by
    dsimp only [t_s]; rw [hLoss1 η_s]; dsimp only [η_s]
    constructor <;> nlinarith only [hε_pos, hε_le]
  have hLb1 :
      (1 / 10 : ℝ) / 2 < empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_b θ₀ t_b) ∧
        empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_b θ₀ t_b) < 1 / 10 := by
    dsimp only [t_b]; rw [hLoss1 η_b]; dsimp only [η_b]
    constructor <;> nlinarith only [hε_pos, hε_le]
  have hinit : (1 / 10 : ℝ) < empiricalQuadLoss (diagCLM dT) 0 θ₀ := by
    have h0 : empiricalQuadLoss (diagCLM dT) 0 θ₀ = 2 := by
      rw [empiricalQuadLoss_def, opNormSq_diagCLM, sub_zero, Fin.sum_univ_two]
      simp only [dT, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    linarith only [h0]
  have hfirst_s (t : ℕ) (ht : t < t_s) :
      (1 / 10 : ℝ) < empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_s θ₀ t) := by
    obtain rfl : t = 0 := by omega
    rw [gdIter_zero]; exact hinit
  have hfirst_b (t : ℕ) (ht : t < t_b) :
      (1 / 10 : ℝ) < empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_b θ₀ t) := by
    obtain rfl : t = 0 := by omega
    rw [gdIter_zero]; exact hinit
  have hfin_s : (t_s : ℝ) < c * Real.log ((1 - η_s * dT 1) / (1 - η_s * dT 0)) := by
    have hcm := mul_lt_mul_of_pos_left hlog_s hc
    dsimp only [t_s]; norm_num; linarith only [hMc, hcm]
  have hfin_b : (t_b : ℝ) < c * Real.log (attenuation η_b (dT 0) / barAb (by decide) dT η_b) := by
    have hcm := mul_lt_mul_of_pos_left hlog_b hc
    dsimp only [t_b]; norm_num; linarith only [hMc, hcm]
  refine ⟨diagCLM dT, diagCLM dU, hT, hU, hn, 0, 0, θ₀, η_s, η_b, 1 / 10, t_s, t_b, ?_⟩
  dsimp -zetaDelta only; rw [show subspaceEigenvalues (diagCLM dT) ⊤ hT hn = dT from hσ,
    show subspaceEigenvalues (diagCLM dU) ⊤ hU hn = dU from hς]
  refine ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, hdT0, hdT_pos 1,
    hdT_strict (by decide : (0 : Fin 2) < 1), rfl, ?_, by linarith only [h1s0, hε_pos],
    by rw [hbarAs]; exact hε_pos, by rw [hbarAb]; positivity, hι_ne 0, hι_ne 1, by norm_num,
    hα_a1, hα_pa1, ?_, le_rfl, hLs1.1, hLs1.2, hfirst_s, le_rfl, hLb1.1, hLb1.2, hfirst_b,
    hfin_s, hfin_b⟩
  · rw [stepSizeRange_iff]
    simp only [Fin.zero_eta, show (⟨2 - 1, _⟩ : Fin 2) = 1 from rfl, hdT0, hdT1, η_s, η_b]
    exact ⟨by linarith, (lt_div_iff₀ (by norm_num)).mpr (by linarith),
      (div_lt_iff₀ (by norm_num)).mpr (by linarith), (lt_div_iff₀ (by norm_num)).mpr (by linarith)⟩
  · rw [populationLoss_self, zero_div, hκT, hκU]; norm_num
end ComplexityCounterexample

section AppendixDisplayCounterexamples
/-- On `EuclideanSpace ℝ (Fin 2)` with `H_n = ⊤`, diagonal SPD operators `T, U` with strictly
decreasing unit-leading spectra, `θStar, νStar`, and `α = 1 > 0` satisfy `R(θStar) / α ≤ min (1 / 4)
(κ_T / (72 * κ_U))` where `c_α = 3 > 2`. -/
theorem counterexample_appendix_c_alpha_gt_two :
    ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ _) = 2) (θStar νStar : EuclideanSpace ℝ (Fin 2))
      (α : ℝ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let κ_T := condNum (by decide) σ; let κ_U := condNum (by decide) ς
      let r := populationLoss U νStar θStar / α
      let c_α := (1 + 2 * (σ 0 / ς 0) * r) / max 0 (1 - √(18 * (σ 1 / ς 1) * r))
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ ς 0 = 1 ∧ 0 < α ∧ r ≤ min (1 / 4) (κ_T / (72 * κ_U)) ∧ c_α = 3 ∧ 2 < c_α := by
  let dT : Fin 2 → ℝ := ![1, 1 / 36]; let dU : Fin 2 → ℝ := ![1, 1 / 2]
  obtain ⟨hdT_pos, hdT_strict⟩ := vec2_pos_strictAnti 1 (1 / 36) (by norm_num) (by norm_num)
  obtain ⟨hdU_pos, hdU_strict⟩ := vec2_pos_strictAnti 1 (1 / 2) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 2; let θStar : Euc 2 := WithLp.toLp 2 ![0, 1]
  have hσ := (diagCLM_eigen hdT_strict hT hn).1; have hς := (diagCLM_eigen hdU_strict hU hn).1
  have hRopt : populationLoss (diagCLM dU) 0 θStar = 1 / 4 := by
    rw [populationLoss_def, sub_zero, opNormSq_diagCLM, Fin.sum_univ_two]
    simp [θStar, dU]; norm_num
  have hcα : (1 + 2 * (dT 0 / dU 0) * ((1 / 4 : ℝ) / 1)) /
      max 0 (1 - √(18 * (dT 1 / dU 1) * ((1 / 4 : ℝ) / 1))) = 3 := by
    rw [show 18 * (dT 1 / dU 1) * ((1 / 4 : ℝ) / 1) = (1 / 2 : ℝ) ^ 2 by norm_num [dT, dU],
      Real.sqrt_sq (by norm_num)]; norm_num [dT, dU]
  refine ⟨diagCLM dT, diagCLM dU, hT, hU, hn, θStar, 0, 1, ?_⟩; dsimp only; rw [hσ, hς, hRopt, hcα]
  exact ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, by norm_num, by norm_num,
    one_pos, by rw [condNum_def, condNum_def]; norm_num, rfl, by norm_num⟩

/-- On `EuclideanSpace ℝ (Fin 2)` with `H_n = ⊤`, diagonal SPD operators `T` (`κ_T = 2`) and `U`
(`κ_U = 100`) with strictly decreasing unit-leading spectra, `θStar = νStar = 0`, `c_α = 1`, step
sizes in `StepSizeRange`, nonzero initialization components, `0 < α ≤ min alpha1 paperAlpha1`, and
stopping times `t_s, t_b` in `[α / 2, α]` satisfy `c_α * R(θ_s) < R(θ_b)`. -/
theorem counterexample_appendix_missing_condNum_factor :
    ∃ (T U : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hT : Optimization.IsSPD (Optimization.reducedOp T (⊤ : Submodule ℝ _).subtypeL))
      (hU : Optimization.IsSPD (Optimization.reducedOp U (⊤ : Submodule ℝ _).subtypeL))
      (hn : Module.finrank ℝ (⊤ : Submodule ℝ _) = 2)
      (θStar νStar θ₀ : EuclideanSpace ℝ (Fin 2)) (η_s η_b α : ℝ) (t_s t_b : ℕ),
      let σ := subspaceEigenvalues T ⊤ hT hn; let ς := subspaceEigenvalues U ⊤ hU hn
      let e := ambientEigenvec T ⊤ hT hn; let ι : Fin 2 → ℝ := fun i ↦ ⟪θ₀ - θStar, e i⟫_ℝ
      let θ_s := gdIter T θStar η_s θ₀ t_s; let θ_b := gdIter T θStar η_b θ₀ t_b
      let κ_T := condNum (by decide) σ; let κ_U := condNum (by decide) ς
      let r := populationLoss U νStar θStar / α
      let c_α := (1 + 2 * (σ 0 / ς 0) * r) / max 0 (1 - √(18 * (σ 1 / ς 1) * r))
      Optimization.IsSPD T ∧ Optimization.IsSPD U ∧ StrictAnti σ ∧ StrictAnti ς ∧
      σ 0 = 1 ∧ ς 0 = 1 ∧ κ_T = 2 ∧ κ_U = 100 ∧ θStar = 0 ∧ νStar = 0 ∧ c_α = 1 ∧
      StepSizeRange (by decide) σ η_s η_b ∧ ι 0 ≠ 0 ∧ ι 1 ≠ 0 ∧ 0 < α ∧
      α ≤ alpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      α ≤ paperAlpha1 (by decide) σ κ_U η_s η_b ι (‖θ₀ - θStar‖ ^ 2) ∧
      r ≤ min (1 / 4) (κ_T / (72 * κ_U)) ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_s ∧ empiricalQuadLoss T θStar θ_s ≤ α ∧
      α / 2 ≤ empiricalQuadLoss T θStar θ_b ∧ empiricalQuadLoss T θStar θ_b ≤ α ∧
      c_α * populationLoss U νStar θ_s < populationLoss U νStar θ_b := by
  let dT : Fin 2 → ℝ := ![1, 1 / 2]; let dU : Fin 2 → ℝ := ![1, 1 / 100]
  obtain ⟨hdT_pos, hdT_strict⟩ := vec2_pos_strictAnti 1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hdU_pos, hdU_strict⟩ := vec2_pos_strictAnti 1 (1 / 100) (by norm_num) (by norm_num)
  have hT_spd := isSPD_diagCLM hdT_pos; have hU_spd := isSPD_diagCLM hdU_pos
  have hT := isSPD_reducedOp_top hT_spd; have hU := isSPD_reducedOp_top hU_spd
  have hn := finrank_top_euclidean 2; obtain ⟨hσ, _, hι_ne'⟩ := diagCLM_eigen hdT_strict hT hn
  have hς := (diagCLM_eigen hdU_strict hU hn).1
  let θ₀ : Euc 2 := WithLp.toLp 2 ![1, 1]; let η_s : ℝ := 1 / 4; let η_b : ℝ := 9 / 5
  have hι_ne (i : Fin 2) : ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ ≠ 0 :=
    (hι_ne' (θ₀ - 0) i).mpr (by fin_cases i <;> simp [θ₀])
  let a1 := alpha1 (by decide) dT (condNum (by decide) dU) η_s η_b
    (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2)
  let pa1 := paperAlpha1 (by decide) dT (condNum (by decide) dU) η_s η_b
    (fun i ↦ ⟪θ₀ - 0, ambientEigenvec (diagCLM dT) ⊤ hT hn i⟫_ℝ) (‖θ₀ - 0‖ ^ 2)
  let α_cap : ℝ := min (min a1 pa1) ((1 / 8 : ℝ) * (7 / 8) ^ 16)
  have hα_cap_pos : 0 < α_cap := lt_min (lt_min
    (alpha1_pos (by decide) hdT_pos _ η_s η_b (hι_ne 0) (hι_ne 1) _)
    (paperAlpha1_pos_fin2 (hdT_pos 1) _ η_s η_b (hι_ne 1) _)) (by positivity)
  have hLossIter (η : ℝ) (t : ℕ) : empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η θ₀ t) =
      (1 / 2 : ℝ) * ((1 - η) ^ (2 * t) + (1 / 2 : ℝ) * (1 - η / 2) ^ (2 * t)) := by
    rw [empiricalQuadLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_two]
    simp only [dT, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hPopIter (η : ℝ) (t : ℕ) : populationLoss (diagCLM dU) 0 (gdIter (diagCLM dT) 0 η θ₀ t) =
      (1 / 2 : ℝ) * ((1 - η) ^ (2 * t) + (1 / 100 : ℝ) * (1 - η / 2) ^ (2 * t)) := by
    rw [populationLoss_def, opNormSq_diagCLM_gdIter_zero, Fin.sum_univ_two]
    simp only [dT, dU, θ₀, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  obtain ⟨t_b, hα_le_cap⟩ := exists_gdIter_diagCLM_le (fun i ↦ (hdT_pos i).le) 0 θ₀ η_b
    (q := (4 / 5 : ℝ) ^ 2) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [dT, η_b]) hα_cap_pos
  let α : ℝ := empiricalQuadLoss (diagCLM dT) 0 (gdIter (diagCLM dT) 0 η_b θ₀ t_b)
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [hLossIter η_b t_b, pow_mul, pow_mul]
    have h1 : 0 < ((1 - η_b) ^ 2) ^ t_b := pow_pos (by norm_num [η_b]) t_b
    have h2 : 0 ≤ ((1 - η_b / 2) ^ 2) ^ t_b := pow_nonneg (sq_nonneg _) t_b
    positivity
  have hcap8 : α ≤ (1 / 8 : ℝ) * (7 / 8) ^ 16 := hα_le_cap.trans (min_le_right _ _)
  have hinit_s : α < empiricalQuadLoss (diagCLM dT) 0 θ₀ := by
    rw [← gdIter_zero (diagCLM dT) 0 η_s θ₀, hLossIter η_s 0]
    exact lt_of_le_of_lt hcap8 (by norm_num)
  obtain ⟨t_s, hts_half, hts_le, _, _⟩ := first_hitting_level_set (fun i ↦ (hdT_pos i).le) hinit_s
    (exists_gdIter_diagCLM_le (fun i ↦ (hdT_pos i).le) 0 θ₀ η_s (q := (7 / 8 : ℝ) ^ 2)
      (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num [dT, η_s]) hα_pos)
    (fun i _ ↦ by fin_cases i <;> norm_num [dT, η_s])
  have hts_ge8 : 8 ≤ t_s := by
    by_contra hlt; push Not at hlt; have hls := hts_le; rw [hLossIter η_s t_s] at hls
    have h1 : 0 ≤ (1 - η_s) ^ (2 * t_s) := pow_nonneg (by norm_num [η_s]) _
    have h2 : (7 / 8 : ℝ) ^ 16 ≤ (1 - η_s / 2) ^ (2 * t_s) := by
      rw [show 1 - η_s / 2 = 7 / 8 by norm_num [η_s]]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (1 / 4 : ℝ) * (7 / 8) ^ 16 ≤ α := le_trans (by
      rw [show (1 / 4 : ℝ) * (7 / 8) ^ 16 = (1 / 2 : ℝ) * (0 + (1 / 2 : ℝ) * (7 / 8) ^ 16) by ring]
      exact mul_le_mul_of_nonneg_left
        (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) (by norm_num)) hls
    exact (lt_of_le_of_lt hcap8 (by norm_num)).not_ge h3
  have hPop_b : (2 / 3 : ℝ) * α ≤
      populationLoss (diagCLM dU) 0 (gdIter (diagCLM dT) 0 η_b θ₀ t_b) := by
    rw [hPopIter η_b t_b]; dsimp only [α]; rw [hLossIter η_b t_b]
    have hcmp : (1 - η_b / 2) ^ (2 * t_b) ≤ (1 - η_b) ^ (2 * t_b) := by
      rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (by norm_num [η_b]) t_b
    linarith [pow_nonneg (sq_nonneg (1 - η_b / 2)) t_b, show (1 - η_b / 2) ^ (2 * t_b) =
      ((1 - η_b / 2) ^ 2) ^ t_b by rw [pow_mul]]
  have hPop_s : populationLoss (diagCLM dU) 0 (gdIter (diagCLM dT) 0 η_s θ₀ t_s) ≤
      (11 / 50 : ℝ) * α := by
    rw [hPopIter η_s t_s]
    have hrat : (1 - η_s) ^ (2 * t_s) ≤ (1 / 10 : ℝ) * (1 - η_s / 2) ^ (2 * t_s) := by
      rw [show 1 - η_s = 3 / 4 by norm_num [η_s], show 1 - η_s / 2 = 7 / 8 by norm_num [η_s],
        ← div_le_iff₀ (by positivity), ← div_pow, show (3 / 4 : ℝ) / (7 / 8) = 6 / 7 by norm_num]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by omega : 16 ≤ 2 * t_s)).trans (by norm_num)
    have hls := hts_le; rw [hLossIter η_s t_s] at hls
    linarith [pow_nonneg (by norm_num [η_s] : (0 : ℝ) ≤ 1 - η_s) (2 * t_s)]
  refine ⟨diagCLM dT, diagCLM dU, hT, hU, hn, 0, 0, θ₀, η_s, η_b, α, t_s, t_b, ?_⟩
  dsimp only; rw [hσ, hς]
  have hcα : (1 + 2 * (dT 0 / dU 0) * (populationLoss (diagCLM dU) 0 0 / α)) /
      max 0 (1 - √(18 * (dT 1 / dU 1) * (populationLoss (diagCLM dU) 0 0 / α))) = 1 := by
    rw [populationLoss_self, zero_div]; norm_num
  refine ⟨hT_spd, hU_spd, hdT_strict, hdU_strict, by norm_num, by norm_num,
    by rw [condNum_def]; norm_num, by rw [condNum_def]; norm_num,
    rfl, rfl, hcα, by rw [stepSizeRange_iff]; norm_num [η_s, η_b], hι_ne 0, hι_ne 1, hα_pos,
    hα_le_cap.trans ((min_le_left _ _).trans (min_le_left _ _)),
    hα_le_cap.trans ((min_le_left _ _).trans (min_le_right _ _)),
    by rw [populationLoss_self, zero_div, condNum_def, condNum_def]; norm_num,
    hts_half, hts_le, by linarith, le_rfl, by rw [hcα, one_mul]; linarith⟩
end AppendixDisplayCounterexamples

end Papers.arxiv_2202_13733
