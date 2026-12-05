module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00713.ExtrapolatingSBP
public import Papers.arxiv_2209_00713.SpectralStability
public import Papers.arxiv_2209_00713.TwoDimAcoustic

/-! # Extrapolating SBP Spectral Bounds, Weak-vs-Strong CFL Contrast, and 2D Strong Rayleigh Bounds
Formalizes under standard Lean axioms Loewner monotonicity of strong vs weak stiffness forms, the
strict bound `< 7 / (3 Δx)` and `6 / 7` CFL stability for 1D strong extrapolating SBP (`M ≥ 7`),
the weak SAT penalty mode (`> 3.13 / Δx`, CFL
`< 0.6356`), and 2D strong Rayleigh bounds.
Source discrepancies: None. -/
@[expose] public section
namespace Papers.arxiv_2209_00713
open scoped Kronecker Matrix
/-! ### Part 1: Loewner Monotonicity and Skew-Adjoint Dual Rayleigh Bounds -/
private def vAt {N : ℕ} (v : Fin N → ℝ) (m : ℕ) : ℝ := if hm : m < N then v ⟨m, hm⟩ else 0
private lemma vAt_lt {N : ℕ} (v : Fin N → ℝ) (m : ℕ) (hm : m < N) : vAt v m = v ⟨m, hm⟩ := by
  simp [vAt, hm]
private lemma vAt_fin {N : ℕ} (v : Fin N → ℝ) (k : Fin N) : vAt v k.1 = v k := by simp [vAt, k.2]
private lemma vAt_rev {N : ℕ} (v : Fin N → ℝ) (c : ℕ) (hc : c < N) :
    vAt (fun k ↦ v k.rev) c = vAt v (N - 1 - c) := by
  rw [vAt_lt _ c hc, vAt_lt _ _ (by omega)]
  exact congrArg v (Fin.ext (by rw [Fin.val_rev]; dsimp; omega))
private lemma sum_ite_nat {n : ℕ} (c : ℕ) (hc : c < n) (f : Fin n → ℝ) :
    (∑ i : Fin n, if i.1 = c then f i else 0) = f ⟨c, hc⟩ := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]; · simp
  · intro i _ hik; simp [show i.1 ≠ c from fun h ↦ hik (Fin.ext h)]
  · exact fun hk ↦ absurd (Finset.mem_univ _) hk
private lemma sum_lt_eq_range {N : ℕ} (h : ℕ → ℝ) (m : ℕ) (hm : m ≤ N) :
    (∑ i : Fin N, if i.1 < m then h i.1 else 0) = ∑ r ∈ Finset.range m, h r := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), ← sum_ite_nat m (by omega) (fun i : Fin N ↦ h i.1),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> first | omega | ring
private lemma sum_fin_eq_range {N : ℕ} (g : Fin N → ℝ) :
    (∑ i : Fin N, g i) = ∑ r ∈ Finset.range N, vAt g r := by
  rw [← sum_lt_eq_range (vAt g) N le_rfl]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2, vAt_fin]
private lemma sum_range_vAt_le {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (m : ℕ) (hm : m ≤ N) :
    (∑ r ∈ Finset.range m, vAt g r) ≤ ∑ i : Fin N, g i := by
  rw [← sum_lt_eq_range (vAt g) m hm]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [vAt_fin]; split_ifs; exacts [le_rfl, hg i]
/-- Evaluating `zeroBoundaryRows DM *ᵥ u` zeroes boundary rows `0` and `N - 1`. -/
theorem zeroBoundaryRows_mulVec_apply {M N : ℕ} (DM : Matrix (Fin N) (Fin M) ℝ) (u : Fin M → ℝ)
    (i : Fin N) : (zeroBoundaryRows DM *ᵥ u) i = if i.1 = 0 ∨ i.1 = N - 1 then 0 else (DM *ᵥ u) i :=
  by simp only [Matrix.mulVec, dotProduct, zeroBoundaryRows_apply]; split_ifs <;> simp
/-- Strong boundary zeroing (`zeroBoundaryRows`) never increases the reduced stiffness form. -/
theorem dotProduct_reducedStiffM_zeroBoundaryRows_le {M N : ℕ} {aN : Fin N → ℝ}
    (haN : ∀ i, 0 ≤ aN i) (DM : Matrix (Fin N) (Fin M) ℝ) (u : Fin M → ℝ) :
    u ⬝ᵥ (reducedStiffM aN (zeroBoundaryRows DM) *ᵥ u) ≤ u ⬝ᵥ (reducedStiffM aN DM *ᵥ u) := by
  rw [dotProduct_reducedStiffM_mulVec, dotProduct_reducedStiffM_mulVec]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [zeroBoundaryRows_mulVec_apply]; split_ifs
  exacts [(by rw [sq, mul_zero, mul_zero]; exact mul_nonneg (haN i) (sq_nonneg _)), le_rfl]
/-- Exact rank-two boundary difference between full (weak) and zeroed (strong) stiffness forms. -/
theorem dotProduct_reducedStiffM_eq_zeroBoundaryRows_add {M N : ℕ} (hN : 2 ≤ N) (aN : Fin N → ℝ)
    (DM : Matrix (Fin N) (Fin M) ℝ) (u : Fin M → ℝ) :
    u ⬝ᵥ (reducedStiffM aN DM *ᵥ u) = u ⬝ᵥ (reducedStiffM aN (zeroBoundaryRows DM) *ᵥ u) +
      aN ⟨0, by omega⟩ * (DM *ᵥ u) ⟨0, by omega⟩ ^ 2 +
      aN ⟨N - 1, by omega⟩ * (DM *ᵥ u) ⟨N - 1, by omega⟩ ^ 2 := by
  rw [dotProduct_reducedStiffM_mulVec, dotProduct_reducedStiffM_mulVec,
    ← sum_ite_nat 0 (by omega) (fun i ↦ aN i * (DM *ᵥ u) i ^ 2),
    ← sum_ite_nat (N - 1) (by omega) (fun i ↦ aN i * (DM *ᵥ u) i ^ 2),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [zeroBoundaryRows_mulVec_apply]
  split_ifs <;> first | omega | ring
/-- Under `sbpQ = 0`, any Rayleigh upper bound `R ^ 2` on `DM` transfers to the dual `DN`. -/
theorem dotProduct_reducedStiffM_dual_le {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    [DecidableEq N] {aM : M → ℝ} {aN : N → ℝ} (haN : ∀ i, 0 ≤ aN i) {DN : Matrix M N ℝ}
    {DM : Matrix N M ℝ} (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DN DM = 0) {R : ℝ}
    (hub : ∀ u : M → ℝ, u ⬝ᵥ (reducedStiffM aN DM *ᵥ u) ≤ R ^ 2 * (u ⬝ᵥ (Matrix.diagonal aM *ᵥ u)))
    (σ : N → ℝ) : σ ⬝ᵥ (reducedStiffM aM DN *ᵥ σ) ≤ R ^ 2 * (σ ⬝ᵥ (Matrix.diagonal aN *ᵥ σ)) := by
  set u : M → ℝ := DN *ᵥ σ; set q : ℝ := u ⬝ᵥ (Matrix.diagonal aM *ᵥ u)
  set A : ℝ := σ ⬝ᵥ (Matrix.diagonal aN *ᵥ σ); set B : ℝ := u ⬝ᵥ (reducedStiffM aN DM *ᵥ u)
  rw [show σ ⬝ᵥ (reducedStiffM aM DN *ᵥ σ) = q by
    rw [dotProduct_reducedStiffM_mulVec]; simp only [q, u, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ by
    simp only [Matrix.mulVec_diagonal]; nlinarith [haN i, mul_self_nonneg (σ i)]
  have htr : Matrix.diagonal aM * DN = -(Matrix.diagonal aN * DM)ᵀ := by
    rw [sbpQ_def] at hQ; simpa [Matrix.transpose_neg] using
      congrArg Matrix.transpose (eq_neg_of_add_eq_zero_right hQ)
  have hq_eq : q = -(σ ⬝ᵥ (Matrix.diagonal aN *ᵥ (DM *ᵥ u))) := by
    dsimp only [q, u]; rw [Matrix.mulVec_mulVec, htr, Matrix.neg_mulVec, dotProduct_neg,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, ← Matrix.mulVec_mulVec]
  have hquad (s t : ℝ) : 0 ≤ s ^ 2 * B - 2 * s * t * q + t ^ 2 * A := by
    rw [hq_eq]; dsimp only [A, B]; rw [dotProduct_reducedStiffM_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, mul_neg, sub_neg_eq_add, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact (Finset.sum_nonneg fun i _ ↦ mul_nonneg (haN i) (sq_nonneg (s * (DM *ᵥ u) i + t * σ i)))
      |>.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rcases eq_or_ne R 0 with rfl | hR
  · nlinarith [hub u, hquad (A + 1) q, sq_nonneg (A + 1), sq_nonneg q,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (A + 1)) (by have := hub u; linarith : B ≤ 0)]
  · nlinarith [hub u, hquad 1 (R ^ 2), sq_pos_of_ne_zero hR]
/-! ### Part 2: Telescoping SOS Decomposition and Unconditional Strong Spectral Bounds -/
private noncomputable def leftQuad3 (x0 x1 x2 x3 x4 : ℝ) : ℝ := (9 / 8 : ℝ) * (-x0 + x1) ^ 2 +
  ((1 / 24 : ℝ) * x0 - (9 / 8 : ℝ) * x1 + (9 / 8 : ℝ) * x2 - (1 / 24 : ℝ) * x3) ^ 2 +
  (71 / 72 : ℝ) * (-(1 / 71 : ℝ) * x0 + (6 / 71 : ℝ) * x1 - (83 / 71 : ℝ) * x2 +
    (81 / 71 : ℝ) * x3 - (3 / 71 : ℝ) * x4) ^ 2
private noncomputable def leftGap5 (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  (637 / 108) * x0 ^ 2 + (343 / 72) * x1 ^ 2 + (301 / 54) * x2 ^ 2 + (49 / 18) * x3 ^ 2 +
    (7 / 72) * x4 ^ 2 - leftQuad3 x0 x1 x2 x3 x4
private noncomputable def lSos0 (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  x0 + (143919 / 585371) * x1 - (7743 / 585371) * x2 + (2157 / 585371) * x3 - (72 / 585371) * x4
private noncomputable def lSos1 (x1 x2 x3 x4 : ℝ) : ℝ :=
  x1 + (29050872 / 43786567) * x2 - (3082356 / 43786567) * x3 + (154485 / 87573134) * x4
private noncomputable def lSos2 (x2 x3 x4 : ℝ) : ℝ :=
  x2 + (1971690939 / 2763563323) * x3 - (69108264 / 2763563323) * x4
private noncomputable def lSos3 (x3 x4 : ℝ) : ℝ := x3 + (4192825671 / 19177761044) * x4
private lemma leftGap5_sos (x0 x1 x2 x3 x4 : ℝ) :
    leftGap5 x0 x1 x2 x3 x4 = (585371 / 122688 : ℝ) * lSos0 x0 x1 x2 x3 x4 ^ 2 +
      (43786567 / 21073356 : ℝ) * lSos1 x1 x2 x3 x4 ^ 2 +
      (19344943261 / 9457898472 : ℝ) * lSos2 x2 x3 x4 ^ 2 +
      (9588880522 / 24872069907 : ℝ) * lSos3 x3 x4 ^ 2 +
      (52296538777 / 690399397584 : ℝ) * x4 ^ 2 := by
  dsimp only [leftGap5, leftQuad3, lSos0, lSos1, lSos2, lSos3]; ring
private lemma leftGap5_nonneg (x0 x1 x2 x3 x4 : ℝ) : 0 ≤ leftGap5 x0 x1 x2 x3 x4 := by
  rw [leftGap5_sos]; positivity
private lemma leftGap5_eq_zero_imp {x0 x1 x2 x3 x4 : ℝ} (h : leftGap5 x0 x1 x2 x3 x4 ≤ 0) :
    x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
  rw [leftGap5_sos] at h; have h0 (z : ℝ) (hz : z ^ 2 ≤ 0) : z = 0 :=
    sq_eq_zero_iff.mp (hz.antisymm (sq_nonneg z))
  have hn0 := sq_nonneg (lSos0 x0 x1 x2 x3 x4); have hn1 := sq_nonneg (lSos1 x1 x2 x3 x4)
  have hn2 := sq_nonneg (lSos2 x2 x3 x4); have hn3 := sq_nonneg (lSos3 x3 x4)
  have hn4 := sq_nonneg x4; have hx4 := h0 x4 (by linarith)
  have hs3 := h0 (lSos3 x3 x4) (by linarith); have hs2 := h0 (lSos2 x2 x3 x4) (by linarith)
  have hs1 := h0 (lSos1 x1 x2 x3 x4) (by linarith); have hs0 := h0 (lSos0 x0 x1 x2 x3 x4)
    (by linarith); dsimp only [lSos0, lSos1, lSos2, lSos3] at hs0 hs1 hs2 hs3
  exact ⟨by linarith, by linarith, by linarith, by linarith, hx4⟩
private noncomputable def intUpper4 (a b c d : ℝ) : ℝ :=
  (7 / 72) * a + (21 / 8) * b + (21 / 8) * c + (7 / 72) * d
private noncomputable def intQuad (a b c d : ℝ) : ℝ :=
  ((1 / 24) * a - (9 / 8) * b + (9 / 8) * c - (1 / 24) * d) ^ 2
private noncomputable def intGap4 (a b c d : ℝ) : ℝ :=
  intUpper4 (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) - intQuad a b c d
private lemma intGap4_nonneg (a b c d : ℝ) : 0 ≤ intGap4 a b c d := by
  dsimp only [intGap4, intUpper4, intQuad]; nlinarith [sq_nonneg (a + b), sq_nonneg (a - c),
    sq_nonneg (a + d), sq_nonneg (b + c), sq_nonneg (b - d), sq_nonneg (c + d)]
private lemma intGap4_zero_imp {d : ℝ} (h : intGap4 0 0 0 d ≤ 0) : d = 0 := sq_eq_zero_iff.mp
  (le_antisymm (by dsimp only [intGap4, intUpper4, intQuad] at h; linarith) (sq_nonneg d))
private lemma sum_range_split_M {M : ℕ} (hM : 7 ≤ M) (h : ℕ → ℝ) :
    (∑ r ∈ Finset.range M, h r) = h 0 + h 1 + h 2 + h 3 +
      (∑ r ∈ Finset.range (M - 7), h (4 + r)) + h (M - 3) + h (M - 2) + h (M - 1) := by
  conv_lhs => rw [show M = 4 + (M - 7) + 3 by omega]
  rw [Finset.sum_range_add _ (4 + (M - 7)) 3, Finset.sum_range_add h 4 (M - 7)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
  rw [show 4 + (M - 7) = M - 3 by omega, show M - 3 + 1 = M - 2 by omega,
    show M - 3 + 2 = M - 1 by omega]; ring
private lemma extrapWeightM_mid {M : ℕ} (dx : ℝ) (k : Fin M) (h1 : 3 ≤ k.1) (h2 : k.1 + 3 < M) :
    extrapWeightM M dx k = dx := by rw [extrapWeightM_apply]; split_ifs <;> first | omega | ring
private lemma extrapWeightN_mid {M : ℕ} (dx : ℝ) (i : Fin (M + 1)) (h1 : 4 ≤ i.1) (h2 : i.1 + 3 < M)
    : extrapWeightN M dx i = dx := by rw [extrapWeightN_apply]; split_ifs <;> first | omega | ring
private lemma extrapWeightM_lt4 {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) :
    extrapWeightM M dx ⟨0, by omega⟩ = dx * (13 / 12) ∧ extrapWeightM M dx ⟨1, by omega⟩ =
      dx * (7 / 8) ∧ extrapWeightM M dx ⟨2, by omega⟩ = dx * (25 / 24) ∧
      extrapWeightM M dx ⟨3, by omega⟩ = dx :=
  ⟨by rw [extrapWeightM_apply]; simp, by rw [extrapWeightM_apply]; simp [show 1 + 1 ≠ M by omega],
    by rw [extrapWeightM_apply]; simp [show 2 + 1 ≠ M by omega, show 2 + 2 ≠ M by omega],
    extrapWeightM_mid dx ⟨3, by omega⟩ (by simp) (by dsimp; omega)⟩
private lemma extrapWeightN_lt4 {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) :
    extrapWeightN M dx ⟨0, by omega⟩ = dx * (7 / 18) ∧
      extrapWeightN M dx ⟨1, by omega⟩ = dx * (9 / 8) ∧ extrapWeightN M dx ⟨2, by omega⟩ = dx * 1 ∧
      extrapWeightN M dx ⟨3, by omega⟩ = dx * (71 / 72) :=
  ⟨by rw [extrapWeightN_apply]; simp, by rw [extrapWeightN_apply]; simp [show (1 : ℕ) ≠ M by omega],
    by rw [extrapWeightN_apply]; simp [show (2 : ℕ) ≠ M by omega, show 2 + 1 ≠ M by omega],
    by rw [extrapWeightN_apply]; simp [show (3 : ℕ) ≠ M by omega, show 3 + 1 ≠ M by omega,
      show 3 + 2 ≠ M by omega]⟩
private lemma left3_stiff_eq {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) (v : Fin M → ℝ) :
    extrapWeightN M dx ⟨1, by omega⟩ * ((extrapDiffM M dx).mulVec v ⟨1, by omega⟩) ^ 2 +
      extrapWeightN M dx ⟨2, by omega⟩ * ((extrapDiffM M dx).mulVec v ⟨2, by omega⟩) ^ 2 +
      extrapWeightN M dx ⟨3, by omega⟩ * ((extrapDiffM M dx).mulVec v ⟨3, by omega⟩) ^ 2 =
    dx * (dx⁻¹) ^ 2 * leftQuad3 (vAt v 0) (vAt v 1) (vAt v 2) (vAt v 3) (vAt v 4) := by
  have hr1 := extrapDiffM_mulVec_left5 hM dx v (i := ⟨1, by omega⟩) (by simp)
  have hr2 := extrapDiffM_mulVec_left5 hM dx v (i := ⟨2, by omega⟩) (by simp)
  have hr3 := extrapDiffM_mulVec_left5 hM dx v (i := ⟨3, by omega⟩) (by simp)
  simp only [extrapStencilM_def] at hr1 hr2 hr3; norm_num at hr1 hr2 hr3
  obtain ⟨_, hw1, hw2, hw3⟩ := extrapWeightN_lt4 hM dx; dsimp only [leftQuad3]
  rw [vAt_lt _ 0 (by omega), vAt_lt _ 1 (by omega), vAt_lt _ 2 (by omega), vAt_lt _ 3 (by omega),
    vAt_lt _ 4 (by omega), hw1, hw2, hw3, hr1, hr2, hr3]; ring
private lemma extrap_strong_gap_eq {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) (v : Fin M → ℝ) :
    (7 / (3 * dx)) ^ 2 * (v ⬝ᵥ (extrapNormM M dx *ᵥ v)) -
      v ⬝ᵥ (reducedStiffM (extrapWeightN M dx) (zeroBoundaryRows (extrapDiffM M dx)) *ᵥ v) =
    dx * (dx⁻¹) ^ 2 * (leftGap5 (vAt v 0) (vAt v 1) (vAt v 2) (vAt v 3) (vAt v 4) +
      leftGap5 (vAt v (M - 1)) (vAt v (M - 2)) (vAt v (M - 3)) (vAt v (M - 4)) (vAt v (M - 5)) +
      ∑ r ∈ Finset.range (M - 7),
        intGap4 (vAt v (r + 2)) (vAt v (r + 3)) (vAt v (4 + r)) (vAt v (r + 5))) := by
  let g (i) := extrapWeightN M dx i * (zeroBoundaryRows (extrapDiffM M dx) *ᵥ v) i ^ 2
  have hg_int (i : Fin (M + 1)) (hi0 : i.1 ≠ 0) (hiM : i.1 ≠ M) :
      g i = extrapWeightN M dx i * ((extrapDiffM M dx).mulVec v i) ^ 2 := by
    dsimp only [g]; rw [zeroBoundaryRows_mulVec_apply, Nat.add_sub_cancel,
      ite_eq_right_iff.mpr fun h ↦ h.elim (fun h0 ↦ absurd h0 hi0) (fun hm ↦ absurd hm hiM)]
  have hrev_g (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3) : g ⟨M - r, by omega⟩ =
      extrapWeightN M dx ⟨r, by omega⟩ *
        ((extrapDiffM M dx).mulVec (fun k ↦ v k.rev) ⟨r, by omega⟩) ^ 2 := by
    rw [show (⟨M - r, by omega⟩ : Fin (M + 1)) = (⟨r, by omega⟩ : Fin (M + 1)).rev from
        Fin.ext (by rw [Fin.val_rev]; dsimp; omega),
      hg_int _ (by rw [Fin.val_rev]; dsimp; omega) (by rw [Fin.val_rev]; dsimp; omega),
      extrapWeightN_rev, extrapDiffM_mulVec_rev hM dx v ⟨r, by omega⟩, neg_sq]
  have hR : g ⟨M - 3, by omega⟩ + (g ⟨M - 2, by omega⟩ + (g ⟨M - 1, by omega⟩ + 0)) =
      dx * (dx⁻¹) ^ 2 *
        leftQuad3 (vAt v (M - 1)) (vAt v (M - 2)) (vAt v (M - 3)) (vAt v (M - 4)) (vAt v (M - 5)) :=
    by
      rw [show g ⟨M - 3, by omega⟩ + (g ⟨M - 2, by omega⟩ + (g ⟨M - 1, by omega⟩ + 0)) =
          g ⟨M - 1, by omega⟩ + g ⟨M - 2, by omega⟩ + g ⟨M - 3, by omega⟩ by ring,
        hrev_g 1 (by omega) (by omega), hrev_g 2 (by omega) (by omega),
        hrev_g 3 (by omega) (by omega), left3_stiff_eq hM dx (fun k ↦ v k.rev),
        vAt_rev v 0 (by omega), vAt_rev v 1 (by omega), vAt_rev v 2 (by omega),
        vAt_rev v 3 (by omega), vAt_rev v 4 (by omega)]
      simp only [Nat.sub_zero, show M - 1 - 1 = M - 2 by omega, show M - 1 - 2 = M - 3 by omega,
        show M - 1 - 3 = M - 4 by omega, show M - 1 - 4 = M - 5 by omega]
  have hI : (∑ r ∈ Finset.range (M - 7), vAt g (4 + r)) = dx * (dx⁻¹) ^ 2 *
      ∑ r ∈ Finset.range (M - 7),
        intQuad (vAt v (r + 2)) (vAt v (r + 3)) (vAt v (4 + r)) (vAt v (r + 5)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have := Finset.mem_range.mp hr; dsimp only [intQuad]
    rw [vAt_lt g (4 + r) (by omega), hg_int ⟨4 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      extrapDiffM_mulVec_interior dx v (i := ⟨4 + r, by omega⟩) (by dsimp; omega) (by dsimp; omega),
      extrapWeightN_mid dx ⟨4 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega),
      vAt_lt _ (r + 2) (by omega), vAt_lt _ (r + 3) (by omega), vAt_lt _ (4 + r) (by omega),
      vAt_lt _ (r + 5) (by omega),
      show (⟨4 + r - 2, by omega⟩ : Fin M) = ⟨r + 2, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨4 + r - 1, by omega⟩ : Fin M) = ⟨r + 3, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨4 + r + 1, by omega⟩ : Fin M) = ⟨r + 5, by omega⟩ from Fin.ext (by dsimp; omega)]; ring
  let hW (k : Fin M) : ℝ := extrapWeightM M 1 k * v k ^ 2
  let Φ (m) := -(7 / 72) * vAt v (m - 2) ^ 2 - (49 / 18) * vAt v (m - 1) ^ 2 +
    (7 / 72) * vAt v m ^ 2
  have hvW (c : ℕ) (hc : c < M) : vAt hW c = extrapWeightM M 1 ⟨c, hc⟩ * vAt v c ^ 2 := by
    rw [vAt_lt hW c hc]; dsimp only [hW]; rw [vAt_lt v c hc]
  obtain ⟨hm0, hm1, hm2, hm3⟩ := extrapWeightM_lt4 hM 1
  obtain ⟨hmR3, hmR2, hmR1⟩ : extrapWeightM M 1 ⟨M - 3, by omega⟩ = 25 / 24 ∧
      extrapWeightM M 1 ⟨M - 2, by omega⟩ = 7 / 8 ∧
      extrapWeightM M 1 ⟨M - 1, by omega⟩ = 13 / 12 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [extrapWeightM_apply, one_mul]; dsimp; split_ifs <;> first | omega | rfl)
  have hW_int : (∑ r ∈ Finset.range (M - 7), vAt hW (4 + r)) =
      ∑ r ∈ Finset.range (M - 7), vAt v (4 + r) ^ 2 := Finset.sum_congr rfl fun r hr ↦ by
    have := Finset.mem_range.mp hr
    rw [hvW (4 + r) (by omega), extrapWeightM_mid 1 _ (by dsimp; omega) (by dsimp; omega), one_mul]
  have hstep (r : ℕ) : intUpper4 (vAt v (r + 2) ^ 2) (vAt v (r + 3) ^ 2) (vAt v (4 + r) ^ 2)
      (vAt v (r + 5) ^ 2) = (49 / 9) * vAt v (4 + r) ^ 2 + (Φ (4 + (r + 1)) - Φ (4 + r)) := by
    dsimp only [intUpper4, Φ]; rw [show 4 + (r + 1) - 2 = r + 3 by omega,
      show 4 + (r + 1) - 1 = 4 + r by omega, show 4 + (r + 1) = r + 5 by omega,
      show 4 + r - 2 = r + 2 by omega, show 4 + r - 1 = r + 3 by omega]; ring
  rw [show (7 / (3 * dx)) ^ 2 * (v ⬝ᵥ (extrapNormM M dx *ᵥ v)) =
      dx * (dx⁻¹) ^ 2 * ((49 / 9 : ℝ) * ∑ k : Fin M, hW k) by
    rw [extrapNormM_def]; simp only [hW, dotProduct, Matrix.mulVec_diagonal, extrapWeightM_apply,
      one_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    have hne := hdx.ne'; field_simp [hne]; ring,
    dotProduct_reducedStiffM_mulVec]; change _ - ∑ i, g i = _
  rw [sum_fin_eq_range g, Finset.sum_range_succ, sum_range_split_M hM (vAt g),
    vAt_lt g 0 (by omega), vAt_lt g 1 (by omega), vAt_lt g 2 (by omega), vAt_lt g 3 (by omega),
    vAt_lt g (M - 3) (by omega), vAt_lt g (M - 2) (by omega), vAt_lt g (M - 1) (by omega),
    vAt_lt g M (by omega), show g ⟨0, by omega⟩ = 0 by simp [g, zeroBoundaryRows_mulVec_apply],
    show g ⟨M, by omega⟩ = 0 by simp [g, zeroBoundaryRows_mulVec_apply], zero_add,
    hg_int ⟨1, by omega⟩ (by simp) (by dsimp; omega),
    hg_int ⟨2, by omega⟩ (by simp) (by dsimp; omega),
    hg_int ⟨3, by omega⟩ (by simp) (by dsimp; omega), left3_stiff_eq hM dx v, hI,
    add_assoc (_ + _), add_assoc (_ + _), add_assoc (_ + _), hR,
    sum_fin_eq_range hW, sum_range_split_M hM (vAt hW), hW_int, hvW 0 (by omega), hvW 1 (by omega),
    hvW 2 (by omega), hvW 3 (by omega), hvW (M - 3) (by omega), hvW (M - 2) (by omega),
    hvW (M - 1) (by omega), hm0, hm1, hm2, hm3, hmR3, hmR2, hmR1]
  simp only [intGap4, Finset.sum_sub_distrib, leftGap5]; simp_rw [hstep]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun r ↦ Φ (4 + r)) (M - 7)]
  dsimp only [Φ]; rw [Nat.add_zero, show 4 + (M - 7) - 2 = M - 5 by omega,
    show 4 + (M - 7) - 1 = M - 4 by omega, show 4 + (M - 7) = M - 3 by omega]; norm_num; ring
/-- Strict Rayleigh bound `< (7 / (3 * dx)) ^ 2` for `v ≠ 0` on 1D strong extrapolating grids. -/
theorem extrap_strong_rayleigh_lt {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) {v : Fin M → ℝ}
    (hv : v ≠ 0) :
    v ⬝ᵥ (reducedStiffM (extrapWeightN M dx) (zeroBoundaryRows (extrapDiffM M dx)) *ᵥ v) <
      (7 / (3 * dx)) ^ 2 * (v ⬝ᵥ (extrapNormM M dx *ᵥ v)) := by
  by_contra! hge; have hgap := extrap_strong_gap_eq hM hdx v
  have hsp : 0 < dx * (dx⁻¹) ^ 2 := by positivity
  have h1 := leftGap5_nonneg (vAt v 0) (vAt v 1) (vAt v 2) (vAt v 3) (vAt v 4)
  have h2 := leftGap5_nonneg (vAt v (M - 1)) (vAt v (M - 2)) (vAt v (M - 3)) (vAt v (M - 4))
    (vAt v (M - 5))
  have h3 := Finset.sum_nonneg fun r (_ : r ∈ Finset.range (M - 7)) ↦
    intGap4_nonneg (vAt v (r + 2)) (vAt v (r + 3)) (vAt v (4 + r)) (vAt v (r + 5))
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := leftGap5_eq_zero_imp (by nlinarith :
    leftGap5 (vAt v 0) (vAt v 1) (vAt v 2) (vAt v 3) (vAt v 4) ≤ 0)
  obtain ⟨hr0, hr1, _, _, _⟩ := leftGap5_eq_zero_imp (by nlinarith :
    leftGap5 (vAt v (M - 1)) (vAt v (M - 2)) (vAt v (M - 3)) (vAt v (M - 4)) (vAt v (M - 5)) ≤ 0)
  have hall_int := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ intGap4_nonneg _ _ _ _).mp
    (by nlinarith : (∑ r ∈ Finset.range (M - 7),
      intGap4 (vAt v (r + 2)) (vAt v (r + 3)) (vAt v (4 + r)) (vAt v (r + 5))) = 0)
  have hv_all (m : ℕ) : m < M → vAt v m = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rcases (by omega : (m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = M - 2 ∨ m = M - 1) ∨
          (5 ≤ m ∧ m + 3 ≤ M)) with hbase | ⟨hm5, hmR⟩
      · rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hv0, hv1, hv2, hv3, hv4, hr1, hr0]
      · have hi := hall_int (m - 5) (Finset.mem_range.mpr (by omega))
        rw [ih (m - 5 + 2) (by omega) (by omega), ih (m - 5 + 3) (by omega) (by omega),
          ih (4 + (m - 5)) (by omega) (by omega), show m - 5 + 5 = m by omega] at hi
        exact intGap4_zero_imp hi.le
  exact hv (funext fun k ↦ (vAt_fin v k).symm.trans (hv_all k.1 k.2))
/-- Unconditional Rayleigh upper bound `(7 / (3 * dx)) ^ 2` for 1D strong extrapolating SBP. -/
theorem extrap_strong_rayleigh_le {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) (v : Fin M → ℝ) :
    v ⬝ᵥ (reducedStiffM (extrapWeightN M dx) (zeroBoundaryRows (extrapDiffM M dx)) *ᵥ v) ≤
      (7 / (3 * dx)) ^ 2 * (v ⬝ᵥ (extrapNormM M dx *ᵥ v)) :=
  (eq_or_ne v 0).elim (fun h ↦ by simp [h]) fun hv ↦ (extrap_strong_rayleigh_lt hM hdx hv).le
private lemma sbpQ_strong_diag {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) :
    sbpQ (Matrix.diagonal (extrapWeightM M dx)) (Matrix.diagonal (extrapWeightN M dx))
      (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (extrapDiffM M dx)) = 0 := by
  simpa only [extrapNormM_def, extrapNormN_def] using sbpQ_extrap_strong_eq_zero hM hdx.ne'
/-- Dual Rayleigh upper bound `(7 / (3 * dx)) ^ 2` for `zeroBoundaryCols (extrapDiffN M dx)`. -/
theorem extrap_strong_dual_rayleigh_le {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx)
    (σ : Fin (M + 1) → ℝ) :
    σ ⬝ᵥ (reducedStiffM (extrapWeightM M dx) (zeroBoundaryCols (extrapDiffN M dx)) *ᵥ σ) ≤
      (7 / (3 * dx)) ^ 2 * (σ ⬝ᵥ (extrapNormN M dx *ᵥ σ)) := by
  rw [extrapNormN_def]; exact dotProduct_reducedStiffM_dual_le
    (fun i ↦ (extrapWeightN_pos hdx i).le) (sbpQ_strong_diag hM hdx)
    (fun u ↦ by rw [← extrapNormM_def]; exact extrap_strong_rayleigh_le hM hdx u) σ
/-- Every 1D strong extrapolating generalized eigenvalue satisfies `‖lam‖ ≤ 7 / (3 * dx)`. -/
theorem IsGenEigenpairLarge.norm_le_extrap_strong {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx)
    {lam : ℂ} {w : Fin M ⊕ Fin (M + 1) → ℂ}
    (h : IsGenEigenpairLarge (extrapNormM M dx) (extrapNormN M dx)
      (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (extrapDiffM M dx)) lam w) :
    ‖lam‖ ≤ 7 / (3 * dx) := by
  rw [extrapNormM_def, extrapNormN_def] at h; exact h.norm_le_of_rayleigh_le
    (R := 7 / (3 * dx)) (extrapWeightM_pos hdx) (extrapWeightN_pos hdx) (sbpQ_strong_diag hM hdx)
    (by positivity) (fun u ↦ by rw [← extrapNormM_def]; exact extrap_strong_rayleigh_le hM hdx u)
/-- Nonzero 1D strong extrapolating eigenvalues satisfy `‖lam‖ < 7 / (3 * dx)`. -/
theorem IsGenEigenpairLarge.norm_lt_extrap_strong {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx)
    {lam : ℂ} {w : Fin M ⊕ Fin (M + 1) → ℂ}
    (h : IsGenEigenpairLarge (extrapNormM M dx) (extrapNormN M dx)
      (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (extrapDiffM M dx)) lam w)
    (hlam : lam ≠ 0) : ‖lam‖ < 7 / (3 * dx) ∧ ‖lam‖ * ((6 / 7 : ℝ) * dx) < 2 := by
  rw [extrapNormM_def, extrapNormN_def] at h; have hne := hdx.ne'
  have hlt := h.norm_lt_of_rayleigh_lt (R := 7 / (3 * dx)) (extrapWeightM_pos hdx)
    (extrapWeightN_pos hdx) (sbpQ_strong_diag hM hdx) (by positivity)
    (fun u hu ↦ by rw [← extrapNormM_def]; exact extrap_strong_rayleigh_lt hM hdx hu) hlam
  have h2 : (7 / (3 * dx)) * ((6 / 7 : ℝ) * dx) = 2 := by field_simp [hne]; ring
  exact ⟨hlt, by nlinarith [mul_lt_mul_of_pos_right hlt (by positivity : 0 < (6 / 7 : ℝ) * dx)]⟩
/-- Staggered-leapfrog stability of 1D strong extrapolating SBP (`M ≥ 7`, `dt / dx ≤ 6 / 7`). -/
theorem IsGenEigenpairLarge.leapfrog_stable_extrap_strong {M : ℕ} (hM : 7 ≤ M) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hcfl : dt / dx ≤ 6 / 7) {lam : ℂ} {w : Fin M ⊕ Fin (M + 1) → ℂ}
    (h : IsGenEigenpairLarge (extrapNormM M dx) (extrapNormN M dx)
      (zeroBoundaryCols (extrapDiffN M dx)) (zeroBoundaryRows (extrapDiffM M dx)) lam w) :
    ‖lam‖ * dt ≤ 2 ∧ ∀ G : ℂ, IsGrowthFactor (-(lam.im ^ 2)) dt G → ‖G‖ = 1 := by
  rw [extrapNormM_def, extrapNormN_def] at h; have hne := hdx.ne'
  have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hdx).mp hcfl)
    (by positivity : 0 ≤ 7 / (3 * dx))
  have h2 : (7 / (3 * dx)) * ((6 / 7 : ℝ) * dx) = 2 := by field_simp [hne]; ring
  exact h.leapfrog_stable_of_rayleigh_le (R := 7 / (3 * dx)) (extrapWeightM_pos hdx)
    (extrapWeightN_pos hdx) (sbpQ_strong_diag hM hdx) (by positivity)
    (fun u ↦ by rw [← extrapNormM_def]; exact extrap_strong_rayleigh_le hM hdx u) hdt (by linarith)
/-! ### Part 3: Weak SAT Spectral Penalty and CFL Time-Step Reduction -/
/-- Boundary-localized test mode `[40, -84, 35, -9, 2, 0, ...]` exhibiting the weak SAT penalty. -/
def extrapWeakMode (M : ℕ) : Fin M → ℝ := fun k ↦ if k.1 = 0 then 40 else if k.1 = 1 then -84
  else if k.1 = 2 then 35 else if k.1 = 3 then -9 else if k.1 = 4 then 2 else 0
/-- Definitional unfolding of `extrapWeakMode`. -/
theorem extrapWeakMode_def (M : ℕ) : extrapWeakMode M = fun k ↦ if k.1 = 0 then 40
  else if k.1 = 1 then -84 else if k.1 = 2 then 35 else if k.1 = 3 then -9
  else if k.1 = 4 then 2 else 0 := rfl
/-- Pointwise evaluation of `extrapWeakMode`. -/
@[simp, grind =] theorem extrapWeakMode_apply (M : ℕ) (k : Fin M) : extrapWeakMode M k =
  if k.1 = 0 then 40 else if k.1 = 1 then -84 else if k.1 = 2 then 35
  else if k.1 = 3 then -9 else if k.1 = 4 then 2 else 0 := rfl
private lemma extrapWeakMode_ne_zero {M : ℕ} (hM : 7 ≤ M) : extrapWeakMode M ≠ 0 := fun h0 ↦
  by simpa [extrapWeakMode_apply] using congrFun h0 ⟨0, by omega⟩
private lemma sbpQ_weak_diag {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) :
    sbpQ (Matrix.diagonal (extrapWeightM M dx)) (Matrix.diagonal (extrapWeightN M dx))
      (weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M))
      (extrapDiffM M dx) = 0 := by
  simpa only [extrapNormM_def, extrapNormN_def] using sbpQ_extrap_weak_eq_zero hM hdx.ne'
private noncomputable def weakRowSq (M : ℕ) (dx : ℝ) (i : Fin (M + 1)) : ℝ :=
  extrapWeightN M dx i * ((extrapDiffM M dx).mulVec (extrapWeakMode M) i) ^ 2
private lemma scale_dx_le {a b c d dx : ℝ} (hb : b ≠ 0) (hdx : 0 < dx)
    (h : a ^ 2 * d ≤ c * b ^ 2) : (a / (b * dx)) ^ 2 * (d * dx) ≤ c * dx * (dx⁻¹) ^ 2 := by
  have hne := hdx.ne'; rw [show (a / (b * dx)) ^ 2 * (d * dx) = a ^ 2 * d / b ^ 2 * dx⁻¹ by
    field_simp [hb, hne], show c * dx * (dx⁻¹) ^ 2 = c * dx⁻¹ by field_simp [hne]]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_ne_zero hb)).mpr h)
    (inv_nonneg.mpr hdx.le)
private lemma extrapWeakMode_norm_eq {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) :
    extrapWeakMode M ⬝ᵥ (extrapNormM M dx *ᵥ extrapWeakMode M) =
      dx * (74115 / 8) + extrapWeightM M dx ⟨4, by omega⟩ * 4 := by
  rw [extrapNormM_def]; simp only [dotProduct, Matrix.mulVec_diagonal]
  let f (k : Fin M) : ℝ := extrapWeakMode M k * (extrapWeightM M dx k * extrapWeakMode M k)
  rw [show (∑ k : Fin M, f k) = ∑ r ∈ Finset.range 5, vAt f r by
    rw [← sum_lt_eq_range (N := M) (vAt f) 5 (by omega)]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [vAt_fin]; dsimp only [f]; rw [extrapWeakMode_apply]; split_ifs <;> first | omega | ring]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, vAt_lt f 0 (by omega),
    vAt_lt f 1 (by omega), vAt_lt f 2 (by omega), vAt_lt f 3 (by omega), vAt_lt f 4 (by omega)]
  dsimp only [f]; obtain ⟨hw0, hw1, hw2, hw3⟩ := extrapWeightM_lt4 hM dx
  rw [hw0, hw1, hw2, hw3]; simp only [extrapWeakMode_apply]; norm_num; ring
private lemma extrapWeakMode_rows03 {M : ℕ} (hM : 7 ≤ M) (dx : ℝ) :
    weakRowSq M dx ⟨0, by omega⟩ + weakRowSq M dx ⟨1, by omega⟩ + weakRowSq M dx ⟨2, by omega⟩ +
      weakRowSq M dx ⟨3, by omega⟩ = (936261359 / 10224 : ℝ) * dx * (dx⁻¹) ^ 2 := by
  let u := extrapWeakMode M; have hr0 := extrapDiffM_mulVec_left5 hM dx u (i := ⟨0, by omega⟩)
    (by simp); have hr1 := extrapDiffM_mulVec_left5 hM dx u (i := ⟨1, by omega⟩) (by simp)
  have hr2 := extrapDiffM_mulVec_left5 hM dx u (i := ⟨2, by omega⟩) (by simp)
  have hr3 := extrapDiffM_mulVec_left5 hM dx u (i := ⟨3, by omega⟩) (by simp)
  simp only [u, extrapStencilM_def, extrapWeakMode_apply] at hr0 hr1 hr2 hr3
  norm_num at hr0 hr1 hr2 hr3; obtain ⟨hw0, hw1, hw2, hw3⟩ := extrapWeightN_lt4 hM dx
  dsimp only [weakRowSq]; rw [hw0, hw1, hw2, hw3,
    show (⟨0, by omega⟩ : Fin (M + 1)) = 0 by ext; simp, hr0, hr1, hr2, hr3]; ring
/-- Weak-SAT Rayleigh quotient lower bound `(314 / (100 * dx)) ^ 2` on `extrapWeakMode M`. -/
theorem extrap_weak_rayleigh_ge {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) :
    (314 / (100 * dx)) ^ 2 * (extrapWeakMode M ⬝ᵥ (extrapNormM M dx *ᵥ extrapWeakMode M)) ≤
      extrapWeakMode M ⬝ᵥ (reducedStiffM (extrapWeightN M dx) (extrapDiffM M dx) *ᵥ
        extrapWeakMode M) := by
  let u := extrapWeakMode M; have hden_le : u ⬝ᵥ (extrapNormM M dx *ᵥ u) ≤ (222445 / 24) * dx := by
    rw [extrapWeakMode_norm_eq hM dx]; rcases eq_or_ne M 7 with rfl | hM8
    · rw [extrapWeightM_apply]; norm_num; linarith
    · rw [extrapWeightM_mid dx ⟨4, by omega⟩ (by simp) (by dsimp; omega)]; linarith
  let g := weakRowSq M dx; have hnum_ge := sum_range_vAt_le (g := g)
    (fun i ↦ mul_nonneg (extrapWeightN_pos hdx i).le (sq_nonneg _)) 4 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hnum_ge
  rw [vAt_lt g 0 (by omega), vAt_lt g 1 (by omega), vAt_lt g 2 (by omega), vAt_lt g 3 (by omega),
    extrapWeakMode_rows03 hM dx] at hnum_ge
  exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans
    ((scale_dx_le (c := 936261359 / 10224) (by norm_num) hdx (by norm_num)).trans
      (by rwa [dotProduct_reducedStiffM_mulVec]))
/-- Existence of a 1D weak SAT extrapolating eigenmode (`M ≥ 7`) exceeding `313 / (100 * dx)`. -/
theorem exists_isGenEigenpairLarge_extrap_weak_gt {M : ℕ} (hM : 7 ≤ M) {dx : ℝ} (hdx : 0 < dx) :
    ∃ lam : ℂ, ∃ w : Fin M ⊕ Fin (M + 1) → ℂ,
      IsGenEigenpairLarge (extrapNormM M dx) (extrapNormN M dx)
        (weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M))
        (extrapDiffM M dx) lam w ∧ 313 / (100 * dx) < ‖lam‖ ∧ 7 / (3 * dx) < ‖lam‖ := by
  obtain ⟨lam, w, hw, hge⟩ := exists_isGenEigenpairLarge_of_rayleigh_ge
    (r := 314 / (100 * dx)) (extrapWeightM_pos hdx) (sbpQ_weak_diag hM hdx) (by positivity)
    (extrapWeakMode_ne_zero hM) (by rw [← extrapNormM_def]; exact extrap_weak_rayleigh_ge hM hdx)
  exact ⟨lam, w, by rwa [← extrapNormM_def, ← extrapNormN_def] at hw,
    lt_of_lt_of_le (by rw [div_lt_div_iff_of_pos_right (by positivity)]; norm_num) hge,
    lt_of_lt_of_le (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith) hge⟩
/-- Existence of a 1D weak SAT extrapolating eigenmode (`M ≥ 9`) with Courant limit `< 0.6356`. -/
theorem exists_isGenEigenpairLarge_extrap_weak_cfl_penalty {M : ℕ} (hM : 9 ≤ M) {dx : ℝ}
    (hdx : 0 < dx) : ∃ lam : ℂ, ∃ w : Fin M ⊕ Fin (M + 1) → ℂ,
      IsGenEigenpairLarge (extrapNormM M dx) (extrapNormN M dx)
        (weakDiffN (extrapWeightM M dx) (extrapDiffN M dx) (extrapProjL M) (extrapProjR M))
        (extrapDiffM M dx) lam w ∧ 2 / (‖lam‖ * dx) < 6356 / 10000 ∧
      (6356 / 10000 : ℝ) < 6 / 7 ∧ ∀ dt : ℝ, 0 < dt → 6356 / 10000 ≤ dt / dx →
        ∃ G : ℂ, IsGrowthFactor (-(lam.im ^ 2)) dt G ∧ 1 < ‖G‖ := by
  have hM7 : 7 ≤ M := (by omega); have hne := hdx.ne'; let u := extrapWeakMode M
  have hden : u ⬝ᵥ (extrapNormM M dx *ᵥ u) = (74147 / 8) * dx := by rw [extrapWeakMode_norm_eq
    hM7 dx, extrapWeightM_mid dx ⟨4, by omega⟩ (by simp) (by dsimp; omega)]; ring
  have hr4 := extrapDiffM_mulVec_interior dx u (i := ⟨4, by omega⟩) (by simp) (by dsimp; omega)
  have hr5 := extrapDiffM_mulVec_interior dx u (i := ⟨5, by omega⟩) (by simp) (by dsimp; omega)
  simp only [u, extrapWeakMode_apply] at hr4 hr5; norm_num at hr4 hr5
  have hg45 : weakRowSq M dx ⟨4, by omega⟩ + weakRowSq M dx ⟨5, by omega⟩ =
      (114193 / 576 : ℝ) * dx * (dx⁻¹) ^ 2 := by dsimp only [weakRowSq]; rw [hr4, hr5,
    extrapWeightN_mid dx _ (by simp) (by dsimp; omega),
    extrapWeightN_mid dx _ (by simp) (by dsimp; omega)]; ring
  let g := weakRowSq M dx; have hnum_ge := sum_range_vAt_le (g := g)
    (fun i ↦ mul_nonneg (extrapWeightN_pos hdx i).le (sq_nonneg _)) 6 (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hnum_ge
  rw [vAt_lt g 0 (by omega), vAt_lt g 1 (by omega), vAt_lt g 2 (by omega), vAt_lt g 3 (by omega),
    vAt_lt g 4 (by omega), vAt_lt g 5 (by omega), extrapWeakMode_rows03 hM7 dx, add_assoc, hg45,
    show (936261359 / 10224 : ℝ) * dx * (dx⁻¹) ^ 2 + (114193 / 576 : ℝ) * dx * (dx⁻¹) ^ 2 =
      (3753153139 / 40896 : ℝ) * dx * (dx⁻¹) ^ 2 by ring] at hnum_ge
  obtain ⟨lam, w, hw, hge⟩ := exists_isGenEigenpairLarge_of_rayleigh_ge
    (r := 200000 / (63559 * dx)) (extrapWeightM_pos hdx) (sbpQ_weak_diag hM7 hdx)
    (by positivity) (extrapWeakMode_ne_zero hM7)
    (by rw [← extrapNormM_def, hden, dotProduct_reducedStiffM_mulVec]
        exact (scale_dx_le (c := 3753153139 / 40896) (by norm_num) hdx (by norm_num)).trans hnum_ge)
  have hprod : 200000 / 63559 ≤ ‖lam‖ * dx := by
    simpa [show 200000 / (63559 * dx) * dx = 200000 / 63559 by field_simp [hne]] using
      mul_le_mul_of_nonneg_right hge hdx.le
  refine ⟨lam, w, by rwa [← extrapNormM_def, ← extrapNormN_def] at hw,
    by rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hprod)]; linarith, by norm_num,
    fun dt hdt hdt_ge ↦ ?_⟩
  have hdt_mul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hdx).mp hdt_ge) (norm_nonneg lam)
  rw [show ‖lam‖ * (6356 / 10000 * dx) = 6356 / 10000 * (‖lam‖ * dx) by ring] at hdt_mul
  by_contra! hall; exact (not_le_of_gt (by linarith : 2 < ‖lam‖ * dt))
    ((hw.leapfrog_stable_iff (extrapWeightM_pos hdx) (extrapWeightN_pos hdx)
      (sbpQ_weak_diag hM7 hdx) hdt).mp hall)
/-! ### Part 4: Two-Dimensional Strong Acoustic Extrapolating Rayleigh Bounds -/
private lemma kronecker_zeroBoundaryDiag_mulVec {I K : Type*} [Fintype K] (A : Matrix I K ℝ)
    (Ny : ℕ) (u : K × Fin Ny → ℝ) (i : I) (j : Fin Ny) : ((A ⊗ₖ zeroBoundaryDiag Ny) *ᵥ u) (i, j) =
      if j.1 = 0 ∨ j.1 = Ny - 1 then 0 else (A *ᵥ fun k ↦ u (k, j)) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    zeroBoundaryDiag_apply]; rw [Finset.sum_comm, Finset.sum_eq_single j]
  · simp only [↓reduceIte]; split_ifs <;> simp
  · exact fun j' _ hj' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj'.symm]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj
private lemma kronecker_right_rayleigh_le {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] {a : I → ℝ} {d : K → ℝ} (hd : ∀ k, 0 ≤ d k) {Ny : ℕ} {b : Fin Ny → ℝ}
    (hb : ∀ j, 0 ≤ b j) {A : Matrix I K ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hub : ∀ v : K → ℝ, v ⬝ᵥ (reducedStiffM a A *ᵥ v) ≤ c * (v ⬝ᵥ (Matrix.diagonal d *ᵥ v)))
    (u : K × Fin Ny → ℝ) :
    u ⬝ᵥ (reducedStiffM (fun p : I × Fin Ny ↦ a p.1 * b p.2) (A ⊗ₖ zeroBoundaryDiag Ny) *ᵥ u) ≤
      c * (u ⬝ᵥ ((Matrix.diagonal d ⊗ₖ Matrix.diagonal b) *ᵥ u)) := by
  rw [dotProduct_reducedStiffM_mulVec, Matrix.diagonal_kronecker_diagonal]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type]
  (conv_lhs => rw [Finset.sum_comm]); conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; simp_rw [kronecker_zeroBoundaryDiag_mulVec]; split_ifs
  · simp only [sq, mul_zero, Finset.sum_const_zero]; exact mul_nonneg hc (Finset.sum_nonneg
      fun k _ ↦ by nlinarith [mul_nonneg (hd k) (hb j), sq_nonneg (u (k, j))])
  · have h := mul_le_mul_of_nonneg_left (hub fun k ↦ u (k, j)) (hb j)
    rw [dotProduct_reducedStiffM_mulVec] at h
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum] at h ⊢
    exact (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)).trans
      (h.trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)))
private lemma sum_comm_congr {α β : Type*} [Fintype α] [Fintype β] {f : α → β → ℝ} {g : β → α → ℝ}
    (hf : ∀ x y, f x y = g y x) : (∑ x, ∑ y, f x y) = ∑ y, ∑ x, g y x :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hf _ _)
private lemma kronecker_left_rayleigh_le {J L : Type*} [Fintype J] [Fintype L] [DecidableEq J]
    [DecidableEq L] {Nx : ℕ} {a : Fin Nx → ℝ} (ha : ∀ i, 0 ≤ a i) {b : J → ℝ} {d : L → ℝ}
    (hd : ∀ l, 0 ≤ d l) {B : Matrix J L ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hub : ∀ v : L → ℝ, v ⬝ᵥ (reducedStiffM b B *ᵥ v) ≤ c * (v ⬝ᵥ (Matrix.diagonal d *ᵥ v)))
    (u : Fin Nx × L → ℝ) :
    u ⬝ᵥ (reducedStiffM (fun p : Fin Nx × J ↦ a p.1 * b p.2) (zeroBoundaryDiag Nx ⊗ₖ B) *ᵥ u) ≤
      c * (u ⬝ᵥ ((Matrix.diagonal a ⊗ₖ Matrix.diagonal d) *ᵥ u)) := by
  let u' : L × Fin Nx → ℝ := fun q ↦ u (q.2, q.1)
  have hmv (i : Fin Nx) (j : J) : ((zeroBoundaryDiag Nx ⊗ₖ B) *ᵥ u) (i, j) =
      ((B ⊗ₖ zeroBoundaryDiag Nx) *ᵥ u') (j, i) := by
    simp only [u', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
    exact sum_comm_congr fun _ _ ↦ by ring
  have h := kronecker_right_rayleigh_le hd ha hc hub u'
  rw [dotProduct_reducedStiffM_mulVec, Matrix.diagonal_kronecker_diagonal] at h ⊢
  simp only [u', dotProduct, Matrix.mulVec_diagonal, Fintype.sum_prod_type, hmv] at h ⊢
  exact (le_of_eq (sum_comm_congr fun _ _ ↦ by ring)).trans
    (h.trans (le_of_eq (congrArg (c * ·) (sum_comm_congr fun _ _ ↦ by ring))))
/-- Directional `x`-velocity Rayleigh bound `(7 / (3 * dx)) ^ 2` for `acousticStrongDiffVxx`. -/
theorem acousticStrongDiffVxx_extrap_rayleigh_le {Mx My : ℕ} (hMx : 7 ≤ Mx) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (Vx : Fin Mx × Fin (My + 1) → ℝ) :
    Vx ⬝ᵥ (reducedStiffM (fun p ↦ extrapWeightN Mx dx p.1 * extrapWeightN My dy p.2)
      (acousticStrongDiffVxx (extrapDiffM Mx dx) (My + 1)) *ᵥ Vx) ≤ (7 / (3 * dx)) ^ 2 *
      (Vx ⬝ᵥ (acousticNormVx (extrapNormM Mx dx) (extrapNormN My dy) *ᵥ Vx)) := by
  rw [acousticStrongDiffVxx_def, acousticNormVx_def, extrapNormM_def, extrapNormN_def]
  exact kronecker_right_rayleigh_le (fun k ↦ (extrapWeightM_pos hdx k).le)
    (fun j ↦ (extrapWeightN_pos hdy j).le) (by positivity) (fun v ↦ by
      rw [← extrapNormM_def]; exact extrap_strong_rayleigh_le hMx hdx v) Vx
/-- Directional `y`-velocity Rayleigh bound `(7 / (3 * dy)) ^ 2` for `acousticStrongDiffVyy`. -/
theorem acousticStrongDiffVyy_extrap_rayleigh_le {Mx My : ℕ} (hMy : 7 ≤ My) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (Vy : Fin (Mx + 1) × Fin My → ℝ) :
    Vy ⬝ᵥ (reducedStiffM (fun p ↦ extrapWeightN Mx dx p.1 * extrapWeightN My dy p.2)
      (acousticStrongDiffVyy (Mx + 1) (extrapDiffM My dy)) *ᵥ Vy) ≤ (7 / (3 * dy)) ^ 2 *
      (Vy ⬝ᵥ (acousticNormVy (extrapNormN Mx dx) (extrapNormM My dy) *ᵥ Vy)) := by
  rw [acousticStrongDiffVyy_def, acousticNormVy_def, extrapNormN_def, extrapNormM_def]
  exact kronecker_left_rayleigh_le (fun i ↦ (extrapWeightN_pos hdx i).le)
    (fun l ↦ (extrapWeightM_pos hdy l).le) (by positivity) (fun v ↦ by
      rw [← extrapNormM_def]; exact extrap_strong_rayleigh_le hMy hdy v) Vy
/-- Directional `x`-pressure Rayleigh bound `(7 / (3 * dx)) ^ 2` for `acousticStrongDiffPx`. -/
theorem acousticStrongDiffPx_extrap_rayleigh_le {Mx My : ℕ} (hMx : 7 ≤ Mx) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (sv : Fin (Mx + 1) × Fin (My + 1) → ℝ) :
    sv ⬝ᵥ (reducedStiffM (fun p ↦ extrapWeightM Mx dx p.1 * extrapWeightN My dy p.2)
      (acousticStrongDiffPx (extrapDiffN Mx dx) (My + 1)) *ᵥ sv) ≤
    (7 / (3 * dx)) ^ 2 * (sv ⬝ᵥ (acousticNormP (extrapNormN Mx dx) (extrapNormN My dy) *ᵥ sv)) := by
  rw [acousticStrongDiffPx_def, acousticNormP_def, extrapNormN_def, extrapNormN_def]
  exact kronecker_right_rayleigh_le (fun i ↦ (extrapWeightN_pos hdx i).le)
    (fun j ↦ (extrapWeightN_pos hdy j).le) (by positivity) (fun v ↦ by
      rw [← extrapNormN_def]; exact extrap_strong_dual_rayleigh_le hMx hdx v) sv
/-- Directional `y`-pressure Rayleigh bound `(7 / (3 * dy)) ^ 2` for `acousticStrongDiffPy`. -/
theorem acousticStrongDiffPy_extrap_rayleigh_le {Mx My : ℕ} (hMy : 7 ≤ My) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (sv : Fin (Mx + 1) × Fin (My + 1) → ℝ) :
    sv ⬝ᵥ (reducedStiffM (fun p ↦ extrapWeightN Mx dx p.1 * extrapWeightM My dy p.2)
      (acousticStrongDiffPy (Mx + 1) (extrapDiffN My dy)) *ᵥ sv) ≤
    (7 / (3 * dy)) ^ 2 * (sv ⬝ᵥ (acousticNormP (extrapNormN Mx dx) (extrapNormN My dy) *ᵥ sv)) := by
  rw [acousticStrongDiffPy_def, acousticNormP_def, extrapNormN_def, extrapNormN_def]
  exact kronecker_left_rayleigh_le (fun i ↦ (extrapWeightN_pos hdx i).le)
    (fun j ↦ (extrapWeightN_pos hdy j).le) (by positivity) (fun v ↦ by
      rw [← extrapNormN_def]; exact extrap_strong_dual_rayleigh_le hMy hdy v) sv
/-- Combined 2D strong pressure-gradient Rayleigh bound `2 * (7 / (3 * dx)) ^ 2` at `dy = dx`. -/
theorem acousticStrong_extrap_pressure_rayleigh_eqSpacing {Mx My : ℕ} (hMx : 7 ≤ Mx) (hMy : 7 ≤ My)
    {dx : ℝ} (hdx : 0 < dx) (p : Fin (Mx + 1) × Fin (My + 1) → ℝ) :
    p ⬝ᵥ (reducedStiffM (fun q ↦ extrapWeightM Mx dx q.1 * extrapWeightN My dx q.2)
        (acousticStrongDiffPx (extrapDiffN Mx dx) (My + 1)) *ᵥ p) +
      p ⬝ᵥ (reducedStiffM (fun q ↦ extrapWeightN Mx dx q.1 * extrapWeightM My dx q.2)
        (acousticStrongDiffPy (Mx + 1) (extrapDiffN My dx)) *ᵥ p) ≤
    2 * (7 / (3 * dx)) ^ 2 * (p ⬝ᵥ (acousticNormP (extrapNormN Mx dx) (extrapNormN My dx) *ᵥ p)) :=
  by linarith [acousticStrongDiffPx_extrap_rayleigh_le hMx hdx hdx p,
      acousticStrongDiffPy_extrap_rayleigh_le hMy hdx hdx p]
end Papers.arxiv_2209_00713
