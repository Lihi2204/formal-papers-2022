module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.NyquistCayleyStability

/-!
# Robust Stability and LQG Performance Bounds (`arxiv.tex` Section 3)

This module formalizes Section 3 of `arxiv.tex`:

1. **`lemma_K_perturbed_still_stable_conditions_old`** (`arxiv.tex` Lemma 3, Anderson–Liu):
   if `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, `(A_Kr, B_Kr, C_Kr)` is continuously
   stabilizable and detectable, `K` and `K_r` have no imaginary-axis poles and equal RHP pole count,
   and `min(‖Δ G (1 - K G)⁻¹‖_{L_∞}, ‖(1 - G K)⁻¹ G Δ‖_{L_∞}) < 1`, then `K_r` internally
   stabilizes `(A, B, C)`.
2. **`closedLoop_perturbed_identities`** (`arxiv.tex` (12)–(16)): algebraic block identities
   relating `(1 - G K_r)⁻¹ G`, `(1 - G K_r)⁻¹ G K_r`, `K_r (1 - G K_r)⁻¹`, and
   `K_r (1 - G K_r)⁻¹ G` to `X`, `Y`, `Δ`, `1 - X Δ`, and `1 - Δ X`.
3. **`theorem_truncated_K_still_stable_conditions`** (`arxiv.tex` Theorem 1): internal stability
   from `Δ (1 - G K)⁻¹ ∈ RH_∞` and `max(‖X Δ‖_{H_∞}, ‖Δ X‖_{H_∞}) < 1`, without requiring equal
   RHP pole counts.
4. **`theorem_stable_K_truncation_result`** (`arxiv.tex` Theorem 2): internal stability and the
   quadratic LQG performance bound `J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Determinant Evaluation and Lemma 3 (`lemma:K_perturbed_still_stable_conditions_old`) -/

section Lemma3Nyquist

private lemma evalEntry_det_eq_of_avoid {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p (RatFunc ℝ)} {s : ℂ}
    (hs : ∀ i j, (denomPolyℂ (M i j)).eval s ≠ 0) :
    (denomPolyℂ M.det).eval s ≠ 0 ∧ evalEntry M.det s = (evalTransfer M s).det := by
  classical
  set ψ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  let D : ℝ[X] := ∏ i : p, ∏ j : p, (M i j).denom
  have hD_dvd : ∀ i j : p, (M i j).denom ∣ D := fun i j ↦
    dvd_trans (Finset.dvd_prod_of_mem (fun b : p ↦ (M i b).denom) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun a : p ↦ ∏ b : p, (M a b).denom) (Finset.mem_univ i))
  have hD_ne0 : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (M i j).denom_ne_zero
  have hD_eval : (D.map Complex.ofRealHom).eval s ≠ 0 := by
    have hprod_ne : ∀ (S : Finset p) (g : p → ℝ[X]),
        (∀ x ∈ S, ((g x).map Complex.ofRealHom).eval s ≠ 0) →
        ((∏ x ∈ S, g x).map Complex.ofRealHom).eval s ≠ 0 := by
      intro S g hg
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Polynomial.map_mul, Polynomial.eval_mul]
        exact mul_ne_zero (hg a (Finset.mem_insert_self a S))
          (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    exact hprod_ne Finset.univ _ fun i _ ↦ hprod_ne Finset.univ _ fun j _ ↦ hs i j
  choose c hc using hD_dvd
  let A : Matrix p p ℝ[X] := Matrix.of fun i j ↦ (M i j).num * c i j
  have hA_eq : A.map ψ = ψ D • M := by
    ext i j
    simp only [A, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hden0 : ψ (M i j).denom ≠ 0 := RatFunc.algebraMap_ne_zero (M i j).denom_ne_zero
    have hM_eq : ψ (M i j).denom * M i j = ψ (M i j).num := by
      conv_lhs => arg 2; rw [← RatFunc.num_div_denom (M i j)]
      exact mul_div_cancel₀ _ hden0
    rw [map_mul, hc i j, map_mul, mul_comm (ψ (M i j).denom), mul_assoc, hM_eq, mul_comm]
  set k : ℕ := Fintype.card p
  have hdet_rel : ψ (D ^ k) * M.det = ψ A.det := by
    have h1 : (A.map ψ).det = ψ A.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [← h1, hA_eq, Matrix.det_smul, map_pow]
  have hDk_ne0 : D ^ k ≠ 0 := pow_ne_zero k hD_ne0
  have hMdet_eq : M.det = ψ A.det / ψ (D ^ k) :=
    eq_div_of_mul_eq (RatFunc.algebraMap_ne_zero hDk_ne0) (by rw [mul_comm]; exact hdet_rel)
  have hDk_eval : ((D ^ k).map Complex.ofRealHom).eval s ≠ 0 := by
    rw [Polynomial.map_pow, Polynomial.eval_pow]
    exact pow_ne_zero k hD_eval
  have hden_ne : (denomPolyℂ M.det).eval s ≠ 0 := by
    rw [hMdet_eq]
    exact evalEntry_denom_dvd ((RatFunc.denom_dvd hDk_ne0).2 ⟨A.det, rfl⟩) hDk_eval
  refine ⟨hden_ne, ?_⟩
  rw [hMdet_eq, evalEntry_algebraMap_div hDk_eval]
  let ev : ℝ[X] →+* ℂ :=
    (Polynomial.evalRingHom s).comp (Polynomial.mapRingHom Complex.ofRealHom)
  have hev_def (q : ℝ[X]) : ev q = (q.map Complex.ofRealHom).eval s := rfl
  have hAdet_eval : (A.det.map Complex.ofRealHom).eval s = (A.map ev).det := by
    rw [← hev_def, RingHom.map_det ev A]
    rfl
  have hA_map : A.map ev = (D.map Complex.ofRealHom).eval s • evalTransfer M s := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, evalTransfer_apply, smul_eq_mul, hev_def]
    dsimp only [A, Matrix.of_apply]
    have hMij_eq : evalEntry (M i j) s * ((M i j).denom.map Complex.ofRealHom).eval s =
        ((M i j).num.map Complex.ofRealHom).eval s := by
      rw [evalEntry_def, RatFunc.eval, Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_eval_map]
      exact div_mul_cancel₀ _ (hs i j)
    rw [Polynomial.map_mul, Polynomial.eval_mul, ← hMij_eq, hc i j,
      Polynomial.map_mul, Polynomial.eval_mul]
    ring
  rw [hAdet_eval, hA_map, Matrix.det_smul, Polynomial.map_pow, Polynomial.eval_pow]
  dsimp only [k, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hD_eval)

private lemma cayleyPoly_eq_of_ratFunc_det {p : Type*} [Fintype p] [DecidableEq p]
    {p_L p_R : ℝ[X]} (hpL_mon : p_L.Monic) (hpR_mon : p_R.Monic)
    (hdeg : p_L.natDegree = p_R.natDegree)
    {F : Matrix p p (RatFunc ℝ)} (hF_sp : IsStrictlyProper F) (hF_im : HasNoImagPole F)
    (halg : algebraMap ℝ[X] (RatFunc ℝ) p_L = algebraMap ℝ[X] (RatFunc ℝ) p_R * (1 - F).det)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    (cayleyPoly (p_L.map Complex.ofRealHom)).eval w =
      (cayleyPoly (p_R.map Complex.ofRealHom)).eval w * (1 - cayleyMatrix F w).det := by
  have hdegL : (p_L.map Complex.ofRealHom).natDegree = p_L.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective p_L
  have hdegR : (p_R.map Complex.ofRealHom).natDegree = p_R.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective p_R
  have hmonL : (p_L.map Complex.ofRealHom).Monic := hpL_mon.map Complex.ofRealHom
  have hmonR : (p_R.map Complex.ofRealHom).Monic := hpR_mon.map Complex.ofRealHom
  by_cases hw1 : w = 1
  · subst hw1
    rw [cayleyPoly_eval_one, cayleyPoly_eval_one, hmonL.leadingCoeff, hmonR.leadingCoeff,
      hdegL, hdegR, hdeg, cayleyMatrix_one_of_isStrictlyProper hF_sp, sub_zero, Matrix.det_one,
      mul_one]
  · set s : ℂ := (1 + w) / (1 - w)
    have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
    have hs_im : s = Complex.I * (s.im : ℂ) := by
      apply Complex.ext <;> simp [s, hre0]
    have h1_im : ∀ i j : p, (denomPolyℂ ((1 : Matrix p p (RatFunc ℝ)) i j)).eval s ≠ 0 := by
      intro i j; rw [hs_im]; exact hasNoImagPole_one i j _
    have hF_im_s : ∀ i j : p, (denomPolyℂ (F i j)).eval s ≠ 0 := by
      intro i j; rw [hs_im]; exact hF_im i j _
    have h1F_im : ∀ i j : p, (denomPolyℂ ((1 - F) i j)).eval s ≠ 0 := by
      intro i j; rw [hs_im]; exact hasNoImagPole_sub hasNoImagPole_one hF_im i j _
    obtain ⟨hdet_den, hdet_ev⟩ := evalEntry_det_eq_of_avoid h1F_im
    have hpR_den : (denomPolyℂ (algebraMap ℝ[X] (RatFunc ℝ) p_R)).eval s ≠ 0 := by
      rw [denomPolyℂ_def, RatFunc.denom_algebraMap]; simp
    have hev_halg := congrArg (fun f : RatFunc ℝ ↦ evalEntry f s) halg
    have hev_sub : evalTransfer (1 - F) s = 1 - evalTransfer F s := by
      rw [evalTransfer_sub h1_im hF_im_s, evalTransfer_one]
    rw [evalEntry_mul hpR_den hdet_den, evalEntry_algebraMap_poly,
      evalEntry_algebraMap_poly, hdet_ev, hev_sub] at hev_halg
    have hcm : cayleyMatrix F w = evalTransfer F s :=
      cayleyMatrix_eq_evalTransfer_of_sphere hF_sp hF_im hw hw1
    rw [cayleyPoly_eval_ne_one _ hw1, cayleyPoly_eval_ne_one _ hw1, hdegL, hdegR, hdeg, hcm,
      hev_halg]
    ring

private lemma cayley_circle_inv_eq_im {ω : ℝ} :
    let s : ℂ := Complex.I * ω
    let w : ℂ := (s - 1) / (s + 1)
    w ∈ sphere (0 : ℂ) 1 ∧ w ≠ 1 ∧ (1 + w) / (1 - w) = s := by
  intro s w
  have hs1 : s + 1 ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [s] at hre
  have hnorm_sq : Complex.normSq (s - 1) = Complex.normSq (s + 1) := by
    simp [Complex.normSq_apply, s]
  have hw_mem : w ∈ sphere (0 : ℂ) 1 := by
    have hsq1 : ‖w‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp only [w]
      rw [Complex.normSq_div, hnorm_sq, div_self (Complex.normSq_pos.mpr hs1).ne']
    rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg w]
  have hw1 : w ≠ 1 := fun h0 ↦ by
    have hsub := (div_eq_one_iff_eq hs1).mp h0
    have h2 : (-1 : ℂ) = 1 := by linear_combination hsub
    norm_num at h2
  have hinv : (1 + w) / (1 - w) = s := by dsimp only [w]; field_simp [hs1]; ring
  exact ⟨hw_mem, hw1, hinv⟩

private lemma isHurwitzStable_closedLoop_of_nyquist_cayley {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hrhp : rhpRootCount A_K.charpoly = rhpRootCount A_Kr.charpoly)
    {s_dim : Type*} [Fintype s_dim] [DecidableEq s_dim]
    {F : Matrix s_dim s_dim (RatFunc ℝ)} (hF_sp : IsStrictlyProper F) (hF_im : HasNoImagPole F)
    (hlt : lInfNorm F < 1)
    (hdet_eq : (1 - transferMatrix A B C * transferMatrix A_Kr B_Kr C_Kr).det =
      (1 - transferMatrix A B C * transferMatrix A_K B_K C_K).det * (1 - F).det) :
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr := by
  classical
  let A_cl := closedLoopA A B C A_K B_K C_K
  let A_cl_r := closedLoopA A B C A_Kr B_Kr C_Kr
  let p_L : ℝ[X] := A_cl_r.charpoly * A_K.charpoly
  let p_R : ℝ[X] := A_cl.charpoly * A_Kr.charpoly
  have hpL_mon : p_L.Monic := A_cl_r.charpoly_monic.mul A_K.charpoly_monic
  have hpR_mon : p_R.Monic := A_cl.charpoly_monic.mul A_Kr.charpoly_monic
  have hdeg : p_L.natDegree = p_R.natDegree := by
    rw [Polynomial.natDegree_mul A_cl_r.charpoly_monic.ne_zero A_K.charpoly_monic.ne_zero,
      Polynomial.natDegree_mul A_cl.charpoly_monic.ne_zero A_Kr.charpoly_monic.ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
    simp only [Fintype.card_sum]; omega
  have halg : algebraMap ℝ[X] (RatFunc ℝ) p_L = algebraMap ℝ[X] (RatFunc ℝ) p_R * (1 - F).det := by
    have hcl := charpoly_closedLoopA_eq A B C A_K B_K C_K
    have hclr := charpoly_closedLoopA_eq A B C A_Kr B_Kr C_Kr
    simp only [p_L, p_R, map_mul]; rw [hclr, hdet_eq, hcl]; ring
  have hKr_char_im : ∀ ω : ℝ, (A_Kr.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    eval_charpoly_imag_ne_zero_of_hasNoImagPole hKr_stab hKr_det hKr_im
  have hAcl_char_im : ∀ ω : ℝ, (A_cl.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    fun ω hev ↦ by
      have haev : Polynomial.aeval (Complex.I * ω) A_cl.charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hev
      have hre := Matrix.isHurwitzStable_iff.mp hstab (Complex.I * ω) haev
      simp at hre
  have hpR_im : ∀ ω : ℝ, (p_R.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := fun ω ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul]; exact mul_ne_zero (hAcl_char_im ω) (hKr_char_im ω)
  have hcay_eq : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly (p_L.map Complex.ofRealHom)).eval w =
        (cayleyPoly (p_R.map Complex.ofRealHom)).eval w * (1 - cayleyMatrix F w).det :=
    fun w hw ↦ cayleyPoly_eq_of_ratFunc_det hpL_mon hpR_mon hdeg hF_sp hF_im halg hw
  have hpR_sphere : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly (p_R.map Complex.ofRealHom)).eval w ≠ 0 := fun w hw ↦
    cayleyPoly_ne_zero_of_sphere (Polynomial.map_ne_zero hpR_mon.ne_zero) hpR_im hw
  have hF_sphere : ∀ w ∈ sphere (0 : ℂ) 1, (1 - cayleyMatrix F w).det ≠ 0 := fun w hw ↦ by
    simpa using det_one_sub_cayleyMatrix_ne_zero_of_sphere hF_sp hF_im hlt
      (zero_le_one : (0 : ℝ) ≤ 1) (le_refl (1 : ℝ)) hw
  have hpL_sphere : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly (p_L.map Complex.ofRealHom)).eval w ≠ 0 := fun w hw ↦ by
    rw [hcay_eq w hw]; exact mul_ne_zero (hpR_sphere w hw) (hF_sphere w hw)
  have hpL_im : ∀ ω : ℝ, (p_L.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := by
    intro ω; obtain ⟨hw_mem, hw1, hinv⟩ := cayley_circle_inv_eq_im (ω := ω)
    have hcay_ne := hpL_sphere _ hw_mem
    rw [cayleyPoly_eval_ne_one _ hw1, hinv] at hcay_ne; exact right_ne_zero_of_mul hcay_ne
  have hAclr_im : ∀ ω : ℝ, (A_cl_r.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    fun ω hev ↦ hpL_im ω (by simp [p_L, hev])
  have hfun_eq :
      ((fun w ↦ (cayleyPoly (p_L.map Complex.ofRealHom)).eval w) ∘ circleMap 0 1) =
        ((fun w ↦ (cayleyPoly (p_R.map Complex.ofRealHom)).eval w *
          (1 - cayleyMatrix F w).det) ∘ circleMap 0 1) :=
    funext fun t ↦ hcay_eq _ (circleMap_mem_sphere 0 zero_le_one t)
  have hwn_prod := windingNumber_comp_circleMap_mul
    (fun w _ ↦ analyticAt_poly_eval _ w)
    (fun w hw ↦ analyticAt_det_one_sub_cayleyMatrix_of_sphere hF_im hw) hpR_sphere hF_sphere
  have hwnL := cayleyPoly_windingNumber_eq_rhpRootCount hpL_mon.ne_zero hpL_im
  have hwnR := cayleyPoly_windingNumber_eq_rhpRootCount hpR_mon.ne_zero hpR_im
  have hwnF := windingNumber_det_one_sub_cayleyMatrix_eq_zero hF_sp hF_im hlt
  have hcard_eq : (rhpRootCount p_L : ℂ) = (rhpRootCount p_R : ℂ) := by
    rw [← hwnL, hfun_eq, hwn_prod, hwnR]
    change (rhpRootCount p_R : ℂ) + TauCeti.Contour.windingNumber
      (fun t ↦ (1 - cayleyMatrix F (circleMap 0 1 t)).det) 0 (2 * Real.pi) 0 = _
    rw [hwnF, add_zero]
  have hnat_eq : rhpRootCount p_L = rhpRootCount p_R := Nat.cast_injective hcard_eq
  rw [rhpRootCount_mul A_cl_r.charpoly_monic.ne_zero A_K.charpoly_monic.ne_zero,
    rhpRootCount_mul A_cl.charpoly_monic.ne_zero A_Kr.charpoly_monic.ne_zero,
    rhpRootCount_eq_zero_of_isHurwitzStable hstab, zero_add, hrhp] at hnat_eq
  exact isHurwitzStable_of_rhpRootCount_eq_zero_of_imag_ne_zero
    (by dsimp only [A_cl_r] at hnat_eq; omega) hAclr_im

/-- **`arxiv.tex` Lemma 3** (`lemma:K_perturbed_still_stable_conditions_old`,
Anderson–Liu 1987): if `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)`, `(A_Kr, B_Kr, C_Kr)`
is continuously stabilizable and detectable, `K` and `K_r` have no imaginary-axis poles and equal
number of open-RHP poles (`rhpRootCount A_K.charpoly = rhpRootCount A_Kr.charpoly`), and
either `‖Δ G (1 - K G)⁻¹‖_{L_∞} < 1` or `‖(1 - G K)⁻¹ G Δ‖_{L_∞} < 1` for `Δ = K_r - K`, then
`(A_Kr, B_Kr, C_Kr)` internally stabilizes `(A, B, C)`. -/
theorem lemma_K_perturbed_still_stable_conditions_old {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hK_im : HasNoImagPole (transferMatrix A_K B_K C_K))
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hrhp : rhpRootCount A_K.charpoly = rhpRootCount A_Kr.charpoly)
    (hsmall :
      lInfNorm ((transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) *
        transferMatrix A B C * (1 - transferMatrix A_K B_K C_K * transferMatrix A B C)⁻¹) < 1 ∨
      lInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)) < 1) :
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr := by
  set G := transferMatrix A B C
  set K := transferMatrix A_K B_K C_K
  set K_r := transferMatrix A_Kr B_Kr C_Kr
  set Δ := K_r - K
  have hG_sp : IsStrictlyProper G := isStrictlyProper_transferMatrix A B C
  have hK_sp : IsStrictlyProper K := isStrictlyProper_transferMatrix A_K B_K C_K
  have hKr_sp : IsStrictlyProper K_r := isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr
  have hΔ_sp : IsStrictlyProper Δ := isStrictlyProper_sub hKr_sp hK_sp
  have hΔ_im : HasNoImagPole Δ := hasNoImagPole_sub hKr_im hK_im
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hT_rhinf : MemRHInf (closedLoopTransfer G K) := (lemma_stability_frequency_forward hstab).2
  have hX_rh2 : MemRH2 ((1 - G * K)⁻¹ * G) :=
    (closedLoop_blocks_memRH_of_memRHInf hG_sp hK_sp hT_rhinf).1
  have hX_sp : IsStrictlyProper ((1 - G * K)⁻¹ * G) := hX_rh2.1
  have hX_im : HasNoImagPole ((1 - G * K)⁻¹ * G) := hX_rh2.memRL2.2
  have hfac_XΔ : 1 - G * K_r = (1 - G * K) * (1 - ((1 - G * K)⁻¹ * G) * Δ) := by
    have hmul : (1 - G * K) * (1 - G * K)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK.1)
    symm
    calc (1 - G * K) * (1 - ((1 - G * K)⁻¹ * G) * Δ)
        = (1 - G * K) - ((1 - G * K) * (1 - G * K)⁻¹) * (G * Δ) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (1 - G * K) - G * (K_r - K) := by rw [hmul, Matrix.one_mul]
      _ = 1 - G * K_r := by rw [Matrix.mul_sub]; abel
  have hdet_XΔ : (1 - G * K_r).det = (1 - G * K).det * (1 - ((1 - G * K)⁻¹ * G) * Δ).det := by
    rw [hfac_XΔ, Matrix.det_mul]
  rcases hsmall with hleft | hright
  · have hpush := (closedLoop_transfer_identities h1GK.1).2.1
    have hrew : Δ * G * (1 - K * G)⁻¹ = Δ * ((1 - G * K)⁻¹ * G) := by
      rw [Matrix.mul_assoc, hpush]
    rw [hrew] at hleft
    have hF_sp : IsStrictlyProper (Δ * ((1 - G * K)⁻¹ * G)) :=
      isProper_mul_isStrictlyProper hΔ_sp.isProper hX_sp
    have hF_im : HasNoImagPole (Δ * ((1 - G * K)⁻¹ * G)) := hasNoImagPole_mul hΔ_im hX_im
    have hdet_ΔX : (1 - G * K_r).det = (1 - G * K).det * (1 - Δ * ((1 - G * K)⁻¹ * G)).det := by
      rw [hdet_XΔ, det_one_sub_mul_comm ((1 - G * K)⁻¹ * G) Δ]
    exact isHurwitzStable_closedLoop_of_nyquist_cayley hstab hKr_stab hKr_det hKr_im hrhp
      hF_sp hF_im hleft hdet_ΔX
  · have hrew : (1 - G * K)⁻¹ * G * Δ = ((1 - G * K)⁻¹ * G) * Δ := rfl
    rw [hrew] at hright
    have hF_sp : IsStrictlyProper (((1 - G * K)⁻¹ * G) * Δ) :=
      isStrictlyProper_mul_isProper hX_sp hΔ_sp.isProper
    have hF_im : HasNoImagPole (((1 - G * K)⁻¹ * G) * Δ) := hasNoImagPole_mul hX_im hΔ_im
    exact isHurwitzStable_closedLoop_of_nyquist_cayley hstab hKr_stab hKr_det hKr_im hrhp
      hF_sp hF_im hright hdet_XΔ

end Lemma3Nyquist

/-! ### 2. Perturbed Feedback Identities and Theorem 1 (`arxiv.tex` Theorem 1) -/

section Theorem1RobustStability

/-- Algebraic perturbation identities (`arxiv.tex` (12)–(16)) for `K_r = K + Δ`,
`Y = (1 - G K)⁻¹`, and `X = (1 - G K)⁻¹ G`. -/
theorem closedLoop_perturbed_identities {p m : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    {G : Matrix p m (RatFunc ℝ)} {K K_r : Matrix m p (RatFunc ℝ)}
    (h1GK : IsUnit (1 - G * K))
    (h1XΔ : IsUnit (1 - ((1 - G * K)⁻¹ * G) * (K_r - K)))
    (h1ΔX : IsUnit (1 - (K_r - K) * ((1 - G * K)⁻¹ * G))) :
    let Y : Matrix p p (RatFunc ℝ) := (1 - G * K)⁻¹
    let X : Matrix p m (RatFunc ℝ) := Y * G
    let Δ : Matrix m p (RatFunc ℝ) := K_r - K
    IsUnit (1 - G * K_r) ∧
      (1 - G * K_r)⁻¹ = (1 - X * Δ)⁻¹ * Y ∧
      (1 - G * K_r)⁻¹ * G = (1 - X * Δ)⁻¹ * X ∧
      (1 - G * K_r)⁻¹ * G * K_r = (1 - X * Δ)⁻¹ * (X * K) + (1 - X * Δ)⁻¹ * (X * Δ) ∧
      K_r * (1 - G * K_r)⁻¹ = K * Y + (K * X) * (1 - Δ * X)⁻¹ * (Δ * Y) +
        (1 - Δ * X)⁻¹ * (Δ * Y) ∧
      K_r * (1 - G * K_r)⁻¹ * G = K * X + (K * X) * (1 - Δ * X)⁻¹ * (Δ * X) +
        (1 - Δ * X)⁻¹ * (Δ * X) := by
  intro Y X Δ
  have hY_left : (1 - G * K) * Y = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK)
  have hXΔ_left : (1 - X * Δ) * (1 - X * Δ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1XΔ)
  have hΔX_right : (1 - Δ * X)⁻¹ * (1 - Δ * X) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1ΔX)
  have hfac : 1 - G * K_r = (1 - G * K) * (1 - X * Δ) := by
    symm
    calc (1 - G * K) * (1 - X * Δ)
        = (1 - G * K) - ((1 - G * K) * Y) * (G * Δ) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [X, Matrix.mul_assoc]
      _ = (1 - G * K) - G * (K_r - K) := by rw [hY_left, Matrix.one_mul]
      _ = 1 - G * K_r := by rw [Matrix.mul_sub]; abel
  have hunit : IsUnit (1 - G * K_r) := by
    rw [hfac]
    exact h1GK.mul h1XΔ
  have h12 : (1 - G * K_r)⁻¹ = (1 - X * Δ)⁻¹ * Y := by
    refine Matrix.inv_eq_right_inv ?_
    calc (1 - G * K_r) * ((1 - X * Δ)⁻¹ * Y)
        = (1 - G * K) * (((1 - X * Δ) * (1 - X * Δ)⁻¹) * Y) := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hXΔ_left, Matrix.one_mul, hY_left]
  have h13 : (1 - G * K_r)⁻¹ * G = (1 - X * Δ)⁻¹ * X := by
    rw [h12, Matrix.mul_assoc]
  have h14 : (1 - G * K_r)⁻¹ * G * K_r = (1 - X * Δ)⁻¹ * (X * K) + (1 - X * Δ)⁻¹ * (X * Δ) := by
    rw [h13, show K_r = K + Δ by simp [Δ], Matrix.mul_add,
      Matrix.mul_assoc (1 - X * Δ)⁻¹ X K, Matrix.mul_assoc (1 - X * Δ)⁻¹ X Δ]
  have hinv_XΔ : (1 - X * Δ)⁻¹ = 1 + X * Δ * (1 - X * Δ)⁻¹ := by
    calc (1 - X * Δ)⁻¹ = (1 - X * Δ + X * Δ) * (1 - X * Δ)⁻¹ := by simp
      _ = (1 - X * Δ) * (1 - X * Δ)⁻¹ + (X * Δ) * (1 - X * Δ)⁻¹ := Matrix.add_mul _ _ _
      _ = 1 + X * Δ * (1 - X * Δ)⁻¹ := by rw [hXΔ_left]
  have hcomm : (1 - Δ * X) * Δ = Δ * (1 - X * Δ) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    conv_rhs => rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
  have hpush : Δ * (1 - X * Δ)⁻¹ = (1 - Δ * X)⁻¹ * Δ := by
    calc Δ * (1 - X * Δ)⁻¹ = ((1 - Δ * X)⁻¹ * (1 - Δ * X)) * (Δ * (1 - X * Δ)⁻¹) := by
          rw [hΔX_right, Matrix.one_mul]
      _ = (1 - Δ * X)⁻¹ * (((1 - Δ * X) * Δ) * (1 - X * Δ)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 - Δ * X)⁻¹ * (Δ * ((1 - X * Δ) * (1 - X * Δ)⁻¹)) := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = (1 - Δ * X)⁻¹ * Δ := by rw [hXΔ_left, Matrix.mul_one]
  have h15 : K_r * (1 - G * K_r)⁻¹ = K * Y + (K * X) * (1 - Δ * X)⁻¹ * (Δ * Y) +
      (1 - Δ * X)⁻¹ * (Δ * Y) := by
    calc K_r * (1 - G * K_r)⁻¹
        = (K + Δ) * ((1 - X * Δ)⁻¹ * Y) := by
          rw [h12]; conv_lhs => arg 1; rw [show K_r = K + Δ by simp [Δ]]
      _ = K * ((1 - X * Δ)⁻¹ * Y) + (Δ * (1 - X * Δ)⁻¹) * Y := by
          rw [Matrix.add_mul, ← Matrix.mul_assoc Δ (1 - X * Δ)⁻¹ Y]
      _ = K * ((1 + X * Δ * (1 - X * Δ)⁻¹) * Y) + ((1 - Δ * X)⁻¹ * Δ) * Y := by
          conv_lhs => arg 1; arg 2; arg 1; rw [hinv_XΔ]
          rw [hpush]
      _ = K * Y + K * X * (Δ * (1 - X * Δ)⁻¹) * Y + (1 - Δ * X)⁻¹ * (Δ * Y) := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = K * Y + (K * X) * (1 - Δ * X)⁻¹ * (Δ * Y) + (1 - Δ * X)⁻¹ * (Δ * Y) := by
          rw [hpush]; simp only [Matrix.mul_assoc]
  have h16 : K_r * (1 - G * K_r)⁻¹ * G = K * X + (K * X) * (1 - Δ * X)⁻¹ * (Δ * X) +
      (1 - Δ * X)⁻¹ * (Δ * X) := by
    rw [h15, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc, X]
  exact ⟨hunit, h12, h13, h14, h15, h16⟩

/-- Frequency-domain sufficient conditions for closed-loop transfer stability `MemRHInf
(closedLoopTransfer G K_r)` (`arxiv.tex` Theorem 1). -/
theorem closedLoopTransfer_memRHInf_of_conditions {p m : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    {G : Matrix p m (RatFunc ℝ)} {K K_r : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsStrictlyProper K)
    (hT : MemRHInf (closedLoopTransfer G K))
    (hΔY : MemRHInf ((K_r - K) * (1 - G * K)⁻¹))
    (hXΔ : MemRHInf (((1 - G * K)⁻¹ * G) * (K_r - K)))
    (hΔX : MemRHInf ((K_r - K) * ((1 - G * K)⁻¹ * G)))
    (hlt : max (hInfNorm (((1 - G * K)⁻¹ * G) * (K_r - K)))
      (hInfNorm ((K_r - K) * ((1 - G * K)⁻¹ * G))) < 1) :
    MemRHInf (closedLoopTransfer G K_r) := by
  set Y := (1 - G * K)⁻¹
  set X := Y * G
  set Δ := K_r - K
  have h1GK := isUnit_one_sub_feedback hG hK.isProper
  obtain ⟨hX_rh2, hXK_rh2, hY_rhinf, hKX_rh2, hKY_rh2⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG hK hT
  have hKX_rh2' : MemRH2 (K * X) := by
    simpa [X, Y, Matrix.mul_assoc] using hKX_rh2
  have hXΔ_lt : hInfNorm (X * Δ) < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
  have hΔX_lt : hInfNorm (Δ * X) < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
  obtain ⟨h1XΔ_u, h1XΔ_rhinf, _⟩ := smallGain_memRHInf_and_inv_norm_le hXΔ hXΔ_lt
  obtain ⟨h1ΔX_u, h1ΔX_rhinf, _⟩ := smallGain_memRHInf_and_inv_norm_le hΔX hΔX_lt
  obtain ⟨_, _, h13, h14, h15, h16⟩ := closedLoop_perturbed_identities h1GK.1 h1XΔ_u h1ΔX_u
  have h11 : MemRHInf ((1 - G * K_r)⁻¹ * G) := by
    rw [h13]
    exact memRHInf_mul h1XΔ_rhinf (MemRH2.memRHInf hX_rh2)
  have h12 : MemRHInf ((1 - G * K_r)⁻¹ * G * K_r) := by
    rw [h14]
    exact memRHInf_add (memRHInf_mul h1XΔ_rhinf (MemRH2.memRHInf hXK_rh2))
      (memRHInf_mul h1XΔ_rhinf hXΔ)
  have h22 : MemRHInf (K_r * (1 - G * K_r)⁻¹) := by
    rw [h15]
    exact memRHInf_add
      (memRHInf_add (MemRH2.memRHInf hKY_rh2)
        (memRHInf_mul (memRHInf_mul (MemRH2.memRHInf hKX_rh2') h1ΔX_rhinf) hΔY))
      (memRHInf_mul h1ΔX_rhinf hΔY)
  have h21 : MemRHInf (K_r * (1 - G * K_r)⁻¹ * G) := by
    rw [h16]
    exact memRHInf_add
      (memRHInf_add (MemRH2.memRHInf hKX_rh2')
        (memRHInf_mul (memRHInf_mul (MemRH2.memRHInf hKX_rh2') h1ΔX_rhinf) hΔX))
      (memRHInf_mul h1ΔX_rhinf hΔX)
  rw [closedLoopTransfer_def]
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) <;>
      (first | exact h11.1 i j | exact h12.1 i j | exact h21.1 i j | exact h22.1 i j)
  · rintro (i | i) (j | j) s hs <;>
      (first | exact h11.2 i j s hs | exact h12.2 i j s hs |
        exact h21.2 i j s hs | exact h22.2 i j s hs)

/-- **`arxiv.tex` Theorem 1** (`theorem:truncated_K_still_stable_conditions`): if `(A_K, B_K, C_K)`
internally stabilizes `(A, B, C)`, `(A_Kr, B_Kr, C_Kr)` is continuously stabilizable and
detectable, `Δ (1 - G K)⁻¹ ∈ RH_∞`, `X Δ ∈ RH_∞`, `Δ X ∈ RH_∞`, and
`max(‖(1 - G K)⁻¹ G Δ‖_{H_∞}, ‖Δ (1 - G K)⁻¹ G‖_{H_∞}) < 1`, then `(A_Kr, B_Kr, C_Kr)` internally
stabilizes `(A, B, C)` (without requiring equal numbers of RHP poles). -/
theorem theorem_truncated_K_still_stable_conditions {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hΔY : MemRHInf ((transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) *
      (1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹))
    (hXΔ : MemRHInf (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)))
    (hΔX : MemRHInf ((transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) *
      ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ * transferMatrix A B C)))
    (hlt : max (hInfNorm (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)))
      (hInfNorm ((transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) *
        ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
          transferMatrix A B C))) < 1) :
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr := by
  have hA_stab := isContinuousStabilizable_plant_of_isInternallyStabilizing hstab
  have hA_det := isContinuousDetectable_plant_of_isInternallyStabilizing hstab
  have hT_rhinf : MemRHInf (closedLoopTransfer (transferMatrix A B C)
      (transferMatrix A_Kr B_Kr C_Kr)) :=
    closedLoopTransfer_memRHInf_of_conditions
      (isStrictlyProper_transferMatrix A B C)
      (isStrictlyProper_transferMatrix A_K B_K C_K)
      (lemma_stability_frequency_forward hstab).2 hΔY hXΔ hΔX hlt
  exact (lemma_stability_frequency hA_stab hA_det hKr_stab hKr_det).mpr hT_rhinf

end Theorem1RobustStability

/-! ### 3. Perturbed LQG Cost Bound (`arxiv.tex` Theorem 2) -/

section Theorem2LQGBound

private lemma hInfNorm_one_le (m : Type*) [Fintype m] [DecidableEq m] :
    hInfNorm (1 : Matrix m m (RatFunc ℝ)) ≤ 1 := by
  refine ciSup_le fun ω ↦ ?_
  rw [evalTransfer_one]
  exact matrixOpNorm_one_le

private lemma h2_row2_pert_le {p m r : Type*}
    [Fintype p] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {K : Matrix m p (RatFunc ℝ)} {X : Matrix p m (RatFunc ℝ)}
    {Δ : Matrix m p (RatFunc ℝ)} {Z : Matrix p r (RatFunc ℝ)} {R T : Matrix m r (RatFunc ℝ)}
    {r_den : ℝ}
    (hKX : MemRH2 (K * X)) (hKZ : MemRH2 (K * Z)) (hZ : MemRHInf Z)
    (h1ΔXΔ : MemRH2 ((1 - Δ * X)⁻¹ * Δ))
    (h1ΔXΔ_bd : h2Norm ((1 - Δ * X)⁻¹ * Δ) ≤ r_den⁻¹ * h2Norm Δ)
    (hr_pos : 0 < r_den) (hr_le1 : r_den ≤ 1)
    (hR_eq : R = K * Z + (K * X) * (1 - Δ * X)⁻¹ * (Δ * Z) + (1 - Δ * X)⁻¹ * (Δ * Z))
    (hT_eq : T = K * Z) :
    h2Norm R ≤ (h2Norm T + h2Norm Δ * (hInfNorm Z * (1 + hInfNorm (K * X)))) / r_den := by
  have hKX_inf : MemRHInf (K * X) := MemRH2.memRHInf hKX
  have hKX1_rhinf : MemRHInf (K * X + 1) := memRHInf_add hKX_inf memRHInf_one
  have hKX1_bd : hInfNorm (K * X + 1) ≤ 1 + hInfNorm (K * X) :=
    (hInfNorm_add_le hKX_inf memRHInf_one).trans (by linarith [hInfNorm_one_le m])
  have heq : R = K * Z + (K * X + 1) * (((1 - Δ * X)⁻¹ * Δ) * Z) := by
    rw [hR_eq, Matrix.add_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]; abel
  have hrem_rh2 : MemRH2 ((K * X + 1) * (((1 - Δ * X)⁻¹ * Δ) * Z)) :=
    memRH2_mul_left hKX1_rhinf (memRH2_mul_right h1ΔXΔ hZ)
  have hrem_bd : h2Norm ((K * X + 1) * (((1 - Δ * X)⁻¹ * Δ) * Z)) ≤
      h2Norm Δ * (hInfNorm Z * (1 + hInfNorm (K * X))) / r_den := by
    calc h2Norm ((K * X + 1) * (((1 - Δ * X)⁻¹ * Δ) * Z))
        ≤ hInfNorm (K * X + 1) * h2Norm (((1 - Δ * X)⁻¹ * Δ) * Z) :=
          h2Norm_mul_le_hInf_mul_h2 hKX1_rhinf (memRH2_mul_right h1ΔXΔ hZ)
      _ ≤ hInfNorm (K * X + 1) * (h2Norm ((1 - Δ * X)⁻¹ * Δ) * hInfNorm Z) :=
          mul_le_mul_of_nonneg_left (h2Norm_mul_le_h2_mul_hInf h1ΔXΔ hZ)
            (hInfNorm_nonneg (MemRHInf.memRLInf hKX1_rhinf))
      _ ≤ (1 + hInfNorm (K * X)) * ((r_den⁻¹ * h2Norm Δ) * hInfNorm Z) :=
          mul_le_mul hKX1_bd
            (mul_le_mul_of_nonneg_right h1ΔXΔ_bd (hInfNorm_nonneg (MemRHInf.memRLInf hZ)))
            (mul_nonneg (l2Norm_nonneg _) (hInfNorm_nonneg (MemRHInf.memRLInf hZ)))
            (by linarith [hInfNorm_nonneg (MemRHInf.memRLInf hKX_inf)])
      _ = h2Norm Δ * (hInfNorm Z * (1 + hInfNorm (K * X))) / r_den := by
          rw [div_eq_inv_mul]; ring
  calc h2Norm R
      ≤ h2Norm (K * Z) + h2Norm ((K * X + 1) * (((1 - Δ * X)⁻¹ * Δ) * Z)) := by
        rw [heq]; exact h2Norm_add_le hKZ hrem_rh2
    _ ≤ h2Norm (K * Z) / r_den + h2Norm Δ * (hInfNorm Z * (1 + hInfNorm (K * X))) / r_den :=
        add_le_add (le_div_self (l2Norm_nonneg _) hr_pos hr_le1) hrem_bd
    _ = (h2Norm T + h2Norm Δ * (hInfNorm Z * (1 + hInfNorm (K * X)))) / r_den := by
        rw [hT_eq]; ring

/-- Linear perturbation term `S₁` in the quadratic LQG performance bound (`arxiv.tex` (17)). -/
def lqgPerturbLinearTerm {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) : ℝ :=
  let Y := (1 - G * K)⁻¹
  let X := Y * G
  let Δ := K_r - K
  2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
    2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
      (1 + hInfNorm (K * X))

theorem lqgPerturbLinearTerm_def {p m : Type*} [Fintype p] [DecidableEq p]
    [Fintype m] [DecidableEq m] (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) :
    lqgPerturbLinearTerm G K K_r =
      2 * hInfNorm (K_r - K) * h2Norm ((1 - G * K)⁻¹ * G) *
          h2Norm (((1 - G * K)⁻¹ * G) * K) +
        2 * h2Norm (K_r - K) *
          (h2Norm (K * (1 - G * K)⁻¹) * hInfNorm (1 - G * K)⁻¹ +
            h2Norm (K * ((1 - G * K)⁻¹ * G)) * hInfNorm ((1 - G * K)⁻¹ * G)) *
          (1 + hInfNorm (K * ((1 - G * K)⁻¹ * G))) :=
  rfl

/-- Quadratic perturbation term `S₂` in the quadratic LQG performance bound (`arxiv.tex` (17)). -/
def lqgPerturbQuadTerm {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) : ℝ :=
  let Y := (1 - G * K)⁻¹
  let X := Y * G
  let Δ := K_r - K
  hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
    h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2

theorem lqgPerturbQuadTerm_def {p m : Type*} [Fintype p] [DecidableEq p]
    [Fintype m] [DecidableEq m] (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) :
    lqgPerturbQuadTerm G K K_r =
      hInfNorm (K_r - K) ^ 2 * h2Norm ((1 - G * K)⁻¹ * G) ^ 2 +
        h2Norm (K_r - K) ^ 2 *
          (hInfNorm (1 - G * K)⁻¹ ^ 2 + hInfNorm ((1 - G * K)⁻¹ * G) ^ 2) *
          (1 + hInfNorm (K * ((1 - G * K)⁻¹ * G))) ^ 2 :=
  rfl

/-- Quadratic LQG cost bound (`arxiv.tex` (17)) for any controller perturbation `Δ = K_r - K` in
`RH_∞` with `‖X‖_{H_∞} ‖Δ‖_{H_∞} < 1`. -/
theorem lqgCost_bound_of_memRHInf_mul_lt_one {p m : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    {G : Matrix p m (RatFunc ℝ)} {K K_r : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsStrictlyProper K) (hKr : IsStrictlyProper K_r)
    (hT : MemRHInf (closedLoopTransfer G K))
    (hΔ_inf : MemRHInf (K_r - K))
    (hlt : hInfNorm ((1 - G * K)⁻¹ * G) * hInfNorm (K_r - K) < 1) :
    MemRHInf (closedLoopTransfer G K_r) ∧
      lqgCost G K_r ≤
        (1 - hInfNorm ((1 - G * K)⁻¹ * G) * hInfNorm (K_r - K))⁻¹ ^ 2 *
          (lqgCost G K + lqgPerturbLinearTerm G K K_r + lqgPerturbQuadTerm G K K_r) := by
  set Y := (1 - G * K)⁻¹
  set X := Y * G
  set Δ := K_r - K
  have h1GK := isUnit_one_sub_feedback hG hK.isProper
  obtain ⟨hX_rh2, hXK_rh2, hY_rhinf, hKX_rh2, hKY_rh2⟩ :=
    closedLoop_blocks_memRH_of_memRHInf hG hK hT
  have hKX_rh2' : MemRH2 (K * X) := by
    simpa [X, Y, Matrix.mul_assoc] using hKX_rh2
  have hX_inf : MemRHInf X := MemRH2.memRHInf hX_rh2
  have hΔ_rh2 : MemRH2 Δ := ⟨isStrictlyProper_sub hKr hK, hΔ_inf.2⟩
  have hXΔ_lt : hInfNorm (X * Δ) < 1 := (hInfNorm_mul_le hX_inf hΔ_inf).trans_lt hlt
  have hΔX_lt : hInfNorm (Δ * X) < 1 :=
    (hInfNorm_mul_le hΔ_inf hX_inf).trans_lt (by simpa [mul_comm] using hlt)
  have hTr_rhinf : MemRHInf (closedLoopTransfer G K_r) :=
    closedLoopTransfer_memRHInf_of_conditions hG hK hT
      (memRHInf_mul hΔ_inf hY_rhinf) (memRHInf_mul hX_inf hΔ_inf)
      (memRHInf_mul hΔ_inf hX_inf) (max_lt hXΔ_lt hΔX_lt)
  refine ⟨hTr_rhinf, ?_⟩
  have h1XΔ_sg := smallGain_rhInf_prod_memRHInf_and_inv_norm_le hX_inf hΔ_inf hlt
  have h1ΔX_sg := smallGain_rhInf_prod_memRHInf_and_inv_norm_le hΔ_inf hX_inf
    (by simpa [mul_comm] using hlt)
  obtain ⟨_, _, h13, h14, h15, h16⟩ := closedLoop_perturbed_identities h1GK.1 h1XΔ_sg.1 h1ΔX_sg.1
  set r : ℝ := 1 - hInfNorm X * hInfNorm Δ
  have hr_pos : 0 < r := sub_pos.mpr hlt
  have hr_le1 : r ≤ 1 := by
    have hnn : 0 ≤ hInfNorm X * hInfNorm Δ :=
      mul_nonneg (hInfNorm_nonneg (MemRHInf.memRLInf hX_inf))
        (hInfNorm_nonneg (MemRHInf.memRLInf hΔ_inf))
    dsimp only [r]; linarith
  have hb1 : h2Norm ((1 - G * K_r)⁻¹ * G) ≤ h2Norm X / r := by
    rw [h13]
    calc h2Norm ((1 - X * Δ)⁻¹ * X)
        ≤ hInfNorm (1 - X * Δ)⁻¹ * h2Norm X := h2Norm_mul_le_hInf_mul_h2 h1XΔ_sg.2.1 hX_rh2
      _ ≤ r⁻¹ * h2Norm X := mul_le_mul_of_nonneg_right h1XΔ_sg.2.2 (l2Norm_nonneg _)
      _ = h2Norm X / r := by rw [div_eq_inv_mul]
  have hb2 : h2Norm ((1 - G * K_r)⁻¹ * G * K_r) ≤
      (h2Norm (X * K) + hInfNorm Δ * h2Norm X) / r := by
    have h13_rh2 : MemRH2 ((1 - G * K_r)⁻¹ * G) := by
      rw [h13]; exact memRH2_mul_left h1XΔ_sg.2.1 hX_rh2
    have hXK_term : MemRH2 ((1 - X * Δ)⁻¹ * (X * K)) := memRH2_mul_left h1XΔ_sg.2.1 hXK_rh2
    have hΔ_term : MemRH2 (((1 - G * K_r)⁻¹ * G) * Δ) := memRH2_mul_right h13_rh2 hΔ_inf
    have heq : (1 - G * K_r)⁻¹ * G * K_r =
        (1 - X * Δ)⁻¹ * (X * K) + ((1 - G * K_r)⁻¹ * G) * Δ := by
      calc (1 - G * K_r)⁻¹ * G * K_r
          = (1 - X * Δ)⁻¹ * (X * K) + (1 - X * Δ)⁻¹ * (X * Δ) := h14
        _ = (1 - X * Δ)⁻¹ * (X * K) + ((1 - X * Δ)⁻¹ * X) * Δ := by
          rw [← Matrix.mul_assoc (1 - X * Δ)⁻¹ X Δ]
        _ = (1 - X * Δ)⁻¹ * (X * K) + ((1 - G * K_r)⁻¹ * G) * Δ := by rw [h13]
    rw [heq]
    calc h2Norm ((1 - X * Δ)⁻¹ * (X * K) + ((1 - G * K_r)⁻¹ * G) * Δ)
        ≤ h2Norm ((1 - X * Δ)⁻¹ * (X * K)) + h2Norm (((1 - G * K_r)⁻¹ * G) * Δ) :=
          h2Norm_add_le hXK_term hΔ_term
      _ ≤ hInfNorm (1 - X * Δ)⁻¹ * h2Norm (X * K) + h2Norm ((1 - G * K_r)⁻¹ * G) * hInfNorm Δ :=
          add_le_add (h2Norm_mul_le_hInf_mul_h2 h1XΔ_sg.2.1 hXK_rh2)
            (h2Norm_mul_le_h2_mul_hInf h13_rh2 hΔ_inf)
      _ ≤ r⁻¹ * h2Norm (X * K) + (h2Norm X / r) * hInfNorm Δ :=
          add_le_add (mul_le_mul_of_nonneg_right h1XΔ_sg.2.2 (l2Norm_nonneg _))
            (mul_le_mul_of_nonneg_right hb1 (hInfNorm_nonneg (MemRHInf.memRLInf hΔ_inf)))
      _ = (h2Norm (X * K) + hInfNorm Δ * h2Norm X) / r := by rw [div_eq_inv_mul]; ring
  have h1ΔX_inv_bd : hInfNorm (1 - Δ * X)⁻¹ ≤ r⁻¹ := by simpa [r, mul_comm] using h1ΔX_sg.2.2
  have h1ΔXΔ_rh2 : MemRH2 ((1 - Δ * X)⁻¹ * Δ) := memRH2_mul_left h1ΔX_sg.2.1 hΔ_rh2
  have h1ΔXΔ_bd : h2Norm ((1 - Δ * X)⁻¹ * Δ) ≤ r⁻¹ * h2Norm Δ :=
    (h2Norm_mul_le_hInf_mul_h2 h1ΔX_sg.2.1 hΔ_rh2).trans
      (mul_le_mul_of_nonneg_right h1ΔX_inv_bd (l2Norm_nonneg _))
  have hb3 : h2Norm (K_r * (1 - G * K_r)⁻¹) ≤
      (h2Norm (K * Y) + h2Norm Δ * (hInfNorm Y * (1 + hInfNorm (K * X)))) / r :=
    h2_row2_pert_le hKX_rh2' hKY_rh2 hY_rhinf h1ΔXΔ_rh2 h1ΔXΔ_bd hr_pos hr_le1 h15 rfl
  have hb4 : h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ≤
      (h2Norm (K * X) + h2Norm Δ * (hInfNorm X * (1 + hInfNorm (K * X)))) / r :=
    h2_row2_pert_le hKX_rh2' hKX_rh2' hX_inf h1ΔXΔ_rh2 h1ΔXΔ_bd hr_pos hr_le1 h16 rfl
  rw [lqgCost_eq_sum_blocks hG hKr hTr_rhinf, lqgCost_eq_sum_blocks hG hK hT]
  have hsum_le :
      h2Norm ((1 - G * K_r)⁻¹ * G) ^ 2 + h2Norm ((1 - G * K_r)⁻¹ * G * K_r) ^ 2 +
        h2Norm (K_r * (1 - G * K_r)⁻¹ * G) ^ 2 + h2Norm (K_r * (1 - G * K_r)⁻¹) ^ 2 ≤
      (h2Norm X / r) ^ 2 + ((h2Norm (X * K) + hInfNorm Δ * h2Norm X) / r) ^ 2 +
        ((h2Norm (K * X) + h2Norm Δ * (hInfNorm X * (1 + hInfNorm (K * X)))) / r) ^ 2 +
        ((h2Norm (K * Y) + h2Norm Δ * (hInfNorm Y * (1 + hInfNorm (K * X)))) / r) ^ 2 :=
    add_le_add (add_le_add (add_le_add (pow_le_pow_left₀ (l2Norm_nonneg _) hb1 2)
      (pow_le_pow_left₀ (l2Norm_nonneg _) hb2 2))
      (pow_le_pow_left₀ (l2Norm_nonneg _) hb4 2))
      (pow_le_pow_left₀ (l2Norm_nonneg _) hb3 2)
  have hKX_eq : h2Norm (K * (1 - G * K)⁻¹ * G) ^ 2 = h2Norm (K * X) ^ 2 := by
    rw [Matrix.mul_assoc]
  refine hsum_le.trans_eq ?_
  rw [lqgPerturbLinearTerm_def, lqgPerturbQuadTerm_def, hKX_eq]
  dsimp only [Y, X, Δ, r]
  field_simp [hr_pos.ne']
  ring

/-- **`arxiv.tex` Theorem 2** (`theorem:stable_K_truncation_result`, multiplicative threshold
`‖(1 - G K)⁻¹ G‖_{H_∞} ‖Δ‖_{H_∞} < 1`): if `K` internally stabilizes `(A, B, C)`,
`(A_Kr, B_Kr, C_Kr)` is continuously stabilizable and detectable, `Δ := K_r - K ∈ RH_∞`, and
`‖X‖_{H_∞} ‖Δ‖_{H_∞} < 1`, then `K_r` internally stabilizes `(A, B, C)` and satisfies the LQG cost
bound `J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)`. -/
theorem theorem_stable_K_truncation_result_of_mul_lt_one {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hΔ_inf : MemRHInf (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
    (hlt : hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) *
      hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) < 1) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤
        (1 - hInfNorm ((1 - G * K)⁻¹ * G) * hInfNorm (K_r - K))⁻¹ ^ 2 *
          (lqgCost G K + lqgPerturbLinearTerm G K K_r + lqgPerturbQuadTerm G K K_r) := by
  have hA_stab := isContinuousStabilizable_plant_of_isInternallyStabilizing hstab
  have hA_det := isContinuousDetectable_plant_of_isInternallyStabilizing hstab
  obtain ⟨hTr_rhinf, hbd⟩ := lqgCost_bound_of_memRHInf_mul_lt_one
    (isStrictlyProper_transferMatrix A B C)
    (isStrictlyProper_transferMatrix A_K B_K C_K)
    (isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr)
    (lemma_stability_frequency_forward hstab).2 hΔ_inf hlt
  exact ⟨(lemma_stability_frequency hA_stab hA_det hKr_stab hKr_det).mpr hTr_rhinf, hbd⟩

/-- **`arxiv.tex` Theorem 2** (`theorem:stable_K_truncation_result`): if `K` internally stabilizes
`(A, B, C)`, `(A_Kr, B_Kr, C_Kr)` is continuously stabilizable and detectable,
`Δ := K_r - K ∈ RH_∞`, and `‖Δ‖_{H_∞} < 1 / ‖(1 - G K)⁻¹ G‖_{H_∞}`, then `K_r` internally
stabilizes `(A, B, C)` and satisfies `J(K_r) ≤ (1 - ‖X‖_{H_∞} ‖Δ‖_{H_∞})⁻² (J(K) + S₁ + S₂)`. -/
theorem theorem_stable_K_truncation_result {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hΔ_inf : MemRHInf (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
    (hlt : hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) <
      (hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C))⁻¹) :
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    let K_r := transferMatrix A_Kr B_Kr C_Kr
    let Y := (1 - G * K)⁻¹
    let X := Y * G
    let Δ := K_r - K
    let S₁ := 2 * hInfNorm Δ * h2Norm X * h2Norm (X * K) +
      2 * h2Norm Δ * (h2Norm (K * Y) * hInfNorm Y + h2Norm (K * X) * hInfNorm X) *
        (1 + hInfNorm (K * X))
    let S₂ := hInfNorm Δ ^ 2 * h2Norm X ^ 2 +
      h2Norm Δ ^ 2 * (hInfNorm Y ^ 2 + hInfNorm X ^ 2) * (1 + hInfNorm (K * X)) ^ 2
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr ∧
      lqgCost G K_r ≤ (1 - hInfNorm X * hInfNorm Δ)⁻¹ ^ 2 * (lqgCost G K + S₁ + S₂) := by
  have hΔ_nn : 0 ≤ hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) :=
    hInfNorm_nonneg hΔ_inf.memRLInf
  have hX_pos : 0 < hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) := inv_pos.mp (lt_of_le_of_lt hΔ_nn hlt)
  have hmul_lt : hInfNorm ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) *
      hInfNorm (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K) < 1 :=
    (mul_lt_mul_of_pos_left hlt hX_pos).trans_eq (mul_inv_cancel₀ hX_pos.ne')
  exact theorem_stable_K_truncation_result_of_mul_lt_one hstab hKr_stab hKr_det hΔ_inf hmul_lt

end Theorem2LQGBound

end Papers.arxiv_2211_16291
