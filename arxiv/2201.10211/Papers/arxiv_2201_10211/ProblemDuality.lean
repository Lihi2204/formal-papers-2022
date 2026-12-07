module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2201_10211.KKTOperator

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Appendix A.1 Dual Derivation, Strong Duality, Proximal Optimality, and Source Discrepancies

This module formalizes under standard Lean axioms the exact Fenchel conjugate of the smooth
quadratic objective and its infimal convolution with the $\ell_1$ regularizer, the dual value
identities $\inf_x \ell(x, y, z) = \sup_x d(x, y, z)$ and
$\sup_{y, z} \inf_x \ell(x, y, z) = \sup_{x, y, z} d(x, y, z)$, strong duality and KKT
attainment under primal and dual feasibility, the proximal optimality and termination criteria
`(A.1)`–`(A.2)`, and genuine 1D counterexamples documenting the swapped-label convention in `(2.10)`
(and the dual maximization direction).

## Main declarations

- **Fenchel conjugates & dual value identities**: `fenchelConjugate_quadSmoothObj`,
  `fenchelConjugate_quadSmoothObj_add_l1Reg`, `iInf_lagrangian_eq_iSup_dualObjective`,
  `iSup_iInf_lagrangian_eq_iSup_dualObjective`.
- **Strong duality & optimality**: `nonempty_zeroSet_kktOperator_of_feasible`,
  `mem_zeroSet_kktOperator_iff_dualObjective_eq_primalObjective`,
  `mem_zeroSet_kktOperator_iff_primal_dual_opt`, `strong_duality_of_feasible`.
- **Proximal optimality & termination**: `mem_zeroSet_kktOperator_iff_proximal_opt`,
  `pdpmmTerminationCriterion`, `pdpmmTerminationCriterion_def`,
  `pdpmmTerminationCriterion_zero_iff_mem_zeroSet`.
- **Counterexamples**: `literalSwappedKKTOperator`,
  `erratum_dualObjective_not_min_and_unbounded_below`,
  `erratum_literalSwappedKKTOperator_not_monotone`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v2`):
- Section 1 (Assumption 1): `nonempty_zeroSet_kktOperator_of_feasible`,
  `strong_duality_of_feasible`.
- Appendix A.1 (dual problem derivation): `fenchelConjugate_quadSmoothObj`,
  `fenchelConjugate_quadSmoothObj_add_l1Reg`, `iInf_lagrangian_eq_iSup_dualObjective`,
  `iSup_iInf_lagrangian_eq_iSup_dualObjective`.
- Appendix A.3 (proximal optimality `(A.1)` and termination `(A.2)`):
  `mem_zeroSet_kktOperator_iff_proximal_opt`, `pdpmmTerminationCriterion`,
  `pdpmmTerminationCriterion_zero_iff_mem_zeroSet`.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2201_10211

section KKTOperatorAndStrongDuality

variable {n m : ℕ}
/-! ### Appendix A.1 Dual Derivation, Strong Duality, and Appendix A.3 Optimality Criteria -/

/-- Exact Fenchel conjugate of the smooth convex quadratic objective `quadSmoothObj c Q` for
arbitrary (possibly singular) positive semidefinite `Q`. -/
theorem fenchelConjugate_quadSmoothObj {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c w : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (quadSmoothObj c Q x : EReal)) w =
      ⨅ x : EuclideanSpace ℝ (Fin n),
        ((((1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ : ℝ) : EReal) +
          VariationalAnalysis.charIndicator {0} (c + Q.toEuclideanLin x - w)) := by
  refine le_antisymm (le_iInf fun x₀ ↦ ?_) ?_
  · by_cases hx₀ : c + Q.toEuclideanLin x₀ - w = 0
    · rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton_iff.mpr hx₀), add_zero]
      have hw_eq : w = c + Q.toEuclideanLin x₀ := sub_eq_zero.mp hx₀ |>.symm
      refine TauCeti.fenchelConjugate_le _ fun u ↦ ?_
      rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, hw_eq, quadSmoothObj_def]
      have hexp : ⟪u, c + Q.toEuclideanLin x₀⟫_ℝ -
          (⟪c, u⟫_ℝ + (1 / 2 : ℝ) * ⟪u, Q.toEuclideanLin u⟫_ℝ) =
          (1 / 2 : ℝ) * ⟪x₀, Q.toEuclideanLin x₀⟫_ℝ -
            (1 / 2 : ℝ) * ⟪u - x₀, Q.toEuclideanLin (u - x₀)⟫_ℝ := by
        rw [inner_add_right, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm u c]
        have hsym : ⟪x₀, Q.toEuclideanLin u⟫_ℝ = ⟪u, Q.toEuclideanLin x₀⟫_ℝ := by
          rw [← inner_posSemidef_symm hQ x₀ u, real_inner_comm]
        rw [hsym]
        ring
      linarith [inner_posSemidef_nonneg hQ (u - x₀)]
    · rw [VariationalAnalysis.charIndicator_of_notMem (by simp [hx₀]),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  · by_cases hex : ∃ x₀ : EuclideanSpace ℝ (Fin n), c + Q.toEuclideanLin x₀ - w = 0
    · obtain ⟨x₀, hx₀⟩ := hex
      have hw_eq : w = c + Q.toEuclideanLin x₀ := (sub_eq_zero.mp hx₀).symm
      refine (iInf_le _ x₀).trans ?_
      rw [VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton_iff.mpr hx₀), add_zero]
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ (quadSmoothObj c Q x : EReal)) x₀ w
      rw [innerₗ_apply_apply, ← EReal.coe_sub] at hle
      refine le_trans ?_ hle
      rw [EReal.coe_le_coe_iff, hw_eq, quadSmoothObj_def, inner_add_right, real_inner_comm x₀ c]
      linarith
    · push Not at hex
      suffices htop : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (quadSmoothObj c Q x : EReal)) w = ⊤ by rw [htop]; exact le_top
      rw [eq_top_iff]
      let R : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Q.toEuclideanLin
      have hv_notMem : w - c ∉ R := by
        rintro ⟨x₀, hx₀⟩
        exact hex x₀ (by rw [hx₀]; simp)
      let p : EuclideanSpace ℝ (Fin n) := R.starProjection (w - c)
      let d : EuclideanSpace ℝ (Fin n) := (w - c) - p
      have hd_orth : d ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal (w - c)
      have hp_mem : p ∈ R := Submodule.starProjection_apply_mem R (w - c)
      have hd_ne : d ≠ 0 := fun h0 ↦ hv_notMem (by
        have : w - c = p := sub_eq_zero.mp h0
        rwa [this])
      have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
      have hQd_zero : ⟪d, Q.toEuclideanLin d⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' R d).mp hd_orth (Q.toEuclideanLin d) ⟨d, rfl⟩
      have hvd_eq : ⟪d, w - c⟫_ℝ = ‖d‖ ^ 2 := by
        have hp_orth : ⟪d, p⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact hd_orth p hp_mem
        have hsplit : w - c = p + d :=
          (sub_add_cancel (w - c) p).symm.trans (add_comm (w - c - p) p)
        rw [hsplit, inner_add_right, hp_orth, zero_add, real_inner_self_eq_norm_sq]
      refine le_of_forall_lt fun b₀ hb₀ ↦ ?_
      rcases eq_or_ne b₀ ⊥ with rfl | hb_bot
      · have hq0 : (fun x ↦ (quadSmoothObj c Q x : EReal)) 0 ≠ ⊤ := EReal.coe_ne_top _
        exact bot_lt_iff_ne_bot.mpr (TauCeti.fenchelConjugate_ne_bot
          (innerₗ (EuclideanSpace ℝ (Fin n))) (f := fun x ↦ (quadSmoothObj c Q x : EReal)) hq0 w)
      · set r := b₀.toReal
        have hr : (r : EReal) = b₀ := EReal.coe_toReal hb₀.ne hb_bot
        let t : ℝ := (max r 0 + 1) / ‖d‖ ^ 2
        have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (quadSmoothObj c Q x : EReal)) (t • d) w
        rw [innerₗ_apply_apply, ← EReal.coe_sub] at hle
        have hval : ⟪t • d, w⟫_ℝ - quadSmoothObj c Q (t • d) = max r 0 + 1 := by
          rw [quadSmoothObj_def, map_smul, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, hQd_zero, mul_zero, mul_zero]
          have hzero : (1 / 2 : ℝ) * 0 = 0 := mul_zero _
          have hcd : ⟪c, d⟫_ℝ = ⟪d, c⟫_ℝ := real_inner_comm d c
          rw [hzero, add_zero, hcd,
            show t * ⟪d, w⟫_ℝ - t * ⟪d, c⟫_ℝ = t * ⟪d, w - c⟫_ℝ by
              rw [inner_sub_right]; ring,
            hvd_eq]
          dsimp only [t]
          exact div_mul_cancel₀ _ hd_pos.ne'
        rw [hval] at hle
        refine lt_of_lt_of_le ?_ hle
        rw [← hr, EReal.coe_lt_coe_iff]
        linarith [le_max_left r 0]

/-- Infimal-convolution conjugate formula $(f + g)^* = f^* \mathbin{\square} g^*$ for
`f = quadSmoothObj c Q` and `g = l1RegEReal D`. -/
theorem fenchelConjugate_quadSmoothObj_add_l1Reg {Q D : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    (c w : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal)) w =
      VariationalAnalysis.infConv
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun x ↦ (quadSmoothObj c Q x : EReal)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D)) w := by
  set fStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (fun x ↦ (quadSmoothObj c Q x : EReal))
  set gStar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D)
  refine le_antisymm ?_ ?_
  · rw [VariationalAnalysis.le_infConv_iff]
    intro u
    refine TauCeti.fenchelConjugate_le _ fun x ↦ ?_
    have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (quadSmoothObj c Q z : EReal)) x u
    have h2 := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (l1RegEReal D) x (w - u)
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at h1
    rw [innerₗ_apply_apply, l1RegEReal_apply, ← EReal.coe_sub] at h2
    have hsplit : ⟪x, w⟫_ℝ - (quadSmoothObj c Q x + l1Reg D x) =
        (⟪x, u⟫_ℝ - quadSmoothObj c Q x) + (⟪x, w - u⟫_ℝ - l1Reg D x) := by
      rw [inner_sub_right]; ring
    rw [innerₗ_apply_apply, ← EReal.coe_sub, hsplit, EReal.coe_add]
    exact add_le_add h1 h2
  · rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal)) w) ⊤ with htop | hne_top
    · rw [htop]; exact le_top
    · have hne_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n)))
        (f := fun x ↦ ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal))
        (EReal.coe_ne_top (quadSmoothObj c Q 0 + l1Reg D 0)) w
      set r := (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal)) w).toReal
      have hr : (r : EReal) = _ := EReal.coe_toReal hne_top hne_bot
      have hbdd : ∃ M : ℝ, ∀ x ∈ BoxProjection.extendedBox (fun _ : Fin n ↦ (⊥ : EReal))
          (fun _ : Fin n ↦ (⊤ : EReal)),
          (0 : Matrix (Fin 0) (Fin n) ℝ).toEuclideanLin x = 0 →
          M ≤ quadSmoothObj (c - w) Q x + l1Reg D x := by
        refine ⟨-r, fun x _ _ ↦ ?_⟩
        have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ ((quadSmoothObj c Q z + l1Reg D z : ℝ) : EReal)) x w
        rw [← hr, innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
        rw [quadSmoothObj_def, inner_sub_left, real_inner_comm x w]
        rw [quadSmoothObj_def] at hle
        linarith
      have hfeas0 : IsPrimalFeasible (fun _ : Fin n ↦ (⊥ : EReal)) (fun _ : Fin n ↦ (⊤ : EReal))
          (0 : Matrix (Fin 0) (Fin n) ℝ) 0 := ⟨0, by simp, by simp⟩
      obtain ⟨xStar, y₀, z₀, hkkt⟩ :=
        exists_kkt_of_primalFeasible_of_bddBelow (c - w) hQ hD_psd hD_diag hfeas0 hbdd
      obtain ⟨hs_mem, -, hz_mem⟩ := mem_zeroSet_kktOperator_iff.mp hkkt
      simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple] at hs_mem hz_mem
      rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hz_mem
      have hz₀_zero : z₀ = 0 := by
        have hself := hz_mem.2 (xStar + z₀) (by simp)
        rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg z₀])
      have hy₀_zero : (0 : Matrix (Fin 0) (Fin n) ℝ)ᵀ.toEuclideanLin y₀ = 0 := by simp
      rw [hz₀_zero, hy₀_zero, sub_zero, add_zero] at hs_mem
      set sStar := -(Q.toEuclideanLin xStar + (c - w))
      have hs_char := (mem_subdifferential_l1RegEReal_iff hD_psd hD_diag).mp hs_mem
      have hg_star : gStar sStar = 0 := by
        dsimp only [gStar]
        rw [fenchelConjugate_l1RegEReal hD_psd hD_diag,
          VariationalAnalysis.charIndicator_of_mem (fun i ↦ (hs_char i).1)]
      have hf_star : fStar (w - sStar) ≤
          (((1 / 2 : ℝ) * ⟪xStar, Q.toEuclideanLin xStar⟫_ℝ : ℝ) : EReal) := by
        dsimp only [fStar]
        rw [fenchelConjugate_quadSmoothObj hQ c (w - sStar)]
        refine (iInf_le _ xStar).trans_eq ?_
        have h0 : c + Q.toEuclideanLin xStar - (w - sStar) = 0 := by dsimp [sStar]; abel
        rw [h0, VariationalAnalysis.charIndicator_of_mem (Set.mem_singleton 0), add_zero]
      have hconv_le := VariationalAnalysis.infConv_le_add fStar gStar w (w - sStar)
      rw [sub_sub_cancel, hg_star, add_zero] at hconv_le
      refine (hconv_le.trans hf_star).trans ?_
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun x ↦ ((quadSmoothObj c Q x + l1Reg D x : ℝ) : EReal)) xStar w
      rw [innerₗ_apply_apply, ← EReal.coe_sub] at hfy
      refine le_trans ?_ hfy
      rw [EReal.coe_le_coe_iff, quadSmoothObj_def, l1Reg_eq_sum_diag hD_psd hD_diag]
      have hs_ip : ⟪xStar, sStar⟫_ℝ = ∑ i : Fin n, D i i * |xStar i| := by
        rw [real_inner_comm, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm]; exact (hs_char i).2
      have hw_eq : w = c + Q.toEuclideanLin xStar + sStar := by dsimp [sStar]; abel
      rw [hw_eq, inner_add_right, inner_add_right, real_inner_comm xStar c, hs_ip]
      linarith

/-- **Lagrangian dual derivation**: $\inf_x \ell(x, y, z) = \sup_x d(x, y, z)$ for every
`(y, z)`. -/
theorem iInf_lagrangian_eq_iSup_dualObjective {Q D : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    (⨅ x, lagrangian c Q D l u A b x y z) = ⨆ x, dualObjective c Q D l u A b x y z := by
  refine le_antisymm ?_
    (iSup_le fun x_d ↦ le_iInf fun x_p ↦ dualObjective_le_lagrangian hQ c D l u A b x_d x_p y z)
  obtain ⟨k₀, hk₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr hBox
  have hk_top : VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) k₀ ≠ ⊤ := by
    simp [hk₀]
  set u₁ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
    (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z
  have hu₁_bot : u₁ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hk_top z
  rcases eq_or_ne u₁ ⊤ with hu₁_top | hu₁_top
  · have hbot_all : ∀ x, lagrangian c Q D l u A b x y z = ⊥ := fun x ↦ by
      rw [lagrangian_def]; change _ - u₁ = ⊥; rw [hu₁_top, EReal.sub_top]
    simp_rw [hbot_all, iInf_const]; exact bot_le
  · set s := u₁.toReal
    have hs_eq : (s : EReal) = u₁ := EReal.coe_toReal hu₁_top hu₁_bot
    let c' : EuclideanSpace ℝ (Fin n) := c + z - Aᵀ.toEuclideanLin y
    have hlag_eq (x : EuclideanSpace ℝ (Fin n)) :
        lagrangian c Q D l u A b x y z =
          ((quadSmoothObj c' Q x + l1Reg D x + ⟪b, y⟫_ℝ - s : ℝ) : EReal) := by
      rw [lagrangian_def]; change _ - u₁ = _; rw [← hs_eq, ← EReal.coe_sub]
      congr 1
      have hAy : ⟪y, A.toEuclideanLin x⟫_ℝ = ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ :=
        (real_inner_comm (A.toEuclideanLin x) y).trans
          ((inner_toEuclideanLin_transpose A x y).trans (real_inner_comm (Aᵀ.toEuclideanLin y) x))
      simp only [quadSmoothObj_def, c', inner_sub_left, inner_add_left, inner_sub_right, hAy,
        real_inner_comm y b]
      ring
    by_cases hbdd : ∃ M : ℝ, ∀ x, M ≤ quadSmoothObj c' Q x + l1Reg D x
    · obtain ⟨M, hM⟩ := hbdd
      have hfeas0 : IsPrimalFeasible (fun _ : Fin n ↦ (⊥ : EReal)) (fun _ : Fin n ↦ (⊤ : EReal))
          (0 : Matrix (Fin 0) (Fin n) ℝ) 0 := ⟨0, by simp, by simp⟩
      obtain ⟨xStar, y₀, z₀, hkkt⟩ :=
        exists_kkt_of_primalFeasible_of_bddBelow c' hQ hD_psd hD_diag hfeas0
          ⟨M, fun x _ _ ↦ hM x⟩
      obtain ⟨hw_mem, -, hz_mem⟩ := mem_zeroSet_kktOperator_iff.mp hkkt
      simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple] at hw_mem hz_mem
      rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hz_mem
      have hz₀_zero : z₀ = 0 := by
        have hself := hz_mem.2 (xStar + z₀) (by simp)
        rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hself
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg z₀])
      have hy₀_zero : (0 : Matrix (Fin 0) (Fin n) ℝ)ᵀ.toEuclideanLin y₀ = 0 := by simp
      rw [hz₀_zero, hy₀_zero, sub_zero, add_zero] at hw_mem
      set wStar := Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin xStar - z
      have hw_eq : -(Q.toEuclideanLin xStar + c') = wStar := by dsimp [c', wStar]; abel
      rw [hw_eq] at hw_mem
      have hw_char := (mem_subdifferential_l1RegEReal_iff hD_psd hD_diag).mp hw_mem
      have hmatch : lagrangian c Q D l u A b xStar y z =
          dualObjective c Q D l u A b xStar y z := by
        rw [hlag_eq, dualObjective_def]
        change _ = _ - u₁ - TauCeti.fenchelConjugate _ (l1RegEReal D) wStar
        rw [← hs_eq, fenchelConjugate_l1RegEReal hD_psd hD_diag wStar,
          VariationalAnalysis.charIndicator_of_mem (fun i ↦ (hw_char i).1), sub_zero,
          ← EReal.coe_sub]
        congr 1
        rw [quadSmoothObj_def, l1Reg_eq_sum_diag hD_psd hD_diag]
        have hw_ip : ⟪wStar, xStar⟫_ℝ = ∑ i : Fin n, D i i * |xStar i| := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [RCLike.inner_apply, conj_trivial]; rw [mul_comm]; exact (hw_char i).2
        have hc'_eq : c' = -(Q.toEuclideanLin xStar + wStar) := by dsimp [c', wStar]; abel
        rw [hc'_eq, inner_neg_left, inner_add_left, real_inner_comm (Q.toEuclideanLin xStar) xStar,
          ← hw_ip]
        ring
      have hsup_le : dualObjective c Q D l u A b xStar y z ≤
          ⨆ x, dualObjective c Q D l u A b x y z :=
        le_iSup (fun x ↦ dualObjective c Q D l u A b x y z) xStar
      exact (iInf_le _ xStar).trans (hmatch.trans_le hsup_le)
    · push Not at hbdd
      have hinf_bot : (⨅ x, lagrangian c Q D l u A b x y z) = ⊥ := by
        rw [eq_bot_iff]
        refine le_of_forall_gt fun b₀ hb₀ ↦ ?_
        rcases eq_or_ne b₀ ⊤ with rfl | hb_top
        · exact (iInf_le (fun x ↦ lagrangian c Q D l u A b x y z) 0).trans_lt
            (by rw [hlag_eq 0]; exact EReal.coe_lt_top _)
        · set r := b₀.toReal
          have hr : (r : EReal) = b₀ := EReal.coe_toReal hb_top hb₀.ne'
          obtain ⟨x₁, hx₁⟩ := hbdd (r - ⟪b, y⟫_ℝ + s)
          refine (iInf_le _ x₁).trans_lt ?_
          rw [hlag_eq x₁, ← hr, EReal.coe_lt_coe_iff]
          linarith
      rw [hinf_bot]; exact bot_le

/-- Global dual value identity $\sup_{y, z} \inf_x \ell(x, y, z) = \sup_{x, y, z} d(x, y, z)$. -/
theorem iSup_iInf_lagrangian_eq_iSup_dualObjective {Q D : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (c : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (⨆ y, ⨆ z, ⨅ x, lagrangian c Q D l u A b x y z) =
      ⨆ x, ⨆ y, ⨆ z, dualObjective c Q D l u A b x y z := by
  simp_rw [iInf_lagrangian_eq_iSup_dualObjective hQ hD_psd hD_diag hBox c A b]
  calc (⨆ y, ⨆ z, ⨆ x, dualObjective c Q D l u A b x y z)
      = ⨆ y, ⨆ x, ⨆ z, dualObjective c Q D l u A b x y z :=
        iSup_congr fun y ↦ iSup_comm
    _ = ⨆ x, ⨆ y, ⨆ z, dualObjective c Q D l u A b x y z := iSup_comm

/-- **Feasibility implies KKT attainment**: under positive semidefinite `Q`, positive semidefinite
diagonal `D`, nonempty box `IsExtendedBox l u`, and primal and dual feasibility, the KKT zero set
`zeroSet (kktOperator c Q D l u A b)` is nonempty. -/
theorem nonempty_zeroSet_kktOperator_of_feasible (c : EuclideanSpace ℝ (Fin n))
    {Q D : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hPrimal : IsPrimalFeasible l u A b) (hDual : IsDualFeasible c Q D l u A b) :
    (MonotoneOperator.zeroSet (kktOperator c Q D l u A b)).Nonempty := by
  obtain ⟨x_d, y_d, z_d, hd_bot⟩ := hDual
  have hd_top := dualObjective_ne_top c Q D hBox A b x_d y_d z_d
  set M₀ := (dualObjective c Q D l u A b x_d y_d z_d).toReal
  have hM₀_eq : (M₀ : EReal) = dualObjective c Q D l u A b x_d y_d z_d :=
    EReal.coe_toReal hd_top hd_bot.ne'
  have hBdd : ∃ M : ℝ, ∀ x ∈ BoxProjection.extendedBox l u, A.toEuclideanLin x = b →
      M ≤ quadSmoothObj c Q x + l1Reg D x := by
    refine ⟨M₀, fun x hx_box hx_eq ↦ ?_⟩
    have hwd := dualObjective_le_primalObjective hQ c D l u A b x_d x y_d z_d
    rwa [← hM₀_eq, primalObjective_of_feasible c Q D hx_box hx_eq, EReal.coe_le_coe_iff] at hwd
  obtain ⟨xStar, yStar, zStar, hmem⟩ :=
    exists_kkt_of_primalFeasible_of_bddBelow c hQ hD_psd hD_diag hPrimal hBdd
  exact ⟨mkTriple xStar yStar zStar, hmem⟩

/-- Zero-duality-gap equivalence: `mkTriple x y z` belongs to `zeroSet (kktOperator c Q D l u A b)`
if and only if `dualObjective` and `primalObjective` coincide at `(x, y, z)`. -/
theorem mem_zeroSet_kktOperator_iff_dualObjective_eq_primalObjective
    {Q : Matrix (Fin n) (Fin n) ℝ} (_hQ : Q.PosSemidef)
    (c : EuclideanSpace ℝ (Fin n)) (D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    mkTriple x y z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) ↔
      dualObjective c Q D l u A b x y z = primalObjective c Q D l u A b x := by
  rw [mem_zeroSet_kktOperator_iff]
  simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple]
  set w' := -(Q.toEuclideanLin x + c - Aᵀ.toEuclideanLin y + z)
  have hw'_eq : Aᵀ.toEuclideanLin y - c - Q.toEuclideanLin x - z = w' := by dsimp [w']; abel
  constructor
  · rintro ⟨hw_sub, hx_eq, hz_sub⟩
    have hx_box : x ∈ BoxProjection.extendedBox l u :=
      ((VariationalAnalysis.mem_subdifferential_charIndicator_iff
        (B := innerₗ (EuclideanSpace ℝ (Fin n)))).mp hz_sub).1
    have hfy_K := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin n)))).mp hz_sub
    rw [VariationalAnalysis.charIndicator_of_mem hx_box, zero_add, innerₗ_apply_apply] at hfy_K
    have hfy_g := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
      (innerₗ (EuclideanSpace ℝ (Fin n)))).mp hw_sub
    rw [l1RegEReal_apply, innerₗ_apply_apply] at hfy_g
    have hg_star_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential _ hw_sub
    have hg_topx : l1RegEReal D x ≠ ⊤ := EReal.coe_ne_top (l1Reg D x)
    have hg_star_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n)))
      hg_topx w'
    set t := (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w').toReal
    have ht_eq : (t : EReal) = _ := EReal.coe_toReal hg_star_top hg_star_bot
    rw [← ht_eq, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfy_g
    rw [primalObjective_of_feasible c Q D hx_box hx_eq, dualObjective_def, hw'_eq, hfy_K, ← ht_eq,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff, quadSmoothObj_def, ← hx_eq]
    have hxw' : ⟪x, w'⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ - ⟪c, x⟫_ℝ -
        ⟪x, Q.toEuclideanLin x⟫_ℝ - ⟪x, z⟫_ℝ := by
      rw [← hw'_eq, inner_sub_right, inner_sub_right, inner_sub_right,
        ← inner_toEuclideanLin_transpose, real_inner_comm c x]
    linarith
  · intro heq
    have hp_top : primalObjective c Q D l u A b x < ⊤ :=
      lt_top_iff_ne_top.mpr (heq ▸ dualObjective_ne_top c Q D hBox A b x y z)
    obtain ⟨hx_box, hx_eq⟩ := primalObjective_lt_top_iff.mp hp_top
    have hd_bot : ⊥ < dualObjective c Q D l u A b x y z :=
      bot_lt_iff_ne_bot.mpr (heq.symm ▸ primalObjective_ne_bot c Q D l u A b x)
    obtain ⟨k₀, hk₀⟩ := BoxProjection.nonempty_extendedBox_iff.mpr hBox
    have hk_top : VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u) k₀ ≠ ⊤ := by
      simp [hk₀]
    set u₁ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) z
    set u₂ := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) w'
    have hu₁_bot : u₁ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hk_top z
    have hg_top0 : l1RegEReal D 0 ≠ ⊤ := EReal.coe_ne_top (l1Reg D 0)
    have hu₂_bot : u₂ ≠ ⊥ := TauCeti.fenchelConjugate_ne_bot _ hg_top0 w'
    have hu₁_top : u₁ ≠ ⊤ := fun ht ↦ by
      rw [dualObjective_def, hw'_eq] at hd_bot
      change ⊥ < _ - u₁ - u₂ at hd_bot
      rw [ht, EReal.sub_top] at hd_bot
      cases hu₂' : u₂ with
      | bot => exact hu₂_bot hu₂'
      | coe r => rw [hu₂'] at hd_bot; simp [sub_eq_add_neg] at hd_bot
      | top => rw [hu₂'] at hd_bot; simp [sub_eq_add_neg] at hd_bot
    have hu₂_top : u₂ ≠ ⊤ := fun ht ↦ by
      rw [dualObjective_def, hw'_eq] at hd_bot
      change ⊥ < _ - u₁ - u₂ at hd_bot
      have hs := EReal.coe_toReal hu₁_top hu₁_bot
      rw [← hs, ← EReal.coe_sub, ht, EReal.sub_top] at hd_bot
      exact lt_irrefl ⊥ hd_bot
    set r₁ := u₁.toReal
    set r₂ := u₂.toReal
    have hr₁ : (r₁ : EReal) = u₁ := EReal.coe_toReal hu₁_top hu₁_bot
    have hr₂ : (r₂ : EReal) = u₂ := EReal.coe_toReal hu₂_top hu₂_bot
    have hfy1 : ⟪x, z⟫_ℝ ≤ r₁ := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) x z
      rw [VariationalAnalysis.charIndicator_of_mem hx_box, sub_zero, innerₗ_apply_apply] at h
      have h' : ((⟪x, z⟫_ℝ : ℝ) : EReal) ≤ u₁ := h
      rwa [← hr₁, EReal.coe_le_coe_iff] at h'
    have hfy2 : ⟪x, w'⟫_ℝ - l1Reg D x ≤ r₂ := by
      have h := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (l1RegEReal D) x w'
      rw [l1RegEReal_apply, innerₗ_apply_apply, ← EReal.coe_sub] at h
      have h' : (((⟪x, w'⟫_ℝ - l1Reg D x : ℝ) : EReal)) ≤ u₂ := h
      rwa [← hr₂, EReal.coe_le_coe_iff] at h'
    rw [primalObjective_of_feasible c Q D hx_box hx_eq, dualObjective_def, hw'_eq] at heq
    change ((_ : ℝ) : EReal) - u₁ - u₂ = _ at heq
    rw [← hr₁, ← hr₂, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
      quadSmoothObj_def, ← hx_eq] at heq
    have hxw' : ⟪x, w'⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ - ⟪c, x⟫_ℝ -
        ⟪x, Q.toEuclideanLin x⟫_ℝ - ⟪x, z⟫_ℝ := by
      rw [← hw'_eq, inner_sub_right, inner_sub_right, inner_sub_right,
        ← inner_toEuclideanLin_transpose, real_inner_comm c x]
    have heq_r₁ : r₁ = ⟪x, z⟫_ℝ := by linarith
    have heq_r₂ : l1Reg D x + r₂ = ⟪x, w'⟫_ℝ := by linarith
    refine ⟨?_, hx_eq, ?_⟩
    · rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, l1RegEReal_apply,
        innerₗ_apply_apply]
      change (l1Reg D x : EReal) + u₂ = _
      rw [← hr₂, ← EReal.coe_add, heq_r₂]
    · rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
        VariationalAnalysis.charIndicator_of_mem hx_box, zero_add, innerₗ_apply_apply]
      change u₁ = _
      rw [← hr₁, heq_r₁]

/-- Exact equivalence between `mkTriple x y z ∈ zeroSet (kktOperator c Q D l u A b)` and joint
primal-dual optimality with zero duality gap. -/
theorem mem_zeroSet_kktOperator_iff_primal_dual_opt {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : EuclideanSpace ℝ (Fin n)) (D : Matrix (Fin n) (Fin n) ℝ)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    mkTriple x y z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) ↔
      IsMinOn (primalObjective c Q D l u A b) Set.univ x ∧
      IsMaxOn (fun p : PrimalDualTriple n m ↦
        dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p))
        Set.univ (mkTriple x y z) ∧
      dualObjective c Q D l u A b x y z = primalObjective c Q D l u A b x := by
  rw [mem_zeroSet_kktOperator_iff_dualObjective_eq_primalObjective hQ c D hBox A b x y z]
  refine ⟨fun heq ↦ ⟨isMinOn_univ_iff.mpr fun x' ↦ ?_, isMaxOn_univ_iff.mpr fun p ↦ ?_, heq⟩,
    fun ⟨_, _, heq⟩ ↦ heq⟩
  · rw [← heq]; exact dualObjective_le_primalObjective hQ c D l u A b x x' y z
  · simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple, heq]
    exact dualObjective_le_primalObjective hQ c D l u A b (tripleX p) x (tripleY p) (tripleZ p)

/-- **Strong Duality from Primal and Dual Feasibility**: under positive semidefinite `Q`, positive
semidefinite diagonal `D`, nonempty box `IsExtendedBox l u`, and primal and dual feasibility, the
primal infimum equals the dual supremum as a finite real number and is attained by a primal-dual
KKT triple. -/
theorem strong_duality_of_feasible (c : EuclideanSpace ℝ (Fin n))
    {Q D : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    (hPrimal : IsPrimalFeasible l u A b) (hDual : IsDualFeasible c Q D l u A b) :
    ∃ x y z,
      mkTriple x y z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) ∧
      IsMinOn (primalObjective c Q D l u A b) Set.univ x ∧
      IsMaxOn (fun p : PrimalDualTriple n m ↦
        dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p))
        Set.univ (mkTriple x y z) ∧
      (⨆ x', ⨆ y', ⨆ z', dualObjective c Q D l u A b x' y' z') =
        ⨅ x', primalObjective c Q D l u A b x' := by
  obtain ⟨pStar, hpStar⟩ :=
    nonempty_zeroSet_kktOperator_of_feasible c hQ hD_psd hD_diag hBox hPrimal hDual
  set x := tripleX pStar; set y := tripleY pStar; set z := tripleZ pStar
  have hp_eta : mkTriple x y z = pStar := mkTriple_eta pStar
  rw [← hp_eta] at hpStar
  obtain ⟨hmin, hmax, heq⟩ :=
    (mem_zeroSet_kktOperator_iff_primal_dual_opt hQ c D hBox A b x y z).mp hpStar
  have hsup_eq : (⨆ x', ⨆ y', ⨆ z', dualObjective c Q D l u A b x' y' z') =
      dualObjective c Q D l u A b x y z :=
    le_antisymm (iSup_le fun x' ↦ iSup_le fun y' ↦ iSup_le fun z' ↦ by
      simpa using isMaxOn_univ_iff.mp hmax (mkTriple x' y' z'))
      (le_iSup_of_le x (le_iSup_of_le y (le_iSup _ z)))
  have hinf_eq : (⨅ x', primalObjective c Q D l u A b x') = primalObjective c Q D l u A b x :=
    le_antisymm (iInf_le _ x) (le_iInf fun x' ↦ isMinOn_univ_iff.mp hmin x')
  exact ⟨x, y, z, hpStar, hmin, hmax, by rw [hsup_eq, hinf_eq, heq]⟩

/-- **Proximal optimality characterization**: `mkTriple x y z` belongs to
`zeroSet (kktOperator c Q D l u A b)` if and only if
`x = softThreshold D 1 (x - c - Q x + Aᵀ y - z)`, `A x = b`, and
`x = extendedEuclideanBoxProj l u (x + z)`. -/
theorem mem_zeroSet_kktOperator_iff_proximal_opt (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    mkTriple x y z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) ↔
      x = softThreshold D 1 (x - c - Q.toEuclideanLin x + Aᵀ.toEuclideanLin y - z) ∧
      A.toEuclideanLin x = b ∧
      x = BoxProjection.extendedEuclideanBoxProj l u (x + z) := by
  rw [mem_zeroSet_kktOperator_iff]
  simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple]
  have h1 : -(Q.toEuclideanLin x + c - Aᵀ.toEuclideanLin y + z) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) x ↔
      x = softThreshold D 1 (x - c - Q.toEuclideanLin x + Aᵀ.toEuclideanLin y - z) := by
    rw [eq_softThreshold_iff_mem_subdifferential hD_psd hD_diag zero_lt_one, div_one, one_smul]
    have hsub : x - c - Q.toEuclideanLin x + Aᵀ.toEuclideanLin y - z - x =
        -(Q.toEuclideanLin x + c - Aᵀ.toEuclideanLin y + z) := by abel
    rw [hsub]
  have h3 : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) x ↔
      x = BoxProjection.extendedEuclideanBoxProj l u (x + z) := by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff,
      BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection hBox (x + z),
      GameTheory.eq_hilbertProjection_iff (BoxProjection.nonempty_extendedBox_iff.mpr hBox)
        (BoxProjection.isComplete_extendedBox l u) (BoxProjection.convex_extendedBox l u)]
    refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
    rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_comm]
  rw [h1, h3]

/-- Relative residual termination predicate `(A.2)` for the primal-dual proximal method of
multipliers at tolerance `ε`, using Euclidean `ℓ₂` residual numerators and `ℓ_∞` (`ofLp`)
denominator norms. -/
noncomputable def pdpmmTerminationCriterion (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖x - softThreshold D 1 (x - c - Q.toEuclideanLin x + Aᵀ.toEuclideanLin y - z)‖ /
      (1 + ‖c.ofLp‖) ≤ ε ∧
    ‖A.toEuclideanLin x - b‖ / (1 + ‖b.ofLp‖) ≤ ε ∧
    ‖x - BoxProjection.extendedEuclideanBoxProj l u (x + z)‖ / (1 + ‖x.ofLp‖ + ‖z.ofLp‖) ≤ ε

theorem pdpmmTerminationCriterion_def (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    pdpmmTerminationCriterion c Q D l u A b ε x y z =
      (‖x - softThreshold D 1 (x - c - Q.toEuclideanLin x + Aᵀ.toEuclideanLin y - z)‖ /
          (1 + ‖c.ofLp‖) ≤ ε ∧
        ‖A.toEuclideanLin x - b‖ / (1 + ‖b.ofLp‖) ≤ ε ∧
        ‖x - BoxProjection.extendedEuclideanBoxProj l u (x + z)‖ /
          (1 + ‖x.ofLp‖ + ‖z.ofLp‖) ≤ ε) := rfl

private lemma norm_sub_div_le_zero_iff {F : Type*} [NormedAddCommGroup F] (v w : F) {d : ℝ}
    (hd : 0 < d) : ‖v - w‖ / d ≤ 0 ↔ v = w := by
  rw [div_le_iff₀ hd, zero_mul, norm_le_zero_iff, sub_eq_zero]

/-- At tolerance `ε = 0`, `pdpmmTerminationCriterion` holds if and only if `(x, y, z)` lies in
`zeroSet (kktOperator c Q D l u A b)`. -/
theorem pdpmmTerminationCriterion_zero_iff_mem_zeroSet (c : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) {D : Matrix (Fin n) (Fin n) ℝ}
    (hD_psd : D.PosSemidef) (hD_diag : D.IsDiag)
    {l u : Fin n → EReal} (hBox : BoxProjection.IsExtendedBox l u)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    pdpmmTerminationCriterion c Q D l u A b 0 x y z ↔
      mkTriple x y z ∈ MonotoneOperator.zeroSet (kktOperator c Q D l u A b) := by
  rw [pdpmmTerminationCriterion_def,
    mem_zeroSet_kktOperator_iff_proximal_opt c Q hD_psd hD_diag hBox A b x y z,
    norm_sub_div_le_zero_iff _ _ (by positivity : 0 < 1 + ‖c.ofLp‖),
    norm_sub_div_le_zero_iff _ _ (by positivity : 0 < 1 + ‖b.ofLp‖),
    norm_sub_div_le_zero_iff _ _ (by positivity : 0 < 1 + ‖x.ofLp‖ + ‖z.ofLp‖)]

end KKTOperatorAndStrongDuality

/-! ### Source Discrepancy Counterexamples on a Genuine Feasible Instance -/

section ErrataCounterexamples

/-- The literally printed swapped-slot operator assigning `v' ∈ Q x + c - Aᵀ y + z + ∂g(x)` to
the second slot and `u' = A x - b` to the first slot when `m = n`. -/
def literalSwappedKKTOperator {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (p : PrimalDualTriple n n) : Set (PrimalDualTriple n n) :=
  {q | tripleY q -
          (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (l1RegEReal D) (tripleX p) ∧
      tripleX q = A.toEuclideanLin (tripleX p) - b ∧
      tripleZ q + tripleX p ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
            (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)))
          (tripleZ p)}

theorem literalSwappedKKTOperator_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q D : Matrix (Fin n) (Fin n) ℝ) (l u : Fin n → EReal)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
    (p : PrimalDualTriple n n) :
    literalSwappedKKTOperator c Q D l u A b p =
      {q | tripleY q -
            (Q.toEuclideanLin (tripleX p) + c - Aᵀ.toEuclideanLin (tripleY p) + tripleZ p) ∈
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (l1RegEReal D) (tripleX p) ∧
          tripleX q = A.toEuclideanLin (tripleX p) - b ∧
          tripleZ q + tripleX p ∈
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
              (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
                (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)))
              (tripleZ p)} := rfl

/-- Genuine feasible 1D counterexample (`n = 1`, `m = 1`, `Q = 1`, `A = 1`, `b = 0`, `c = 0`,
`D = 0`, `K = [-2, 2]`) satisfying all standing assumptions (`m ≤ n`, `Q ⪰ 0`, `D ⪰ 0` diagonal,
`IsExtendedBox`, `IsPrimalFeasible`, `IsDualFeasible`) with unique KKT solution `(0, 0, 0)`:
`dualObjective` is maximized at `(0, 0, 0)` (value `0`), fails minimization at `(0, 0, 0)`, and is
unbounded below along dual-feasible points. -/
theorem erratum_dualObjective_not_min_and_unbounded_below :
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let l : Fin 1 → EReal := fun _ ↦ (-2 : ℝ)
    let u : Fin 1 → EReal := fun _ ↦ (2 : ℝ)
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    (1 ≤ 1) ∧ Q.PosSemidef ∧ D.PosSemidef ∧ D.IsDiag ∧ BoxProjection.IsExtendedBox l u ∧
      IsPrimalFeasible l u A b ∧ IsDualFeasible c Q D l u A b ∧
      MonotoneOperator.zeroSet (kktOperator c Q D l u A b) = {mkTriple 0 0 0} ∧
      ¬ IsMinOn (fun p : PrimalDualTriple 1 1 ↦
          dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p))
        Set.univ (mkTriple 0 0 0) ∧
      ∀ B : ℝ, ∃ x y z, ⊥ < dualObjective c Q D l u A b x y z ∧
        dualObjective c Q D l u A b x y z < (B : EReal) := by
  intro c Q D l u A b
  have hQ : Q.PosSemidef := by
    refine ⟨Matrix.isHermitian_one, fun x ↦ ?_⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Q i j * xj) =
        x.sum fun i xi ↦ xi * xi := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.sum_eq_single i]
      · simp [Q]
      · intro j _ hji; simp [Q, hji.symm]
      · intro hx0; simp [hx0]
    rw [hsum]
    exact Finsupp.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hD_psd : D.PosSemidef := by
    refine ⟨Matrix.isHermitian_zero, fun x ↦ ?_⟩
    simp [D]
  have hD_diag : D.IsDiag := Matrix.isDiag_zero
  have hBox : BoxProjection.IsExtendedBox l u := fun _ ↦
    ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have h0_box : (0 : EuclideanSpace ℝ (Fin 1)) ∈ BoxProjection.extendedBox l u := fun _ ↦ by
    simp [l, u]
  have hPrimal : IsPrimalFeasible l u A b := ⟨0, h0_box, by simp [A, b]⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [e₀, EuclideanSpace.single, PiLp.single_apply]
  have hQ_eq (v : EuclideanSpace ℝ (Fin 1)) : Q.toEuclideanLin v = v := by
    ext i; simp [Q]
  have hAT_eq (v : EuclideanSpace ℝ (Fin 1)) : Aᵀ.toEuclideanLin v = v := by
    ext i; simp [A]
  have hA_eq (v : EuclideanSpace ℝ (Fin 1)) : A.toEuclideanLin v = v := by
    ext i; simp [A]
  have hsupp0 : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u)) 0 = 0 := by
    rw [VariationalAnalysis.fenchelConjugate_charIndicator,
      VariationalAnalysis.supportFun_zero_right _ ⟨0, h0_box⟩]
  have hray (t : ℝ) : dualObjective c Q D l u A b (t • e₀) (t • e₀) 0 =
      ((-(1 / 2 : ℝ) * t ^ 2 : ℝ) : EReal) := by
    rw [dualObjective_def, hQ_eq, hAT_eq, hsupp0, fenchelConjugate_l1RegEReal hD_psd hD_diag]
    have hrem : t • e₀ - c - t • e₀ - 0 = 0 := by simp [c]
    rw [hrem, VariationalAnalysis.charIndicator_of_mem (by simp [D]), sub_zero, sub_zero]
    congr 1
    simp only [b, inner_zero_left, zero_sub, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, he₀_norm, mul_one]
    ring
  have hDual : IsDualFeasible c Q D l u A b := by
    refine ⟨0, 0, 0, ?_⟩
    have h0 := hray 0
    rw [zero_smul] at h0
    rw [h0]
    exact EReal.bot_lt_coe _
  have huniq : MonotoneOperator.zeroSet (kktOperator c Q D l u A b) = {mkTriple 0 0 0} := by
    ext p
    rw [Set.mem_singleton_iff, ← mkTriple_eta p,
      mem_zeroSet_kktOperator_iff_proximal_opt c Q hD_psd hD_diag hBox A b]
    simp only [mkTriple_inj, hA_eq, hQ_eq, hAT_eq, b, c]
    constructor
    · rintro ⟨h1, hx0, h3⟩
      rw [hx0, sub_zero] at h1
      rw [hx0, zero_add] at h3
      have hz0 : tripleZ p = 0 := by
        ext i; fin_cases i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h3
        simp only [PiLp.zero_apply, BoxProjection.extendedEuclideanBoxProj_apply, l, u,
          BoxProjection.extendedScalarBoxProj_coe_coe] at hi
        set z0 := tripleZ p 0
        rcases le_or_gt z0 2 with hle2 | hgt2
        · rcases le_or_gt z0 (-2) with hlem2 | hgtm2
          · rw [min_eq_left hle2, max_eq_right hlem2] at hi; norm_num at hi
          · rw [min_eq_left hle2, max_eq_left hgtm2.le] at hi; exact hi.symm
        · rw [min_eq_right hgt2.le, max_eq_left (by norm_num)] at hi; norm_num at hi
      rw [hz0, sub_zero] at h1
      have hy0 : tripleY p = 0 := by
        ext i; fin_cases i
        have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h1
        simp only [PiLp.zero_apply, softThreshold_apply, D, Matrix.zero_apply, mul_zero,
          sub_zero, zero_add] at hi
        set y0 := tripleY p 0
        rw [max_eq_left (abs_nonneg y0)] at hi
        change 0 = |y0| * Real.sign y0 at hi
        rcases lt_trichotomy y0 0 with hn | hz | hp
        · rw [Real.sign_of_neg hn, abs_of_neg hn] at hi; linarith
        · exact hz
        · rw [Real.sign_of_pos hp, abs_of_pos hp] at hi; linarith
      exact ⟨hx0, hy0, hz0⟩
    · rintro ⟨hx0, hy0, hz0⟩
      rw [hx0, hy0, hz0]
      refine ⟨?_, rfl, ?_⟩
      · ext i; simp [softThreshold_apply, D]
      · simpa using (BoxProjection.extendedEuclideanBoxProj_eq_self h0_box).symm
  have hnot_min : ¬ IsMinOn (fun p : PrimalDualTriple 1 1 ↦
      dualObjective c Q D l u A b (tripleX p) (tripleY p) (tripleZ p))
      Set.univ (mkTriple 0 0 0) := by
    intro hmin
    have hle := isMinOn_univ_iff.mp hmin (mkTriple ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) 0)
    simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple] at hle
    have h0 : dualObjective c Q D l u A b 0 0 0 = ((0 : ℝ) : EReal) := by
      have h0' := hray 0
      rw [zero_smul] at h0'
      simpa using h0'
    have h2 : dualObjective c Q D l u A b ((2 : ℝ) • e₀) ((2 : ℝ) • e₀) 0 = ((-2 : ℝ) : EReal) := by
      have h2' := hray 2
      norm_num at h2'
      exact h2'
    rw [h0, h2, EReal.coe_le_coe_iff] at hle
    norm_num at hle
  refine ⟨le_rfl, hQ, hD_psd, hD_diag, hBox, hPrimal, hDual, huniq, hnot_min, fun B ↦ ?_⟩
  let t : ℝ := |B| + 2
  refine ⟨t • e₀, t • e₀, 0, ?_, ?_⟩
  · rw [hray t]; exact EReal.bot_lt_coe _
  · rw [hray t, EReal.coe_lt_coe_iff]
    have hB : -|B| ≤ B := neg_abs_le B
    dsimp only [t]
    nlinarith [abs_nonneg B]

/-- On the same genuine feasible 1D instance (`n = 1`, `m = 1`, `Q = 1`, `A = 1`, `b = 0`, `c = 0`,
`D = 0`, `K = [-2, 2]`), the literally swapped operator `literalSwappedKKTOperator` is NOT
monotone (`¬ MonotoneOperator.IsSetMonotone`), whereas `kktOperator` is maximally monotone. -/
theorem erratum_literalSwappedKKTOperator_not_monotone :
    let c : EuclideanSpace ℝ (Fin 1) := 0
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let l : Fin 1 → EReal := fun _ ↦ (-2 : ℝ)
    let u : Fin 1 → EReal := fun _ ↦ (2 : ℝ)
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := 0
    MonotoneOperator.IsMaximalMonotone (kktOperator c Q D l u A b) ∧
      ¬ MonotoneOperator.IsSetMonotone (literalSwappedKKTOperator c Q D l u A b) := by
  intro c Q D l u A b
  have hQ : Q.PosSemidef := by
    refine ⟨Matrix.isHermitian_one, fun x ↦ ?_⟩
    have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * Q i j * xj) =
        x.sum fun i xi ↦ xi * xi := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.sum_eq_single i]
      · simp [Q]
      · intro j _ hji; simp [Q, hji.symm]
      · intro hx0; simp [hx0]
    rw [hsum]
    exact Finsupp.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hD_psd : D.PosSemidef := by
    refine ⟨Matrix.isHermitian_zero, fun x ↦ ?_⟩
    simp [D]
  have hBox : BoxProjection.IsExtendedBox l u := fun _ ↦
    ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  refine ⟨isMaximalMonotone_kktOperator c hQ D hBox A b, fun hmono ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_sq : ⟪e₀, e₀⟫_ℝ = 1 := by
    simp [e₀, EuclideanSpace.single]
  have h0_sub_g : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1))) (l1RegEReal D) 0 := by
    rw [mem_subdifferential_l1RegEReal_iff hD_psd Matrix.isDiag_zero]
    intro i; simp [D]
  have h0_sub_K : (0 : EuclideanSpace ℝ (Fin 1)) + 0 ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (VariationalAnalysis.charIndicator (BoxProjection.extendedBox l u))) 0 := by
    rw [mem_subdifferential_fenchelConjugate_extendedBox_iff, zero_add,
      VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨fun _ ↦ by simp [l, u], fun _ _ ↦ by simp⟩
  have hmem0 : (0 : PrimalDualTriple 1 1) ∈ literalSwappedKKTOperator c Q D l u A b 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [c, Q, A] using h0_sub_g
    · simp [A, b]
    · simpa using h0_sub_K
  have hmem1 : mkTriple 0 (-e₀) 0 ∈
      literalSwappedKKTOperator c Q D l u A b (mkTriple 0 e₀ 0) := by
    refine ⟨?_, ?_, ?_⟩
    · have hAT : Aᵀ.toEuclideanLin e₀ = e₀ := by ext i; simp [A]
      simpa [c, Q, hAT] using h0_sub_g
    · simp [A, b]
    · simpa using h0_sub_K
  have hineq := hmono hmem1 hmem0
  rw [sub_zero, sub_zero, inner_primalDualTriple] at hineq
  simp only [tripleX_mkTriple, tripleY_mkTriple, tripleZ_mkTriple, inner_zero_left, zero_add,
    add_zero, inner_neg_right, he₀_sq] at hineq
  linarith

end ErrataCounterexamples

end Papers.arxiv_2201_10211
