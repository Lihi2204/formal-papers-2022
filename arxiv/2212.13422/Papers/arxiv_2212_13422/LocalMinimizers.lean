module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Lämmel, Vladimir Shikhman,
   "Global aspects of the continuous reformulation for cardinality-constrained optimization
   problems", arXiv:2212.13422, https://arxiv.org/abs/2212.13422. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13422.Correspondence

/-!
# Vanishing T-Index at Local Minimizers and Corollary 1

Formalization of vanishing T-index at nondegenerate local minimizers of
$\mathcal{R}(c, \varepsilon)$ (including $a_{00}(\bar x, \bar y) = \emptyset$, $BI = 0$,
$QI = 0$, and $TI = 0$) and Corollary 1 (exact one-to-one correspondence of nondegenerate local
minimizers between CCOP and $\mathcal{R}(c, \varepsilon)$) from Section 3 of Lämmel and Shikhman
("Global aspects of the continuous reformulation for cardinality-constrained optimization problems",
arXiv:2212.13422), all proved in Lean with standard axioms.

## Main declarations

- **Local-minimizer T-index vanishing**:
  `CCOP.IsNondegenerateTStatAt.a00_eq_empty_of_isLocalMinOn`,
  `CCOP.IsNondegenerateTStatAt.biactiveIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateTStatAt.regQuadraticIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateTStatAt.tIndex_eq_zero_of_isLocalMinOn`.
- **Corollary 1 (local minimizer correspondence)**:
  `CCOP.IsNondegenerateMStat.existsUnique_isLocalMinOn_reg`,
  `CCOP.IsNondegenerateTStat.isNondegenerateMStat_isLocalMinOn_of_isLocalMinOn`.

## Source correspondence

- Section 3 (Corollary 1, ):
  `CCOP.IsNondegenerateTStatAt.a00_eq_empty_of_isLocalMinOn`,
  `CCOP.IsNondegenerateTStatAt.biactiveIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateTStatAt.regQuadraticIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateTStatAt.tIndex_eq_zero_of_isLocalMinOn`,
  `CCOP.IsNondegenerateMStat.existsUnique_isLocalMinOn_reg`,
  `CCOP.IsNondegenerateTStat.isNondegenerateMStat_isLocalMinOn_of_isLocalMinOn`.

## Formalization Notes

None.
-/

public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2212_13422

/-! ### 1. Vanishing T-Index at Nondegenerate Local Minimizers and Corollary 1 -/

namespace CCOP
section LocalMinAndCorollaryOne
variable {n : ℕ} {P Q : Type*} [Fintype P] [Fintype Q]

omit [Fintype P] [Fintype Q] in
private lemma toDual_pairVec_grad (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.toDual ℝ (PairSpace n) (pairVec (∇ φ x) 0) =
      fderiv ℝ (fun z ↦ φ (fstVec z)) (pairVec x y) := by
  ext w
  rw [InnerProductSpace.toDual_apply_apply, ← pairVec_fstVec_sndVec w, inner_pairVec,
    inner_zero_left, add_zero, show (fun z : PairSpace n ↦ φ (fstVec z)) = φ ∘ fstVec from rfl,
    fderiv_comp_fstVec, ContinuousLinearMap.comp_apply, fstVecL_apply, fstVec_pairVec,
    fstVec_pairVec, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]

omit [Fintype P] [Fintype Q] in
private lemma fderiv_upper_con (eps : ℝ) (i : Fin n) (z : PairSpace n) :
    fderiv ℝ (fun w : PairSpace n ↦ (1 + eps) - sndVec w i) z =
      -InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) z := by
    rw [← fderiv_snd_apply i z]
    exact ((contDiff_sndVec_apply n 1 i).differentiable one_ne_zero z).hasFDerivAt
  exact (HasFDerivAt.const_sub h1 (1 + eps)).fderiv

omit [Fintype P] [Fintype Q] in
private lemma fderiv_sum_con (a : ℝ) (z : PairSpace n) :
    fderiv ℝ (fun w : PairSpace n ↦ (∑ i : Fin n, sndVec w i) - a) z =
      InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := by
  have h1 : HasFDerivAt (fun w : PairSpace n ↦ ∑ i : Fin n, sndVec w i)
      (InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n))) z := by
    rw [← fderiv_sum_sndVec z]
    exact ((contDiff_sum_sndVec n 1).differentiable one_ne_zero z).hasFDerivAt
  exact (h1.sub_const a).fderiv

private noncomputable def regBranchNLPSub (C : CCOP n P Q) (c : EuclideanSpace ℝ (Fin n))
    (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n) :
    Optimization.NonlinearProgram (PairSpace n)
      (P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ upperSet eps yBar} ⊕
        {u : Unit // u ∈ C.sumActSet yBar} ⊕
        {i : Fin n // i ∈ (a01 xBar yBar ∪ a00 xBar yBar).erase i₀} ⊕
        {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar}) Empty where
  obj := C.regObj c
  eqCon := Sum.elim (fun p z ↦ C.h p (fstVec z))
    (Sum.elim (fun q z ↦ C.g q.1 (fstVec z))
      (Sum.elim (fun i z ↦ (1 + eps) - sndVec z i.1)
        (Sum.elim (fun _ z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)))
          (Sum.elim (fun i z ↦ fstVec z i.1) (fun i z ↦ sndVec z i.1)))))
  ineqCon := isEmptyElim

private def regBranchSubIncl (C : CCOP n P Q) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n) :
    (P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ upperSet eps yBar} ⊕
      {u : Unit // u ∈ C.sumActSet yBar} ⊕
      {i : Fin n // i ∈ (a01 xBar yBar ∪ a00 xBar yBar).erase i₀} ⊕
      {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar}) →
    (P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ upperSet eps yBar} ⊕
      {u : Unit // u ∈ C.sumActSet yBar} ⊕
      {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar} ⊕
      {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar})
  | Sum.inl p => Sum.inl p
  | Sum.inr (Sum.inl q) => Sum.inr (Sum.inl q)
  | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl u))) => Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i.1, Finset.mem_of_mem_erase i.2⟩))))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))

omit [Fintype P] in
private lemma regBranchSubIncl_injective (C : CCOP n P Q) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n) :
    Function.Injective (regBranchSubIncl C eps xBar yBar i₀) := by
  rintro (p₁ | q₁ | i₁ | u₁ | i₁ | i₁) (p₂ | q₂ | i₂ | u₂ | i₂ | i₂) heq <;>
    (simp only [regBranchSubIncl, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at heq;
      try contradiction)
  · subst heq; rfl
  · subst heq; rfl
  · subst heq; rfl
  · subst heq; rfl
  · have h : i₁ = i₂ := Subtype.ext (heq : i₁.1 = i₂.1); subst h; rfl
  · subst heq; rfl

omit [Fintype P] in
private lemma regBranchNLPSub_hasLICQ {C : CCOP n P Q} {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hlicq : C.HasMPOCLICQ eps xBar yBar) (i₀ : Fin n) :
    (regBranchNLPSub C c eps xBar yBar i₀).HasLICQ (pairVec xBar yBar) := by
  have hbranch := (C.hasMPOCLICQ_iff_nonlinearProgram_hasLICQ c eps xBar yBar).2 hlicq
  rw [Optimization.NonlinearProgram.hasLICQ_iff] at hbranch ⊢
  let incl := Sum.map (regBranchSubIncl C eps xBar yBar i₀)
    (fun j : {j : Empty //
        (regBranchNLPSub C c eps xBar yBar i₀).ineqCon j (pairVec xBar yBar) = 0} ↦
      (⟨j.1, j.2⟩ :
        {j : Empty // (C.regBranchNLP c eps xBar yBar).ineqCon j (pairVec xBar yBar) = 0}))
  have hinj : Function.Injective incl :=
    (regBranchSubIncl_injective C eps xBar yBar i₀).sumMap fun j₁ _ _ ↦ isEmptyElim j₁.1
  rw [show Sum.elim
        (fun k ↦ fderiv ℝ ((regBranchNLPSub C c eps xBar yBar i₀).eqCon k) (pairVec xBar yBar))
        (fun j : {j : Empty //
            (regBranchNLPSub C c eps xBar yBar i₀).ineqCon j (pairVec xBar yBar) = 0} ↦
          fderiv ℝ ((regBranchNLPSub C c eps xBar yBar i₀).ineqCon j.1) (pairVec xBar yBar)) =
      (Sum.elim (fun k ↦ fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon k) (pairVec xBar yBar))
        (fun j : {j : Empty //
            (C.regBranchNLP c eps xBar yBar).ineqCon j (pairVec xBar yBar) = 0} ↦
          fderiv ℝ ((C.regBranchNLP c eps xBar yBar).ineqCon j.1) (pairVec xBar yBar))) ∘
        incl from by
    funext k; rcases k with (p | q | i | u | i | i) | j <;>
      first | exact isEmptyElim j.1 | rfl]
  exact hbranch.comp incl hinj

omit [Fintype P] in
private lemma eventually_reg_feasible_of_active_eq {C : CCOP n P Q} {eps : ℝ}
    {xBar yBar : EuclideanSpace ℝ (Fin n)} (hf : C.IsRegFeasible eps xBar yBar)
    (hcont : ∀ q, ContinuousAt (C.g q) xBar) :
    ∀ᶠ z in 𝓝 (pairVec xBar yBar),
      (∀ p, C.h p (fstVec z) = 0) →
      (∀ q ∈ C.activeIneq xBar, C.g q (fstVec z) = 0) →
      (∀ i ∈ upperSet eps yBar, (1 + eps) - sndVec z i = 0) →
      (∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ) →
        (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)) = 0) →
      (∀ i : Fin n, fstVec z i * sndVec z i = 0) →
      (∀ i ∈ a10 xBar yBar ∪ a00 xBar yBar, sndVec z i = 0) →
      z ∈ C.regFeasibleSet eps := by
  have hg : ∀ᶠ z in 𝓝 (pairVec xBar yBar),
      ∀ q : Q, q ∉ C.activeIneq xBar → 0 < C.g q (fstVec z) :=
    Filter.eventually_all.2 fun q ↦ by
      by_cases hq : q ∈ C.activeIneq xBar
      · exact Eventually.of_forall fun _ hnot ↦ absurd hq hnot
      · have hpos : 0 < C.g q xBar :=
          lt_of_le_of_ne (hf.g_nonneg q) (Ne.symm ((C.mem_activeIneq_iff).not.1 hq))
        exact (((hcont q).comp (fstVecL n).continuous.continuousAt).eventually
          (Ioi_mem_nhds hpos)).mono fun _ hy _ ↦ hy
  have hsum : ∀ᶠ z in 𝓝 (pairVec xBar yBar),
      ∑ i : Fin n, yBar i ≠ (n : ℝ) - (C.s : ℝ) →
        (n : ℝ) - (C.s : ℝ) < ∑ i : Fin n, sndVec z i := by
    by_cases hact : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)
    · exact Eventually.of_forall fun _ hne ↦ absurd hact hne
    · have hgt : (n : ℝ) - (C.s : ℝ) < ∑ i : Fin n, yBar i :=
        lt_of_le_of_ne hf.sum_ge (Ne.symm hact)
      exact ((contDiff_sum_sndVec n 1).continuous.continuousAt.eventually
        (Ioi_mem_nhds hgt)).mono fun _ hy _ ↦ hy
  have hyb : ∀ᶠ z in 𝓝 (pairVec xBar yBar),
      ∀ i : Fin n, i ∉ a10 xBar yBar ∪ a00 xBar yBar → i ∉ upperSet eps yBar →
        0 < sndVec z i ∧ sndVec z i < 1 + eps :=
    Filter.eventually_all.2 fun i ↦ by
      by_cases h10 : i ∈ a10 xBar yBar ∪ a00 xBar yBar
      · exact Eventually.of_forall fun _ hnot _ ↦ absurd h10 hnot
      · by_cases hup : i ∈ upperSet eps yBar
        · exact Eventually.of_forall fun _ _ hnot ↦ absurd hup hnot
        · have hi01 : i ∈ a01 xBar yBar := by
            rcases hf.mem_a00_or_a01_or_a10 i with h00 | h01 | h10'
            · exact absurd (Finset.mem_union_right _ h00) h10
            · exact h01
            · exact absurd (Finset.mem_union_left _ h10') h10
          exact ((contDiff_sndVec_apply n 1 i).continuous.continuousAt.eventually
            (Ioo_mem_nhds (mem_a01_iff.1 hi01).2
              (lt_of_le_of_ne (hf.y_le i) ((mem_upperSet_iff).not.1 hup)))).mono fun _ hy _ _ ↦ hy
  filter_upwards [hg, hsum, hyb] with z hg' hsum' hyb' hh hq hup hs hmul hy10
  refine ⟨hh, fun q ↦ ?_, ?_, hmul, fun i ↦ ?_⟩
  · by_cases hq' : q ∈ C.activeIneq xBar
    · exact le_of_eq (hq q hq').symm
    · exact (hg' q hq').le
  · by_cases hact : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)
    · linarith [hs hact]
    · exact (hsum' hact).le
  · by_cases h10 : i ∈ a10 xBar yBar ∪ a00 xBar yBar
    · rw [hy10 i h10]; exact ⟨le_rfl, (hf.y_nonneg i).trans (hf.y_le i)⟩
    · by_cases hup' : i ∈ upperSet eps yBar
      · have h0 := hup i hup'; have hyup := (mem_upperSet_iff).1 hup'
        constructor <;> linarith [hf.y_nonneg i]
      · obtain ⟨hlo, hhi⟩ := hyb' i h10 hup'; exact ⟨hlo.le, hhi.le⟩

private noncomputable def regBranchMultOf (C : CCOP n P Q) (eps : ℝ)
    (xBar yBar : EuclideanSpace ℝ (Fin n)) (rm : RegMultipliers n P Q) :
    P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ upperSet eps yBar} ⊕
      {u : Unit // u ∈ C.sumActSet yBar} ⊕ {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar} ⊕
      {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar} → ℝ :=
  Sum.elim rm.lam
    (Sum.elim (fun q ↦ rm.mu1 q.1)
      (Sum.elim (fun i ↦ rm.mu2 i.1)
        (Sum.elim (fun _ ↦ rm.mu3)
          (Sum.elim (fun i ↦ if i.1 ∈ a01 xBar yBar then rm.sigma1 i.1 else rm.rho1 i.1)
            (fun i ↦ if i.1 ∈ a10 xBar yBar then rm.sigma2 i.1 else rm.rho2 i.1)))))

private lemma regBranchNLP_isKKTPoint_of_isTStationaryAt {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hSmooth : C.IsSmoothAt xBar)
    (hm : C.IsTStationaryAt c eps xBar yBar rm) :
    (C.regBranchNLP c eps xBar yBar).IsKKTPoint (pairVec xBar yBar)
      (regBranchMultOf C eps xBar yBar rm) isEmptyElim := by
  rw [Optimization.NonlinearProgram.isKKTPoint_iff]
  refine ⟨C.regBranchNLP_isFeasible_self hm.isRegFeasible, isEmptyElim, isEmptyElim, ?_⟩
  rw [Fintype.sum_empty (ι := Empty), sub_zero, sub_eq_zero, ← toDual_gradient,
    regBranchNLP_obj,
    C.gradient_regObj c (by simpa only [fstVec_pairVec] using hSmooth.differentiableAt_f),
    fstVec_pairVec, hm.grad_eq]
  simp only [map_add, map_sub, map_sum, map_smul, Fintype.sum_sum_type,
    regBranchMultOf, Sum.elim_inl, Sum.elim_inr]
  have hp : ∑ p : P, rm.lam p • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p))
        (pairVec xBar yBar) =
      ∑ p : P, rm.lam p • InnerProductSpace.toDual ℝ (PairSpace n)
        (pairVec (∇ (C.h p) xBar) 0) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p) =
            fun z ↦ C.h p (fstVec z) from rfl, toDual_pairVec_grad]
  have hq : ∑ q : {q : Q // q ∈ C.activeIneq xBar},
        rm.mu1 q.1 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl q)))
          (pairVec xBar yBar) =
      ∑ q ∈ C.activeIneq xBar, rm.mu1 q • InnerProductSpace.toDual ℝ (PairSpace n)
        (pairVec (∇ (C.g q) xBar) 0) := by
    rw [← Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦
      rm.mu1 q • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec (∇ (C.g q) xBar) 0))]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl q)) =
            fun z ↦ C.g q.1 (fstVec z) from rfl, toDual_pairVec_grad]
  have he : ∑ i : {i : Fin n // i ∈ upperSet eps yBar},
        rm.mu2 i.1 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inl i)))) (pairVec xBar yBar) =
      -(∑ i ∈ upperSet eps yBar, rm.mu2 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) := by
    have hcon : ∀ i : {i : Fin n // i ∈ upperSet eps yBar},
        rm.mu2 i.1 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inl i)))) (pairVec xBar yBar) =
        -(rm.mu2 i.1 • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i.1)) := fun i ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inr (Sum.inl i))) =
            fun z ↦ (1 + eps) - sndVec z i.1 from rfl, fderiv_upper_con, smul_neg]
    simp_rw [hcon, Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_coe_sort (upperSet eps yBar) (fun i ↦
      rm.mu2 i • InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i))
  have hu : ∑ u : {u : Unit // u ∈ C.sumActSet yBar},
        rm.mu3 • fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))) (pairVec xBar yBar) =
      rm.mu3 • InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := by
    have hcon : ∀ u : {u : Unit // u ∈ C.sumActSet yBar},
        fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inl u))))) (pairVec xBar yBar) =
        InnerProductSpace.toDual ℝ (PairSpace n) (pairVec 0 (onesVec n)) := fun _ ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) =
            fun z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)) from rfl, fderiv_sum_con]
    simp_rw [hcon]
    by_cases hact : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)
    · have hun : Unique {u : Unit // u ∈ C.sumActSet yBar} :=
        { default := ⟨(), (C.mem_sumActSet_iff).2 hact⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
      rw [Fintype.sum_unique]
    · have hemp : IsEmpty {u : Unit // u ∈ C.sumActSet yBar} :=
        ⟨fun u ↦ hact ((C.mem_sumActSet_iff).1 u.2)⟩
      rw [Fintype.sum_empty, hm.mu3_eq_zero_of_sum_ne hact, zero_smul]
  have hl : ∑ i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a01 xBar yBar then rm.sigma1 i.1 else rm.rho1 i.1) •
          fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) (pairVec xBar yBar) =
      (∑ i ∈ a01 xBar yBar, rm.sigma1 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) +
      (∑ i ∈ a00 xBar yBar, rm.rho1 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)) := by
    have hcon : ∀ i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar},
        fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) (pairVec xBar yBar) =
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i.1) := fun i ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =
            fun z ↦ fstVec z i.1 from rfl, fderiv_fst_apply]
    simp_rw [hcon]
    rw [Finset.sum_coe_sort (a01 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a01 xBar yBar then rm.sigma1 i else rm.rho1 i) •
          InnerProductSpace.toDual ℝ (PairSpace n) (pairInlVec i)),
      Finset.sum_union (disjoint_a01_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  have hr : ∑ i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a10 xBar yBar then rm.sigma2 i.1 else rm.rho2 i.1) •
          fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) (pairVec xBar yBar) =
      (∑ i ∈ a10 xBar yBar, rm.sigma2 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) +
      (∑ i ∈ a00 xBar yBar, rm.rho2 i •
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)) := by
    have hcon : ∀ i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar},
        fderiv ℝ ((C.regBranchNLP c eps xBar yBar).eqCon
          (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) (pairVec xBar yBar) =
        InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i.1) := fun i ↦ by
      rw [show (C.regBranchNLP c eps xBar yBar).eqCon
            (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) =
            fun z ↦ sndVec z i.1 from rfl, fderiv_snd_apply]
    simp_rw [hcon]
    rw [Finset.sum_coe_sort (a10 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a10 xBar yBar then rm.sigma2 i else rm.rho2 i) •
          InnerProductSpace.toDual ℝ (PairSpace n) (pairInrVec i)),
      Finset.sum_union (disjoint_a10_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a10 xBar yBar := Finset.disjoint_right.1 (disjoint_a10_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  rw [hp, hq, he, hu, hl, hr, Finset.sum_add_distrib]
  abel

/-- At a nondegenerate T-stationary local minimizer of a $C^2$ regularized problem
$\mathcal{R}(c, \varepsilon)$, the biactive index set $a_{00}(\bar x, \bar y)$ is empty. -/
theorem IsNondegenerateTStatAt.a00_eq_empty_of_isLocalMinOn {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hSmooth : C.IsSmoothAt xBar)
    (hndt : C.IsNondegenerateTStatAt c eps xBar yBar rm)
    (hmin : IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar)) :
    a00 xBar yBar = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i₀ hi₀
  have hf := hndt.isTStationaryAt.isRegFeasible
  let P₀ := regBranchNLPSub C c eps xBar yBar i₀
  let P₁ := C.regBranchNLP c eps xBar yBar
  have hP₀_feas : P₀.IsFeasible (pairVec xBar yBar) := ⟨fun k ↦ by
    rcases k with p | q | i | u | i | i
    · exact hf.h_eq p
    · exact (C.mem_activeIneq_iff).1 q.2
    · simp [P₀, regBranchNLPSub, (mem_upperSet_iff).1 i.2]
    · simp [P₀, regBranchNLPSub, (C.mem_sumActSet_iff).1 u.2]
    · simp only [P₀, regBranchNLPSub, Sum.elim_inr, Sum.elim_inl, fstVec_pairVec]
      rcases Finset.mem_union.1 (Finset.mem_of_mem_erase i.2) with hi | hi
      · exact (mem_a01_iff.1 hi).1
      · exact (mem_a00_iff.1 hi).1
    · simp only [P₀, regBranchNLPSub, Sum.elim_inr, sndVec_pairVec]
      rcases Finset.mem_union.1 i.2 with hi | hi
      · exact (mem_a10_iff.1 hi).2
      · exact (mem_a00_iff.1 hi).2, isEmptyElim⟩
  have hP₀_min : IsLocalMinOn P₀.obj P₀.feasibleSet (pairVec xBar yBar) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, eventually_reg_feasible_of_active_eq hf
      (fun q ↦ hSmooth.continuousAt_g q)] with z hzmin hsub hzP₀
    have hbf := (P₀.isFeasible_iff z).1 hzP₀
    refine hzmin (hsub (fun p ↦ hbf.1 (Sum.inl p))
      (fun q hq ↦ hbf.1 (Sum.inr (Sum.inl ⟨q, hq⟩)))
      (fun i hi ↦ hbf.1 (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))))
      (fun hact ↦ hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), (C.mem_sumActSet_iff).2 hact⟩)))))
      (fun i ↦ ?_)
      (fun i hi ↦ hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩)))))))
    by_cases hi : i = i₀
    · rw [hi]; exact mul_eq_zero.2 (Or.inr (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        (Sum.inr ⟨i₀, Finset.mem_union_right _ hi₀⟩)))))))
    · rcases hf.mem_a00_or_a01_or_a10 i with h00 | h01 | h10
      · exact mul_eq_zero.2 (Or.inl (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_union_right _ h00⟩⟩)))))))
      · exact mul_eq_zero.2 (Or.inl (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
          ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_union_left _ h01⟩⟩)))))))
      · exact mul_eq_zero.2 (Or.inr (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          ⟨i, Finset.mem_union_left _ h10⟩)))))))
  have hP₀_cd : ∀ k, ContDiffAt ℝ 1 (P₀.eqCon k) (pairVec xBar yBar) := fun k ↦ by
    rcases k with p | q | i | u | i | i
    · exact (contDiffAt_comp_fstVec (hSmooth.2.1 p)).of_le one_le_two
    · exact (contDiffAt_comp_fstVec (hSmooth.2.2 q.1)).of_le one_le_two
    · exact (contDiffAt_const.sub (contDiff_sndVec_apply n 2 i.1).contDiffAt).of_le one_le_two
    · exact ((contDiff_sum_sndVec n 2).contDiffAt.sub contDiffAt_const).of_le one_le_two
    · exact (contDiff_fstVec_apply n 2 i.1).contDiffAt.of_le one_le_two
    · exact (contDiff_sndVec_apply n 2 i.1).contDiffAt.of_le one_le_two
  obtain ⟨μ₀, lam₀, hkkt₀⟩ := P₀.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    hP₀_feas hP₀_min ((C.contDiffAt_regObj c
      (by simpa only [fstVec_pairVec] using hSmooth.1)).differentiableAt (by norm_num))
    hP₀_cd isEmptyElim (regBranchNLPSub_hasLICQ hndt.hasMPOCLICQ i₀)
  rw [show lam₀ = isEmptyElim from funext isEmptyElim] at hkkt₀
  have hd₀ := ((P₀.isKKTPoint_iff (pairVec xBar yBar) μ₀ isEmptyElim).1 hkkt₀).2.2.2
  have hd₁ := ((P₁.isKKTPoint_iff (pairVec xBar yBar) (regBranchMultOf C eps xBar yBar rm)
    isEmptyElim).1 (regBranchNLP_isKKTPoint_of_isTStationaryAt hSmooth hndt.isTStationaryAt)).2.2.2
  rw [Fintype.sum_empty (ι := Empty), sub_zero, sub_eq_zero] at hd₀ hd₁
  rw [show P₀.obj = P₁.obj from rfl] at hd₀
  let incl := regBranchSubIncl C eps xBar yBar i₀
  have hinj := regBranchSubIncl_injective C eps xBar yBar i₀
  let μ₀' := fun k₁ ↦ if h : ∃ k₀, incl k₀ = k₁ then μ₀ h.choose else 0
  have hsum_incl : ∑ k₀, μ₀ k₀ • fderiv ℝ (P₀.eqCon k₀) (pairVec xBar yBar) =
      ∑ k₁, μ₀' k₁ • fderiv ℝ (P₁.eqCon k₁) (pairVec xBar yBar) := by
    have hzero : ∀ k₁ ∈ (Finset.univ : Finset _), k₁ ∉ Finset.univ.image incl →
        μ₀' k₁ • fderiv ℝ (P₁.eqCon k₁) (pairVec xBar yBar) = 0 := fun k₁ _ hnot ↦ by
      have hne : ¬∃ k₀, incl k₀ = k₁ := fun ⟨k₀, hk⟩ ↦
        hnot (Finset.mem_image.2 ⟨k₀, Finset.mem_univ _, hk⟩)
      rw [show μ₀' k₁ = 0 from dite_eq_right_iff.2 fun hex ↦ absurd hex hne, zero_smul]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    have hex : ∃ k₀', incl k₀' = incl k₀ := ⟨k₀, rfl⟩
    rw [show μ₀' (incl k₀) = μ₀ k₀ by
          dsimp only [μ₀']; rw [dite_eq_left hex, hinj hex.choose_spec],
      show P₀.eqCon k₀ = P₁.eqCon (incl k₀) by
        dsimp only [P₀, P₁, incl]; rcases k₀ with p | q | i | u | i | i <;> rfl]
  have hlicq₁ : LinearIndependent ℝ (fun k₁ ↦ fderiv ℝ (P₁.eqCon k₁) (pairVec xBar yBar)) := by
    have hL := (C.hasMPOCLICQ_iff_nonlinearProgram_hasLICQ c eps xBar yBar).2 hndt.hasMPOCLICQ
    rw [Optimization.NonlinearProgram.hasLICQ_iff] at hL
    exact hL.comp Sum.inl Sum.inl_injective
  have hcoeff := Fintype.linearIndependent_iff.1 hlicq₁
    (fun k₁ ↦ regBranchMultOf C eps xBar yBar rm k₁ - μ₀' k₁) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hd₁, ← hsum_incl, ← hd₀, sub_self])
  let kᵢ : P ⊕ {q : Q // q ∈ C.activeIneq xBar} ⊕ {i : Fin n // i ∈ upperSet eps yBar} ⊕
      {u : Unit // u ∈ C.sumActSet yBar} ⊕ {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar} ⊕
      {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar} :=
    Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i₀, Finset.mem_union_right _ hi₀⟩))))
  have hkᵢ_not : ¬∃ k₀, incl k₀ = kᵢ := by
    rintro ⟨p | q | i | u | i | i, hk⟩ <;>
      simp only [incl, regBranchSubIncl, kᵢ, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, Subtype.mk.injEq] at hk
    exact (Finset.mem_erase.1 i.2).1 hk
  have hnot01 : i₀ ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi₀
  have hki_eq := hcoeff kᵢ
  simp only [kᵢ, regBranchMultOf, Sum.elim_inl, Sum.elim_inr, hnot01, ↓reduceIte, μ₀', hkᵢ_not,
    ↓reduceDIte, sub_zero] at hki_eq
  exact (hndt.rho_nonzero hi₀).1 hki_eq

/-- At a nondegenerate T-stationary local minimizer of a $C^2$ regularized problem
$\mathcal{R}(c, \varepsilon)$, the biactive index $BI$ vanishes. -/
theorem IsNondegenerateTStatAt.biactiveIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hSmooth : C.IsSmoothAt xBar)
    (hndt : C.IsNondegenerateTStatAt c eps xBar yBar rm)
    (hmin : IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar)) :
    biactiveIndex xBar yBar = 0 := by
  rw [biactiveIndex_def, hndt.a00_eq_empty_of_isLocalMinOn hSmooth hmin, Finset.card_empty]

omit [Fintype P] in
private lemma regTangentSpace_eq_regBranchNLP_activeKernel (C : CCOP n P Q)
    (c : EuclideanSpace ℝ (Fin n)) (eps : ℝ) (xBar yBar : EuclideanSpace ℝ (Fin n)) :
    C.regTangentSpace eps xBar yBar =
      (C.regBranchNLP c eps xBar yBar).activeKernel (pairVec xBar yBar) := by
  ext ξ
  rw [C.mem_regTangentSpace_iff, Optimization.NonlinearProgram.mem_activeKernel_iff]
  have hcomp_fderiv : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      fderiv ℝ (fun z : PairSpace n ↦ φ (fstVec z)) (pairVec xBar yBar) ξ =
        fderiv ℝ φ xBar (fstVec ξ) := fun φ ↦ by
    rw [show (fun z : PairSpace n ↦ φ (fstVec z)) = φ ∘ fstVec from rfl, fderiv_comp_fstVec]; simp
  refine ⟨fun ⟨hh, hg, hup, hsum, hx0, hy0⟩ ↦ ⟨fun k ↦ ?_, fun j ↦ isEmptyElim j⟩,
    fun ⟨hk, _⟩ ↦ ⟨fun p ↦ by
        have h0 := hk (Sum.inl p)
        rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p) =
              fun z ↦ C.h p (fstVec z) from rfl, hcomp_fderiv] at h0
        exact h0,
      fun q hq ↦ by
        have h0 := hk (Sum.inr (Sum.inl ⟨q, (C.mem_activeIneq_iff).2 hq⟩))
        rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl
              ⟨q, (C.mem_activeIneq_iff).2 hq⟩)) = fun z ↦ C.g q (fstVec z) from rfl,
          hcomp_fderiv] at h0
        exact h0,
      fun i hi ↦ by
        have h0 := hk (Sum.inr (Sum.inr (Sum.inl ⟨i, (mem_upperSet_iff).2 hi⟩)))
        rw [show (C.regBranchNLP c eps xBar yBar).eqCon
              (Sum.inr (Sum.inr (Sum.inl ⟨i, (mem_upperSet_iff).2 hi⟩))) =
              fun z ↦ (1 + eps) - sndVec z i from rfl, fderiv_upper_con, neg_apply,
          InnerProductSpace.toDual_apply_apply, inner_pairInrVec_left, neg_eq_zero] at h0
        exact h0,
      fun hs ↦ by
        have h0 := hk (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), (C.mem_sumActSet_iff).2 hs⟩))))
        rw [show (C.regBranchNLP c eps xBar yBar).eqCon
              (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), (C.mem_sumActSet_iff).2 hs⟩)))) =
              fun z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)) from rfl,
          fderiv_sum_con, InnerProductSpace.toDual_apply_apply,
          ← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_left, zero_add,
          inner_onesVec_left] at h0
        exact h0,
      fun i hi ↦ by
        have hi' : i ∈ a01 xBar yBar ∪ a00 xBar yBar :=
          Finset.union_comm (a00 xBar yBar) (a01 xBar yBar) ▸ hi
        have h0 := hk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi'⟩)))))
        rw [show (C.regBranchNLP c eps xBar yBar).eqCon
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, hi'⟩))))) =
              fun z ↦ fstVec z i from rfl, fderiv_fst_apply,
          InnerProductSpace.toDual_apply_apply, inner_pairInlVec_left] at h0
        exact h0,
      fun i hi ↦ by
        have hi' : i ∈ a10 xBar yBar ∪ a00 xBar yBar :=
          Finset.union_comm (a00 xBar yBar) (a10 xBar yBar) ▸ hi
        have h0 := hk (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, hi'⟩)))))
        rw [show (C.regBranchNLP c eps xBar yBar).eqCon
              (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, hi'⟩))))) =
              fun z ↦ sndVec z i from rfl, fderiv_snd_apply,
          InnerProductSpace.toDual_apply_apply, inner_pairInrVec_left] at h0
        exact h0⟩⟩
  rcases k with p | q | i | u | i | i
  · rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inl p) = fun z ↦ C.h p (fstVec z) from rfl,
      hcomp_fderiv]
    exact hh p
  · rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inl q)) =
        fun z ↦ C.g q.1 (fstVec z) from rfl, hcomp_fderiv]
    exact hg q.1 ((C.mem_activeIneq_iff).1 q.2)
  · rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inr (Sum.inl i))) =
        fun z ↦ (1 + eps) - sndVec z i.1 from rfl, fderiv_upper_con, neg_apply,
      InnerProductSpace.toDual_apply_apply, inner_pairInrVec_left,
      hup i.1 ((mem_upperSet_iff).1 i.2), neg_zero]
  · rw [show (C.regBranchNLP c eps xBar yBar).eqCon (Sum.inr (Sum.inr (Sum.inr (Sum.inl u)))) =
        fun z ↦ (∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ)) from rfl,
      fderiv_sum_con, InnerProductSpace.toDual_apply_apply,
      ← pairVec_fstVec_sndVec ξ, inner_pairVec, inner_zero_left, zero_add, inner_onesVec_left]
    exact hsum ((C.mem_sumActSet_iff).1 u.2)
  · rw [show (C.regBranchNLP c eps xBar yBar).eqCon
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) = fun z ↦ fstVec z i.1 from rfl,
      fderiv_fst_apply, InnerProductSpace.toDual_apply_apply, inner_pairInlVec_left]
    exact hx0 i.1 (by rw [Finset.union_comm]; exact i.2)
  · rw [show (C.regBranchNLP c eps xBar yBar).eqCon
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) = fun z ↦ sndVec z i.1 from rfl,
      fderiv_snd_apply, InnerProductSpace.toDual_apply_apply, inner_pairInrVec_left]
    exact hy0 i.1 (by rw [Finset.union_comm]; exact i.2)

private lemma regLagrangian_eq_regBranchNLP_lagrangian {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hm : C.IsTStationaryAt c eps xBar yBar rm)
    (z : PairSpace n) :
    C.regLagrangian c eps xBar yBar rm z =
      (C.regBranchNLP c eps xBar yBar).lagrangian z
        (regBranchMultOf C eps xBar yBar rm) isEmptyElim := by
  classical
  rw [regLagrangian_apply, Optimization.NonlinearProgram.lagrangian_apply,
    Fintype.sum_empty (ι := Empty), sub_zero, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [regBranchNLP_obj, regBranchMultOf, Sum.elim_inl, Sum.elim_inr,
    regBranchNLP_eqCon_p, regBranchNLP_eqCon_q, regBranchNLP_eqCon_upper,
    regBranchNLP_eqCon_sum, regBranchNLP_eqCon_fst, regBranchNLP_eqCon_snd]
  have hq : ∑ q : {q : Q // q ∈ C.activeIneq xBar}, rm.mu1 q.1 * C.g q.1 (fstVec z) =
      ∑ q ∈ C.activeIneq xBar, rm.mu1 q * C.g q (fstVec z) :=
    Finset.sum_coe_sort (C.activeIneq xBar) (fun q ↦ rm.mu1 q * C.g q (fstVec z))
  have he : ∑ i : {i : Fin n // i ∈ upperSet eps yBar},
        rm.mu2 i.1 * ((1 + eps) - sndVec z i.1) =
      -(∑ i ∈ upperSet eps yBar, rm.mu2 i * (sndVec z i - (1 + eps))) := by
    rw [Finset.sum_coe_sort (upperSet eps yBar) (fun i ↦ rm.mu2 i * ((1 + eps) - sndVec z i)),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hu : ∑ _u : {u : Unit // u ∈ C.sumActSet yBar},
        rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) =
      rm.mu3 * ((∑ i : Fin n, sndVec z i) - ((n : ℝ) - (C.s : ℝ))) := by
    by_cases hact : ∑ i : Fin n, yBar i = (n : ℝ) - (C.s : ℝ)
    · have hun : Unique {u : Unit // u ∈ C.sumActSet yBar} :=
        { default := ⟨(), (C.mem_sumActSet_iff).2 hact⟩, uniq := fun ⟨(), _⟩ ↦ rfl }
      rw [Fintype.sum_unique]
    · have hemp : IsEmpty {u : Unit // u ∈ C.sumActSet yBar} :=
        ⟨fun u ↦ hact ((C.mem_sumActSet_iff).1 u.2)⟩
      rw [Fintype.sum_empty, hm.mu3_eq_zero_of_sum_ne hact, zero_mul]
  have hl : ∑ i : {i : Fin n // i ∈ a01 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a01 xBar yBar then rm.sigma1 i.1 else rm.rho1 i.1) * fstVec z i.1 =
      (∑ i ∈ a01 xBar yBar, rm.sigma1 i * fstVec z i) +
        (∑ i ∈ a00 xBar yBar, rm.rho1 i * fstVec z i) := by
    rw [Finset.sum_coe_sort (a01 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a01 xBar yBar then rm.sigma1 i else rm.rho1 i) * fstVec z i),
      Finset.sum_union (disjoint_a01_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a01 xBar yBar := Finset.disjoint_right.1 (disjoint_a01_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  have hr : ∑ i : {i : Fin n // i ∈ a10 xBar yBar ∪ a00 xBar yBar},
        (if i.1 ∈ a10 xBar yBar then rm.sigma2 i.1 else rm.rho2 i.1) * sndVec z i.1 =
      (∑ i ∈ a10 xBar yBar, rm.sigma2 i * sndVec z i) +
        (∑ i ∈ a00 xBar yBar, rm.rho2 i * sndVec z i) := by
    rw [Finset.sum_coe_sort (a10 xBar yBar ∪ a00 xBar yBar)
        (fun i ↦ (if i ∈ a10 xBar yBar then rm.sigma2 i else rm.rho2 i) * sndVec z i),
      Finset.sum_union (disjoint_a10_a00 xBar yBar)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceIte]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        have hnot : i ∉ a10 xBar yBar := Finset.disjoint_right.1 (disjoint_a10_a00 xBar yBar) hi
        simp only [hnot, ↓reduceIte]
  rw [hq, he, hu, hl, hr, Finset.sum_add_distrib]
  ring

/-- At a nondegenerate T-stationary local minimizer of a $C^2$ regularized problem
$\mathcal{R}(c, \varepsilon)$, the quadratic index $QI$ vanishes. -/
theorem IsNondegenerateTStatAt.regQuadraticIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hSmooth : C.IsSmoothAt xBar)
    (hndt : C.IsNondegenerateTStatAt c eps xBar yBar rm)
    (hmin : IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar)) :
    C.regQuadraticIndex c eps xBar yBar rm = 0 := by
  let P₁ := C.regBranchNLP c eps xBar yBar
  have hP₁_min : IsLocalMinOn P₁.obj P₁.feasibleSet (pairVec xBar yBar) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, eventually_reg_feasible_of_active_eq
      hndt.isTStationaryAt.isRegFeasible (fun q ↦ hSmooth.continuousAt_g q)] with
      z hzmin hsub hzP₁
    have hbf := (P₁.isFeasible_iff z).1 hzP₁
    refine hzmin (hsub (fun p ↦ hbf.1 (Sum.inl p))
      (fun q hq ↦ hbf.1 (Sum.inr (Sum.inl ⟨q, hq⟩)))
      (fun i hi ↦ hbf.1 (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))))
      (fun hact ↦ hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(), (C.mem_sumActSet_iff).2 hact⟩)))))
      (fun i ↦ ?_)
      (fun i hi ↦ hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩)))))))
    rcases hndt.isTStationaryAt.isRegFeasible.mem_a00_or_a01_or_a10 i with h00 | h01 | h10
    · exact mul_eq_zero.2 (Or.inl (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        ⟨i, Finset.mem_union_right _ h00⟩)))))))
    · exact mul_eq_zero.2 (Or.inl (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl
        ⟨i, Finset.mem_union_left _ h01⟩)))))))
    · exact mul_eq_zero.2 (Or.inr (hbf.1 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
        ⟨i, Finset.mem_union_left _ h10⟩)))))))
  have hSmooth' : C.IsSmoothAt (fstVec (pairVec xBar yBar)) := by
    simpa only [fstVec_pairVec] using hSmooth
  have hP₁_cd := C.regBranchNLP_contDiffAt (c := c) (eps := eps) (xBar := xBar) (yBar := yBar)
    hSmooth'
  have hhess_eq : fderiv ℝ (fderiv ℝ (C.regLagrangian c eps xBar yBar rm)) (pairVec xBar yBar) =
      fderiv ℝ (fderiv ℝ
        (fun z ↦ P₁.lagrangian z (regBranchMultOf C eps xBar yBar rm) isEmptyElim))
        (pairVec xBar yBar) := by
    rw [show C.regLagrangian c eps xBar yBar rm = fun z ↦
          P₁.lagrangian z (regBranchMultOf C eps xBar yBar rm) isEmptyElim from
        funext fun z ↦ regLagrangian_eq_regBranchNLP_lagrangian hndt.isTStationaryAt z]
  refine (C.isPosSemidef_regHessianRestricted_iff_regQuadraticIndex_eq_zero c eps rm).1 fun u ↦ ?_
  rw [regHessianRestricted_apply, regHessianBilin_apply, hhess_eq]
  exact P₁.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ hP₁_min hP₁_cd.1 hP₁_cd.2
    ((C.hasMPOCLICQ_iff_nonlinearProgram_hasLICQ c eps xBar yBar).2 hndt.hasMPOCLICQ)
    (regBranchNLP_isKKTPoint_of_isTStationaryAt hSmooth hndt.isTStationaryAt)
    (by rw [← C.regTangentSpace_eq_regBranchNLP_activeKernel c eps xBar yBar]; exact u.2)

/-- **Vanishing T-index at nondegenerate local minimizers**: if $(\bar x, \bar y)$ is a
nondegenerate T-stationary local minimizer of a $C^2$ regularized problem
$\mathcal{R}(c, \varepsilon)$, then $TI(\bar x, \bar y) = 0$. -/
theorem IsNondegenerateTStatAt.tIndex_eq_zero_of_isLocalMinOn {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    {rm : RegMultipliers n P Q} (hSmooth : C.IsSmoothAt xBar)
    (hndt : C.IsNondegenerateTStatAt c eps xBar yBar rm)
    (hmin : IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar)) :
    C.tIndex c eps xBar yBar rm = 0 := by
  rw [tIndex_def, hndt.regQuadraticIndex_eq_zero_of_isLocalMinOn hSmooth hmin,
    hndt.biactiveIndex_eq_zero_of_isLocalMinOn hSmooth hmin]

/-- **Corollary 1(a) (minimizers from CCOP to $\mathcal{R}(c, \varepsilon)$)**: under Assumption 1
with $\varepsilon > 0$ and $s < n$, if $\bar x$ is a nondegenerate local minimizer of a $C^2$
CCOP, there exists a unique regularized-feasible $\bar y$ such that $(\bar x, \bar y)$ is a local
minimizer of $\mathcal{R}(c, \varepsilon)$, and this unique $(\bar x, \bar y)$ is nondegenerate
T-stationary. -/
theorem IsNondegenerateMStat.existsUnique_isLocalMinOn_reg {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hSmooth : C.IsSmoothAt xBar)
    (hndm : C.IsNondegenerateMStat xBar) (hmin : IsLocalMinOn C.f C.feasibleSet xBar) :
    (∃! yBar : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible eps xBar yBar ∧
        IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar)) ∧
    (∀ yBar : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible eps xBar yBar →
        IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar) →
        C.IsNondegenerateTStat c eps xBar yBar) := by
  have hl0 : xBar.l0Norm = C.s := hndm.l0Norm_eq_s_of_isLocalMinOn hs.le hSmooth hmin
  let hvan := nonempty_vanishingSet_of_l0Norm_le hs hndm.isMStationary.isFeasible.l0Norm_le
  let iBar := argmaxCoord c (vanishingSet xBar) hvan
  have hsdiff_card : (vanishingSet xBar \ {iBar}).card = n - C.s - 1 := by
    rw [Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.2 (argmaxCoord_mem c (vanishingSet xBar) hvan)),
      Finset.card_singleton, card_vanishingSet_eq_sub_l0Norm, hl0]
  have hpow_unique : ∃! EBar : Finset (Fin n),
      EBar ∈ (vanishingSet xBar \ {iBar}).powersetCard (n - C.s - 1) := by
    refine ⟨vanishingSet xBar \ {iBar},
      Finset.mem_powersetCard.2 ⟨Finset.Subset.rfl, hsdiff_card⟩, fun EBar hEBar ↦ ?_⟩
    rcases Finset.mem_powersetCard.1 hEBar with ⟨hsub, hcard⟩
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hsdiff_card, hcard])
  obtain ⟨EBar, hEBar, hEBar_uniq⟩ := hpow_unique
  have hEBar_eq : EBar = vanishingSet xBar \ {iBar} :=
    (hEBar_uniq (vanishingSet xBar \ {iBar})
      (Finset.mem_powersetCard.2 ⟨Finset.Subset.rfl, hsdiff_card⟩)).symm
  let yBar := regLiftY C.s eps iBar EBar
  have ⟨m, hm⟩ := hndm
  have hstat_at := hm.isMStationaryAt.isTStationaryAt_regLift hs heps0 ha hEBar
  have hyBar_feas : C.IsRegFeasible eps xBar yBar := hstat_at.isRegFeasible
  obtain ⟨hndt_y, _, _⟩ :=
    IsNondegenerateMStat.isNondegenerateTStat_and_tIndex_eq hs heps0 ha hSmooth hndm ⟨_, hstat_at⟩
  have hnot_iBar : iBar ∉ EBar := fun h ↦
    (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 hEBar).1 h)).2 (Finset.mem_singleton_self _)
  have hins_eq : insert iBar EBar = vanishingSet xBar := by
    ext x
    simp only [hEBar_eq, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨?_, fun hx ↦ by_cases (fun h : x = iBar ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
    rintro (rfl | ⟨hx, _⟩)
    · exact argmaxCoord_mem c (vanishingSet xBar) hvan
    · exact hx
  have hyBar_zero_off : ∀ i : Fin n, i ∉ vanishingSet xBar → yBar i = 0 := fun i hi ↦
    regLiftY_apply_of_not_mem C.s eps
      (fun h ↦ hi ((Finset.mem_powersetCard.1 hEBar).1.trans Finset.sdiff_subset h))
      (fun h ↦ hi (h ▸ argmaxCoord_mem c (vanishingSet xBar) hvan))
  have hsum_yBar : ∑ i ∈ insert iBar EBar, yBar i = (n : ℝ) - (C.s : ℝ) := by
    rw [hins_eq, Finset.sum_subset (Finset.subset_univ _)]
    · exact hstat_at.sum_y_eq_of_isAssump1 hs heps0.le ha
    · exact fun i _ hi ↦ hyBar_zero_off i hi
  have hyBar_sub_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, i ∉ vanishingSet xBar → y i = 0) →
      ⟪c, y⟫_ℝ - ⟪c, yBar⟫_ℝ =
        c iBar * (∑ i : Fin n, y i - ((n : ℝ) - (C.s : ℝ))) +
          ∑ i ∈ EBar, (c iBar - c i) * ((1 + eps) - y i) := by
    intro y hy_off
    rw [← inner_sub_right]
    simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hsub_sum : (∑ i : Fin n, (y i - yBar i) * c i) =
        ∑ i ∈ insert iBar EBar, (y i - yBar i) * c i := by
      rw [hins_eq, ← Finset.sum_subset (Finset.subset_univ _)]
      intro i _ hi
      rw [hy_off i hi, hyBar_zero_off i hi]; ring
    have hsum_y : ∑ i ∈ insert iBar EBar, y i = ∑ i : Fin n, y i := by
      rw [hins_eq, Finset.sum_subset (Finset.subset_univ _)]
      exact fun i _ hi ↦ hy_off i hi
    have hiBar_sub : y iBar - yBar iBar =
        (∑ i : Fin n, y i - ((n : ℝ) - (C.s : ℝ))) + ∑ i ∈ EBar, ((1 + eps) - y i) := by
      have h1 : y iBar + ∑ i ∈ EBar, y i = ∑ i : Fin n, y i := by
        rw [← Finset.sum_insert hnot_iBar, hsum_y]
      have h2 : yBar iBar + ∑ i ∈ EBar, (1 + eps) = (n : ℝ) - (C.s : ℝ) := by
        rw [← hsum_yBar, Finset.sum_insert hnot_iBar]
        congr 1
        exact Finset.sum_congr rfl fun i hi ↦ (regLiftY_apply_of_mem C.s eps iBar hi).symm
      have h3 : ∑ i ∈ EBar, ((1 + eps) - y i) =
          (∑ _i ∈ EBar, (1 + eps)) - ∑ i ∈ EBar, y i := by
        rw [Finset.sum_sub_distrib]
      linarith
    rw [hsub_sum, Finset.sum_insert hnot_iBar, hiBar_sub, add_mul, mul_comm _ (c iBar), add_assoc]
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [regLiftY_apply_of_mem C.s eps iBar hi]; ring
  have hinner_le_of : ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, i ∉ vanishingSet xBar → y i = 0) →
      ((n : ℝ) - (C.s : ℝ)) ≤ ∑ i : Fin n, y i →
      (∀ i ∈ EBar, y i ≤ 1 + eps) →
      ⟪c, yBar⟫_ℝ ≤ ⟪c, y⟫_ℝ := by
    intro y hy_off hsum hy_le
    rw [← sub_nonneg, hyBar_sub_eq y hy_off]
    refine add_nonneg (mul_nonneg (ha.c_pos iBar).le (sub_nonneg.2 hsum))
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ (sub_nonneg.2 (hy_le i hi)))
    exact sub_nonneg.2 (le_argmaxCoord c (vanishingSet xBar) hvan
      ((Finset.mem_powersetCard.1 hEBar).1.trans Finset.sdiff_subset hi))
  have hmin_reg : IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar) := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [((fstVecL n).continuous.continuousAt.tendsto).eventually hmin,
      ((fstVecL n).continuous.continuousAt.tendsto).eventually
        (eventually_vanishingSet_subset xBar)] with z hfz hvanz hzreg
    have hfle : C.f xBar ≤ C.f (fstVec z) := hfz (hzreg.isFeasible_ccop hs heps0.le ha.eps_le)
    have hinner_le : ⟪c, yBar⟫_ℝ ≤ ⟪c, sndVec z⟫_ℝ :=
      hinner_le_of (sndVec z)
        (fun i hi ↦ hzreg.y_eq_zero_of_x_ne_zero fun hxi ↦
          hi (hvanz ((mem_vanishingSet_iff).2 hxi)))
        hzreg.sum_ge (fun i _ ↦ hzreg.y_le i)
    simp only [regObj_apply, fstVec_pairVec, sndVec_pairVec]; linarith
  have huniq_y : ∃! y : EuclideanSpace ℝ (Fin n),
      C.IsRegFeasible eps xBar y ∧
        IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar y) := by
    refine ⟨yBar, ⟨hyBar_feas, hmin_reg⟩, fun y' ⟨hy'_feas, hy'_min⟩ ↦ ?_⟩
    by_contra hne
    have hy'_off : ∀ i : Fin n, i ∉ vanishingSet xBar → y' i = 0 := fun i hi ↦
      hy'_feas.y_eq_zero_of_x_ne_zero fun hxi ↦ hi ((mem_vanishingSet_iff).2 hxi)
    have hsum_y' : ∑ i ∈ insert iBar EBar, y' i = ∑ i : Fin n, y' i := by
      rw [hins_eq, Finset.sum_subset (Finset.subset_univ _)]
      exact fun i _ hi ↦ hy'_off i hi
    have hdiff_nonneg : 0 ≤ ⟪c, y'⟫_ℝ - ⟪c, yBar⟫_ℝ :=
      sub_nonneg.2 (hinner_le_of y' hy'_off hy'_feas.sum_ge (fun i _ ↦ hy'_feas.y_le i))
    have hdiff_pos : 0 < ⟪c, y'⟫_ℝ - ⟪c, yBar⟫_ℝ := by
      refine lt_of_le_of_ne hdiff_nonneg (Ne.symm fun hzero ↦ hne ?_)
      rw [hyBar_sub_eq y' hy'_off] at hzero
      have hterm1_nn : 0 ≤ c iBar * (∑ i : Fin n, y' i - ((n : ℝ) - (C.s : ℝ))) :=
        mul_nonneg (ha.c_pos iBar).le (sub_nonneg.2 hy'_feas.sum_ge)
      have hsummand_nn : ∀ i ∈ EBar, 0 ≤ (c iBar - c i) * ((1 + eps) - y' i) := fun i hi ↦
        mul_nonneg (sub_nonneg.2 (le_argmaxCoord c (vanishingSet xBar) hvan
          ((Finset.mem_powersetCard.1 hEBar).1.trans Finset.sdiff_subset hi)))
          (sub_nonneg.2 (hy'_feas.y_le i))
      have hterm2_nn : 0 ≤ ∑ i ∈ EBar, (c iBar - c i) * ((1 + eps) - y' i) :=
        Finset.sum_nonneg hsummand_nn
      have hterm1_eq : c iBar * (∑ i : Fin n, y' i - ((n : ℝ) - (C.s : ℝ))) = 0 := by linarith
      have hterm2_eq : ∑ i ∈ EBar, (c iBar - c i) * ((1 + eps) - y' i) = 0 := by linarith
      have hsum_eq : ∑ i : Fin n, y' i = (n : ℝ) - (C.s : ℝ) := by
        rcases mul_eq_zero.1 hterm1_eq with hc0 | hsub0
        · exact absurd hc0 (ha.c_pos iBar).ne'
        · linarith
      have hy'_E : ∀ i ∈ EBar, y' i = yBar i := fun i hi ↦ by
        have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg hsummand_nn).1 hterm2_eq i hi
        have hlt_c : c i < c iBar := lt_argmaxCoord_of_ne ha.c_injective (vanishingSet xBar) hvan
          ((Finset.mem_powersetCard.1 hEBar).1.trans Finset.sdiff_subset hi)
          fun (h : i = iBar) ↦ hnot_iBar (h ▸ hi)
        rcases mul_eq_zero.1 hmul0 with hcdiff | hydiff
        · linarith
        · rw [regLiftY_apply_of_mem C.s eps iBar hi]; linarith
      have hiBar_eq : y' iBar = yBar iBar := by
        have h1 := (hsum_y'.trans hsum_eq).trans hsum_yBar.symm
        rw [Finset.sum_insert hnot_iBar, Finset.sum_insert hnot_iBar,
          Finset.sum_congr rfl hy'_E] at h1
        linarith
      ext i
      by_cases hiE : i ∈ EBar
      · exact hy'_E i hiE
      · by_cases hi : i = iBar
        · subst hi; exact hiBar_eq
        · have hnot : i ∉ vanishingSet xBar := by
            rw [← hins_eq, Finset.mem_insert]; exact not_or.2 ⟨hi, hiE⟩
          rw [hy'_off i hnot, hyBar_zero_off i hnot]
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hy'_min
    obtain ⟨r, hr, hy'_ball⟩ := hy'_min
    let t : ℝ := min (1 / 2) (r / (2 * (‖yBar - y'‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let yt : EuclideanSpace ℝ (Fin n) := (1 - t) • y' + t • yBar
    have hyt_feas : C.IsRegFeasible eps xBar yt := by
      refine ⟨hy'_feas.h_eq, hy'_feas.g_nonneg, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hsum_yt : ∑ i : Fin n, yt i =
            (1 - t) * (∑ i : Fin n, y' i) + t * (∑ i : Fin n, yBar i) := by
          simp only [yt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hsum_yt]
        nlinarith [hy'_feas.sum_ge, hyBar_feas.sum_ge]
      · simp only [yt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add]
        have h1 : xBar i * ((1 - t) * y' i) = (1 - t) * (xBar i * y' i) := by ring
        have h2 : xBar i * (t * yBar i) = t * (xBar i * yBar i) := by ring
        rw [h1, h2, hy'_feas.mul_eq_zero i, hyBar_feas.mul_eq_zero i, mul_zero, mul_zero, add_zero]
      · simp only [yt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hy'_feas.y_nonneg i, hyBar_feas.y_nonneg i],
          by nlinarith [hy'_feas.y_le i, hyBar_feas.y_le i]⟩
    have hyt_dist : dist (pairVec xBar yt) (pairVec xBar y') < r := by
      rw [dist_eq_norm, pairVec_sub, sub_self,
        show yt - y' = t • (yBar - y') by dsimp only [yt]; rw [sub_smul, one_smul, smul_sub]; abel,
        norm_zero_pairVec, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have ht_le : t ≤ r / (2 * (‖yBar - y'‖ + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (‖yBar - y'‖ + 1) := by positivity
      calc
        t * ‖yBar - y'‖ ≤ (r / (2 * (‖yBar - y'‖ + 1))) * ‖yBar - y'‖ :=
          mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (r / (2 * (‖yBar - y'‖ + 1))) * (2 * (‖yBar - y'‖ + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (div_pos hr hden_pos)
          linarith [norm_nonneg (yBar - y')]
        _ = r := div_mul_cancel₀ r hden_pos.ne'
    have hyt_lt : C.regObj c (pairVec xBar yt) < C.regObj c (pairVec xBar y') := by
      simp only [regObj_apply, fstVec_pairVec, sndVec_pairVec, yt, inner_add_right,
        real_inner_smul_right]
      nlinarith
    have hle := hy'_ball hyt_dist ((C.mem_regFeasibleSet_pairVec_iff).2 hyt_feas)
    linarith
  exact ⟨huniq_y, fun y' hy'f hy'm ↦ (huniq_y.unique ⟨hy'f, hy'm⟩ ⟨hyBar_feas, hmin_reg⟩) ▸ hndt_y⟩

/-- **Corollary 1(b) (minimizers from $\mathcal{R}(c, \varepsilon)$ to CCOP)**: under Assumption 1
with $\varepsilon > 0$ and $s < n$, if $(\bar x, \bar y)$ is a nondegenerate local minimizer of a
$C^2$ regularized problem $\mathcal{R}(c, \varepsilon)$, then $\bar x$ is a nondegenerate local
minimizer of CCOP. -/
theorem IsNondegenerateTStat.isNondegenerateMStat_isLocalMinOn_of_isLocalMinOn {C : CCOP n P Q}
    {c : EuclideanSpace ℝ (Fin n)} {eps : ℝ} {xBar yBar : EuclideanSpace ℝ (Fin n)}
    (hs : C.s < n) (heps0 : 0 < eps) (ha : C.IsAssump1 c eps) (hSmooth : C.IsSmoothAt xBar)
    (hndt : C.IsNondegenerateTStat c eps xBar yBar)
    (hmin : IsLocalMinOn (C.regObj c) (C.regFeasibleSet eps) (pairVec xBar yBar)) :
    C.IsNondegenerateMStat xBar ∧ IsLocalMinOn C.f C.feasibleSet xBar := by
  have ⟨rm, hrm⟩ := hndt
  have ha00_empty := hrm.a00_eq_empty_of_isLocalMinOn hSmooth hmin
  have hndt5 : C.SatisfiesNDT5 c eps xBar yBar := fun _ _ hne ↦ absurd hne (by simp [ha00_empty])
  obtain ⟨hndm, _⟩ :=
    IsNondegenerateTStat.isNondegenerateMStat_and_mIndex_eq hs heps0 ha hSmooth hndt hndt5
  obtain ⟨_, ha01_card, _, _, _⟩ := hrm.isTStationaryAt.lemma1_auxiliary_y_variables hs heps0 ha
  have hvan_eq_a01 : vanishingSet xBar = a01 xBar yBar := by
    rw [← a01_union_a00_eq_vanishingSet hrm.isTStationaryAt.isRegFeasible.y_nonneg,
      ha00_empty, Finset.union_empty]
  have hmin_ccop : IsLocalMinOn C.f C.feasibleSet xBar := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    have hcont_lift : ContinuousAt (fun x : EuclideanSpace ℝ (Fin n) ↦ pairVec x yBar) xBar := by
      have hlin : (fun x : EuclideanSpace ℝ (Fin n) ↦ pairVec x yBar) =
          fun x ↦ inlPairL n x + pairVec 0 yBar := by
        ext x k; rcases k with i | i <;> simp [inlPairL_apply]
      rw [hlin]; exact ((inlPairL n).continuous.add continuous_const).continuousAt
    filter_upwards [hcont_lift.tendsto.eventually hmin, eventually_vanishingSet_subset xBar] with
      x hxmin hvansub hxf
    have hvan_eq : vanishingSet x = vanishingSet xBar :=
      Finset.eq_of_subset_of_card_le hvansub (by
        rw [hvan_eq_a01, ha01_card]
        exact (l0Norm_le_s_iff_le_card_vanishingSet hs.le x).1 hxf.l0Norm_le)
    have hregf : pairVec x yBar ∈ C.regFeasibleSet eps := by
      rw [mem_regFeasibleSet_pairVec_iff]
      refine ⟨hxf.h_eq, hxf.g_nonneg, hrm.isTStationaryAt.isRegFeasible.sum_ge, fun i ↦ ?_,
        fun i ↦ ⟨hrm.isTStationaryAt.isRegFeasible.y_nonneg i,
          hrm.isTStationaryAt.isRegFeasible.y_le i⟩⟩
      by_cases hxi : x i = 0
      · simp [hxi]
      · have hnotx : i ∉ vanishingSet x := (mem_vanishingSet_iff).not.2 hxi
        rw [hvan_eq, mem_vanishingSet_iff] at hnotx
        simp [hrm.isTStationaryAt.isRegFeasible.y_eq_zero_of_x_ne_zero hnotx]
    have hobj := hxmin hregf
    simp only [regObj_apply, fstVec_pairVec, sndVec_pairVec] at hobj; linarith
  exact ⟨hndm, hmin_ccop⟩

end LocalMinAndCorollaryOne
end CCOP

end Papers.arxiv_2212_13422
