module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Ching-pei Lee,
   "Global convergence and acceleration of projection methods for feasibility problems involving
   union convex sets", arXiv:2202.10052, https://arxiv.org/abs/2202.10052. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Papers.arxiv_2202_10052.Acceleration
public import Papers.arxiv_2202_10052.LcpNondegenerate

/-!
# Linear Complementarity Problems with $P$-Matrices and Global Convergence of MAP

Formalizes Section 6.2.1 (Definition , Theorem ,
Corollary , Remark ), Section 6.2.2
(Theorem , Theorem , and the
specialization to classical MAP at $Q = (A A^\top)^{-1}$, $\lambda = 1$), Appendix A
(: Lemma ,
Definition , Proposition ,
Lemma , Lemma ), and Appendix B of Jan Harold Alcantara and Ching-pei Lee, *Global convergence and
acceleration of projection methods for feasibility problems involving union convex sets*
(`arXiv:2202.10052v4`, `pm-lcp.tex`, lines 4442–4769 and
6006–6344), under standard Lean axioms.

## Main declarations & source correspondence

- , `[CPS92, Thm. 3.3.7]` (`pm-lcp.tex` lines 4448–4452, 6149–6152):
  `isPMatrix_iff_forall_mul_mulVec_nonpos_imp_zero`, `existsUnique_mem_inter_lcp_of_isPMatrix`.
- ,  (lines 4462–4469, 6295–6344):
  `eq_of_mem_metricProjSet_lcpCompSet_of_sub_mem_range_transpose`,
  `fixedPoints_affinePdmcOp_lcp_of_isPMatrix`, `fixedPoints_affineFbOp_lcp_of_isPMatrix`,
  `fixedPoints_affinePsOp_lcp_of_isPMatrix`, `fixedPoints_lcp_of_isPMatrix`.
- ,  (lines 4480–4570):
  `lcp_global_Pmatrix_cor`, `lcp_component_identification_and_linear_system`.
- ,  (lines 4582–4588,
  6006–6292): `quadAffineObj_lt_of_nearestPointProj_lcpCone_ne`, `IsNondegeneratePoint`,
  `isNondegeneratePoint_lcpCone_iff`, `quadAffineObj_lt_of_isNondegeneratePoint`, `lcpEscapeSet`,
  `quadAffineObj_lt_of_lcpEscapeSet_nonempty`, `quadAffineObj_lt_of_isPMatrix`,
  `isLyapunovFun_lcpPs_of_isPMatrix`.
-  and classical MAP specialization (lines 4598–4769):
  `lcp_ps_global_qLinear_of_isPMatrix`, `lcp_map_global_qLinear_of_isPMatrix`,
  `lcp_pmatrix_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_10052

open Filter Set Topology Optimization SetValuedMap
open scoped ENNReal NNReal RealInnerProductSpace Matrix

/-! ### 1. $P$-Matrix Characterizations and Unique LCP Solution -/

section PMatrixLcpBasics

/-- **Lemma A.4** (, `[CPS92, Theorem 3.3.4]`): $M \in \mathbb{R}^{n \times
n}$ is a $P$-matrix if and only if $x_j (M x)_j \le 0$ for all $j$ implies $x = 0$. -/
theorem isPMatrix_iff_forall_mul_mulVec_nonpos_imp_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    M.IsPMatrix ↔ ∀ x : n → ℝ, (∀ j, x j * (M *ᵥ x) j ≤ 0) → x = 0 := by
  rw [Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos]
  refine ⟨fun h x hx ↦ ?_, fun h x hx0 ↦ ?_⟩
  · by_contra hx0; obtain ⟨j, hj⟩ := h x hx0; exact not_lt_of_ge (hx j) hj
  · by_contra hnot; push Not at hnot; exact hx0 (h x hnot)

/-- Unique LCP feasibility solution for $P$-matrices (`pm-lcp.tex` lines 4448–4452,
`[CPS92, Theorem 3.3.7]`): if $M \in \mathbb{R}^{n \times n}$ is a $P$-matrix, then
$S_1 \cap S_2$ contains a unique point for every $b \in \mathbb{R}^n$. -/
theorem existsUnique_mem_inter_lcp_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) (b : EuclideanSpace ℝ n) :
    ∃! wStar : EuclideanSpace ℝ (n ⊕ n), wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n := by
  obtain ⟨xStar, hxStar, hxUniq⟩ := hM.existsUnique_isLCPSolution (-b.ofLp)
  let wStar : EuclideanSpace ℝ (n ⊕ n) := WithLp.toLp 2 (Sum.elim xStar (M *ᵥ xStar - b.ofLp))
  refine ⟨wStar, (mem_inter_lcp_iff_isLCPSolution M b wStar).mpr ⟨fun _ ↦ by simp [wStar],
    by simpa [wStar] using hxStar⟩, fun w hw ↦ ?_⟩
  obtain ⟨hy, hx⟩ := (mem_inter_lcp_iff_isLCPSolution M b w).mp hw
  have hxeq : (fun i ↦ w (Sum.inl i)) = xStar := hxUniq _ hx
  ext k; rcases k with j | j
  · simpa [wStar] using congrFun hxeq j
  · simpa [wStar, hxeq] using hy j

end PMatrixLcpBasics

/-! ### 2. Appendix B and Theorem 6.9: Fixed Points for $P$-Matrices -/

section FixedPointsPMatrix

private lemma eq_of_sub_mem_range_transpose_of_pair_nonpos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) {w wBar : EuclideanSpace ℝ (n ⊕ n)}
    (hrange : ∃ y : n → ℝ, (wBar - w).ofLp = (lcpMatrix M)ᵀ *ᵥ y)
    (hpair : ∀ j : n,
      -(wBar (Sum.inl j) - w (Sum.inl j)) * (wBar (Sum.inr j) - w (Sum.inr j)) ≤ 0) :
    w = wBar := by
  have hker := (mem_range_lcpMatrix_transpose_iff M (wBar - w)).mp hrange
  let v : n → ℝ := fun j ↦ (wBar - w) (Sum.inr j)
  have hv0 : v = 0 := (isPMatrix_iff_forall_mul_mulVec_nonpos_imp_zero Mᵀ).mp hM.transpose v
    fun j ↦ by
      have hEq : (Mᵀ *ᵥ v) j = -(wBar - w) (Sum.inl j) := by linarith [hker j]
      rw [hEq]
      have hprod : v j * -(wBar - w) (Sum.inl j) =
          -(wBar (Sum.inl j) - w (Sum.inl j)) * (wBar (Sum.inr j) - w (Sum.inr j)) := by
        simp only [v, PiLp.sub_apply]; ring
      exact hprod ▸ hpair j
  ext k; rcases k with j | j
  · have hj : (wBar - w) (Sum.inl j) + (Mᵀ *ᵥ v) j = 0 := hker j
    rw [hv0, Matrix.mulVec_zero, Pi.zero_apply, add_zero] at hj
    simp only [PiLp.sub_apply] at hj; linarith
  · have hj := congrFun hv0 j
    simp only [v, PiLp.sub_apply, Pi.zero_apply] at hj; linarith

private lemma neg_mul_sub_nonpos_of_mem_metricProjSet_lcpCompSet {a b x y : ℝ}
    (h : (a < b → x = 0 ∧ y = max b 0) ∧
      (b < a → x = max a 0 ∧ y = 0) ∧
      (a = b → (x = 0 ∧ y = max b 0) ∨ (x = max a 0 ∧ y = 0))) :
    -(a - x) * (b - y) ≤ 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨rfl, rfl⟩ := h.1 hab
    rcases le_total b 0 with hb | hb
    · rw [max_eq_right hb, sub_zero, sub_zero]; nlinarith
    · rw [max_eq_left hb, sub_self, mul_zero]
  · rcases h.2.2 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, sub_zero]; nlinarith
    · rw [max_eq_left ha, sub_self, mul_zero]
    · rw [max_eq_right ha, sub_zero]; nlinarith
    · rw [max_eq_left ha, sub_self, neg_zero, zero_mul]
  · obtain ⟨rfl, rfl⟩ := h.2.1 hba
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha, sub_zero, sub_zero]; nlinarith
    · rw [max_eq_left ha, sub_self, neg_zero, zero_mul]

/-- **Appendix B regularity property**: if
$M$ is a $P$-matrix, $w \in P_{S_2}(\bar{w})$, and $\bar{w} - w \in \mathrm{Ran}(A^\top)$ for
$A = [M, -I_n]$, then $w = \bar{w}$. -/
theorem eq_of_mem_metricProjSet_lcpCompSet_of_sub_mem_range_transpose {n : Type*} [Fintype n]
    [DecidableEq n] {M : Matrix n n ℝ} (hM : M.IsPMatrix) {w wBar : EuclideanSpace ℝ (n ⊕ n)}
    (hw : w ∈ Metric.metricProjSet (lcpCompSet n) wBar)
    (hrange : ∃ y : n → ℝ, (wBar - w).ofLp = (lcpMatrix M)ᵀ *ᵥ y) : w = wBar :=
  eq_of_sub_mem_range_transpose_of_pair_nonpos hM hrange fun j ↦
    neg_mul_sub_nonpos_of_mem_metricProjSet_lcpCompSet (mem_metricProjSet_lcpCompSet_iff.mp hw j)

private lemma smul_quadAffineGrad_mem_range_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (M Q : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ (n ⊕ n)) (c : ℝ) :
    ∃ y : n → ℝ, (c • quadAffineGrad (lcpMatrix M) Q b w).ofLp = (lcpMatrix M)ᵀ *ᵥ y := by
  obtain ⟨y, hy⟩ := quadAffineGrad_mem_range_lcpMatrix_transpose M Q b w
  exact ⟨c • y, by rw [WithLp.ofLp_smul, hy, Matrix.mulVec_smul]⟩

/-- Fixed-point characterization of `affinePdmcOp` for $P$-matrices
(, Appendix B(i)). -/
theorem fixedPoints_affinePdmcOp_lcp_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    SetValuedMap.fixedPoints (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam) =
      affineSet (lcpMatrix M) b ∩ lcpCompSet n := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have h1lam : (0 : ℝ) < 1 + (lam : ℝ) := by linarith
  ext w; rw [SetValuedMap.mem_fixedPoints_iff, mem_affinePdmcOp_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hmul : w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w + (lam : ℝ) • p =
        (1 + (lam : ℝ)) • w := by
      have h1 := congrArg ((1 + (lam : ℝ)) • ·) hpeq
      rwa [smul_smul, mul_one_div_cancel h1lam.ne', one_smul] at h1
    have hwp : w - p = (-1 : ℝ) • quadAffineGrad (lcpMatrix M) Q b w := by
      refine smul_right_injective _ hlam'.ne' ?_
      dsimp only
      rw [smul_sub, smul_smul, mul_neg_one, neg_smul]; rw [add_smul, one_smul] at hmul
      exact eq_neg_of_add_eq_zero_left (by
        calc (lam : ℝ) • w - (lam : ℝ) • p + (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w
            = (w + (lam : ℝ) • w) - (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w +
                (lam : ℝ) • p) := by abel
          _ = 0 := by rw [hmul, sub_self])
    have hp_eq : p = w := eq_of_mem_metricProjSet_lcpCompSet_of_sub_mem_range_transpose hM hp
      (hwp ▸ smul_quadAffineGrad_mem_range_transpose M Q b w (-1))
    have hgrad0 : quadAffineGrad (lcpMatrix M) Q b w = 0 := by
      rw [hp_eq, sub_self, neg_one_smul] at hwp; exact neg_eq_zero.mp hwp.symm
    exact ⟨(quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b w).mp
      hgrad0, hp_eq ▸ (Metric.mem_metricProjSet_iff.mp hp).1⟩
  · rintro ⟨hw1, hw2⟩
    have hgrad0 :=
      (quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b w).mpr hw1
    refine ⟨w, Metric.self_mem_metricProjSet hw2, ?_⟩
    rw [hgrad0, smul_zero, sub_zero,
      show w + (lam : ℝ) • w = (1 + (lam : ℝ)) • w by rw [add_smul, one_smul],
      smul_smul, one_div_mul_cancel h1lam.ne', one_smul]

/-- Fixed-point characterization of `affineFbOp` for $P$-matrices
(, Appendix B(ii)). -/
theorem fixedPoints_affineFbOp_lcp_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    SetValuedMap.fixedPoints (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam) =
      affineSet (lcpMatrix M) b ∩ lcpCompSet n := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have h1lam : (0 : ℝ) < 1 + (lam : ℝ) := by linarith
  have hcoef : (lam : ℝ) / (1 + (lam : ℝ)) + 1 / (1 + (lam : ℝ)) = 1 := by
    field_simp [h1lam.ne']; ring
  ext z; rw [SetValuedMap.mem_fixedPoints_iff, mem_affineFbOp_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨w, hw, hweq⟩
    set wBar := z - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b z
    have hmul : (lam : ℝ) • w + wBar = (1 + (lam : ℝ)) • z := by
      have h1 := congrArg ((1 + (lam : ℝ)) • ·) hweq
      rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1lam.ne',
        mul_one_div_cancel h1lam.ne', one_smul] at h1
    have hwBar_w : wBar - w = (-(1 + (lam : ℝ))) • quadAffineGrad (lcpMatrix M) Q b z := by
      refine smul_right_injective _ hlam'.ne' ?_
      dsimp only
      have h1 : (lam : ℝ) • w = (1 + (lam : ℝ)) • z - wBar := eq_sub_of_add_eq hmul
      have h2 : (lam : ℝ) • (wBar - w) = (1 + (lam : ℝ)) • (wBar - z) := by
        rw [smul_sub, h1, smul_sub, add_smul, one_smul, add_smul, one_smul]; module
      have h3 : wBar - z = -((lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b z) := by
        simp only [wBar]; abel
      rw [h2, h3, smul_neg, smul_smul, smul_smul, ← neg_smul]; congr 1; ring
    have hw_eq : w = wBar := eq_of_mem_metricProjSet_lcpCompSet_of_sub_mem_range_transpose hM hw
      (hwBar_w ▸ smul_quadAffineGrad_mem_range_transpose M Q b z (-(1 + (lam : ℝ))))
    have hgrad0 : quadAffineGrad (lcpMatrix M) Q b z = 0 := by
      rw [hw_eq, sub_self] at hwBar_w
      exact (smul_eq_zero.mp hwBar_w.symm).resolve_left (by linarith)
    have hz_eq : w = z := by
      rw [hw_eq, ← add_smul, hcoef, one_smul] at hweq; exact hw_eq.trans hweq
    exact ⟨(quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b z).mp
      hgrad0, hz_eq ▸ (Metric.mem_metricProjSet_iff.mp hw).1⟩
  · rintro ⟨hz1, hz2⟩
    have hgrad0 :=
      (quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b z).mpr hz1
    refine ⟨z, by simpa [hgrad0] using Metric.self_mem_metricProjSet hz2, ?_⟩
    rw [hgrad0, smul_zero, sub_zero, ← add_smul, hcoef, one_smul]

/-- Fixed-point characterization of `affinePsOp` for $P$-matrices
(, Appendix B(iii)). -/
theorem fixedPoints_affinePsOp_lcp_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam) =
      affineSet (lcpMatrix M) b ∩ lcpCompSet n := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  ext w; rw [SetValuedMap.mem_fixedPoints_iff, mem_affinePsOp_iff, Set.mem_inter_iff]
  constructor
  · intro hw
    set wBar := w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w
    have hsub : wBar - w = (-(lam : ℝ)) • quadAffineGrad (lcpMatrix M) Q b w := by
      simp only [wBar, neg_smul]; abel
    have heq : w = wBar := eq_of_mem_metricProjSet_lcpCompSet_of_sub_mem_range_transpose hM hw
      (hsub ▸ smul_quadAffineGrad_mem_range_transpose M Q b w (-(lam : ℝ)))
    have hgrad0 : quadAffineGrad (lcpMatrix M) Q b w = 0 := by
      rw [← heq, sub_self] at hsub; exact (smul_eq_zero.mp hsub.symm).resolve_left (by linarith)
    exact ⟨(quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b w).mp
      hgrad0, (Metric.mem_metricProjSet_iff.mp hw).1⟩
  · rintro ⟨hw1, hw2⟩
    have hgrad0 :=
      (quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b w).mpr hw1
    simpa [hgrad0] using Metric.self_mem_metricProjSet hw2

/-- **Theorem 6.9**: when $M$ is a $P$-matrix and
$Q \in \{(A A^\top)^{-1}, I\}$, the fixed-point sets of PDMC, FB, and PS all coincide with the
unique LCP solution set $S_1 \cap S_2$ for every $\lambda > 0$ (in particular, all
$\lambda \in (0, 1 / L_Q]$). -/
theorem fixedPoints_lcp_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n)
    {lam : ℝ≥0} (hlam : 0 < lam) :
    SetValuedMap.fixedPoints (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam) =
        affineSet (lcpMatrix M) b ∩ lcpCompSet n ∧
      SetValuedMap.fixedPoints (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam) =
        affineSet (lcpMatrix M) b ∩ lcpCompSet n ∧
      SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam) =
        affineSet (lcpMatrix M) b ∩ lcpCompSet n :=
  ⟨fixedPoints_affinePdmcOp_lcp_of_isPMatrix hM hQ b hlam,
    fixedPoints_affineFbOp_lcp_of_isPMatrix hM hQ b hlam,
    fixedPoints_affinePsOp_lcp_of_isPMatrix hM hQ b hlam⟩

end FixedPointsPMatrix

/-! ### 3. Corollary 6.10 and Remark 6.11: Global Convergence and Component Identification -/

section GlobalConvergenceAndIdentification

private lemma tendsto_of_isBounded_of_unique_clusterPt {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {w : ℕ → E} {wStar : E} (hbdd : Bornology.IsBounded (Set.range w))
    (huniq : ∀ z, MapClusterPt z atTop w → z = wStar) : Tendsto w atTop (𝓝 wStar) := by
  by_contra hnot
  rw [Filter.tendsto_iff_forall_eventually_mem] at hnot; push Not at hnot
  obtain ⟨U, hU_nhds, hU_freq⟩ := hnot
  obtain ⟨V, hVU, hV_open, hwStar_V⟩ := mem_nhds_iff.mp hU_nhds
  have hfreq : ∃ᶠ k in atTop, w k ∈ Vᶜ := hU_freq.mono fun k hk hV ↦ hk (hVU hV)
  have hcomp : IsCompact (closure (Set.range w) ∩ Vᶜ) :=
    hbdd.isCompact_closure.inter_right hV_open.isClosed_compl
  obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨z, hz_mem, ψ, hψ_mono, hz_lim⟩ :=
    hcomp.tendsto_subseq fun r ↦ ⟨subset_closure ⟨φ r, rfl⟩, hφ_mem r⟩
  have hcl : MapClusterPt z atTop w := by
    rw [mapClusterPt_iff_frequently]; intro W hW; rw [Filter.frequently_atTop]; intro N
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp (hz_lim.eventually hW)
    obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
      ((hφ_mono.comp hψ_mono).tendsto_atTop.eventually (eventually_ge_atTop N))
    exact ⟨φ (ψ (max R₁ R₂)), hR₂ _ (le_max_right _ _), hR₁ _ (le_max_left _ _)⟩
  exact hz_mem.2 (huniq z hcl ▸ hwStar_V)

private lemma lcpCone_props {n : Type*} (Λ : Finset n) :
    (lcpCone Λ).Nonempty ∧ IsClosed (lcpCone Λ) ∧ Convex ℝ (lcpCone Λ) :=
  ⟨nonempty_lcpCone Λ, isClosed_lcpCone Λ, convex_lcpCone Λ⟩

private lemma lcp_coercive_dist {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n) (Λ : Finset n) :
    Tendsto (fun w ↦ quadAffineObj (lcpMatrix M) Q b w +
        (1 / 2 : ℝ) * Metric.infDist w (lcpCone Λ) ^ 2)
      (cocompact (EuclideanSpace ℝ (n ⊕ n))) atTop :=
  tendsto_atTop_mono (fun w ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset (lcpCone_subset_coordSubspace Λ)
        (nonempty_lcpCone Λ)) 2) (by norm_num)))
    (coordSubspace_coercive_of_rank_submatrix (hasFullRowRank_lcpMatrix M) hQ b
      (lcpMatrix_submatrix_rank_of_isNondegenerate hM Λ))

private lemma lcp_coercive_charIndicator {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n) (Λ : Finset n) :
    Tendsto (fun w ↦ (quadAffineObj (lcpMatrix M) Q b w : EReal) +
        VariationalAnalysis.charIndicator (lcpCone Λ) w)
      (cocompact (EuclideanSpace ℝ (n ⊕ n))) (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro c
  refine ((coordSubspace_coercive_of_rank_submatrix (hasFullRowRank_lcpMatrix M) hQ b
    (lcpMatrix_submatrix_rank_of_isNondegenerate hM Λ)).eventually
      (eventually_gt_atTop c)).mono fun x hx ↦ ?_
  by_cases hxΛ : x ∈ lcpCone Λ
  · rw [VariationalAnalysis.charIndicator_of_mem hxΛ, add_zero, EReal.coe_lt_coe_iff]
    simpa [Metric.infDist_zero_of_mem (lcpCone_subset_coordSubspace Λ hxΛ)] using hx
  · rw [VariationalAnalysis.charIndicator_of_notMem hxΛ, EReal.coe_add_top]
    exact EReal.coe_lt_top c

private lemma tendsto_coe_ereal_top_of_atTop {E : Type*} [TopologicalSpace E] {φ : E → ℝ}
    (hφ : Tendsto φ (cocompact E) atTop) :
    Tendsto (fun w ↦ (φ w : EReal)) (cocompact E) (𝓝 ⊤) :=
  EReal.tendsto_nhds_top_iff_real.mpr fun c ↦
    (hφ.eventually (eventually_gt_atTop c)).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h

private lemma isMinConvexAssump_lcp_pdmc {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n) :
    IsMinConvexAssump (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
      (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
      (fun _ : Fin 1 ↦ quadAffineLip (lcpMatrix M) Q)
      (fun _ : Fin 1 ↦ fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) 1
      (fun (Λ : Finset n) x ↦
        (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2)
      (fun (Λ : Finset n) ↦ Metric.nearestPointProj (lcpCone Λ)) := by
  have hA := hasFullRowRank_lcpMatrix M
  have hgrad_h : ∀ Λ : Finset n, TauCeti.HasLipschitzGrad 1
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2)
      (Metric.nearestPointProj (lcpCone Λ)) := fun Λ ↦
    Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq
      (nonempty_lcpCone Λ) (isClosed_lcpCone Λ) (convex_lcpCone Λ)
  refine isMinConvexAssump_iff.mpr ⟨fun _ ↦ ⟨quadAffineLip_pos hA hQ,
    hasLipschitzGrad_quadAffineObj hA hQ b⟩, fun _ ↦ ⟨?_, ?_, ?_⟩, fun Λ ↦ ?_, fun _ _ Λ ↦ ?_⟩
  · convert isClosed_univ using 1
    ext x; exact iff_of_true (EReal.coe_ne_top _) (Set.mem_univ x)
  · refine isRhoConvex_iff.mpr ⟨TauCeti.isProper_coe _, fun p hp q hq a c ha hc hac ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, one_div, sub_self, EReal.coe_zero,
      EReal.coe_nonneg, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢; nlinarith
  · exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (n ⊕ n) ↦
        (1 / 2 : ℝ) * ‖x‖ ^ 2).continuousOn).congr fun _ _ ↦ by simp only [EReal.toReal_coe]
  · exact ⟨Optimization.convexOn_half_norm_sq_sub_half_infDist_sq
      (nonempty_lcpCone Λ) (isClosed_lcpCone Λ) (convex_lcpCone Λ),
      (hgrad_h Λ).hasFDerivAt, (hgrad_h Λ).continuous_grad⟩
  · have hfn : (fun x : EuclideanSpace ℝ (n ⊕ n) ↦
        (((quadAffineObj (lcpMatrix M) Q b x -
          ((1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2) : ℝ) : EReal) +
          (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))) =
      fun x ↦ ((quadAffineObj (lcpMatrix M) Q b x +
        (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2 : ℝ) : EReal) := by
      ext x; rw [← EReal.coe_add]; congr 1; ring
    rw [hfn]; exact tendsto_coe_ereal_top_of_atTop (lcp_coercive_dist hM hQ b Λ)

private lemma isMinConvexAssump_lcp_fb {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n) :
    IsMinConvexAssump (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
      (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
      (fun _ : Fin 1 ↦ quadAffineLip (lcpMatrix M) Q)
      (fun (Λ : Finset n) x ↦ (((1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2 : ℝ) : EReal)) 0
      (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ)
      (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n)) := by
  have hA := hasFullRowRank_lcpMatrix M
  refine isMinConvexAssump_iff.mpr ⟨fun _ ↦ ⟨quadAffineLip_pos hA hQ,
    hasLipschitzGrad_quadAffineObj hA hQ b⟩, fun Λ ↦ ⟨?_, ?_, ?_⟩, fun _ ↦ ?_, fun _ Λ k ↦ ?_⟩
  · convert isClosed_univ using 1
    ext x; exact iff_of_true (EReal.coe_ne_top _) (Set.mem_univ x)
  · refine isRhoConvex_zero_iff_convex_epigraph.mpr ⟨TauCeti.isProper_coe _, ?_⟩
    have hcv := Optimization.convexOn_half_infDist_sq
      (nonempty_lcpCone Λ) (isClosed_lcpCone Λ) (convex_lcpCone Λ)
    intro p hp q hq a c ha hc hac
    have h1 := hcv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hc hac
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq h1 ⊢; nlinarith
  · exact (((Optimization.hasLipschitzGrad_half_infDist_sq (nonempty_lcpCone Λ)
      (isClosed_lcpCone Λ) (convex_lcpCone Λ)).continuous).continuousOn).congr fun _ _ ↦ by
        simp only [EReal.toReal_coe]
  · refine ⟨convexOn_const 0 convex_univ, fun x ↦ ?_, continuous_const⟩
    change HasFDerivAt (fun _ : EuclideanSpace ℝ (n ⊕ n) ↦ (0 : ℝ)) (innerSL ℝ 0) x
    simpa using hasFDerivAt_const (0 : ℝ) x
  · have hfn : (fun x : EuclideanSpace ℝ (n ⊕ n) ↦
        (((quadAffineObj (lcpMatrix M) Q b x -
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ) k x : ℝ) : EReal) +
          (((1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2 : ℝ) : EReal))) =
      fun x ↦ ((quadAffineObj (lcpMatrix M) Q b x +
        (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2 : ℝ) : EReal) := by
      ext x; simp only [Pi.zero_apply, sub_zero, ← EReal.coe_add]
    rw [hfn]; exact tendsto_coe_ereal_top_of_atTop (lcp_coercive_dist hM hQ b Λ)

private lemma isMinConvexAssump_lcp_ps {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) {Q : Matrix n n ℝ}
    (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1) (b : EuclideanSpace ℝ n) :
    IsMinConvexAssump (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
      (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
      (fun _ : Fin 1 ↦ quadAffineLip (lcpMatrix M) Q)
      (fun (Λ : Finset n) ↦ VariationalAnalysis.charIndicator (lcpCone Λ)) 0
      (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ)
      (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n)) :=
  isMinConvexAssump_charIndicator
    (fun _ ↦ ⟨quadAffineLip_pos (hasFullRowRank_lcpMatrix M) hQ,
      hasLipschitzGrad_quadAffineObj (hasFullRowRank_lcpMatrix M) hQ b⟩)
    lcpCone_props (fun _ Λ ↦ lcp_coercive_charIndicator hM hQ b Λ)

private lemma lcp_ps_op_eq {n : Type*} [Fintype n] [DecidableEq n] (M Q : Matrix n n ℝ)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam : 0 < lam) :
    affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam =
      pdmcOp (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
        (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
        (fun (Λ : Finset n) ↦ VariationalAnalysis.charIndicator (lcpCone Λ))
        (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ)
        (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n)) lam := by
  rw [lcpCompSet_eq_iUnion_lcpCone]
  exact funext fun x ↦ (affinePsOp_eq_psOp (lcpMatrix M) Q b lcpCone_props hlam x).trans
    ((psOp_def _ _ _ lam x).trans (fbOp_def _ _ _ lam x))

/-- **Corollary 6.10**: when $M$ is a $P$-matrix and
$w^*$ is the unique point in $S_1 \cap S_2$, unaccelerated PDMC ($\lambda \in (0, 1/L_Q]$),
FB ($\lambda \in (0, 1/L_Q)$), PS ($\lambda \in (0, 1/L_Q)$, with local $Q$-linear rate), and
their accelerated versions via Algorithm 2 all converge globally
to $w^*$. -/
theorem lcp_global_Pmatrix_cor {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ (n ⊕ n)}
    (hwStar : wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n) :
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ (n ⊕ n),
        SetValuedMap.IsFixedPtSeq (affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam) w →
        Tendsto w atTop (𝓝 wStar)) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ (n ⊕ n),
        SetValuedMap.IsFixedPtSeq (affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam) w →
        Tendsto w atTop (𝓝 wStar)) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ w : ℕ → EuclideanSpace ℝ (n ⊕ n),
        SetValuedMap.IsFixedPtSeq (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam) w →
        Tendsto w atTop (𝓝 wStar) ∧
          ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
            ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ (σ : ℝ) (w : ℕ → EuclideanSpace ℝ (n ⊕ n)) (t : ℕ → ℝ),
        IsAccelPdmcSeq (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
          (fun (Λ : Finset n) x ↦
            (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2)
          (fun (Λ : Finset n) ↦ Metric.nearestPointProj (lcpCone Λ)) lam σ w t →
        Tendsto w atTop (𝓝 wStar)) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ (σ : ℝ) (w : ℕ → EuclideanSpace ℝ (n ⊕ n)) (t : ℕ → ℝ),
        IsAccelPdmcSeq (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
          (fun (Λ : Finset n) x ↦ (((1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2 : ℝ) : EReal))
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ)
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n)) lam σ w t →
        Tendsto w atTop (𝓝 wStar)) ∧
    (∀ (lam : ℝ≥0), 0 < lam → (lam : ℝ) < (quadAffineLip (lcpMatrix M) Q)⁻¹ →
      ∀ (σ : ℝ) (w : ℕ → EuclideanSpace ℝ (n ⊕ n)) (t : ℕ → ℝ),
        IsAccelPdmcSeq (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
          (fun (Λ : Finset n) ↦ VariationalAnalysis.charIndicator (lcpCone Λ))
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ)
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n)) lam σ w t →
        Tendsto w atTop (𝓝 wStar)) := by
  have hMnd := isNondegenerateMatrix_of_isPMatrix hM
  have hnd := lcp_global_nondegenerate hMnd hQ b
  have huniq : ∀ z, z ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n → z = wStar := by
    obtain ⟨u, _, hu⟩ := existsUnique_mem_inter_lcp_of_isPMatrix hM b
    exact fun z hz ↦ (hu z hz).trans (hu wStar hwStar).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hpos hle w hw
    obtain ⟨hbdd, hcl, _, _⟩ := hnd.1 lam hpos hle w hw
    exact tendsto_of_isBounded_of_unique_clusterPt hbdd fun z hz ↦
      huniq z (fixedPoints_affinePdmcOp_lcp_of_isPMatrix hM hQ b hpos ▸ hcl z hz)
  · intro lam hpos hlt w hw
    obtain ⟨hbdd, hcl, _, _⟩ := hnd.2.1 lam hpos hlt w hw
    exact tendsto_of_isBounded_of_unique_clusterPt hbdd fun z hz ↦
      huniq z (fixedPoints_affineFbOp_lcp_of_isPMatrix hM hQ b hpos ▸ hcl z hz)
  · intro lam hpos hlt w hw
    obtain ⟨_, _, ⟨z₀, hz₀, hz₀_fix⟩, hlin⟩ := hnd.2.2 lam hpos hlt w hw
    have hz₀_eq : z₀ = wStar :=
      huniq z₀ (fixedPoints_affinePsOp_lcp_of_isPMatrix hM hQ b hpos ▸ hz₀_fix)
    subst hz₀_eq
    have hgrad0 :=
      (quadAffineGrad_eq_zero_iff_mem_affineSet (hasFullRowRank_lcpMatrix M) hQ b z₀).mpr hwStar.1
    refine hlin z₀ hz₀ ?_
    rw [affinePsOp_def, hgrad0, smul_zero, sub_zero,
      Metric.metricProjSet_eq_singleton_of_mem hwStar.2]
    exact Set.subsingleton_singleton
  · intro lam hpos hle σ w t hacc
    have hconv : Convex ℝ {p : EuclideanSpace ℝ (n ⊕ n) × ℝ |
        (⨅ _ : Fin 1, (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 : ℝ) : EReal)) ≤ (p.2 : EReal)} := by
      have hcv := Optimization.convexOn_half_infDist_sq (H := EuclideanSpace ℝ (n ⊕ n))
        (R := {0}) ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
      intro p hp q hq a c ha hc hac
      have h1 := hcv.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hc hac
      simp only [Metric.infDist_singleton, dist_zero_right, smul_eq_mul] at h1
      simp only [ciInf_const, Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
        Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢; nlinarith
    obtain ⟨hbdd, hcl⟩ := bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq_of_convex
      (isMinConvexAssump_lcp_pdmc hMnd hQ b) hconv hpos (by simpa using hle) hacc
    have hop : affinePdmcOp (lcpMatrix M) Q b (lcpCompSet n) lam =
        pdmcOp (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal))
          (fun (Λ : Finset n) x ↦
            (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2)
          (fun (Λ : Finset n) ↦ Metric.nearestPointProj (lcpCone Λ)) lam := by
      rw [lcpCompSet_eq_iUnion_lcpCone]
      exact funext (affinePdmcOp_eq_pdmcOp (lcpMatrix M) Q b lcpCone_props hpos)
    exact tendsto_of_isBounded_of_unique_clusterPt hbdd fun z hz ↦
      huniq z (fixedPoints_affinePdmcOp_lcp_of_isPMatrix hM hQ b hpos ▸ (hop.symm ▸ hcl z hz))
  · intro lam hpos hlt σ w t hacc
    have hlam_min : ((lam : ℝ) : EReal) < min (rhoStepThreshold 0)
        (((pdmcLipMax (fun _ : Fin 1 ↦ quadAffineLip (lcpMatrix M) Q))⁻¹ : ℝ) : EReal) := by
      rw [rhoStepThreshold_of_nonneg le_rfl, min_eq_right le_top, EReal.coe_lt_coe_iff]
      simpa using hlt
    obtain ⟨hbdd, hcl⟩ := bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq
      (isMinConvexAssump_lcp_fb hMnd hQ b) hpos hlam_min hacc
    have hop : affineFbOp (lcpMatrix M) Q b (lcpCompSet n) lam =
        pdmcOp (fun _ : Fin 1 ↦ quadAffineObj (lcpMatrix M) Q b)
          (fun _ : Fin 1 ↦ quadAffineGrad (lcpMatrix M) Q b)
          (fun (Λ : Finset n) x ↦ (((1 / 2 : ℝ) * Metric.infDist x (lcpCone Λ) ^ 2 : ℝ) : EReal))
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → ℝ)
          (0 : Fin 1 → EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n)) lam := by
      rw [lcpCompSet_eq_iUnion_lcpCone]
      exact funext fun x ↦ (affineFbOp_eq_fbOp (lcpMatrix M) Q b lcpCone_props hpos x).trans
        (fbOp_def _ _ _ lam x)
    exact tendsto_of_isBounded_of_unique_clusterPt hbdd fun z hz ↦
      huniq z (fixedPoints_affineFbOp_lcp_of_isPMatrix hM hQ b hpos ▸ (hop.symm ▸ hcl z hz))
  · intro lam hpos hlt σ w t hacc
    have hlam_min : ((lam : ℝ) : EReal) < min (rhoStepThreshold 0)
        (((pdmcLipMax (fun _ : Fin 1 ↦ quadAffineLip (lcpMatrix M) Q))⁻¹ : ℝ) : EReal) := by
      rw [rhoStepThreshold_of_nonneg le_rfl, min_eq_right le_top, EReal.coe_lt_coe_iff]
      simpa using hlt
    obtain ⟨hbdd, hcl⟩ := bounded_and_cluster_mem_fixedPoints_of_isAccelPdmcSeq
      (isMinConvexAssump_lcp_ps hMnd hQ b) hpos hlam_min hacc
    exact tendsto_of_isBounded_of_unique_clusterPt hbdd fun z hz ↦
      huniq z (fixedPoints_affinePsOp_lcp_of_isPMatrix hM hQ b hpos ▸
        ((lcp_ps_op_eq M Q b hpos).symm ▸ hcl z hz))

/-- **Remark 6.11**: for any nondegenerate matrix $M$ and any
sequence $w_k \to w^* \in S_1 \cap S_2$, (a) after finitely many steps every active orthant cone
$R_{\iota(\Lambda)}$ containing $w_k$ also contains $w^*$, and (b) for every $\Lambda$ with
$w^* \in R_{\iota(\Lambda)}$, $w^*$ is the unique solution in
`ProperCone.coordSubspace (lcpIndexFinset Λ : Set _)` of the $n \times n$ linear system
$A w = b$. -/
theorem lcp_component_identification_and_linear_system {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M) (b : EuclideanSpace ℝ n)
    {w : ℕ → EuclideanSpace ℝ (n ⊕ n)} {wStar : EuclideanSpace ℝ (n ⊕ n)}
    (hwStar : wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n)
    (hlim : Tendsto w atTop (𝓝 wStar)) :
    (∃ N, ∀ k ≥ N, ∀ Λ : Finset n, w k ∈ lcpCone Λ → wStar ∈ lcpCone Λ) ∧
      ∀ Λ : Finset n, wStar ∈ lcpCone Λ →
        ∀ z ∈ (ProperCone.coordSubspace (lcpIndexFinset Λ : Set (n ⊕ n)) :
          Set (EuclideanSpace ℝ (n ⊕ n))),
          lcpMatrix M *ᵥ z.ofLp = b.ofLp ↔ z = wStar := by
  constructor
  · let U : Set (EuclideanSpace ℝ (n ⊕ n)) :=
      ⋂ (Λ : Finset n) (_ : wStar ∉ lcpCone Λ), (lcpCone Λ)ᶜ
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun Λ ↦ isOpen_iInter_of_finite fun _ ↦
      (isClosed_lcpCone Λ).isOpen_compl
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      hlim.eventually (hU_open.mem_nhds
        (by simp only [U, Set.mem_iInter, Set.mem_compl_iff]; tauto))
    exact ⟨N, fun k hk Λ hwk ↦ Classical.byContradiction fun hnot ↦
      (Set.mem_iInter.mp (Set.mem_iInter.mp (hN k hk) Λ) hnot) hwk⟩
  · intro Λ hwStar_Λ z hz_sub
    refine ⟨fun hz_aff ↦ ?_, fun h ↦ h ▸ mem_affineSet_iff.mp hwStar.1⟩
    obtain ⟨ν, hν_pos, hbd⟩ := lcpMatrix_lower_bound_coordSubspace_of_isNondegenerate hM
    have hdiff_sub : z - wStar ∈ (ProperCone.coordSubspace (lcpIndexFinset Λ : Set (n ⊕ n)) :
        Set (EuclideanSpace ℝ (n ⊕ n))) :=
      ProperCone.mem_coordSubspace_iff.mpr fun k hk ↦ by
        simp [ProperCone.mem_coordSubspace_iff.mp hz_sub k hk,
          ProperCone.mem_coordSubspace_iff.mp (lcpCone_subset_coordSubspace Λ hwStar_Λ) k hk]
    have hA0 : (lcpMatrix M).toEuclideanLin (z - wStar) = 0 := by
      rw [Matrix.toLpLin_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, hz_aff,
        mem_affineSet_iff.mp hwStar.1, sub_self]; rfl
    have hle := hbd Λ (z - wStar) hdiff_sub
    rw [hA0, norm_zero, zero_pow two_ne_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by nlinarith) (sq_nonneg _))))

end GlobalConvergenceAndIdentification

/-! ### 4. Appendix A and Theorem 6.12: Strict Descent and Lyapunov Property for $P$-Matrices -/

section AppendixALyapunov

private lemma quadAffine_majorizer_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹)
    (w z : EuclideanSpace ℝ (n ⊕ n)) :
    quadAffineObj (lcpMatrix M) Q b z ≤
      quadAffineObj (lcpMatrix M) Q b w + ⟪quadAffineGrad (lcpMatrix M) Q b w, z - w⟫ +
        (1 / (2 * (lam : ℝ))) * ‖z - w‖ ^ 2 := by
  have hA := hasFullRowRank_lcpMatrix M
  have hL_pos := quadAffineLip_pos hA hQ
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam_pos
  have hlip := (hasLipschitzGrad_quadAffineObj hA hQ b).apply_le_add_inner_add_div_norm_sq w z
  have hL_le : quadAffineLip (lcpMatrix M) Q / 2 ≤ 1 / (2 * (lam : ℝ)) := by
    have h1 : (lam : ℝ) * quadAffineLip (lcpMatrix M) Q ≤ 1 := by
      simpa [inv_mul_cancel₀ hL_pos.ne'] using mul_le_mul_of_nonneg_right hlam_le hL_pos.le
    rw [div_le_div_iff₀ two_pos (by positivity)]; linarith
  nlinarith [sq_nonneg ‖z - w‖]

private lemma quadAffine_majorizer_complete_sq {n : Type*} [Fintype n] [DecidableEq n]
    (M Q : Matrix n n ℝ) (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (w z : EuclideanSpace ℝ (n ⊕ n)) :
    quadAffineObj (lcpMatrix M) Q b w + ⟪quadAffineGrad (lcpMatrix M) Q b w, z - w⟫ +
        (1 / (2 * (lam : ℝ))) * ‖z - w‖ ^ 2 =
      quadAffineObj (lcpMatrix M) Q b w -
        ((lam : ℝ) / 2) * ‖quadAffineGrad (lcpMatrix M) Q b w‖ ^ 2 +
        (1 / (2 * (lam : ℝ))) * ‖z - (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w)‖ ^ 2 := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam_pos
  have hnorm : ‖z - (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w)‖ ^ 2 =
      ‖z - w‖ ^ 2 + 2 * (lam : ℝ) * ⟪quadAffineGrad (lcpMatrix M) Q b w, z - w⟫ +
        (lam : ℝ) ^ 2 * ‖quadAffineGrad (lcpMatrix M) Q b w‖ ^ 2 := by
    rw [show z - (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w) =
        (z - w) + (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w by abel,
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam'.le, mul_pow,
      real_inner_smul_right, real_inner_comm (z - w)]
    ring
  rw [hnorm]; field_simp [hlam'.ne']; ring

private lemma quadAffine_majorizer_ps_le {n : Type*} [Fintype n] [DecidableEq n]
    (M Q : Matrix n n ℝ) (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    {w wPlus z : EuclideanSpace ℝ (n ⊕ n)}
    (hwPlus : wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w)
    (hz : z ∈ lcpCompSet n) :
    quadAffineObj (lcpMatrix M) Q b w + ⟪quadAffineGrad (lcpMatrix M) Q b w, wPlus - w⟫ +
        (1 / (2 * (lam : ℝ))) * ‖wPlus - w‖ ^ 2 ≤
      quadAffineObj (lcpMatrix M) Q b w + ⟪quadAffineGrad (lcpMatrix M) Q b w, z - w⟫ +
        (1 / (2 * (lam : ℝ))) * ‖z - w‖ ^ 2 := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam_pos
  rw [quadAffine_majorizer_complete_sq M Q b hlam_pos w wPlus,
    quadAffine_majorizer_complete_sq M Q b hlam_pos w z]
  have hmin := (Metric.mem_metricProjSet_iff.mp (mem_affinePsOp_iff.mp hwPlus)).2 z hz
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev _ wPlus, norm_sub_rev _ z] at hmin
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmin 2)
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (lam : ℝ)))]

/-- **Lemma A.1**: if $w \in R_{\iota(\Lambda)}$,
$w^+ \in T_{\mathrm{PS}}^{\lambda}(w)$ with $\lambda \in (0, 1/L_Q]$, and
$\hat{w} = P_{R_{\iota(\Lambda)}}(w - \lambda \nabla f_Q(w)) \ne w$, then $f_Q(w^+) < f_Q(w)$. -/
theorem quadAffineObj_lt_of_nearestPointProj_lcpCone_ne {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹) {Λ : Finset n}
    {w wPlus : EuclideanSpace ℝ (n ⊕ n)} (hwΛ : w ∈ lcpCone Λ)
    (hwPlus : wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w)
    (hne : Metric.nearestPointProj (lcpCone Λ)
      (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w) ≠ w) :
    quadAffineObj (lcpMatrix M) Q b wPlus < quadAffineObj (lcpMatrix M) Q b w := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam_pos
  set wBar := w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w
  set wHat := Metric.nearestPointProj (lcpCone Λ) wBar
  have hunp : wBar ∈ Metric.unpSet (lcpCone Λ) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_lcpCone Λ)
      (isClosed_lcpCone Λ) (convex_lcpCone Λ)]; exact Set.mem_univ wBar
  obtain ⟨hwHat_mem, hwHat_inner⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero
    (convex_lcpCone Λ)).mp (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp)
  have hinner_le : ⟪wBar - wHat, w - wHat⟫ ≤ 0 := hwHat_inner w hwΛ
  have hid : (lam : ℝ) * ⟪quadAffineGrad (lcpMatrix M) Q b w, wHat - w⟫ =
      ⟪wBar - wHat, w - wHat⟫ - ‖wHat - w‖ ^ 2 := by
    have ha : ⟪w - wHat, wHat - w⟫ = -‖wHat - w‖ ^ 2 := by
      rw [show w - wHat = -(wHat - w) by abel, inner_neg_left, real_inner_self_eq_norm_sq]
    have hb : ⟪wHat - wBar, wHat - w⟫ = ⟪wBar - wHat, w - wHat⟫ := by
      rw [show wHat - wBar = -(wBar - wHat) by abel, show wHat - w = -(w - wHat) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    rw [← real_inner_smul_left,
      show (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w = (w - wHat) + (wHat - wBar) by
        simp only [wBar]; abel, inner_add_left, ha, hb]; ring
  have hinner_div : ⟪quadAffineGrad (lcpMatrix M) Q b w, wHat - w⟫ ≤
      -(1 / (lam : ℝ)) * ‖wHat - w‖ ^ 2 := by
    have hc : (lam : ℝ) * (-(1 / (lam : ℝ)) * ‖wHat - w‖ ^ 2) = -‖wHat - w‖ ^ 2 := by
      field_simp [hlam'.ne']
    exact le_of_mul_le_mul_left (by linarith) hlam'
  have h1 := quadAffine_majorizer_le hQ b hlam_pos hlam_le w wPlus
  have h2 := quadAffine_majorizer_ps_le M Q b hlam_pos hwPlus
    (lcpCone_subset_lcpCompSet Λ hwHat_mem)
  have hpos_norm : 0 < ‖wHat - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcoeff : 1 / (2 * (lam : ℝ)) - 1 / (lam : ℝ) = -(1 / (2 * (lam : ℝ))) := by
    field_simp [hlam'.ne']; ring
  have hstrict : (0 : ℝ) < (1 / (2 * (lam : ℝ))) * ‖wHat - w‖ ^ 2 := by positivity
  have hcomb : -(1 / (lam : ℝ)) * ‖wHat - w‖ ^ 2 + (1 / (2 * (lam : ℝ))) * ‖wHat - w‖ ^ 2 =
      -((1 / (2 * (lam : ℝ))) * ‖wHat - w‖ ^ 2) := by
    calc -(1 / (lam : ℝ)) * ‖wHat - w‖ ^ 2 + (1 / (2 * (lam : ℝ))) * ‖wHat - w‖ ^ 2
        = (1 / (2 * (lam : ℝ)) - 1 / (lam : ℝ)) * ‖wHat - w‖ ^ 2 := by ring
      _ = -((1 / (2 * (lam : ℝ))) * ‖wHat - w‖ ^ 2) := by rw [hcoeff]; ring
  dsimp only [wHat] at hinner_div hstrict hcomb
  linarith

/-- **Definition A.2**: a point $w$ is a **nondegenerate point**
with respect to a family of sets $\{R_i\}_{i \in I}$ if there is a unique index $i$ with
$w \in R_i$. -/
def IsNondegeneratePoint {E ι : Type*} (R : ι → Set E) (w : E) : Prop :=
  ∃! i : ι, w ∈ R i

/-- Definitional unfolding of `IsNondegeneratePoint`. -/
theorem isNondegeneratePoint_def {E ι : Type*} (R : ι → Set E) (w : E) :
    IsNondegeneratePoint R w = (∃! i : ι, w ∈ R i) := by rfl

/-- Characterization of `IsNondegeneratePoint`. -/
@[simp, grind =]
theorem isNondegeneratePoint_iff {E ι : Type*} {R : ι → Set E} {w : E} :
    IsNondegeneratePoint R w ↔ ∃! i : ι, w ∈ R i := by rfl

/-- For $w \in S_2$, $w$ is a nondegenerate point with respect to the orthant faces
$\{R_{\iota(\Lambda)}\}$ iff $(w_j, w_{n+j}) \ne (0, 0)$ for every $j$. -/
theorem isNondegeneratePoint_lcpCone_iff {n : Type*} [Finite n] {w : EuclideanSpace ℝ (n ⊕ n)}
    (hw : w ∈ lcpCompSet n) :
    IsNondegeneratePoint lcpCone w ↔ ∀ j : n, w (Sum.inl j) ≠ 0 ∨ w (Sum.inr j) ≠ 0 := by
  classical
  constructor
  · rintro ⟨Λ, hwΛ, huniq⟩ j; by_contra hboth; push Not at hboth
    have ⟨hwL, hwR⟩ := mem_lcpCone_iff.mp hwΛ
    have hins : w ∈ lcpCone (insert j Λ) := mem_lcpCone_iff.mpr ⟨fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkΛ
      · exact ⟨by rw [hboth.1], hboth.2⟩
      · exact hwL k hkΛ, fun k hk ↦ hwR k fun h ↦ hk (Finset.mem_insert_of_mem h)⟩
    have herase : w ∈ lcpCone (Λ.erase j) := mem_lcpCone_iff.mpr
      ⟨fun k hk ↦ hwL k (Finset.mem_of_mem_erase hk), fun k hk ↦ by
        by_cases hkj : k = j
        · subst hkj; exact ⟨hboth.1, by rw [hboth.2]⟩
        · exact hwR k fun h ↦ hk (Finset.mem_erase.mpr ⟨hkj, h⟩)⟩
    have heq : insert j Λ = Λ.erase j := (huniq _ hins).trans (huniq _ herase).symm
    exact Finset.notMem_erase j Λ (heq ▸ Finset.mem_insert_self j Λ)
  · intro hne; rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hw
    obtain ⟨Λ, hwΛ⟩ := hw; have ⟨hwL, hwR⟩ := mem_lcpCone_iff.mp hwΛ
    refine ⟨Λ, hwΛ, fun Λ' hwΛ' ↦ ?_⟩
    have ⟨hwL', hwR'⟩ := mem_lcpCone_iff.mp hwΛ'
    ext j; constructor
    · intro hj'; by_contra hj; rcases hne j with hL | hR
      · exact hL (hwR j hj).1
      · exact hR (hwL' j hj').2
    · intro hj; by_contra hj'; rcases hne j with hL | hR
      · exact hL (hwR' j hj').1
      · exact hR (hwL j hj).2

/-- **Proposition A.3**: if $M$ is nondegenerate,
$w \in S_2 \setminus \mathrm{Fix}(T_{\mathrm{PS}}^{\lambda})$ is a nondegenerate point, and
$w^+ \in T_{\mathrm{PS}}^{\lambda}(w)$ with $\lambda \in (0, 1/L_Q]$, then
$f_Q(w^+) < f_Q(w)$. -/
theorem quadAffineObj_lt_of_isNondegeneratePoint {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹)
    {w wPlus : EuclideanSpace ℝ (n ⊕ n)} (hw : w ∈ lcpCompSet n)
    (hnotfix : w ∉ SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam))
    (hnd : IsNondegeneratePoint lcpCone w)
    (hwPlus : wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w) :
    quadAffineObj (lcpMatrix M) Q b wPlus < quadAffineObj (lcpMatrix M) Q b w := by
  obtain ⟨Λ, hwΛ, _⟩ := isNondegeneratePoint_iff.mp hnd
  have ⟨hwL, hwR⟩ := mem_lcpCone_iff.mp hwΛ
  refine quadAffineObj_lt_of_nearestPointProj_lcpCone_ne hQ b hlam_pos hlam_le hwΛ hwPlus ?_
  intro heq; set wBar := w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w
  have hne := (isNondegeneratePoint_lcpCone_iff hw).mp hnd
  have hcomp : ∀ j : n, (wBar - w) (Sum.inl j) * (wBar - w) (Sum.inr j) = 0 := fun j ↦ by
    by_cases hj : j ∈ Λ
    · have hLpos : 0 < w (Sum.inl j) :=
        lt_of_le_of_ne (hwL j hj).1 ((hne j).resolve_right (not_not.mpr (hwL j hj).2)).symm
      have hproj := congrFun (congrArg WithLp.ofLp heq) (Sum.inl j)
      simp only [nearestPointProj_lcpCone_inl, hj, ↓reduceIte] at hproj
      have hbar_pos : 0 < wBar (Sum.inl j) := by
        by_contra hle; push Not at hle; rw [max_eq_right hle] at hproj; linarith
      rw [max_eq_left hbar_pos.le] at hproj; simp [PiLp.sub_apply, hproj]
    · have hRpos : 0 < w (Sum.inr j) :=
        lt_of_le_of_ne (hwR j hj).2 ((hne j).resolve_left (not_not.mpr (hwR j hj).1)).symm
      have hproj := congrFun (congrArg WithLp.ofLp heq) (Sum.inr j)
      simp only [nearestPointProj_lcpCone_inr, hj, ↓reduceIte] at hproj
      have hbar_pos : 0 < wBar (Sum.inr j) := by
        by_contra hle; push Not at hle; rw [max_eq_right hle] at hproj; linarith
      rw [max_eq_left hbar_pos.le] at hproj; simp [PiLp.sub_apply, hproj]
  have hsub : wBar - w = (-(lam : ℝ)) • quadAffineGrad (lcpMatrix M) Q b w := by
    simp only [wBar, neg_smul]; abel
  have hrange := (mem_range_lcpMatrix_transpose_iff M (wBar - w)).mp
    (hsub ▸ smul_quadAffineGrad_mem_range_transpose M Q b w (-(lam : ℝ)))
  have hwBar_eq : wBar = w :=
    sub_eq_zero.mp (eq_zero_of_isNondegenerate_of_range_transpose_of_compl hM hrange hcomp)
  exact hnotfix (by
    rw [SetValuedMap.mem_fixedPoints_iff, mem_affinePsOp_iff]
    change w ∈ Metric.metricProjSet (lcpCompSet n) wBar
    rw [hwBar_eq]; exact Metric.self_mem_metricProjSet hw)

/-- Degenerate escape index set $\Gamma(w) = \{j : w_j = w_{n+j} = 0 \text{ and }
(\bar{w}_j, \bar{w}_{n+j}) \notin \mathbb{R}^2_-\}$. -/
def lcpEscapeSet {n : Type*} (w wBar : EuclideanSpace ℝ (n ⊕ n)) : Set n :=
  {j | w (Sum.inl j) = 0 ∧ w (Sum.inr j) = 0 ∧ ¬(wBar (Sum.inl j) ≤ 0 ∧ wBar (Sum.inr j) ≤ 0)}

/-- Definitional unfolding of `lcpEscapeSet`. -/
theorem lcpEscapeSet_def {n : Type*} (w wBar : EuclideanSpace ℝ (n ⊕ n)) :
    lcpEscapeSet w wBar =
      {j | w (Sum.inl j) = 0 ∧ w (Sum.inr j) = 0 ∧
        ¬(wBar (Sum.inl j) ≤ 0 ∧ wBar (Sum.inr j) ≤ 0)} := by rfl

/-- Membership characterization of `lcpEscapeSet`. -/
@[simp, grind =]
theorem mem_lcpEscapeSet_iff {n : Type*} {w wBar : EuclideanSpace ℝ (n ⊕ n)} {j : n} :
    j ∈ lcpEscapeSet w wBar ↔
      w (Sum.inl j) = 0 ∧ w (Sum.inr j) = 0 ∧
        ¬(wBar (Sum.inl j) ≤ 0 ∧ wBar (Sum.inr j) ≤ 0) := by rfl

/-- **Lemma A.5**: if $w \in R_{\iota(\Lambda)}$,
$w = P_{R_{\iota(\Lambda)}}(w - \lambda \nabla f_Q(w))$, $w^+ \in T_{\mathrm{PS}}^{\lambda}(w)$
with $\lambda \in (0, 1/L_Q]$, and $\Gamma(w) \ne \emptyset$, then $f_Q(w^+) < f_Q(w)$. -/
theorem quadAffineObj_lt_of_lcpEscapeSet_nonempty {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹) {Λ : Finset n}
    {w wPlus : EuclideanSpace ℝ (n ⊕ n)} (hwΛ : w ∈ lcpCone Λ)
    (hwPlus : wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w)
    (hproj : w = Metric.nearestPointProj (lcpCone Λ)
      (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w))
    (hΓ : (lcpEscapeSet w (w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w)).Nonempty) :
    quadAffineObj (lcpMatrix M) Q b wPlus < quadAffineObj (lcpMatrix M) Q b w := by
  set wBar := w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w
  have ⟨hwL, hwR⟩ := mem_lcpCone_iff.mp hwΛ
  obtain ⟨j₀, hj₀L, hj₀R, hj₀_not⟩ := hΓ
  by_cases hj₀Λ : j₀ ∈ Λ
  · let Λ' : Finset n := Λ.erase j₀
    have hwΛ' : w ∈ lcpCone Λ' := mem_lcpCone_iff.mpr
      ⟨fun k hk ↦ hwL k (Finset.mem_of_mem_erase hk), fun k hk ↦ by
        by_cases hkj : k = j₀
        · subst hkj; exact ⟨hj₀L, by rw [hj₀R]⟩
        · exact hwR k fun h ↦ hk (Finset.mem_erase.mpr ⟨hkj, h⟩)⟩
    have hL_le : wBar (Sum.inl j₀) ≤ 0 := by
      have h0 := congrFun (congrArg WithLp.ofLp hproj) (Sum.inl j₀)
      simp only [nearestPointProj_lcpCone_inl, hj₀Λ, ↓reduceIte, hj₀L] at h0
      exact max_eq_right_iff.mp h0.symm
    have hR_pos : 0 < wBar (Sum.inr j₀) := by
      by_contra hle; push Not at hle; exact hj₀_not ⟨hL_le, hle⟩
    refine quadAffineObj_lt_of_nearestPointProj_lcpCone_ne hQ b hlam_pos hlam_le hwΛ' hwPlus
      fun heq ↦ ?_
    have h1 := congrFun (congrArg WithLp.ofLp heq) (Sum.inr j₀)
    have hnot : j₀ ∉ Λ' := Finset.notMem_erase j₀ Λ
    simp only [nearestPointProj_lcpCone_inr, hnot, ↓reduceIte, hj₀R] at h1
    rw [max_eq_left hR_pos.le] at h1; linarith
  · let Λ' : Finset n := insert j₀ Λ
    have hwΛ' : w ∈ lcpCone Λ' := mem_lcpCone_iff.mpr ⟨fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hkΛ
      · exact ⟨by rw [hj₀L], hj₀R⟩
      · exact hwL k hkΛ, fun k hk ↦ hwR k fun h ↦ hk (Finset.mem_insert_of_mem h)⟩
    have hR_le : wBar (Sum.inr j₀) ≤ 0 := by
      have h0 := congrFun (congrArg WithLp.ofLp hproj) (Sum.inr j₀)
      simp only [nearestPointProj_lcpCone_inr, hj₀Λ, ↓reduceIte, hj₀R] at h0
      exact max_eq_right_iff.mp h0.symm
    have hL_pos : 0 < wBar (Sum.inl j₀) := by
      by_contra hle; push Not at hle; exact hj₀_not ⟨hle, hR_le⟩
    refine quadAffineObj_lt_of_nearestPointProj_lcpCone_ne hQ b hlam_pos hlam_le hwΛ' hwPlus
      fun heq ↦ ?_
    have h1 := congrFun (congrArg WithLp.ofLp heq) (Sum.inl j₀)
    have hmem : j₀ ∈ Λ' := Finset.mem_insert_self j₀ Λ
    simp only [nearestPointProj_lcpCone_inl, hmem, ↓reduceIte, hj₀L] at h1
    rw [max_eq_left hL_pos.le] at h1; linarith

/-- **Theorem 6.12, Part 1**: if $M$ is a $P$-matrix,
$w \in S_2 \setminus \mathrm{Fix}(T_{\mathrm{PS}}^{\lambda})$, and
$w^+ \in T_{\mathrm{PS}}^{\lambda}(w)$ with $\lambda \in (0, 1/L_Q]$, then
$f_Q(w^+) < f_Q(w)$. -/
theorem quadAffineObj_lt_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹)
    {w wPlus : EuclideanSpace ℝ (n ⊕ n)} (hw : w ∈ lcpCompSet n)
    (hnotfix : w ∉ SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam))
    (hwPlus : wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w) :
    quadAffineObj (lcpMatrix M) Q b wPlus < quadAffineObj (lcpMatrix M) Q b w := by
  by_cases hnd : IsNondegeneratePoint lcpCone w
  · exact quadAffineObj_lt_of_isNondegeneratePoint (isNondegenerateMatrix_of_isPMatrix hM)
      hQ b hlam_pos hlam_le hw hnotfix hnd hwPlus
  · have hw_union := hw; rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hw_union
    obtain ⟨Λ, hwΛ⟩ := hw_union; have ⟨hwL, hwR⟩ := mem_lcpCone_iff.mp hwΛ
    set wBar := w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w
    by_cases hne : Metric.nearestPointProj (lcpCone Λ) wBar ≠ w
    · exact quadAffineObj_lt_of_nearestPointProj_lcpCone_ne hQ b hlam_pos hlam_le hwΛ hwPlus hne
    · push Not at hne
      suffices hΓ : (lcpEscapeSet w wBar).Nonempty from
        quadAffineObj_lt_of_lcpEscapeSet_nonempty hQ b hlam_pos hlam_le hwΛ hwPlus hne.symm hΓ
      by_contra hΓ_empty; rw [Set.not_nonempty_iff_eq_empty] at hΓ_empty
      have hsub : wBar - w = (-(lam : ℝ)) • quadAffineGrad (lcpMatrix M) Q b w := by
        simp only [wBar, neg_smul]; abel
      have hw_eq : w = wBar := eq_of_sub_mem_range_transpose_of_pair_nonpos hM
        (hsub ▸ smul_quadAffineGrad_mem_range_transpose M Q b w (-(lam : ℝ))) fun j ↦ by
          have hwj := mem_lcpCompSet_iff.mp hw j
          rcases hwj.1.eq_or_lt with hL0 | hLpos
          · rcases hwj.2.1.eq_or_lt with hR0 | hRpos
            · have hnotΓ : j ∉ lcpEscapeSet w wBar := by rw [hΓ_empty]; exact Set.notMem_empty j
              rw [mem_lcpEscapeSet_iff] at hnotΓ
              have hle : wBar (Sum.inl j) ≤ 0 ∧ wBar (Sum.inr j) ≤ 0 := by
                by_contra hnot; exact hnotΓ ⟨hL0.symm, hR0.symm, hnot⟩
              rw [← hL0, ← hR0, sub_zero, sub_zero]; nlinarith
            · have hjΛ : j ∉ Λ := fun h ↦ hRpos.ne' (hwL j h).2
              have h0 := congrFun (congrArg WithLp.ofLp hne) (Sum.inr j)
              simp only [nearestPointProj_lcpCone_inr, hjΛ, ↓reduceIte] at h0
              have hbar_pos : 0 < wBar (Sum.inr j) := by
                by_contra hle; push Not at hle; rw [max_eq_right hle] at h0; linarith
              rw [max_eq_left hbar_pos.le] at h0; rw [h0, sub_self, mul_zero]
          · have hjΛ : j ∈ Λ := Classical.byContradiction fun h ↦ hLpos.ne' (hwR j h).1
            have h0 := congrFun (congrArg WithLp.ofLp hne) (Sum.inl j)
            simp only [nearestPointProj_lcpCone_inl, hjΛ, ↓reduceIte] at h0
            have hbar_pos : 0 < wBar (Sum.inl j) := by
              by_contra hle; push Not at hle; rw [max_eq_right hle] at h0; linarith
            rw [max_eq_left hbar_pos.le] at h0; rw [h0, sub_self, neg_zero, zero_mul]
      exact hnotfix (by
        rw [SetValuedMap.mem_fixedPoints_iff, mem_affinePsOp_iff]
        change w ∈ Metric.metricProjSet (lcpCompSet n) wBar
        rw [← hw_eq]; exact Metric.self_mem_metricProjSet hw)

private lemma isUnionUsc_affinePsOp_lcp {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam) :
    SetValuedMap.IsUnionUsc (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam) := by
  rw [lcp_ps_op_eq M Q b hlam_pos]
  exact pdmcOp_isUnionUsc (isMinConvexAssump_lcp_ps hM hQ b) hlam_pos
    (by rw [rhoStepThreshold_of_nonneg le_rfl]; exact EReal.coe_lt_top _)

private lemma quadAffineObj_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ (n ⊕ n)) :
    0 ≤ quadAffineObj (lcpMatrix M) Q b w := by
  rcases hQ with rfl | rfl
  · rw [quadAffineObj_inv_mul_transpose (hasFullRowRank_lcpMatrix M) b w]; positivity
  · rw [quadAffineObj_one (lcpMatrix M) b w]; positivity

/-- **Theorem 6.12, Part 2**: if $M$ is a $P$-matrix and
$Q \in \{(A A^\top)^{-1}, I\}$, then $V = f_Q + \delta_{S_2}$ is a Lyapunov function for
$T_{\mathrm{PS}}^{\lambda}$ for all $\lambda \in (0, 1/L_Q]$ (including $\lambda = 1/L_Q$). -/
theorem isLyapunovFun_lcpPs_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {lam : ℝ≥0} (hlam_pos : 0 < lam)
    (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹) :
    SetValuedMap.IsLyapunovFun (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam)
      (fun w ↦ (quadAffineObj (lcpMatrix M) Q b w : EReal) +
        VariationalAnalysis.charIndicator (lcpCompSet n) w) := by
  set V : EuclideanSpace ℝ (n ⊕ n) → EReal :=
    fun w ↦ (quadAffineObj (lcpMatrix M) Q b w : EReal) +
      VariationalAnalysis.charIndicator (lcpCompSet n) w
  have hne_bot : ∀ w, V w ≠ ⊥ := fun w ↦ by
    by_cases hw : w ∈ lcpCompSet n <;> simp [V, hw]
  have hdom : {w | V w ≠ ⊤} = lcpCompSet n := by
    ext w; by_cases hw : w ∈ lcpCompSet n <;> simp [V, hw]
  have hcont : ContinuousOn (fun w ↦ (V w).toReal) {w | V w ≠ ⊤} := by
    rw [hdom]
    exact ((hasLipschitzGrad_quadAffineObj (hasFullRowRank_lcpMatrix M) hQ b).continuous
      ).continuousOn.congr fun w hw ↦ by simp [V, hw]
  have hbdd : ∃ c : ℝ, ∀ w, (c : EReal) ≤ V w := ⟨0, fun w ↦ by
    by_cases hw : w ∈ lcpCompSet n
    · simp only [V, VariationalAnalysis.charIndicator_of_mem hw, add_zero, EReal.coe_le_coe_iff]
      exact quadAffineObj_nonneg hQ b w
    · simp [V, hw]⟩
  have hle : ∀ w, ∀ wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w, V wPlus ≤ V w := by
    intro w wPlus hwPlus
    have hwPlus_mem := (Metric.mem_metricProjSet_iff.mp (mem_affinePsOp_iff.mp hwPlus)).1
    by_cases hw : w ∈ lcpCompSet n
    · simp only [V, VariationalAnalysis.charIndicator_of_mem hw,
        VariationalAnalysis.charIndicator_of_mem hwPlus_mem, add_zero, EReal.coe_le_coe_iff]
      simpa using (quadAffine_majorizer_le hQ b hlam_pos hlam_le w wPlus).trans
        (quadAffine_majorizer_ps_le M Q b hlam_pos hwPlus hw)
    · simp [V, hw]
  have hstrict : ∀ w ∉ SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam),
      ∀ wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam w, V wPlus < V w := by
    intro w hnotfix wPlus hwPlus
    have hwPlus_mem := (Metric.mem_metricProjSet_iff.mp (mem_affinePsOp_iff.mp hwPlus)).1
    by_cases hw : w ∈ lcpCompSet n
    · simp only [V, VariationalAnalysis.charIndicator_of_mem hw,
        VariationalAnalysis.charIndicator_of_mem hwPlus_mem, add_zero, EReal.coe_lt_coe_iff]
      exact quadAffineObj_lt_of_isPMatrix hM hQ b hlam_pos hlam_le hw hnotfix hwPlus
    · simp [V, hw, hwPlus_mem]
  exact SetValuedMap.IsLyapunovFun.of_isUnionUsc_of_strict_descent
    (isUnionUsc_affinePsOp_lcp (isNondegenerateMatrix_of_isPMatrix hM) hQ b hlam_pos)
    hne_bot hcont hbdd hle hstrict

end AppendixALyapunov

/-! ### 5. Theorem 6.13, Classical MAP Specialization, and Non-Vacuity Witness -/

section GlobalPsAndMapPMatrix

private lemma lcp_V_coercive {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) :
    Tendsto (fun w ↦ (quadAffineObj (lcpMatrix M) Q b w : EReal) +
        VariationalAnalysis.charIndicator (lcpCompSet n) w)
      (cocompact (EuclideanSpace ℝ (n ⊕ n))) (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro c
  refine (Filter.eventually_all.mpr fun Λ : Finset n ↦
    (EReal.tendsto_nhds_top_iff_real.mp (lcp_coercive_charIndicator hM hQ b Λ)) c).mono
      fun x hx ↦ ?_
  by_cases hx_mem : x ∈ lcpCompSet n
  · rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hx_mem
    obtain ⟨Λ, hxΛ⟩ := hx_mem
    simpa [hxΛ, lcpCone_subset_lcpCompSet Λ hxΛ] using hx Λ
  · simp [hx_mem, EReal.coe_lt_top c]

private lemma quadAffineObj_ge_norm_sq_of_coordSubspace {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : IsNondegenerateMatrix M)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ (n ⊕ n)}
    (hwStar : wStar ∈ affineSet (lcpMatrix M) b) :
    ∃ η > (0 : ℝ), ∀ Λ : Finset n, ∀ w : EuclideanSpace ℝ (n ⊕ n),
      w - wStar ∈ (ProperCone.coordSubspace (lcpIndexFinset Λ : Set (n ⊕ n)) :
        Set (EuclideanSpace ℝ (n ⊕ n))) →
        (1 / 2 : ℝ) * ‖w - wStar‖ ^ 2 ≤ η * quadAffineObj (lcpMatrix M) Q b w := by
  have hA := hasFullRowRank_lcpMatrix M
  obtain ⟨ν, hν_pos, hν⟩ := lcpMatrix_lower_bound_coordSubspace_of_isNondegenerate hM
  rcases hQ with rfl | rfl
  · set K : ℝ := ‖(lcpMatrix M).toEuclideanLin.toContinuousLinearMap‖
    have hK_sq_pos : 0 < K ^ 2 := by
      simpa [K, quadAffineLip_one] using quadAffineLip_pos hA (Or.inr rfl)
    refine ⟨K ^ 2 / ν, div_pos hK_sq_pos hν_pos, fun Λ w hsub ↦ ?_⟩
    set u := w - wStar
    set p : EuclideanSpace ℝ (n ⊕ n) :=
      WithLp.toLp 2 ((lcpMatrix M).pinv *ᵥ (lcpMatrix M *ᵥ w.ofLp - b.ofLp))
    have hres : lcpMatrix M *ᵥ w.ofLp - b.ofLp = lcpMatrix M *ᵥ u.ofLp := by
      rw [WithLp.ofLp_sub, Matrix.mulVec_sub, mem_affineSet_iff.mp hwStar]
    have hAp : (lcpMatrix M).toEuclideanLin p = (lcpMatrix M).toEuclideanLin u := by
      rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply]
      simp only [p, hres, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_of_hasFullRowRank hA,
        Matrix.one_mul]
    have hsq_le : ‖(lcpMatrix M).toEuclideanLin u‖ ^ 2 ≤ K ^ 2 * ‖p‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hAp ▸ (lcpMatrix M).toEuclideanLin.toContinuousLinearMap.le_opNorm p) 2
    have hf_eq : quadAffineObj (lcpMatrix M) (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ b w =
        (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
      rw [quadAffineObj_inv_mul_transpose hA b w, infDist_sq_affineSet hA b w]
    have hνu := hν Λ u hsub
    rw [hf_eq, show (K ^ 2 / ν) * ((1 / 2 : ℝ) * ‖p‖ ^ 2) = (K ^ 2 * ‖p‖ ^ 2 / 2) / ν by ring,
      le_div_iff₀ hν_pos]; nlinarith
  · refine ⟨1 / ν, div_pos zero_lt_one hν_pos, fun Λ w hsub ↦ ?_⟩
    have hf_eq : quadAffineObj (lcpMatrix M) 1 b w =
        (1 / 2 : ℝ) * ‖(lcpMatrix M).toEuclideanLin (w - wStar)‖ ^ 2 := by
      rw [quadAffineObj_one (lcpMatrix M) b w, map_sub]
      have hAwStar : (lcpMatrix M).toEuclideanLin wStar = b := by
        rw [Matrix.toLpLin_apply, mem_affineSet_iff.mp hwStar, WithLp.toLp_ofLp]
      rw [hAwStar]
    have hνu := hν Λ (w - wStar) hsub
    rw [hf_eq, show (1 / ν) * ((1 / 2 : ℝ) * ‖(lcpMatrix M).toEuclideanLin (w - wStar)‖ ^ 2) =
      (‖(lcpMatrix M).toEuclideanLin (w - wStar)‖ ^ 2 / 2) / ν by ring,
      le_div_iff₀ hν_pos]; linarith

/-- **Theorem 6.13**: if $M \in \mathbb{R}^{n \times n}$ is a
$P$-matrix, $Q \in \{(A A^\top)^{-1}, I\}$, $w^*$ is the unique point in $S_1 \cap S_2$, and
$\lambda \in (0, 1/L_Q]$ (including the full step size $\lambda = 1/L_Q$), then every PS sequence
converges globally to $w^*$ at a local $Q$-linear rate, and the objective values $f_Q(w^k)$
converge to $0$ at a local $Q$-linear rate. -/
theorem lcp_ps_global_qLinear_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix)
    {Q : Matrix n n ℝ} (hQ : Q = (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ∨ Q = 1)
    (b : EuclideanSpace ℝ n) {wStar : EuclideanSpace ℝ (n ⊕ n)}
    (hwStar : wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹)
    {w : ℕ → EuclideanSpace ℝ (n ⊕ n)}
    (hw : SetValuedMap.IsFixedPtSeq (affinePsOp (lcpMatrix M) Q b (lcpCompSet n) lam) w) :
    Tendsto w atTop (𝓝 wStar) ∧
      (∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
        ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) ∧
      (Tendsto (fun k ↦ quadAffineObj (lcpMatrix M) Q b (w k)) atTop (𝓝 0) ∧
        ∃ N, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∀ k ≥ N,
            quadAffineObj (lcpMatrix M) Q b (w (k + 1)) ≤
              ρ * quadAffineObj (lcpMatrix M) Q b (w k)) := by
  have hMnd := isNondegenerateMatrix_of_isPMatrix hM
  have hA := hasFullRowRank_lcpMatrix M
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam_pos
  have hw_seq := SetValuedMap.isFixedPtSeq_iff.mp hw
  have hw_S2 : ∀ k ≥ 1, w k ∈ lcpCompSet n := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    exact (Metric.mem_metricProjSet_iff.mp (mem_affinePsOp_iff.mp (hw_seq m))).1
  set V : EuclideanSpace ℝ (n ⊕ n) → EReal :=
    fun x ↦ (quadAffineObj (lcpMatrix M) Q b x : EReal) +
      VariationalAnalysis.charIndicator (lcpCompSet n) x
  have hLyap := isLyapunovFun_lcpPs_of_isPMatrix hM hQ b hlam_pos hlam_le
  have hV_lsc : LowerSemicontinuous V := SetValuedMap.lowerSemicontinuous_of_isClosed_dom
    hLyap.ne_bot hLyap.continuousOn (by
      have hdom : {x | V x ≠ ⊤} = lcpCompSet n := by
        ext x; by_cases hx : x ∈ lcpCompSet n <;> simp [V, hx]
      rw [hdom]; exact isClosed_lcpCompSet n)
  have hV_le1 : ∀ k ≥ 1, V (w k) ≤ V (w 1) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (hLyap.le_of_mem (hw_seq m)).trans ih
  have hbdd : Bornology.IsBounded (Set.range w) := by
    let c : ℝ := (V (w 1)).toReal
    have hw1_top : V (w 1) ≠ ⊤ := by simp [V, hw_S2 1 le_rfl]
    have hc_eq : (c : EReal) = V (w 1) := EReal.coe_toReal hw1_top (hLyap.ne_bot (w 1))
    obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
      ((EReal.tendsto_nhds_top_iff_real.mp (lcp_V_coercive hMnd hQ b)) c)
    refine (hK_comp.isBounded.insert (w 0)).subset fun x ⟨k, hk⟩ ↦ hk ▸ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · exact Set.mem_insert (w 0) K
    · exact Set.mem_insert_of_mem _ <| Classical.byContradiction fun hxK ↦
        not_lt_of_ge (hV_le1 k (Nat.one_le_iff_ne_zero.mpr hk0)) (hc_eq ▸ hK_sub hxK)
  have huniq : ∀ z, z ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n → z = wStar := by
    obtain ⟨u, _, hu⟩ := existsUnique_mem_inter_lcp_of_isPMatrix hM b
    exact fun z hz ↦ (hu z hz).trans (hu wStar hwStar).symm
  have hlim : Tendsto w atTop (𝓝 wStar) :=
    tendsto_of_isBounded_of_unique_clusterPt hbdd fun z hz ↦
      huniq z (fixedPoints_affinePsOp_lcp_of_isPMatrix hM hQ b hlam_pos ▸
        SetValuedMap.isFixedPtSeq_cluster_mem_fixedPoints
          (isUnionUsc_affinePsOp_lcp hMnd hQ b hlam_pos) hLyap hV_lsc hw hz)
  obtain ⟨N₀, hN₀⟩ := (lcp_component_identification_and_linear_system hMnd b hwStar hlim).1
  have hgradStar : quadAffineGrad (lcpMatrix M) Q b wStar = 0 :=
    (quadAffineGrad_eq_zero_iff_mem_affineSet hA hQ b wStar).mpr hwStar.1
  have hfStar : quadAffineObj (lcpMatrix M) Q b wStar = 0 := by
    rcases hQ with rfl | rfl
    · rw [quadAffineObj_inv_mul_transpose hA b wStar, Metric.infDist_zero_of_mem hwStar.1]; ring
    · rw [quadAffineObj_one (lcpMatrix M) b wStar]
      have hAwStar : (lcpMatrix M).toEuclideanLin wStar = b := by
        rw [Matrix.toLpLin_apply, mem_affineSet_iff.mp hwStar.1, WithLp.toLp_ofLp]
      rw [hAwStar, sub_self, norm_zero]; ring
  have hiter_lin : ∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
      ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖ := by
    choose κFun hκFun_mem hκFun_lip using fun Λ : Finset n ↦
      coordSubspace_gradStep_contraction_of_rank_submatrix hA hQ b
        (lcpMatrix_submatrix_rank_of_isNondegenerate hMnd Λ) hlam_pos hlam_le
    obtain ⟨Λ₀, _, hΛ₀_max⟩ := Finset.exists_max_image Finset.univ κFun Finset.univ_nonempty
    refine ⟨max N₀ 1, κFun Λ₀, hκFun_mem Λ₀, fun k hk ↦ ?_⟩
    have hwk_union := hw_S2 k (le_trans (le_max_right _ _) hk)
    rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hwk_union
    obtain ⟨Λk, hwk_Λk⟩ := hwk_union
    have hwStar_Λk : wStar ∈ lcpCone Λk := hN₀ k (le_trans (le_max_left _ _) hk) Λk hwk_Λk
    have hwk1_union := hw_S2 (k + 1) (by omega)
    rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hwk1_union
    obtain ⟨Λ1, hwk1_Λ1⟩ := hwk1_union
    have hwStar_Λ1 : wStar ∈ lcpCone Λ1 := hN₀ (k + 1) (by omega) Λ1 hwk1_Λ1
    set gStep : EuclideanSpace ℝ (n ⊕ n) → EuclideanSpace ℝ (n ⊕ n) :=
      fun x ↦ x - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b x
    have hunp1 : gStep (w k) ∈ Metric.unpSet (lcpCone Λ1) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_lcpCone Λ1)
        (isClosed_lcpCone Λ1) (convex_lcpCone Λ1)]; exact Set.mem_univ _
    have hproj_k1 : w (k + 1) = Metric.nearestPointProj (lcpCone Λ1) (gStep (w k)) :=
      Metric.eq_nearestPointProj_of_mem_unpSet hunp1 <|
        Metric.mem_metricProjSet_iff.mpr ⟨hwk1_Λ1, fun q hq ↦
          (Metric.mem_metricProjSet_iff.mp (mem_affinePsOp_iff.mp (hw_seq k))).2 q
            (lcpCone_subset_lcpCompSet Λ1 hq)⟩
    have hproj_star : wStar = Metric.nearestPointProj (lcpCone Λ1) (gStep wStar) := by
      simp only [gStep, hgradStar, smul_zero, sub_zero]
      exact (Metric.nearestPointProj_of_mem hwStar_Λ1).symm
    have hnonexp : ‖w (k + 1) - wStar‖ ≤ ‖gStep (w k) - gStep wStar‖ := by
      conv_lhs => rw [hproj_k1, hproj_star]
      simpa using (Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq
        (nonempty_lcpCone Λ1) (isClosed_lcpCone Λ1) (convex_lcpCone Λ1)).lipschitz
        (gStep (w k)) (gStep wStar)
    have hcontr := (hκFun_lip Λk).dist_le_mul (w k) (lcpCone_subset_coordSubspace Λk hwk_Λk)
      wStar (lcpCone_subset_coordSubspace Λk hwStar_Λk)
    rw [Real.coe_toNNReal _ (hκFun_mem Λk).1, dist_eq_norm, dist_eq_norm] at hcontr
    exact (hnonexp.trans hcontr).trans
      (mul_le_mul_of_nonneg_right (hΛ₀_max Λk (Finset.mem_univ Λk)) (norm_nonneg _))
  have hf_lim : Tendsto (fun k ↦ quadAffineObj (lcpMatrix M) Q b (w k)) atTop (𝓝 0) :=
    hfStar ▸ ((hasLipschitzGrad_quadAffineObj hA hQ b).continuous.tendsto wStar).comp hlim
  have hf_lin : ∃ N, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ k ≥ N, quadAffineObj (lcpMatrix M) Q b (w (k + 1)) ≤
        ρ * quadAffineObj (lcpMatrix M) Q b (w k) := by
    obtain ⟨η, hη_pos, hη⟩ := quadAffineObj_ge_norm_sq_of_coordSubspace hMnd hQ b hwStar.1
    set α : ℝ := min 1 ((lam : ℝ) / (2 * η))
    have hα_pos : 0 < α := lt_min zero_lt_one (div_pos hlam' (by positivity))
    have hα_le1 : α ≤ 1 := min_le_left _ _
    have hα_le2 : α ≤ (lam : ℝ) / (2 * η) := min_le_right _ _
    set ρ : ℝ := 1 - α + (η / (lam : ℝ)) * α ^ 2
    have hρ_nonneg : 0 ≤ ρ := by
      dsimp only [ρ]; nlinarith [div_nonneg hη_pos.le hlam'.le, sq_nonneg α]
    have hρ_lt1 : ρ < 1 := by
      have hmul : (η / (lam : ℝ)) * α ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hα_le2 (div_nonneg hη_pos.le hlam'.le)
        have h2 : (η / (lam : ℝ)) * ((lam : ℝ) / (2 * η)) = 1 / 2 := by
          field_simp [hη_pos.ne', hlam'.ne']
        linarith
      dsimp only [ρ]; nlinarith [mul_le_mul_of_nonneg_right hmul hα_pos.le]
    refine ⟨max N₀ 1, ρ, ⟨hρ_nonneg, hρ_lt1⟩, fun k hk ↦ ?_⟩
    have hwk_union := hw_S2 k (le_trans (le_max_right _ _) hk)
    rw [lcpCompSet_eq_iUnion_lcpCone, Set.mem_iUnion] at hwk_union
    obtain ⟨Λk, hwk_Λk⟩ := hwk_union
    have hwStar_Λk : wStar ∈ lcpCone Λk := hN₀ k (le_trans (le_max_left _ _) hk) Λk hwk_Λk
    set z := α • wStar + (1 - α) • w k
    have hz_S2 : z ∈ lcpCompSet n := lcpCone_subset_lcpCompSet Λk <|
      (convex_lcpCone Λk) hwStar_Λk hwk_Λk hα_pos.le (by linarith) (by ring)
    have h1 := quadAffine_majorizer_le hQ b hlam_pos hlam_le (w k) (w (k + 1))
    have h2 := quadAffine_majorizer_ps_le M Q b hlam_pos (hw_seq k) hz_S2
    have hconv_tan := (convexOn_quadAffineObj hA hQ b).add_inner_le_of_hasFDerivAt
      ((hasLipschitzGrad_quadAffineObj hA hQ b).hasFDerivAt (w k)) z
    have hconv_val : quadAffineObj (lcpMatrix M) Q b z ≤
        (1 - α) * quadAffineObj (lcpMatrix M) Q b (w k) := by
      have hcv := (convexOn_quadAffineObj hA hQ b).2 (Set.mem_univ wStar) (Set.mem_univ (w k))
        (hα_pos.le : 0 ≤ α) (by linarith : 0 ≤ 1 - α) (by ring : α + (1 - α) = 1)
      simpa [z, hfStar, smul_eq_mul] using hcv
    have hznorm : ‖z - w k‖ ^ 2 = α ^ 2 * ‖w k - wStar‖ ^ 2 := by
      have hdz : z - w k = (-α) • (w k - wStar) := by
        simp only [z, sub_smul, one_smul, neg_smul, smul_sub]; abel
      rw [hdz, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos, mul_pow]
    have hdiff_sub : w k - wStar ∈
        (ProperCone.coordSubspace (lcpIndexFinset Λk : Set (n ⊕ n)) :
          Set (EuclideanSpace ℝ (n ⊕ n))) :=
      ProperCone.mem_coordSubspace_iff.mpr fun j hj ↦ by
        simp [ProperCone.mem_coordSubspace_iff.mp (lcpCone_subset_coordSubspace Λk hwk_Λk) j hj,
          ProperCone.mem_coordSubspace_iff.mp (lcpCone_subset_coordSubspace Λk hwStar_Λk) j hj]
    have hquad_term : (1 / (2 * (lam : ℝ))) * ‖z - w k‖ ^ 2 ≤
        (η / (lam : ℝ)) * α ^ 2 * quadAffineObj (lcpMatrix M) Q b (w k) := by
      rw [hznorm, show (1 / (2 * (lam : ℝ))) * (α ^ 2 * ‖w k - wStar‖ ^ 2) =
          (α ^ 2 / (lam : ℝ)) * ((1 / 2 : ℝ) * ‖w k - wStar‖ ^ 2) by ring,
        show (η / (lam : ℝ)) * α ^ 2 * quadAffineObj (lcpMatrix M) Q b (w k) =
          (α ^ 2 / (lam : ℝ)) * (η * quadAffineObj (lcpMatrix M) Q b (w k)) by ring]
      exact mul_le_mul_of_nonneg_left (hη Λk (w k) hdiff_sub) (div_nonneg (sq_nonneg α) hlam'.le)
    linarith [show (1 - α) * quadAffineObj (lcpMatrix M) Q b (w k) +
        (η / (lam : ℝ)) * α ^ 2 * quadAffineObj (lcpMatrix M) Q b (w k) =
        ρ * quadAffineObj (lcpMatrix M) Q b (w k) by dsimp only [ρ]; ring]
  exact ⟨hlim, hiter_lin, hf_lim, hf_lin⟩

/-- **Classical MAP convergence for $P$-matrix LCPs** (specialization of Theorem 6.13 to
$Q = (A A^\top)^{-1}$ and $\lambda = 1 = L_Q^{-1}$): any alternating-projections sequence
$w^{k+1} \in P_{S_2}(P_{S_1}(w^k))$ converges globally to the unique solution $w^* \in S_1 \cap S_2$
at a local $Q$-linear rate, and $\mathrm{dist}(w^k, S_1)^2 \to 0$ at a local $Q$-linear rate. -/
theorem lcp_map_global_qLinear_of_isPMatrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsPMatrix) (b : EuclideanSpace ℝ n)
    {wStar : EuclideanSpace ℝ (n ⊕ n)}
    (hwStar : wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet n)
    {w : ℕ → EuclideanSpace ℝ (n ⊕ n)}
    (hw : ∀ k, w (k + 1) ∈ Metric.metricProjSet (lcpCompSet n)
      (Metric.nearestPointProj (affineSet (lcpMatrix M) b) (w k))) :
    Tendsto w atTop (𝓝 wStar) ∧
      (∃ N, ∃ κ ∈ Set.Ico (0 : ℝ) 1,
        ∀ k ≥ N, ‖w (k + 1) - wStar‖ ≤ κ * ‖w k - wStar‖) ∧
      (Tendsto (fun k ↦ Metric.infDist (w k) (affineSet (lcpMatrix M) b) ^ 2) atTop (𝓝 0) ∧
        ∃ N, ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
          ∀ k ≥ N,
            Metric.infDist (w (k + 1)) (affineSet (lcpMatrix M) b) ^ 2 ≤
              ρ * Metric.infDist (w k) (affineSet (lcpMatrix M) b) ^ 2) := by
  have hA := hasFullRowRank_lcpMatrix M
  have hseq : SetValuedMap.IsFixedPtSeq
      (affinePsOp (lcpMatrix M) (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ b (lcpCompSet n) 1) w :=
    SetValuedMap.isFixedPtSeq_iff.mpr fun k ↦ by
      rw [affinePsOp_inv_mul_transpose hA b (lcpCompSet n) 1 (w k)]; simpa using hw k
  obtain ⟨hlim, hiter, hf_lim, N, ρ, hρ, hf_lin⟩ := lcp_ps_global_qLinear_of_isPMatrix hM
    (Or.inl rfl) b hwStar zero_lt_one (by simp) hseq
  refine ⟨hlim, hiter, ?_, N, ρ, hρ, fun k hk ↦ ?_⟩
  · have hEq : (fun k ↦ Metric.infDist (w k) (affineSet (lcpMatrix M) b) ^ 2) =
        fun k ↦ 2 * quadAffineObj (lcpMatrix M) (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ b (w k) := by
      ext k; rw [quadAffineObj_inv_mul_transpose hA b (w k)]; ring
    rw [hEq]; simpa using hf_lim.const_mul (2 : ℝ)
  · have hk' := hf_lin k hk
    rw [quadAffineObj_inv_mul_transpose hA b (w (k + 1)),
      quadAffineObj_inv_mul_transpose hA b (w k)] at hk'
    linarith

/-- **Joint non-vacuity witness for Theorems 6.8, 6.11, and 6.12**: the asymmetric $2 \times 2$
$P$-matrix $M = \begin{bmatrix} 2 & 1 \\ -1 & 2 \end{bmatrix}$ is non-symmetric, satisfies
$(A A^\top)^{-1} \ne I_2$, and has an explicit nonzero unique solution $w^* \in S_1 \cap S_2$ for
$b = (2, -2)$. -/
theorem lcp_pmatrix_nonvacuity_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![-1, 2]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
    let wStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim ![1, 0] ![0, 1])
    M.IsPMatrix ∧ ¬ M.IsSymm ∧
      (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ≠ 1 ∧
      wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet (Fin 2) ∧
      (∀ z ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet (Fin 2), z = wStar) ∧
      wStar ≠ 0 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![-1, 2]]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  set wStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 (Sum.elim ![1, 0] ![0, 1])
  have hdetM : M.det = 5 := by rw [Matrix.det_fin_two]; norm_num [M]
  have hM : M.IsPMatrix := Matrix.isPMatrix_iff.mpr fun s hs ↦ by
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs' : s = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hs', Matrix.principalMinor_univ, hdetM]; norm_num
    · have hs' : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs', Matrix.principalMinor_singleton, M]
    · have hs' : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hs', Matrix.principalMinor_singleton, M]
    · exfalso; obtain ⟨i, hi⟩ := hs; fin_cases i <;> [exact h0 hi; exact h1 hi]
  have hnotSymm : ¬ M.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; simp [M] at h01; norm_num at h01
  have hA := hasFullRowRank_lcpMatrix M
  have hneQ : (lcpMatrix M * (lcpMatrix M)ᵀ)⁻¹ ≠ 1 := fun h ↦ by
    have hmul : lcpMatrix M * (lcpMatrix M)ᵀ = 1 := by
      have := Matrix.mul_nonsing_inv (lcpMatrix M * (lcpMatrix M)ᵀ)
        ((Matrix.isUnit_iff_isUnit_det _).mp hA.posDef_mul_transpose.isUnit)
      rwa [h, Matrix.mul_one] at this
    have h00 := congrFun (congrFun hmul 0) 0
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, M] at h00; norm_num at h00
  have hwStar_mem : wStar ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet (Fin 2) := by
    refine ⟨mem_affineSet_iff.mpr ?_, mem_lcpCompSet_iff.mpr fun j ↦ ?_⟩
    · rw [lcpMatrix_mulVec]; ext i; fin_cases i <;> simp [M, b, wStar]; norm_num
    · fin_cases j <;> simp [wStar]
  have hwStar_uniq : ∀ z ∈ affineSet (lcpMatrix M) b ∩ lcpCompSet (Fin 2), z = wStar := by
    obtain ⟨u, _, hu⟩ := existsUnique_mem_inter_lcp_of_isPMatrix hM b
    exact fun z hz ↦ (hu z hz).trans (hu wStar hwStar_mem).symm
  have hwStar_ne : wStar ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) (Sum.inl 0); simp [wStar] at h0
  exact ⟨hM, hnotSymm, hneQ, hwStar_mem, hwStar_uniq, hwStar_ne⟩

/-- **Joint non-vacuity witness for Definition A.2 and Proposition A.3**: for
$M = [1] \in \mathbb{R}^{1 \times 1}$, $Q = [1]$, $b = [1]$, and $\lambda = 1 / 2 = L_Q^{-1}$,
$w = (0, 1) \in S_2 \setminus \mathrm{Fix}(T_{\mathrm{PS}}^{\lambda})$ is a nonzero
nondegenerate point with $w^+ = (1, 0) \in T_{\mathrm{PS}}^{\lambda}(w)$ and
$f_Q(w^+) = 0 < 2 = f_Q(w)$. -/
theorem isNondegeneratePoint_lcp_nonvacuity_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let lam : ℝ≥0 := 1 / 2
    let w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![0] ![1])
    let wPlus : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![1] ![0])
    IsNondegenerateMatrix M ∧
      0 < lam ∧ (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹ ∧
      w ∈ lcpCompSet (Fin 1) ∧
      w ∉ SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet (Fin 1)) lam) ∧
      IsNondegeneratePoint lcpCone w ∧
      wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet (Fin 1)) lam w ∧
      quadAffineObj (lcpMatrix M) Q b wPlus < quadAffineObj (lcpMatrix M) Q b w := by
  dsimp only
  set M : Matrix (Fin 1) (Fin 1) ℝ := 1
  set Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  set b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set lam : ℝ≥0 := 1 / 2
  set w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![0] ![1])
  set wPlus : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![1] ![0])
  have hM : IsNondegenerateMatrix M := isNondegenerateMatrix_iff.mpr fun s ↦ by
    by_cases h0 : (0 : Fin 1) ∈ s
    · have hs : s = Finset.univ := by ext i; fin_cases i; simp [h0]
      simp [hs, M]
    · have hs : s = ∅ := by ext i; fin_cases i; simp [h0]
      simp [hs]
  have hA := hasFullRowRank_lcpMatrix M
  have hL_pos : 0 < quadAffineLip (lcpMatrix M) Q := quadAffineLip_pos hA (Or.inr rfl)
  have hL_le : quadAffineLip (lcpMatrix M) Q ≤ 2 := by
    rw [show Q = 1 from rfl, quadAffineLip_one]
    have hnorm : ‖(lcpMatrix M).toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg v))).mp ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hTv : ‖(lcpMatrix M).toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
          (v (Sum.inl 0) - v (Sum.inr 0)) ^ 2 := by
        change ‖(lcpMatrix M).toEuclideanLin v‖ ^ 2 = _
        rw [Matrix.toLpLin_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
        simp [M, Matrix.mulVec, dotProduct]; ring
      have hv : ‖v‖ ^ 2 = v (Sum.inl 0) ^ 2 + v (Sum.inr 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        change (∑ k : Fin 1 ⊕ Fin 1, v k ^ 2) = _
        rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      rw [hTv, hv]
      nlinarith [sq_nonneg (v (Sum.inl 0) + v (Sum.inr 0))]
    calc ‖(lcpMatrix M).toEuclideanLin.toContinuousLinearMap‖ ^ 2
        ≤ (Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hlam_pos : 0 < lam := by norm_num [lam]
  have hlam_le : (lam : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹ := by
    have hinv : (1 / 2 : ℝ) ≤ (quadAffineLip (lcpMatrix M) Q)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hL_pos]; linarith
    simpa [lam] using hinv
  have hw_mem : w ∈ lcpCompSet (Fin 1) := mem_lcpCompSet_iff.mpr fun j ↦ by
    fin_cases j; simp [w]
  have hwBar_eq :
      w - (lam : ℝ) • quadAffineGrad (lcpMatrix M) Q b w = wPlus := by
    ext k; rcases k with j | j <;> fin_cases j <;>
      simp [w, wPlus, lam, quadAffineGrad_def, lcpMatrix_mulVec, M, Q, b, Matrix.mulVec,
        dotProduct] <;> norm_num
  have hwPlus_mem : wPlus ∈ affinePsOp (lcpMatrix M) Q b (lcpCompSet (Fin 1)) lam w := by
    rw [mem_affinePsOp_iff, hwBar_eq]
    exact Metric.self_mem_metricProjSet (mem_lcpCompSet_iff.mpr fun j ↦ by
      fin_cases j; simp [wPlus])
  have hnotfix :
      w ∉ SetValuedMap.fixedPoints (affinePsOp (lcpMatrix M) Q b (lcpCompSet (Fin 1)) lam) := by
    intro hfix
    rw [SetValuedMap.mem_fixedPoints_iff, mem_affinePsOp_iff, hwBar_eq,
      mem_metricProjSet_lcpCompSet_iff] at hfix
    have h0 := (hfix 0).2.1 (by simp [wPlus])
    have hw0 := h0.1
    simp [w, wPlus] at hw0
  have hnd : IsNondegeneratePoint lcpCone w :=
    (isNondegeneratePoint_lcpCone_iff hw_mem).mpr fun j ↦ by fin_cases j; simp [w]
  exact ⟨hM, hlam_pos, hlam_le, hw_mem, hnotfix, hnd, hwPlus_mem,
    quadAffineObj_lt_of_isNondegeneratePoint hM (Or.inr rfl) b hlam_pos hlam_le hw_mem hnotfix
      hnd hwPlus_mem⟩

end GlobalPsAndMapPMatrix

end Papers.arxiv_2202_10052

end
