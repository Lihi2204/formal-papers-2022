module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14579.OrthogonalACI.PositiveConvergence
public import Papers.arxiv_2209_14579.OrthogonalACI.ZeroFieldOfValues

/-!
# Ideal Arnoldi Problem and Optimality of Orthogonal $\mathrm{ACI}(1)$ Limits

Formalization of the $s = 1$ ideal Arnoldi minimax characterization (`lines 988–1013` of
`arXiv:2209.14579v1`, Section 4.3):

- For every matrix $A \in \mathbb{R}^{n \times n}$,
  $\min_{\alpha \in \mathbb{R}} \|A - \alpha I\| =
  \max_{\|v\| = 1} (\|A v\|^2 - \langle v, A v \rangle^2)^{1/2}$.
- For orthogonal block-diagonal $A$ in the positive-real-part setting ($0 \notin F(A)$), any
  limit vector $v_* \in \Sigma_*^A$ attains
  $\min_{\alpha \in \mathbb{R}} \|A - \alpha I\| = \|A - c_1 I\| = \|A v_* - c_1 v_*\| =
  \sqrt{1 - c_1^2}$.
- When $0 \in F(A)$, any limit vector $v_* \in \Sigma_*^A$ satisfies $v_*^T A v_* = 0$ and
  attains $\min_{\alpha \in \mathbb{R}} \|A - \alpha I\| = \|A\| = \|A v_*\| = 1$.

All proofs run under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.idealArnoldi_one_eq_sup_rayleigh`: minimax identity for
  $\min_{\alpha \in \mathbb{R}} \|A - \alpha I\|$ (`lines 992–994`).
- `Papers.arxiv_2209_14579.orth_pos_limit_attains_idealArnoldi`: attainment in the
  positive-real-part case (`lines 1002–1008`).
- `Papers.arxiv_2209_14579.orth_zero_fieldOfValues_limit_attains_idealArnoldi`: attainment
  when $0 \in F(A)$ (`line 1010`).

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section 4.3
  (lines 988–1013):
  - Minimax identity (`lines 992–994`): `idealArnoldi_one_eq_sup_rayleigh`.
  - Positive-real-part attainment (`lines 1002–1008`): `orth_pos_limit_attains_idealArnoldi`.
  - Zero-in-field-of-values attainment (`line 1010`):
    `orth_zero_fieldOfValues_limit_attains_idealArnoldi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_14579

open Polynomial Matrix Filter
open scoped InnerProductSpace Topology

section IdealArnoldi

private lemma idealArnoldi_not_all_pos {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (α₀ : ℝ)
    (hα₀_min : ∀ α : ℝ,
      ‖((A - α₀ • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖ ≤
      ‖((A - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖)
    (hr_pos : 0 < ‖((A - α₀ • 1).toEuclideanLin :
      Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖)
    (hpos_sign : ∀ v ∈ {v ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 |
      ‖((A - α₀ • 1).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖ ≤
      ‖((A - α₀ • 1).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap v‖},
      0 < ⟪v, A.toEuclideanLin v⟫_ℝ - α₀) : False := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ I) 1
  let B : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
    ((A - α₀ • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap
  let r := ‖B‖
  let K : Set (EuclideanSpace ℝ I) := {v ∈ S | r ≤ ‖B v‖}
  let φ : EuclideanSpace ℝ I → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ - α₀
  have hS_comp : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ I) 1
  have hK_comp : IsCompact K := hS_comp.inter_right (isClosed_le continuous_const B.continuous.norm)
  have hφ_cont : Continuous φ :=
    (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)).sub continuous_const
  have hS_ne : S.Nonempty := by
    by_cases hI : Nonempty I
    · rcases hI with ⟨i₀⟩
      refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0), ?_⟩
      have hsq : ‖WithLp.toLp 2 (fun i : I ↦ if i = i₀ then (1 : ℝ) else 0)‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp
      simpa [S, Metric.mem_sphere] using (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    · exfalso
      have hB0 : B = 0 := by ext v i; exact False.elim (hI ⟨i⟩)
      have hr0 : ‖((A - α₀ • 1).toEuclideanLin :
          Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖ = 0 := by
        change ‖B‖ = 0; rw [hB0, norm_zero]
      linarith only [hr_pos, hr0]
  have hK_ne : K.Nonempty := by
    rcases hS_comp.exists_isMaxOn hS_ne B.continuous.norm.continuousOn with ⟨vmax, hvmax_S, hvmax⟩
    refine ⟨vmax, hvmax_S, ?_⟩
    change ‖B‖ ≤ ‖B vmax‖
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hunit : (‖x‖⁻¹ • x) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have h1 : ‖B (‖x‖⁻¹ • x)‖ ≤ ‖B vmax‖ := hvmax hunit
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
        inv_mul_le_iff₀ (norm_pos_iff.mpr hx), mul_comm] at h1
      exact h1
  rcases hK_comp.exists_isMinOn hK_ne hφ_cont.continuousOn with ⟨vmin, hvminK, hvmin⟩
  set ε := φ vmin
  have hε : 0 < ε := hpos_sign vmin hvminK
  let U : Set (EuclideanSpace ℝ I) := {v | ε / 2 < φ v}
  have hKU : K ⊆ U := fun v hv ↦ lt_of_lt_of_le (half_lt_self hε) (hvmin hv)
  let C := S \ U
  have hC_comp : IsCompact C := hS_comp.diff (isOpen_lt continuous_const hφ_cont)
  have hC_lt_r : ∃ r₁ < r, ∀ v ∈ C, ‖B v‖ ≤ r₁ := by
    by_cases hC_ne : C.Nonempty
    · rcases hC_comp.exists_isMaxOn hC_ne B.continuous.norm.continuousOn with ⟨vc, hvcC, hvc⟩
      refine ⟨‖B vc‖, ?_, fun v hv ↦ hvc hv⟩
      by_contra hge; push Not at hge; exact hvcC.2 (hKU ⟨hvcC.1, hge⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
      exact ⟨0, hr_pos, fun v hv ↦ by simp [hC_ne] at hv⟩
  rcases hC_lt_r with ⟨r₁, hr₁_lt, hr₁⟩
  let δ := min (ε / 2) ((r - r₁) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hr₁_lt))
  let T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
    ((A - (α₀ + δ) • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap
  rcases hS_comp.exists_isMaxOn hS_ne T.continuous.norm.continuousOn with ⟨umax, humax_S, humax⟩
  have hTumax_lt : ‖T umax‖ < r := by
    have hu1 : ‖umax‖ = 1 := by simpa [S, Metric.mem_sphere] using humax_S
    have hlin : T umax = B umax - δ • umax := by
      ext i; simp [T, B, toEuclideanLin, toLpLin_apply]; ring
    rw [hlin]
    by_cases huU : umax ∈ U
    · have hφu : ε / 2 < φ umax := huU
      have hBu_le : ‖B umax‖ ≤ r := by simpa [hu1] using B.le_opNorm umax
      have hsq_lt : ‖B umax - δ • umax‖ ^ 2 < r ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu1, mul_one, sq_abs,
          inner_smul_right, real_inner_comm]
        have hinner_eq : ⟪umax, B umax⟫_ℝ = φ umax := by
          have hBu_def : B umax = A.toEuclideanLin umax - α₀ • umax := by
            ext i; simp [B, toEuclideanLin, toLpLin_apply]
          rw [hBu_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hu1, one_pow, mul_one]
        rw [hinner_eq]
        have hδ_le : δ ≤ ε / 2 := min_le_left _ _
        nlinarith only [hBu_le, hφu, hδ_pos, hδ_le, norm_nonneg (B umax)]
      exact (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).mp hsq_lt
    · have hδ_le : δ ≤ (r - r₁) / 2 := min_le_right _ _
      calc ‖B umax - δ • umax‖ ≤ ‖B umax‖ + ‖δ • umax‖ := norm_sub_le _ _
        _ ≤ r₁ + δ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, hu1, mul_one]
          linarith only [hr₁ umax ⟨humax_S, huU⟩]
        _ < r := by linarith only [hr₁_lt, hδ_le]
  have hT_le : ‖T‖ ≤ ‖T umax‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have huS : (‖v‖⁻¹ • v) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hnv_pos.ne']
      have h1 : ‖T (‖v‖⁻¹ • v)‖ ≤ ‖T umax‖ := humax huS
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
        inv_mul_le_iff₀ hnv_pos, mul_comm] at h1
      exact h1
  exact not_lt_of_ge (hα₀_min (α₀ + δ)) (hT_le.trans_lt hTumax_lt)

/-- Characterization of the $s = 1$ ideal Arnoldi minimax value (`lines 992–994`):
$\min_{\alpha \in \mathbb{R}} \|A - \alpha I\| =
\max_{\|v\| = 1} (\|Av\|^2 - \langle v, Av\rangle^2)^{1/2}$. -/
theorem idealArnoldi_one_eq_sup_rayleigh {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℝ) :
    (⨅ α : ℝ,
      ‖((A - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖) =
    sSup ((fun v : EuclideanSpace ℝ I ↦
      Real.sqrt (‖A.toEuclideanLin v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ ^ 2)) ''
      Metric.sphere (0 : EuclideanSpace ℝ I) 1) := by
  let f : ℝ → ℝ := fun α ↦
    ‖((A - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap‖
  let S := Metric.sphere (0 : EuclideanSpace ℝ I) 1
  let g : EuclideanSpace ℝ I → ℝ := fun v ↦
    Real.sqrt (‖A.toEuclideanLin v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ ^ 2)
  have hf_bdd : BddBelow (Set.range f) := ⟨0, fun _ ⟨α, h⟩ ↦ h ▸ norm_nonneg _⟩
  let v₀ : EuclideanSpace ℝ I := WithLp.toLp 2 (fun i ↦ if i = Classical.arbitrary I then 1 else 0)
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [v₀]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hv₀ : v₀ ∈ S := by simpa [S, Metric.mem_sphere] using hv₀_norm
  have hS_ne : S.Nonempty := ⟨v₀, hv₀⟩
  have hS_comp : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ I) 1
  have hpt_le : ∀ v ∈ S, ∀ α : ℝ, g v ≤ f α := fun v hv α ↦ by
    have hv1 : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere] using hv
    have hquad : ‖A.toEuclideanLin v‖ ^ 2 - ⟪v, A.toEuclideanLin v⟫_ℝ ^ 2 ≤
        ‖(A - α • 1).toEuclideanLin v‖ ^ 2 := by
      have hlin : (A - α • 1).toEuclideanLin v = A.toEuclideanLin v - α • v := by
        ext i; simp [toEuclideanLin, toLpLin_apply]
      have hcomm : ⟪A.toEuclideanLin v, v⟫_ℝ = ⟪v, A.toEuclideanLin v⟫_ℝ := real_inner_comm _ _
      rw [hlin, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hv1, mul_one,
        inner_smul_right, hcomm, sq_abs]
      nlinarith only [sq_nonneg (α - ⟪v, A.toEuclideanLin v⟫_ℝ)]
    calc g v ≤ Real.sqrt (‖(A - α • 1).toEuclideanLin v‖ ^ 2) := Real.sqrt_le_sqrt hquad
      _ = ‖(A - α • 1).toEuclideanLin v‖ := Real.sqrt_sq (norm_nonneg _)
      _ = ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap v‖ := rfl
      _ ≤ f α * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ = f α := by rw [hv1, mul_one]
  have hsup_le : sSup (g '' S) ≤ ⨅ α : ℝ, f α :=
    csSup_le (hS_ne.image g) fun _ ⟨v, hv, hgv⟩ ↦ hgv ▸ le_ciInf (hpt_le v hv)
  refine le_antisymm ?_ hsup_le
  have hf_cont : Continuous f := by
    have heq : (fun α : ℝ ↦
        ((A - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap) =
        fun α : ℝ ↦
          (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap -
            α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I) := by
      ext α v i; simp [toEuclideanLin, toLpLin_apply]
    exact (by rw [heq]; fun_prop : Continuous fun α : ℝ ↦
      ((A - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap).norm
  let R := f 0 + ‖A.toEuclideanLin v₀‖
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), neg_nonpos.mpr hR_nn, hR_nn⟩
    hf_cont.continuousOn with ⟨α₀, _, hα₀_box⟩
  have hα₀_min : ∀ α : ℝ, f α₀ ≤ f α := fun α ↦ by
    by_cases hmem : α ∈ Set.Icc (-R) R
    · exact hα₀_box hmem
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨neg_nonpos.mpr hR_nn, hR_nn⟩
      have habs_gt : R < |α| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_neg (lt_of_lt_of_le h1 (neg_nonpos.mpr hR_nn))]; linarith only [h1]
        · rw [abs_of_pos (hR_nn.trans_lt h2)]; exact h2
      have h1 : ‖(A - α • 1).toEuclideanLin v₀‖ ≤ f α := by
        have := ContinuousLinearMap.le_opNorm
          ((A - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap v₀
        rw [hv₀_norm, mul_one] at this; exact this
      have h2 : |α| - ‖A.toEuclideanLin v₀‖ ≤ ‖(A - α • 1).toEuclideanLin v₀‖ := by
        have hlin : (A - α • 1).toEuclideanLin v₀ = A.toEuclideanLin v₀ - α • v₀ := by
          ext i; simp [toEuclideanLin, toLpLin_apply]
        have := norm_sub_norm_le (α • v₀) (A.toEuclideanLin v₀)
        rw [norm_sub_rev, ← hlin, norm_smul, Real.norm_eq_abs, hv₀_norm, mul_one] at this
        exact this
      exact (hα₀_box h0_mem).trans (by dsimp [R] at habs_gt; linarith only [habs_gt, h1, h2])
  refine (ciInf_le hf_bdd α₀).trans ?_
  by_contra hlt; push Not at hlt
  set M := sSup (g '' S)
  set r := f α₀
  have hM_nn : 0 ≤ M := le_csSup_of_le
    (hS_comp.image (by fun_prop : Continuous g)).bddAbove ⟨v₀, hv₀, rfl⟩ (Real.sqrt_nonneg _)
  have hr_pos : 0 < r := hM_nn.trans_lt hlt
  let B : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I :=
    ((A - α₀ • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap
  let K : Set (EuclideanSpace ℝ I) := {v ∈ S | r ≤ ‖B v‖}
  let φ : EuclideanSpace ℝ I → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ - α₀
  have hφ_cont : Continuous φ :=
    (continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)).sub continuous_const
  have hφ_ne : ∀ v ∈ K, φ v ≠ 0 := fun v ⟨hvS, hvB⟩ hφ0 ↦ by
    have hv1 : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere] using hvS
    have hαv : ⟪v, A.toEuclideanLin v⟫_ℝ = α₀ := sub_eq_zero.mp hφ0
    have hBv_eq : ‖B v‖ = g v := by
      have hlin : B v = A.toEuclideanLin v - ⟪v, A.toEuclideanLin v⟫_ℝ • v := by
        rw [hαv]; ext i; simp [B, toEuclideanLin, toLpLin_apply]
      have hcomm : ⟪A.toEuclideanLin v, v⟫_ℝ = ⟪v, A.toEuclideanLin v⟫_ℝ := real_inner_comm _ _
      rw [hlin, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        hv1, mul_one, inner_smul_right, hcomm, sq_abs]
      congr 1; ring
    have hgv_le : g v ≤ M := le_csSup
      (hS_comp.image (by fun_prop : Continuous g)).bddAbove ⟨v, hvS, rfl⟩
    linarith only [hvB, hBv_eq, hgv_le, hlt]
  have hK_const_sign : (∀ v ∈ K, 0 < φ v) ∨ (∀ v ∈ K, φ v < 0) := by
    by_contra hmix; push Not at hmix
    rcases hmix with ⟨⟨v₂, hv₂K, hv₂_le⟩, ⟨v₁, hv₁K, hv₁_ge⟩⟩
    have hv₁_pos : 0 < φ v₁ := lt_of_le_of_ne hv₁_ge (Ne.symm (hφ_ne v₁ hv₁K))
    have hv₂_neg : φ v₂ < 0 := lt_of_le_of_ne hv₂_le (hφ_ne v₂ hv₂K)
    have hne_neg : v₂ ≠ -v₁ := fun hneg ↦ by
      have : φ v₂ = φ v₁ := by simp [φ, hneg, inner_neg_left, inner_neg_right]
      linarith only [hv₁_pos, hv₂_neg, this]
    have hv₁_norm : ‖v₁‖ = 1 := by simpa [S, Metric.mem_sphere] using hv₁K.1
    have hv₂_norm : ‖v₂‖ = 1 := by simpa [S, Metric.mem_sphere] using hv₂K.1
    have hBv₁ : ‖B v₁‖ = r := le_antisymm (by simpa [hv₁_norm] using B.le_opNorm v₁) hv₁K.2
    have hBv₂ : ‖B v₂‖ = r := le_antisymm (by simpa [hv₂_norm] using B.le_opNorm v₂) hv₂K.2
    have hw_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • v₁ + t • v₂ ≠ 0 := fun t ht hw0 ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [sub_zero, one_smul, zero_smul, add_zero] at hw0
        exact absurd hw0 (by intro h0; simp [h0] at hv₁_norm)
      · have hsmul : v₂ = (-(1 - t) / t) • v₁ := by
          have : t • v₂ = (-(1 - t)) • v₁ := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hw0
          calc v₂ = t⁻¹ • (t • v₂) := by rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
            _ = (-(1 - t) / t) • v₁ := by rw [this, smul_smul]; ring_nf
        have hnorms := congr_arg norm hsmul
        rw [hv₂_norm, norm_smul, Real.norm_eq_abs, hv₁_norm, mul_one] at hnorms
        rcases abs_eq zero_le_one |>.mp hnorms.symm with h1 | hm1
        · have := (div_eq_iff ht_pos.ne').mp h1; linarith only [this]
        · have := (div_eq_iff ht_pos.ne').mp hm1
          have : t = 1 / 2 := by linarith only [this]
          rw [this] at hsmul; apply hne_neg; convert hsmul using 1; norm_num
    let u : ℝ → EuclideanSpace ℝ I := fun t ↦
      ‖(1 - t) • v₁ + t • v₂‖⁻¹ • ((1 - t) • v₁ + t • v₂)
    have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
      ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦
        norm_ne_zero_iff.mpr (hw_ne t ht)) (by fun_prop)
    have hu_mem_K : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t ∈ K := fun t ht ↦ by
      have hw := hw_ne t ht
      have huS : u t ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
      refine ⟨huS, ?_⟩
      let w := (1 - t) • v₁ + t • v₂
      have hBw_eq : ‖B w‖ = r * ‖w‖ := by
        have hpar_w : ‖(1 - t) • v₁ + t • v₂‖ ^ 2 + ‖(1 - t) • v₁ - t • v₂‖ ^ 2 =
            2 * (‖(1 - t) • v₁‖ ^ 2 + ‖t • v₂‖ ^ 2) := by
          rw [norm_add_sq_real, norm_sub_sq_real]; ring
        have hpar_Bw : ‖B ((1 - t) • v₁) + B (t • v₂)‖ ^ 2 +
            ‖B ((1 - t) • v₁) - B (t • v₂)‖ ^ 2 =
            2 * (‖B ((1 - t) • v₁)‖ ^ 2 + ‖B (t • v₂)‖ ^ 2) := by
          rw [norm_add_sq_real, norm_sub_sq_real]; ring
        have hle_plus : ‖B w‖ ^ 2 ≤ r ^ 2 * ‖w‖ ^ 2 := by
          have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr_pos.le (norm_nonneg _))).mpr
            (B.le_opNorm w)
          rwa [mul_pow] at this
        have hle_minus : ‖B ((1 - t) • v₁ - t • v₂)‖ ^ 2 ≤
            r ^ 2 * ‖(1 - t) • v₁ - t • v₂‖ ^ 2 := by
          have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr_pos.le (norm_nonneg _))).mpr
            (B.le_opNorm ((1 - t) • v₁ - t • v₂))
          rwa [mul_pow] at this
        have hsum_eq : ‖B w‖ ^ 2 + ‖B ((1 - t) • v₁ - t • v₂)‖ ^ 2 =
            r ^ 2 * (‖w‖ ^ 2 + ‖(1 - t) • v₁ - t • v₂‖ ^ 2) := by
          have h3 : B ((1 - t) • v₁) + B (t • v₂) = B w := by rw [← map_add]
          have h4 : B ((1 - t) • v₁) - B (t • v₂) = B ((1 - t) • v₁ - t • v₂) := by rw [← map_sub]
          rw [h3, h4, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, hBv₁, hBv₂] at hpar_Bw
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            hv₁_norm, hv₂_norm] at hpar_w
          change ‖B w‖ ^ 2 + ‖B ((1 - t) • v₁ - t • v₂)‖ ^ 2 = _ at hpar_Bw
          change ‖w‖ ^ 2 + ‖(1 - t) • v₁ - t • v₂‖ ^ 2 = _ at hpar_w
          linear_combination hpar_Bw - r ^ 2 * hpar_w
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr_pos.le (norm_nonneg _))).mp
          (by linarith only [hle_plus, hle_minus, hsum_eq])
      change r ≤ ‖B (u t)‖
      simp only [u, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw))]
      rw [hBw_eq, mul_comm r, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul]
    have h0_mem : (0 : ℝ) ∈ (φ ∘ u) '' Set.Icc 0 1 :=
      intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) (hφ_cont.comp_continuousOn hu_cont)
        (by simp [u, hv₁_norm, hv₂_norm, le_of_lt hv₂_neg, le_of_lt hv₁_pos])
    rcases h0_mem with ⟨t₀, ht₀, hφt₀⟩
    exact hφ_ne (u t₀) (hu_mem_K t₀ ht₀) hφt₀
  rcases hK_const_sign with hpos_sign | hneg_sign
  · exact idealArnoldi_not_all_pos A α₀ hα₀_min hr_pos hpos_sign
  · have hneg_op : ∀ α : ℝ,
        (((-A) - α • 1).toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap =
        -(((A - (-α) • 1).toEuclideanLin :
          Module.End ℝ (EuclideanSpace ℝ I)).toContinuousLinearMap) := fun α ↦ by
      ext v i; simp [toEuclideanLin, toLpLin_apply]; ring
    refine idealArnoldi_not_all_pos (-A) (-α₀) (fun α ↦ ?_) ?_ fun v hv ↦ ?_
    · rw [hneg_op (-α₀), hneg_op α, norm_neg, norm_neg, neg_neg]; exact hα₀_min (-α)
    · rw [hneg_op (-α₀), norm_neg, neg_neg]; exact hr_pos
    · have hvK : v ∈ K := ⟨hv.1, by
        have h2 := hv.2
        simp only [hneg_op (-α₀), norm_neg, neg_apply, neg_neg] at h2
        exact h2⟩
      have hneg_φ : ⟪v, (-A).toEuclideanLin v⟫_ℝ - (-α₀) = -φ v := by
        have : (-A).toEuclideanLin v = -A.toEuclideanLin v := by
          ext i; simp [toEuclideanLin, toLpLin_apply]
        rw [this, inner_neg_right]; dsimp [φ]; ring
      rw [hneg_φ]; exact neg_pos.mpr (hneg_sign v hvK)

/-- Ideal Arnoldi optimality in the positive-real-part case (`lines 1002–1008`):
any limit vector $v_* \in \Sigma_*^A$ attains
$\min_{\alpha \in \mathbb{R}} \|A - \alpha I\| = \|A - c_1 I\| = \|A v_* - c_1 v_*\| =
\sqrt{1 - c_1^2}$. -/
theorem orth_pos_limit_attains_idealArnoldi {m : ℕ} (hm : 0 < m) (c s : Fin m → ℝ)
    {hasNegOne hasOne : Bool} (hneg : hasNegOne = false)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_pos : ∀ j, 0 < c j)
    {v₀ v_star : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (hv₀_0 : orthBlockVec v₀ ⟨0, hm⟩ ≠ 0)
    (hv_star : v_star ∈ aciLimitSet (orthBlockDiag c s hasNegOne hasOne) 1 v₀) :
    let A := orthBlockDiag c s hasNegOne hasOne
    (⨅ α : ℝ,
      ‖((A - α • 1).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖) =
      ‖((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ ∧
    ‖((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
      Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ =
      ‖A.toEuclideanLin v_star - c ⟨0, hm⟩ • v_star‖ ∧
    ‖A.toEuclideanLin v_star - c ⟨0, hm⟩ • v_star‖ = Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) := by
  have : NeZero m := ⟨hm.ne'⟩
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hv_dom := aciLimitSet_subset_aciDomain A le_rfl hsd hv₀_norm hv₀_grade hv_star
  rw [mem_aciDomain_iff] at hv_dom
  rcases orth_limit_first_block hm c s hneg hc_unit hs_ne hc_mono hc_pos hv₀_norm
    hv₀_grade hv₀_0 with ⟨_, _, hstar_blk⟩
  rcases hstar_blk v_star hv_star with ⟨hv_blk0, hv_other, hv_h1⟩
  have hc0_pos : 0 < c ⟨0, hm⟩ := hc_pos ⟨0, hm⟩
  have hc0_lt_one : c ⟨0, hm⟩ < 1 := by
    nlinarith only [sq_pos_of_ne_zero (hs_ne ⟨0, hm⟩), hc_unit ⟨0, hm⟩, hc0_pos]
  have h1c0_pos : 0 < 1 - c ⟨0, hm⟩ ^ 2 := by nlinarith only [hc0_pos, hc0_lt_one]
  have hinner_star : ⟪v_star, A.toEuclideanLin v_star⟫_ℝ = c ⟨0, hm⟩ := by
    rw [inner_orthBlockDiag_self]
    have hneg0 : (if h : hasNegOne = true then -(orthBlockNegOne v_star h ^ 2) else 0) = 0 := by
      simp [hneg]
    have hsum : ∑ j : Fin m, c j * ‖orthBlockVec v_star j‖ ^ 2 = c ⟨0, hm⟩ := by
      rw [Finset.sum_eq_single ⟨0, hm⟩
        (fun j _ hj ↦ by rw [hv_other j hj, norm_zero, sq, mul_zero, mul_zero])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem), hv_blk0, one_pow, mul_one]
    have hone0 : (if h : hasOne = true then orthBlockOne v_star h ^ 2 else 0) = 0 := by
      split_ifs with h1; · rw [hv_h1 h1, sq, zero_mul]
      · rfl
    rw [hneg0, hsum, hone0, zero_add, add_zero]
  have hres_star : ‖A.toEuclideanLin v_star - c ⟨0, hm⟩ • v_star‖ =
      Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← hinner_star, rayleigh_residual_norm_sq hA hv_dom.1]
  have hop_le : ‖((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
      Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ ≤
      Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) := by
    rw [ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)]
    intro x
    have hsq : ‖((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
          x‖ ^ 2 ≤
        (Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1c0_pos.le, norm_sq_eq_sum_orthBlock, norm_sq_eq_sum_orthBlock x]
      have hneg0 : ∀ u : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne),
          (if h : hasNegOne = true then orthBlockNegOne u h ^ 2 else 0) = 0 :=
        fun _ ↦ by simp [hneg]
      rw [hneg0, hneg0, zero_add, zero_add, mul_add, Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) ?_
      · have hlin_x : ((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
            Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
              x = A.toEuclideanLin x - c ⟨0, hm⟩ • x := by
          ext i; simp [toEuclideanLin, toLpLin_apply]
        have hproj : orthBlockVec (((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
            Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
              x) j =
            (rotBlock2 (c j) (s j) - c ⟨0, hm⟩ • 1).toEuclideanLin (orthBlockVec x j) := by
          rw [hlin_x]
          have h := orthBlockVec_toEuclideanLin c s x j
          apply WithLp.ofLp_injective 2; ext r
          have hr := congr_arg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp r) h
          simp only [orthBlockVec_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hr ⊢
          rw [hr]
          simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two]
        rw [hproj, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Real.norm_eq_abs, sq_abs, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          zero_ne_one, one_ne_zero, ↓reduceIte,
          rotBlock2_apply_zero_zero, rotBlock2_apply_zero_one, rotBlock2_apply_one_zero,
          rotBlock2_apply_one_one, smul_eq_mul, mul_one, mul_zero, sub_zero]
        have hcj_ge : c ⟨0, hm⟩ ≤ c j := hc_mono.monotone (Fin.zero_le j)
        have hcsj := hc_unit j
        have hquad : 0 ≤ ((orthBlockVec x j).ofLp 0 ^ 2 + (orthBlockVec x j).ofLp 1 ^ 2) *
            (2 * c ⟨0, hm⟩ * (c j - c ⟨0, hm⟩)) :=
          mul_nonneg (by positivity) (by nlinarith only [hc0_pos, hcj_ge])
        linear_combination ((orthBlockVec x j).ofLp 0 ^ 2 + (orthBlockVec x j).ofLp 1 ^ 2) * hcsj +
          hquad
      · rcases eq_or_ne hasOne true with h1 | h1
        · simp only [h1, ↓reduceDIte]
          have hlin_x : ((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
              Module.End ℝ
                (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
                x = A.toEuclideanLin x - c ⟨0, hm⟩ • x := by
            ext i; simp [toEuclideanLin, toLpLin_apply]
          have hproj : orthBlockOne (((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
              Module.End ℝ
                (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
                x) h1 =
              (1 - c ⟨0, hm⟩) * orthBlockOne x h1 := by
            rw [hlin_x]
            have h := orthBlockOne_toEuclideanLin c s x h1
            simp only [orthBlockOne_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
            rw [h]; ring
          rw [hproj, mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hc0_pos, hc0_lt_one]) (sq_nonneg _)
        · simp only [h1, Bool.false_eq_true, ↓reduceDIte, mul_zero, le_refl]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
  have hle_inf : Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) ≤ ⨅ α : ℝ,
      ‖((A - α • 1).toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ := by
    refine le_ciInf fun α ↦ ?_
    have hv_norm : ‖v_star‖ = 1 := hv_dom.1
    have hquad : 1 - c ⟨0, hm⟩ ^ 2 ≤ ‖(A - α • 1).toEuclideanLin v_star‖ ^ 2 := by
      have hlin : (A - α • 1).toEuclideanLin v_star = A.toEuclideanLin v_star - α • v_star := by
        ext i; simp [toEuclideanLin, toLpLin_apply]
      have hcomm : ⟪A.toEuclideanLin v_star, v_star⟫_ℝ = ⟪v_star, A.toEuclideanLin v_star⟫_ℝ :=
        real_inner_comm _ _
      rw [hlin, norm_sub_sq_real, norm_toEuclideanLin_of_orthogonal hA v_star, hv_norm,
        norm_smul, Real.norm_eq_abs, hv_norm, mul_one, inner_smul_right, hcomm, hinner_star, sq_abs]
      nlinarith only [sq_nonneg (α - c ⟨0, hm⟩)]
    calc Real.sqrt (1 - c ⟨0, hm⟩ ^ 2)
      _ ≤ Real.sqrt (‖(A - α • 1).toEuclideanLin v_star‖ ^ 2) := Real.sqrt_le_sqrt hquad
      _ = ‖(A - α • 1).toEuclideanLin v_star‖ := Real.sqrt_sq (norm_nonneg _)
      _ = ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
              v_star‖ := rfl
      _ ≤ ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ
              (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ *
            ‖v_star‖ := ContinuousLinearMap.le_opNorm _ v_star
      _ = ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ
              (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ := by
          rw [hv_norm, mul_one]
  have hb : BddBelow (Set.range fun α : ℝ ↦
      ‖((A - α • 1).toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖) :=
    ⟨0, fun _ ⟨α, h⟩ ↦ h ▸ norm_nonneg _⟩
  have hle_c0 : Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) ≤
      ‖((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ :=
    hle_inf.trans (ciInf_le hb (c ⟨0, hm⟩))
  have hop_eq_sqrt :
      ‖((A - c ⟨0, hm⟩ • 1).toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ =
        Real.sqrt (1 - c ⟨0, hm⟩ ^ 2) :=
    le_antisymm hop_le hle_c0
  exact ⟨le_antisymm (ciInf_le hb (c ⟨0, hm⟩)) (hop_le.trans hle_inf),
    hop_eq_sqrt.trans hres_star.symm, hres_star⟩

/-- Ideal Arnoldi optimality when $0 \in F(A)$ (`line 1010`):
any limit vector $v_* \in \Sigma_*^A$ satisfies $v_*^T A v_* = 0$ and attains
$\min_{\alpha \in \mathbb{R}} \|A - \alpha I\| = \|A\| = \|A v_*\| = 1$. -/
theorem orth_zero_fieldOfValues_limit_attains_idealArnoldi {m : ℕ} (hm : 0 < m)
    (c s : Fin m → ℝ) (hasNegOne hasOne : Bool)
    (hc_unit : ∀ j, c j ^ 2 + s j ^ 2 = 1) (hs_ne : ∀ j, s j ≠ 0)
    (hc_mono : StrictMono c) (hc_Ioo : ∀ j, c j ∈ Set.Ioo (-1 : ℝ) 1)
    {v₀ v_star : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne)} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : 2 ≤ Module.End.krylovGrade
      ((orthBlockDiag c s hasNegOne hasOne).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))) v₀)
    (ℓ : Fin m) (hv₀_ℓ : orthBlockVec v₀ ℓ ≠ 0)
    (hzero_foV :
      (0 ≤ c ℓ ∧ ((∃ h0 : hasNegOne = true, orthBlockNegOne v₀ h0 ≠ 0) ∨
        (∃ j : Fin m, orthBlockVec v₀ j ≠ 0 ∧ c j ≤ 0))) ∨
      (c ℓ ≤ 0 ∧ ((∃ h1 : hasOne = true, orthBlockOne v₀ h1 ≠ 0) ∨
        (∃ j : Fin m, orthBlockVec v₀ j ≠ 0 ∧ 0 ≤ c j))))
    (hv_star : v_star ∈ aciLimitSet (orthBlockDiag c s hasNegOne hasOne) 1 v₀) :
    let A := orthBlockDiag c s hasNegOne hasOne
    ⟪v_star, A.toEuclideanLin v_star⟫_ℝ = 0 ∧
    (⨅ α : ℝ,
      ‖((A - α • 1).toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖) =
      ‖(A.toEuclideanLin :
        Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ ∧
    ‖(A.toEuclideanLin :
      Module.End ℝ (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ =
      ‖A.toEuclideanLin v_star‖ ∧
    ‖A.toEuclideanLin v_star‖ = 1 := by
  let A := orthBlockDiag c s hasNegOne hasOne
  have hA := orthBlockDiag_mem_orthogonalGroup c s hasNegOne hasOne hc_unit
  have hsd := one_lt_natDegree_minpoly_of_two_le_krylovGrade A hv₀_grade
  have hv_dom := aciLimitSet_subset_aciDomain A le_rfl hsd hv₀_norm hv₀_grade hv_star
  rw [mem_aciDomain_iff] at hv_dom
  rcases orth_zero_fieldOfValues_rayleigh_tendsto hm c s hasNegOne hasOne hc_unit hs_ne
    hc_mono hc_Ioo hv₀_norm hv₀_grade ℓ hv₀_ℓ hzero_foV with ⟨hα0, _⟩
  rw [mem_aciLimitSet_iff] at hv_star
  rcases hv_star.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
  have hcont : Continuous (fun v : EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne) ↦
      ⟪v, A.toEuclideanLin v⟫_ℝ) :=
    continuous_id.inner (LinearMap.continuous_of_finiteDimensional _)
  have hinner0 : ⟪v_star, A.toEuclideanLin v_star⟫_ℝ = 0 :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hφ_lim)
      (hα0.comp hφ_mono.tendsto_atTop)
  have hAv_norm : ‖A.toEuclideanLin v_star‖ = 1 := by
    rw [norm_toEuclideanLin_of_orthogonal hA v_star, hv_dom.1]
  have hop_le : ‖(A.toEuclideanLin :
      Module.End ℝ
        (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro x; rw [one_mul]; exact (norm_toEuclideanLin_of_orthogonal hA x).le
  have hle_inf : 1 ≤ ⨅ α : ℝ,
      ‖((A - α • 1).toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ := by
    refine le_ciInf fun α ↦ ?_
    have hv_norm : ‖v_star‖ = 1 := hv_dom.1
    have hquad : 1 ≤ ‖(A - α • 1).toEuclideanLin v_star‖ ^ 2 := by
      have hlin : (A - α • 1).toEuclideanLin v_star = A.toEuclideanLin v_star - α • v_star := by
        ext i; simp [toEuclideanLin, toLpLin_apply]
      have hcomm : ⟪A.toEuclideanLin v_star, v_star⟫_ℝ = ⟪v_star, A.toEuclideanLin v_star⟫_ℝ :=
        real_inner_comm _ _
      rw [hlin, norm_sub_sq_real, hAv_norm, norm_smul, Real.norm_eq_abs, hv_dom.1, mul_one,
        inner_smul_right, hcomm, hinner0, sq_abs]
      nlinarith only [sq_nonneg α]
    have h1_le : 1 ≤ ‖(A - α • 1).toEuclideanLin v_star‖ :=
      (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith only [hquad])
    calc (1 : ℝ) ≤ ‖(A - α • 1).toEuclideanLin v_star‖ := h1_le
      _ = ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ
              (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap
              v_star‖ := rfl
      _ ≤ ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ
              (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ *
            ‖v_star‖ := ContinuousLinearMap.le_opNorm _ v_star
      _ = ‖((A - α • 1).toEuclideanLin :
            Module.End ℝ
              (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ := by
          rw [hv_norm, mul_one]
  have hb : BddBelow (Set.range fun α : ℝ ↦
      ‖((A - α • 1).toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖) :=
    ⟨0, fun _ ⟨α, h⟩ ↦ h ▸ norm_nonneg _⟩
  have hA0 : ((A - (0 : ℝ) • 1).toEuclideanLin :
      Module.End ℝ
        (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap =
      (A.toEuclideanLin :
        Module.End ℝ
          (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap := by
    ext x i; simp
  have hop_eq_one : ‖(A.toEuclideanLin :
      Module.End ℝ
        (EuclideanSpace ℝ (OrthBlockIdx m hasNegOne hasOne))).toContinuousLinearMap‖ = 1 :=
    le_antisymm hop_le (hle_inf.trans (by rw [← hA0]; exact ciInf_le hb 0))
  exact ⟨hinner0, le_antisymm (by rw [← hA0]; exact ciInf_le hb 0) (hop_le.trans hle_inf),
    hop_eq_one.trans hAv_norm.symm, hAv_norm⟩

end IdealArnoldi

end Papers.arxiv_2209_14579
