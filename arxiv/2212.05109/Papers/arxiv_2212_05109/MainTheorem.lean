module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taduri Srinivasa Siva Rama Krishna Rao,
   "Orthogonality for biadjoints of operators", arXiv:2212.05109,
   https://arxiv.org/abs/2212.05109v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2212_05109.MinimaxAndExtrema

/-!
# Extremal Biadjoint Orthogonality for Finite-Codimensional and Compact Quotients

This module formalizes Theorem 6 and Remark 7 of T. S. S. R. K. Rao,
*Orthogonality for biadjoints of operators* (`arXiv:2212.05109`, Section 2, `lines 180–199`):

1. **Compact operator extremal norm attainment
   (`exists_extremePoints_bidual_norm_eq_of_isCompactOperator`)**:
   for a compact operator $K : X \toL[\mathbb{K}] W$ into a Banach space $W$, there exist extreme
   points $\Lambda \in \mathrm{ext}(X^{**}_1)$ and $w^* \in \mathrm{ext}(W^*_1)$ such that
   $\|K\| = \|K^{**}(\Lambda)(w^*)\|$ (cf. Harmand–Werner–Werner, *M-Ideals in Banach Spaces and
   Banach Algebras*, p. 226, cited at `main.tex` line 186).
2. **Quotient lifting via contractive projection (`quotientLiftOfContractiveProj`)**: for a
   contractive projection $P : Y \toL[\mathbb{K}] Y$ with $\ker P = Z$, the induced map
   $P' : Y / Z \toL[\mathbb{K}] Y$ satisfies $P'(\pi(y)) = P(y)$, $\|P'\| \le 1$, and
   $\pi \circ P' = \mathrm{id}_{Y/Z}$.
3. **Remark 7 — compact quotient lifting (`remark_7_main_compact_quotient`,
   `remark_7_biadjoint_orthogonality`)**: if $Z \subseteq Y$ is a closed subspace admitting a
   contractive linear projection $P : Y \toL[\mathbb{K}] Y$ with $\ker P = Z$, and
   $T \in \mathcal{L}(X, Y)$ satisfies $T \perp \mathcal{L}(X, Z)$ and $\pi \circ T$ compact,
   then there exists an extreme point $\Lambda \in \mathrm{ext}(X^{**}_1)$ such that
   $\|T\| = \|T^{**}\| = \|T^{**}(\Lambda)\|$ and $T^{**}(\Lambda) \perp Z^{\bot\bot}$, whence
   $T^{**} \perp \mathcal{L}(X^{**}, Z^{\bot\bot})$.
4. **Theorem 6 — main theorem (`theorem_6_main`, `theorem_6_biadjoint_orthogonality`)**: when
   $Z \subseteq Y$ is a closed finite-codimensional subspace admitting a contractive projection
   $P : Y \toL[\mathbb{K}] Y$ with $\ker P = Z$ and $T \in \mathcal{L}(X, Y)$ satisfies
   $T \perp \mathcal{L}(X, Z)$, $\pi \circ T$ is automatically compact, yielding extremal
   orthogonality and $T^{**} \perp \mathcal{L}(X^{**}, Z^{\bot\bot})$.
5. **Remark 7 — range of a contractive projection and compact-operator counterpart
   (`remark_7_range_contractive_proj_subset_orthComplement`, `remark_7_compact_operators`)**:
   for every contractive projection $P : Y \toL[\mathbb{K}] Y$ acting on $Y$ with $\ker P = Z$,
   $\|P y\| \le \|(x - P x) - P y\|$ for all $x, y \in Y$, $\mathrm{ran}(P) \subseteq Z^\dagger$,
   and for compact $T \perp \mathcal{K}(X, Z)$ the extremal and minimax identities of Remark 2
   hold.

## Main declarations

* `Papers.arxiv_2212_05109.exists_extremePoints_bidual_norm_eq_of_isCompactOperator`
* `Papers.arxiv_2212_05109.quotientLiftOfContractiveProj`
* `Papers.arxiv_2212_05109.remark_7_main_compact_quotient`
* `Papers.arxiv_2212_05109.remark_7_biadjoint_orthogonality`
* `Papers.arxiv_2212_05109.theorem_6_main`
* `Papers.arxiv_2212_05109.theorem_6_biadjoint_orthogonality`
* `Papers.arxiv_2212_05109.remark_7_range_contractive_proj_subset_orthComplement`
* `Papers.arxiv_2212_05109.remark_7_compact_operators`

## Source correspondence

* `main.tex` Abstract (`line 64`), Section 1 (`line 68`), and
  Section 2 (`lines 180–199`): Theorem 6 and Remark 7.
-/

public section

open Filter Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2212_05109

/-! ### Compact Operator Extremal Norm Attainment (`main.tex` line 186) -/

section CompactExtremal

variable {𝕜 X W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

private lemma exists_extremePoint_strongDual_re_eq_norm
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (v : E) :
    ∃ f ∈ (Metric.closedBall (0 : StrongDual 𝕜 E) 1).extremePoints ℝ,
      RCLike.re (f v) = ‖v‖ := by
  have : LocallyConvexSpace ℝ (WeakDual 𝕜 E) :=
    (topDualPairing 𝕜 E).weakBilin_withSeminorms.toLocallyConvexSpace
  let B : Set (WeakDual 𝕜 E) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 E) 1
  have hB_comp : IsCompact B := WeakDual.isCompact_closedBall 0 1
  let F : Set (WeakDual 𝕜 E) :=
    B ∩ { f : WeakDual 𝕜 E | RCLike.re (WeakDual.toStrongDual f v) = ‖v‖ }
  have hF_closed : IsClosed F :=
    (WeakDual.isClosed_closedBall 0 1).inter
      (isClosed_singleton.preimage
        (RCLike.continuous_re.comp (WeakBilin.eval_continuous (topDualPairing 𝕜 E) v)))
  have hF_comp : IsCompact F := hB_comp.of_isClosed_subset hF_closed inter_subset_left
  obtain ⟨f₀, hf₀_norm, hf₀_val⟩ := exists_dual_vector'' 𝕜 v
  have hF_ne : F.Nonempty := by
    refine ⟨StrongDual.toWeakDual f₀, ?_, ?_⟩
    · simp [B, Metric.mem_closedBall, dist_zero_right, hf₀_norm]
    · change RCLike.re (f₀ v) = ‖v‖
      rw [hf₀_val, RCLike.ofReal_re]
  have hf_bound : ∀ f ∈ B, RCLike.re (WeakDual.toStrongDual f v) ≤ ‖v‖ := by
    intro f hf
    have hfn : ‖WeakDual.toStrongDual f‖ ≤ 1 := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hf
    calc
      RCLike.re (WeakDual.toStrongDual f v) ≤ ‖WeakDual.toStrongDual f v‖ :=
        RCLike.re_le_norm _
      _ ≤ ‖WeakDual.toStrongDual f‖ * ‖v‖ := (WeakDual.toStrongDual f).le_opNorm v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hfn (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hF_ext : IsExtreme ℝ B F := by
    refine ⟨inter_subset_left, fun f₁ hf₁ f₂ hf₂ f hfF hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hcombF : a • f₁ + b • f₂ ∈ F := hcomb ▸ hfF
    have hlin : a * RCLike.re (WeakDual.toStrongDual f₁ v) +
        b * RCLike.re (WeakDual.toStrongDual f₂ v) = ‖v‖ := by
      have h1 : WeakDual.toStrongDual (a • f₁ + b • f₂) =
          a • WeakDual.toStrongDual f₁ + b • WeakDual.toStrongDual f₂ := rfl
      have h2 : RCLike.re (WeakDual.toStrongDual (a • f₁ + b • f₂) v) = ‖v‖ := hcombF.2
      rw [h1, add_apply, smul_apply, smul_apply, map_add, RCLike.smul_re, RCLike.smul_re] at h2
      exact h2
    have hsum : a * ‖v‖ + b * ‖v‖ = ‖v‖ := by rw [← add_mul, hab, one_mul]
    have hf₁_eq : RCLike.re (WeakDual.toStrongDual f₁ v) = ‖v‖ := by
      nlinarith [hf_bound f₁ hf₁, hf_bound f₂ hf₂]
    exact ⟨hf₁, hf₁_eq⟩
  obtain ⟨f₁, hf₁_ext⟩ := hF_comp.extremePoints_nonempty hF_ne
  have hf₁_B : f₁ ∈ B.extremePoints ℝ := hF_ext.extremePoints_subset_extremePoints hf₁_ext
  exact ⟨WeakDual.toStrongDual f₁, ⟨hf₁_B.1, fun x hx y hy hxy ↦ hf₁_B.2 hx hy hxy⟩,
    (extremePoints_subset hf₁_ext).2⟩

/-- For a compact linear operator `K : X →L[𝕜] W` into a normed space `W`, there exist extreme
points `Λ ∈ ext(X**_1)` and `w' ∈ ext(W*_1)` such that `‖K‖ = ‖(biadjoint K Λ) w'‖`
(cf. Harmand–Werner–Werner, *M-Ideals in Banach Spaces and Banach Algebras*, p. 226, cited at
`main.tex` line 186). -/
theorem exists_extremePoints_bidual_norm_eq_of_isCompactOperator
    (K : X →L[𝕜] W) (hK : IsCompactOperator K) :
    ∃ Λ ∈ (Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints ℝ,
      ∃ w' ∈ (Metric.closedBall (0 : StrongDual 𝕜 W) 1).extremePoints ℝ,
        ‖K‖ = ‖(biadjoint K Λ) w'‖ := by
  let C₀ : Set W := closure (K '' Metric.closedBall (0 : X) 1)
  have hC₀_comp : IsCompact C₀ := hK.isCompact_closure_image_closedBall 1
  have hC₀_ne : C₀.Nonempty :=
    ⟨0, subset_closure ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩⟩
  have hC₀_bound : ∀ w ∈ C₀, ‖w‖ ≤ ‖K‖ := by
    have hcl : C₀ ⊆ { w : W | ‖w‖ ≤ ‖K‖ } :=
      (isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr <| by
        rintro _ ⟨x, hx, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hx
        calc
          ‖K x‖ ≤ ‖K‖ * ‖x‖ := K.le_opNorm x
          _ ≤ ‖K‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg K)
          _ = ‖K‖ := mul_one _
    exact fun w hw ↦ hcl hw
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := hC₀_comp.exists_isMaxOn hC₀_ne continuous_norm.continuousOn
  have hw₀_norm : ‖w₀‖ = ‖K‖ := by
    apply le_antisymm (hC₀_bound w₀ hw₀_mem)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, hx_norm, hx_gt⟩ :=
      ContinuousLinearMap.exists_lt_apply_of_lt_opNorm K (sub_lt_self _ hε)
    have hx_mem : K x ∈ C₀ :=
      subset_closure ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx_norm.le, rfl⟩
    have hle : ‖K x‖ ≤ ‖w₀‖ := hw₀_max hx_mem
    linarith
  obtain ⟨w'₁, hw'₁_ext, hw'₁_re⟩ := exists_extremePoint_strongDual_re_eq_norm (𝕜 := 𝕜) W w₀
  have hdual_norm : ‖dualMap K w'₁‖ = ‖K‖ := by
    apply le_antisymm
    · have hw'₁_norm : ‖w'₁‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hw'₁_ext.1
      calc
        ‖dualMap K w'₁‖ ≤ ‖dualMap K‖ * ‖w'₁‖ := (dualMap K).le_opNorm w'₁
        _ ≤ ‖K‖ * 1 := mul_le_mul (opNorm_dualMap K).le hw'₁_norm (norm_nonneg w'₁) (norm_nonneg K)
        _ = ‖K‖ := mul_one _
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < ‖w'₁‖ + 1 := by linarith [norm_nonneg w'₁]
      obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp hw₀_mem (ε / (‖w'₁‖ + 1)) (div_pos hε hpos)
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [dist_eq_norm] at hdist
      have hre_le : RCLike.re (w'₁ w₀) ≤ ‖dualMap K w'₁‖ + ε := by
        calc
          RCLike.re (w'₁ w₀) ≤ ‖w'₁ w₀‖ := RCLike.re_le_norm _
          _ = ‖w'₁ (K x) + w'₁ (w₀ - K x)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖w'₁ (K x)‖ + ‖w'₁ (w₀ - K x)‖ := norm_add_le _ _
          _ = ‖dualMap K w'₁ x‖ + ‖w'₁ (w₀ - K x)‖ := by rw [dualMap_apply]
          _ ≤ ‖dualMap K w'₁‖ * ‖x‖ + ‖w'₁‖ * ‖w₀ - K x‖ :=
            add_le_add ((dualMap K w'₁).le_opNorm x) (w'₁.le_opNorm _)
          _ ≤ ‖dualMap K w'₁‖ * 1 + ‖w'₁‖ * (ε / (‖w'₁‖ + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg w'₁))
          _ ≤ ‖dualMap K w'₁‖ * 1 + (‖w'₁‖ + 1) * (ε / (‖w'₁‖ + 1)) := by
            nlinarith [norm_nonneg w'₁, div_pos hε hpos]
          _ = ‖dualMap K w'₁‖ + ε := by rw [mul_one, mul_div_cancel₀ _ hpos.ne']
      linarith [hw'₁_re, hw₀_norm]
  obtain ⟨Λ₁, hΛ₁_ext, hΛ₁_re⟩ :=
    exists_extremePoint_strongDual_re_eq_norm (𝕜 := 𝕜) (StrongDual 𝕜 X) (dualMap K w'₁)
  have hΛ₁_norm_le : ‖Λ₁‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hΛ₁_ext.1
  have hΛ₁_val_le : ‖(biadjoint K Λ₁) w'₁‖ ≤ ‖K‖ := by
    calc
      ‖(biadjoint K Λ₁) w'₁‖ = ‖Λ₁ (dualMap K w'₁)‖ := by rw [biadjoint_apply]
      _ ≤ ‖Λ₁‖ * ‖dualMap K w'₁‖ := Λ₁.le_opNorm _
      _ ≤ 1 * ‖K‖ := mul_le_mul hΛ₁_norm_le hdual_norm.le (norm_nonneg _) zero_le_one
      _ = ‖K‖ := one_mul _
  refine ⟨Λ₁, hΛ₁_ext, w'₁, hw'₁_ext, le_antisymm ?_ hΛ₁_val_le⟩
  calc
    ‖K‖ = ‖dualMap K w'₁‖ := hdual_norm.symm
    _ = RCLike.re (Λ₁ (dualMap K w'₁)) := hΛ₁_re.symm
    _ = RCLike.re ((biadjoint K Λ₁) w'₁) := by rw [biadjoint_apply]
    _ ≤ ‖(biadjoint K Λ₁) w'₁‖ := RCLike.re_le_norm _

end CompactExtremal

/-! ### Theorem 6 and Remark 7 (`main.tex` lines 180–199) -/

section MainResults

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Canonical quotient lifting `P' : (Y / Z) →L[𝕜] Y` induced by a contractive linear projection
`P : Y →L[𝕜] Y` with `ker P = Z`, defined by `P'(π(y)) = P(y)` (`main.tex` line 191). -/
noncomputable def quotientLiftOfContractiveProj (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_contr : ‖P‖ ≤ 1) (hP_ker : LinearMap.ker P.toLinearMap = Z) :
    (Y ⧸ Z) →L[𝕜] Y :=
  (Z.liftQ P.toLinearMap fun z hz ↦ by
    rwa [hP_ker]).mkContinuous 1 fun q ↦ by
    rw [one_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt q hε
    change ‖P y‖ ≤ ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε
    calc
      ‖P y‖ ≤ ‖P‖ * ‖y‖ := P.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hP_contr (norm_nonneg y)
      _ = ‖y‖ := one_mul ‖y‖
      _ ≤ ‖(Submodule.Quotient.mk y : Y ⧸ Z)‖ + ε := hy.le

@[simp]
theorem quotientLiftOfContractiveProj_mk (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_contr : ‖P‖ ≤ 1) (hP_ker : LinearMap.ker P.toLinearMap = Z) (y : Y) :
    quotientLiftOfContractiveProj Z P hP_contr hP_ker (Submodule.Quotient.mk y) = P y := by
  simp [quotientLiftOfContractiveProj]

theorem opNorm_quotientLiftOfContractiveProj_le_one (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_contr : ‖P‖ ≤ 1) (hP_ker : LinearMap.ker P.toLinearMap = Z) :
    ‖quotientLiftOfContractiveProj Z P hP_contr hP_ker‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma exists_extremePoint_bidual_orth_of_norm_le_mkQL
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (T : X →L[𝕜] Y) (hT_le_πT : ‖T‖ ≤ ‖(Submodule.mkQL Z).comp T‖)
    (hπT_comp : IsCompactOperator ((Submodule.mkQL Z).comp T)) :
    ∃ Λ ∈ (Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints ℝ,
      ‖T‖ = ‖biadjoint T‖ ∧
        ‖biadjoint T‖ = ‖biadjoint T Λ‖ ∧
        BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z) := by
  let π := Submodule.mkQL Z
  obtain ⟨Λ, hΛ_ext, ψ, hψ_ext, hπT_attain⟩ :=
    exists_extremePoints_bidual_norm_eq_of_isCompactOperator (π.comp T) hπT_comp
  have hΛ_norm : ‖Λ‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hΛ_ext.1
  have hψ_norm : ‖ψ‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hψ_ext.1
  have hchain_le1 : ‖π.comp T‖ ≤
      Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) := by
    rw [hπT_attain, infDist_bidualAnnihilator_eq_norm_biadjoint_mkQL]
    calc
      ‖(biadjoint (π.comp T) Λ) ψ‖ = ‖biadjoint π (biadjoint T Λ) ψ‖ := by
        rw [biadjoint_comp, ContinuousLinearMap.comp_apply]
      _ ≤ ‖biadjoint π (biadjoint T Λ)‖ * ‖ψ‖ := (biadjoint π (biadjoint T Λ)).le_opNorm ψ
      _ ≤ ‖biadjoint π (biadjoint T Λ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hψ_norm (norm_nonneg _)
      _ = ‖biadjoint (Submodule.mkQL Z) (biadjoint T Λ)‖ := mul_one _
  have hchain_le2 : Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) ≤
      ‖biadjoint T Λ‖ := by
    simpa [dist_zero_right] using
      Metric.infDist_le_dist_of_mem (x := biadjoint T Λ) (bidualAnnihilator 𝕜 Z).zero_mem
  have hchain_le3 : ‖biadjoint T Λ‖ ≤ ‖biadjoint T‖ := by
    calc
      ‖biadjoint T Λ‖ ≤ ‖biadjoint T‖ * ‖Λ‖ := (biadjoint T).le_opNorm Λ
      _ ≤ ‖biadjoint T‖ * 1 := mul_le_mul_of_nonneg_left hΛ_norm (norm_nonneg _)
      _ = ‖biadjoint T‖ := mul_one _
  have hbi_norm : ‖T‖ = ‖biadjoint T‖ := (opNorm_biadjoint T).symm
  have hdist_Λ_eq : Metric.infDist (biadjoint T Λ) (bidualAnnihilator 𝕜 Z : Set _) =
      ‖biadjoint T Λ‖ := by
    linarith
  have hΛ_norm_eq : ‖biadjoint T‖ = ‖biadjoint T Λ‖ := by
    linarith
  have hΛ_bidual_orth : BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z) :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 (biadjoint T Λ)
      (bidualAnnihilator 𝕜 Z)).mpr hdist_Λ_eq
  exact ⟨Λ, hΛ_ext, hbi_norm, hΛ_norm_eq, hΛ_bidual_orth⟩

private lemma opNorm_le_mkQL_of_orth_submodule
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_contr : ‖P‖ ≤ 1) (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (M : Submodule 𝕜 (X →L[𝕜] Y))
    (hT_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T M)
    (hST_mem :
      (quotientLiftOfContractiveProj Z P hP_contr hP_ker).comp ((Submodule.mkQL Z).comp T) - T ∈
        M) :
    ‖T‖ ≤ ‖(Submodule.mkQL Z).comp T‖ := by
  let π := Submodule.mkQL Z
  let P' := quotientLiftOfContractiveProj Z P hP_contr hP_ker
  let S : X →L[𝕜] Y := P'.comp (π.comp T)
  have hS_norm_le : ‖S‖ ≤ ‖π.comp T‖ := by
    calc
      ‖S‖ ≤ ‖P'‖ * ‖π.comp T‖ := P'.opNorm_comp_le (π.comp T)
      _ ≤ 1 * ‖π.comp T‖ :=
        mul_le_mul_of_nonneg_right (opNorm_quotientLiftOfContractiveProj_le_one Z P hP_contr hP_ker)
          (norm_nonneg _)
      _ = ‖π.comp T‖ := one_mul _
  have hne : (M : Set (X →L[𝕜] Y)).Nonempty := ⟨0, M.zero_mem⟩
  have hdist_TS : Metric.infDist T (M : Set (X →L[𝕜] Y)) =
      Metric.infDist S (M : Set (X →L[𝕜] Y)) := by
    apply le_antisymm
    · refine (Metric.le_infDist hne).mpr fun R hR ↦ ?_
      calc
        Metric.infDist T (M : Set _) ≤ dist T (R - (S - T)) :=
          Metric.infDist_le_dist_of_mem (M.sub_mem hR hST_mem)
        _ = dist S R := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
    · refine (Metric.le_infDist hne).mpr fun R hR ↦ ?_
      calc
        Metric.infDist S (M : Set _) ≤ dist S (R + (S - T)) :=
          Metric.infDist_le_dist_of_mem (M.add_mem hR hST_mem)
        _ = dist T R := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
  have hT_dist : Metric.infDist T (M : Set (X →L[𝕜] Y)) = ‖T‖ :=
    (birkhoffJamesOrthogonalSubspace_iff_infDist_eq_norm 𝕜 T M).mp hT_orth
  have hS_dist : Metric.infDist S (M : Set (X →L[𝕜] Y)) ≤ ‖S‖ := by
    simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := S) M.zero_mem
  linarith

private lemma quotientLift_comp_mkQL_sub_mem_ker
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (x : X) :
    ((quotientLiftOfContractiveProj Z P hP_contr hP_ker).comp ((Submodule.mkQL Z).comp T) - T) x ∈
      Z := by
  have hP0 : P (((quotientLiftOfContractiveProj Z P hP_contr hP_ker).comp
      ((Submodule.mkQL Z).comp T) - T) x) = 0 := by
    simp only [sub_apply, ContinuousLinearMap.comp_apply, Submodule.mkQL_apply,
      Submodule.mkQ_apply, quotientLiftOfContractiveProj_mk]
    have hidem : P (P (T x)) = P (T x) := DFunLike.congr_fun hP_idem (T x)
    rw [map_sub, hidem, sub_self]
  have hmem :
      ((quotientLiftOfContractiveProj Z P hP_contr hP_ker).comp ((Submodule.mkQL Z).comp T) - T) x ∈
        LinearMap.ker P.toLinearMap :=
    LinearMap.mem_ker.mpr hP0
  rwa [hP_ker] at hmem

/-- **Remark 7 (compact quotient generalization of Theorem 6)** (`arXiv:2212.05109`,
`main.tex:196–197`): let `Y` be a normed space, `Z ⊆ Y` a closed subspace admitting a contractive
linear projection `P : Y →L[𝕜] Y` with `ker P = Z`, and `T : X →L[𝕜] Y` an operator with
`T ⊥ ℒ(X, Z)` such that `π ∘ T : X →L[𝕜] Y / Z` is compact. Then there exists an extreme point
`Λ ∈ ext(X**_1)` such that `‖T‖ = ‖T**‖ = ‖T**(Λ)‖` and `T**(Λ) ⊥ Z⊥⊥`. -/
theorem remark_7_main_compact_quotient
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (hT_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (rangeSubmodule 𝕜 Z))
    (hπT_comp : IsCompactOperator ((Submodule.mkQL Z).comp T)) :
    ∃ Λ ∈ (Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints ℝ,
      ‖T‖ = ‖biadjoint T‖ ∧
        ‖biadjoint T‖ = ‖biadjoint T Λ‖ ∧
        BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z) := by
  have hST_mem :
      (quotientLiftOfContractiveProj Z P hP_contr hP_ker).comp ((Submodule.mkQL Z).comp T) - T ∈
        rangeSubmodule 𝕜 Z :=
    (mem_rangeSubmodule_iff 𝕜).mpr
      (quotientLift_comp_mkQL_sub_mem_ker Z P hP_idem hP_contr hP_ker T)
  exact exists_extremePoint_bidual_orth_of_norm_le_mkQL Z T
    (opNorm_le_mkQL_of_orth_submodule Z P hP_contr hP_ker T (rangeSubmodule 𝕜 Z) hT_orth hST_mem)
    hπT_comp

/-- **Remark 7 (biadjoint operator-space orthogonality)** (`arXiv:2212.05109`,
`main.tex:64, 196`): under the hypotheses of Remark 7, `T** ⊥ ℒ(X**, Z⊥⊥)`. -/
theorem remark_7_biadjoint_orthogonality
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (hT_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (rangeSubmodule 𝕜 Z))
    (hπT_comp : IsCompactOperator ((Submodule.mkQL Z).comp T)) :
    BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
      (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) := by
  obtain ⟨_, hΛ_ext, _, hΛ_norm, hΛ_orth⟩ :=
    remark_7_main_compact_quotient Z P hP_idem hP_contr hP_ker T hT_orth hπT_comp
  exact (proposition_1_orthogonality T Z hΛ_ext.1 hΛ_norm hΛ_orth).1

/-- **Theorem 6** (`arXiv:2212.05109`, `main.tex:184–195`): let `Y` be a normed space and
`Z ⊆ Y` a closed finite-codimensional subspace admitting a contractive linear projection
`P : Y →L[𝕜] Y` with `ker P = Z`. If `T : X →L[𝕜] Y` satisfies `T ⊥ ℒ(X, Z)`, then there exists
an extreme point `Λ ∈ ext(X**_1)` such that `‖T‖ = ‖T**‖ = ‖T**(Λ)‖` and `T**(Λ) ⊥ Z⊥⊥`. -/
theorem theorem_6_main
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)] [FiniteDimensional 𝕜 (Y ⧸ Z)]
    (P : Y →L[𝕜] Y) (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (hT_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (rangeSubmodule 𝕜 Z)) :
    ∃ Λ ∈ (Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints ℝ,
      ‖T‖ = ‖biadjoint T‖ ∧
        ‖biadjoint T‖ = ‖biadjoint T Λ‖ ∧
        BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z) := by
  have : ProperSpace (Y ⧸ Z) := FiniteDimensional.proper 𝕜 (Y ⧸ Z)
  exact remark_7_main_compact_quotient Z P hP_idem hP_contr hP_ker T hT_orth
    (isCompactOperator_of_locallyCompactSpace_dom ((Submodule.mkQL Z).comp T))

/-- **Theorem 6 (biadjoint operator-space orthogonality)** (`arXiv:2212.05109`,
`main.tex:64, 184`): under the hypotheses of Theorem 6, `T** ⊥ ℒ(X**, Z⊥⊥)`. -/
theorem theorem_6_biadjoint_orthogonality
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)] [FiniteDimensional 𝕜 (Y ⧸ Z)]
    (P : Y →L[𝕜] Y) (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (hT_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (rangeSubmodule 𝕜 Z)) :
    BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
      (rangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) := by
  obtain ⟨_, hΛ_ext, _, hΛ_norm, hΛ_orth⟩ :=
    theorem_6_main Z P hP_idem hP_contr hP_ker T hT_orth
  exact (proposition_1_orthogonality T Z hΛ_ext.1 hΛ_norm hΛ_orth).1

/-- **Remark 7 (second observation)** (`arXiv:2212.05109`, `main.tex:197`): for any contractive
linear projection `P : Y →L[𝕜] Y` with `ker P = Z`, `‖P y‖ ≤ ‖(x - P x) - P y‖` for all
`x, y : Y`, so the range of `P` is contained in `Z†`. -/
theorem remark_7_range_contractive_proj_subset_orthComplement
    (Z : Submodule 𝕜 Y) (P : Y →L[𝕜] Y)
    (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z) :
    (∀ x y : Y, ‖P y‖ ≤ ‖(x - P x) - P y‖) ∧
      Set.range P ⊆ birkhoffJamesOrthogonalComplement 𝕜 Z := by
  have hnorm : ∀ x y : Y, ‖P y‖ ≤ ‖(x - P x) - P y‖ := by
    intro x y
    have hP_eval : P ((x - P x) - P y) = -P y := by
      have hx : P (P x) = P x := DFunLike.congr_fun hP_idem x
      have hy : P (P y) = P y := DFunLike.congr_fun hP_idem y
      rw [map_sub, map_sub, hx, hy, sub_self, zero_sub]
    calc
      ‖P y‖ = ‖-P y‖ := (norm_neg _).symm
      _ = ‖P ((x - P x) - P y)‖ := by rw [hP_eval]
      _ ≤ ‖P‖ * ‖(x - P x) - P y‖ := P.le_opNorm _
      _ ≤ 1 * ‖(x - P x) - P y‖ := mul_le_mul_of_nonneg_right hP_contr (norm_nonneg _)
      _ = ‖(x - P x) - P y‖ := one_mul _
  refine ⟨hnorm, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [mem_birkhoffJamesOrthogonalComplement_iff, birkhoffJamesOrthogonalSubspace_def]
  intro z hz
  have hPz : P z = 0 := by
    change z ∈ LinearMap.ker P.toLinearMap
    rwa [hP_ker]
  have hneg : P (-z) = 0 := by rw [map_neg, hPz, neg_zero]
  have h1 := hnorm (-z) y
  rw [hneg, sub_zero, ← neg_add', norm_neg, add_comm] at h1
  exact h1

/-- **Remark 7 (compact-operator counterpart)** (`arXiv:2212.05109`, `main.tex:198`): for closed
`Z ⊆ Y`, a contractive projection `P : Y →L[𝕜] Y` with `ker P = Z`, and a compact operator
`T : X →L[𝕜] Y` with `T ⊥ 𝒦(X, Z)`, there exists `Λ ∈ ext(X**_1)` attaining `‖T**‖` with
`T**(Λ) ⊥ Z⊥⊥` and satisfying the compact-operator orthogonality, distance, minimax, and
canonical-image conclusions of Remark 2. -/
theorem remark_7_compact_operators
    (Z : Submodule 𝕜 Y) [IsClosed (Z : Set Y)]
    (P : Y →L[𝕜] Y) (hP_idem : P.comp P = P) (hP_contr : ‖P‖ ≤ 1)
    (hP_ker : LinearMap.ker P.toLinearMap = Z)
    (T : X →L[𝕜] Y) (hT_comp : IsCompactOperator T)
    (hT_orth : BirkhoffJamesOrthogonalSubspace 𝕜 T (compactRangeSubmodule 𝕜 Z)) :
    ∃ Λ ∈ (Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1).extremePoints ℝ,
      ‖T‖ = ‖biadjoint T‖ ∧
      ‖biadjoint T‖ = ‖biadjoint T Λ‖ ∧
      BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T Λ) (bidualAnnihilator 𝕜 Z) ∧
      BirkhoffJamesOrthogonalSubspace 𝕜 (biadjoint T)
        (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X)) (bidualAnnihilator 𝕜 Z)) ∧
      ‖T‖ = Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) ∧
      Metric.infDist T (compactRangeSubmodule 𝕜 (X := X) Z : Set (X →L[𝕜] Y)) =
        Metric.infDist (biadjoint T)
          (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
            (bidualAnnihilator 𝕜 Z) :
            Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) ∧
      Metric.infDist (biadjoint T)
          (compactRangeSubmodule 𝕜 (X := StrongDual 𝕜 (StrongDual 𝕜 X))
            (bidualAnnihilator 𝕜 Z) :
            Set (StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y))) =
        sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
            Metric.infDist (biadjoint T τ)
              (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
            Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) ∧
      sSup ((fun τ : StrongDual 𝕜 (StrongDual 𝕜 X) ↦
          Metric.infDist (biadjoint T τ)
            (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y)))) ''
          Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1) =
        Metric.infDist (biadjoint T Λ)
          (bidualAnnihilator 𝕜 Z : Set (StrongDual 𝕜 (StrongDual 𝕜 Y))) ∧
      ∃ y₀ : Y, NormedSpace.inclusionInDoubleDual 𝕜 Y y₀ = biadjoint T Λ ∧
        BirkhoffJamesOrthogonalSubspace 𝕜 y₀ Z ∧
        ‖biadjoint T Λ‖ = Metric.infDist y₀ (Z : Set Y) := by
  let π := Submodule.mkQL Z
  let P' := quotientLiftOfContractiveProj Z P hP_contr hP_ker
  have hπT_comp : IsCompactOperator (π.comp T) := hT_comp.clm_comp π
  have hS_comp : IsCompactOperator (P'.comp (π.comp T)) := hπT_comp.clm_comp P'
  have hST_mem : P'.comp (π.comp T) - T ∈ compactRangeSubmodule 𝕜 (X := X) Z :=
    (mem_compactRangeSubmodule_iff 𝕜).mpr
      ⟨quotientLift_comp_mkQL_sub_mem_ker Z P hP_idem hP_contr hP_ker T, hS_comp.sub hT_comp⟩
  obtain ⟨Λ, hΛ_ext, hbi_norm, hΛ_norm_eq, hΛ_bidual_orth⟩ :=
    exists_extremePoint_bidual_orth_of_norm_le_mkQL Z T
      (opNorm_le_mkQL_of_orth_submodule Z P hP_contr hP_ker T (compactRangeSubmodule 𝕜 Z)
        hT_orth hST_mem)
      hπT_comp
  obtain ⟨hbi_comp_orth, _, _, _, _, hy₀_ex⟩ :=
    remark_2_compact_orthogonality T Z hT_comp hΛ_ext.1 hΛ_norm_eq hΛ_bidual_orth
  obtain ⟨_, hd2, hd3⟩ :=
    remark_2_compact_distance T Z hΛ_ext.1 hΛ_norm_eq hΛ_bidual_orth
  obtain ⟨hm1, hm2⟩ :=
    remark_2_compact_minimax T Z hΛ_ext.1 hΛ_norm_eq hΛ_bidual_orth
  exact ⟨Λ, hΛ_ext, hbi_norm, hΛ_norm_eq, hΛ_bidual_orth, hbi_comp_orth, hbi_norm.trans hd2, hd3,
    hm1, hm2, hy₀_ex⟩

end MainResults

/-! ### Active Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitness

private lemma opNorm_eq_one_and_orth_ker_of_fixed_unit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP_contr : ‖P‖ ≤ 1)
    (u : E) (hu_norm : ‖u‖ = 1) (hPu : P u = u) :
    P ≠ 0 ∧ ‖P‖ = 1 ∧
      BirkhoffJamesOrthogonalSubspace ℝ P
        (rangeSubmodule ℝ (LinearMap.ker P.toLinearMap)) := by
  have hP_norm : ‖P‖ = 1 := by
    apply le_antisymm hP_contr
    calc
      1 = ‖u‖ := hu_norm.symm
      _ = ‖P u‖ := by rw [hPu]
      _ ≤ ‖P‖ * ‖u‖ := P.le_opNorm u
      _ = ‖P‖ := by rw [hu_norm, mul_one]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hP_norm
    norm_num at hP_norm
  refine ⟨hP_ne, hP_norm, ?_⟩
  rw [birkhoffJamesOrthogonalSubspace_def]
  intro R hR
  have hRu : P (R u) = 0 := by
    have hmem : R u ∈ LinearMap.ker P.toLinearMap := (mem_rangeSubmodule_iff ℝ).mp hR u
    rwa [LinearMap.mem_ker] at hmem
  have hPRu : P ((P + R) u) = u := by
    simp only [add_apply, map_add, hPu, hRu, add_zero]
  calc
    ‖P‖ ≤ 1 := hP_contr
    _ = ‖u‖ := hu_norm.symm
    _ = ‖P ((P + R) u)‖ := by rw [hPRu]
    _ ≤ ‖P‖ * ‖(P + R) u‖ := P.le_opNorm _
    _ ≤ 1 * (‖P + R‖ * ‖u‖) :=
      mul_le_mul hP_contr ((P + R).le_opNorm u) (norm_nonneg _) zero_le_one
    _ = ‖P + R‖ := by rw [hu_norm, mul_one, one_mul]

private noncomputable def coordZeroProj :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 ![y 0, 0]
      map_add' := fun a b ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c a ↦ by
        ext i
        fin_cases i <;> simp }

private lemma coordZeroProj_idem : coordZeroProj.comp coordZeroProj = coordZeroProj := by
  ext y i
  fin_cases i <;> rfl

private lemma opNorm_coordZeroProj_le_one : ‖coordZeroProj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul]
  have hsq : ‖coordZeroProj y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [coordZeroProj, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg (y 1))
  nlinarith [norm_nonneg (coordZeroProj y), norm_nonneg y]

/-- Concrete intended-domain witness verifying that the hypotheses and conclusions of
`theorem_6_main` and `theorem_6_biadjoint_orthogonality` are simultaneously satisfied by a
nontrivial operator `T ≠ 0`, nontrivial contractive projection `P` with `‖P‖ = 1`, and proper
nontrivial closed finite-codimensional subspace `Z` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_theorem_6_nonvacuous :
    ∃ (Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))))
      (_ : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) ⧸ Z))
      (P T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Z ≠ ⊥ ∧ Z ≠ ⊤ ∧ P ≠ 0 ∧ ‖P‖ = 1 ∧ T ≠ 0 ∧
        P.comp P = P ∧ ‖P‖ ≤ 1 ∧ LinearMap.ker P.toLinearMap = Z ∧
        BirkhoffJamesOrthogonalSubspace ℝ T (rangeSubmodule ℝ Z) ∧
        BirkhoffJamesOrthogonalSubspace ℝ (biadjoint T)
          (rangeSubmodule ℝ (bidualAnnihilator ℝ Z)) ∧
        ∃ Λ ∈ (Metric.closedBall
            (0 : StrongDual ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) 1).extremePoints ℝ,
          ‖T‖ = ‖biadjoint T‖ ∧
            ‖biadjoint T‖ = ‖biadjoint T Λ‖ ∧
            BirkhoffJamesOrthogonalSubspace ℝ (biadjoint T Λ) (bidualAnnihilator ℝ Z) := by
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := LinearMap.ker coordZeroProj.toLinearMap
  have : IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) :=
    ContinuousLinearMap.isClosed_ker coordZeroProj
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2) ⧸ Z) := inferInstance
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hPe₀ : coordZeroProj e₀ = e₀ := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨hP_ne, hP_norm, hT_orth⟩ :=
    opNorm_eq_one_and_orth_ker_of_fixed_unit coordZeroProj opNorm_coordZeroProj_le_one e₀
      he₀_norm hPe₀
  have hZ_ne_bot : Z ≠ ⊥ := by
    intro hbot
    have he₁_mem : e₁ ∈ Z := by
      change coordZeroProj e₁ = 0
      ext i
      fin_cases i <;> rfl
    rw [hbot, Submodule.mem_bot] at he₁_mem
    have h1 : e₁ 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) he₁_mem
    simp [e₁] at h1
  have hZ_ne_top : Z ≠ ⊤ := by
    intro htop
    have he₀_mem : e₀ ∈ Z := by
      rw [htop]
      trivial
    change coordZeroProj e₀ = 0 at he₀_mem
    rw [hPe₀] at he₀_mem
    have h0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) he₀_mem
    simp [e₀] at h0
  refine ⟨Z, inferInstance, inferInstance, coordZeroProj, coordZeroProj,
    hZ_ne_bot, hZ_ne_top, hP_ne, hP_norm, hP_ne,
    coordZeroProj_idem, opNorm_coordZeroProj_le_one, rfl, hT_orth,
    theorem_6_biadjoint_orthogonality Z coordZeroProj coordZeroProj_idem
      opNorm_coordZeroProj_le_one rfl coordZeroProj hT_orth,
    theorem_6_main Z coordZeroProj coordZeroProj_idem opNorm_coordZeroProj_le_one rfl
      coordZeroProj hT_orth⟩

private noncomputable def bcfBasis (n : ℕ) : BoundedContinuousFunction ℕ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun k ↦ if k = n then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1 fun k y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      split_ifs <;> simp

private lemma bcfBasis_apply (n k : ℕ) : bcfBasis n k = if k = n then 1 else 0 :=
  rfl

private lemma bcfBasis_linearIndependent : LinearIndependent ℝ bcfBasis := by
  rw [linearIndependent_iff']
  intro s c hc n hn
  have h0 : (∑ i ∈ s, c i • bcfBasis i) n = 0 := by
    rw [hc]
    rfl
  rw [FunLike.coe_sum, Finset.sum_apply] at h0
  simp only [FunLike.coe_smul, Pi.smul_apply, bcfBasis_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hn, ↓reduceIte] at h0
  exact h0

private noncomputable def bcfEvalZeroProj :
    BoundedContinuousFunction ℕ ℝ →L[ℝ] BoundedContinuousFunction ℕ ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ BoundedContinuousFunction.const ℕ (f 0)
      map_add' := fun f g ↦ by
        ext k
        simp
      map_smul' := fun c f ↦ by
        ext k
        simp }
    1 fun f ↦ by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro _
      exact BoundedContinuousFunction.norm_coe_le_norm f 0

private lemma bcfEvalZeroProj_idem :
    bcfEvalZeroProj.comp bcfEvalZeroProj = bcfEvalZeroProj := by
  ext f k
  rfl

private lemma opNorm_bcfEvalZeroProj_le_one : ‖bcfEvalZeroProj‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma bcf_not_surjective_inclusionInDoubleDual :
    ¬ Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (BoundedContinuousFunction ℕ ℝ)) := by
  let u : Ultrafilter ℕ := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have hex (f : BoundedContinuousFunction ℕ ℝ) :
      ∃ c ∈ Set.Icc (-‖f‖) ‖f‖, Filter.Tendsto f u (𝓝 c) :=
    isCompact_Icc.ultrafilter_le_nhds' (u.map f) <| Ultrafilter.mem_map.mpr <|
      Filter.Eventually.of_forall fun n ↦ abs_le.mp <| by
        simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f n
  let L₀Fun (f : BoundedContinuousFunction ℕ ℝ) : ℝ := Classical.choose (hex f)
  have hL₀_spec (f) : L₀Fun f ∈ Set.Icc (-‖f‖) ‖f‖ ∧ Filter.Tendsto f u (𝓝 (L₀Fun f)) :=
    Classical.choose_spec (hex f)
  let L₀ : StrongDual ℝ (BoundedContinuousFunction ℕ ℝ) := LinearMap.mkContinuous
    { toFun := L₀Fun
      map_add' := fun f g ↦
        tendsto_nhds_unique (hL₀_spec (f + g)).2 ((hL₀_spec f).2.add (hL₀_spec g).2)
      map_smul' := fun c f ↦
        tendsto_nhds_unique (hL₀_spec (c • f)).2 ((hL₀_spec f).2.const_smul c) }
    1 fun f ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_le.mpr (hL₀_spec f).1
  let ev (k : ℕ) : StrongDual ℝ (BoundedContinuousFunction ℕ ℝ) :=
    BoundedContinuousFunction.evalCLM ℝ k
  let S : Submodule ℝ (StrongDual ℝ (BoundedContinuousFunction ℕ ℝ)) :=
    Submodule.span ℝ (Set.range ev)
  have hS_fin : ∀ g ∈ S, ∃ s : Finset ℕ,
      ∀ f : BoundedContinuousFunction ℕ ℝ, (∀ k ∈ s, f k = 0) → g f = 0 := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem _ h => rcases h with ⟨k, rfl⟩; exact ⟨{k}, fun f hf ↦ hf k (Finset.mem_singleton_self k)⟩
    | zero => exact ⟨∅, fun _ _ ↦ rfl⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨s₁, hs₁⟩; rcases ih₂ with ⟨s₂, hs₂⟩
      exact ⟨s₁ ∪ s₂, fun f hf ↦ by
        simp [hs₁ f fun k hk ↦ hf k (Finset.mem_union_left s₂ hk),
          hs₂ f fun k hk ↦ hf k (Finset.mem_union_right s₁ hk)]⟩
    | smul _ _ _ ih => rcases ih with ⟨s, hs⟩; exact ⟨s, fun f hf ↦ by simp [hs f hf]⟩
  have hL₀_not_mem : L₀ ∉ closure (S : Set _) := by
    intro hmem
    obtain ⟨g, hgS, hg_dist⟩ := Metric.mem_closure_iff.mp hmem 1 one_pos
    obtain ⟨s, hs⟩ := hS_fin g hgS
    let h : BoundedContinuousFunction ℕ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun k ↦ if k ∈ s then 0 else 1, continuous_of_discreteTopology⟩ 1 fun k y ↦ by
        dsimp only [ContinuousMap.coe_mk]; split_ifs <;> simp
    have hh_norm : ‖h‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ by
      change ‖if k ∈ s then (0 : ℝ) else 1‖ ≤ 1; split_ifs <;> norm_num
    have hh_ev : ∀ᶠ k in (u : Filter ℕ), h k = 1 := (Ultrafilter.of_le Filter.atTop) <|
      (Filter.eventually_ge_atTop (s.sup id + 1)).mono fun k hk ↦ ite_eq_right_iff.mpr fun hks ↦
        False.elim (Nat.not_lt_of_ge (Finset.le_sup (f := id) hks) hk)
    have hL₀h : L₀ h = 1 := tendsto_nhds_unique (hL₀_spec h).2
      (tendsto_const_nhds.congr' (hh_ev.mono fun _ hk ↦ hk.symm))
    have hgh : g h = 0 := hs h fun k hk ↦ by
      change (if k ∈ s then (0 : ℝ) else 1) = 0; simp [hk]
    have h1 : (1 : ℝ) ≤ ‖L₀ - g‖ := by
      have hle := (L₀ - g).le_opNorm h
      simp only [sub_apply, hL₀h, hgh, sub_zero, norm_one] at hle
      nlinarith [norm_nonneg (L₀ - g)]
    linarith [dist_eq_norm L₀ g]
  obtain ⟨Λ, u₀, hΛ_lt, hu₀_lt⟩ := geometric_hahn_banach_closed_point
    S.convex.closure isClosed_closure hL₀_not_mem
  have hu₀_pos : 0 < u₀ := by simpa using hΛ_lt 0 (subset_closure S.zero_mem)
  have hΛ_ev (k : ℕ) : Λ (ev k) = 0 := by_contra fun hne ↦ by
    have hlt :=
      hΛ_lt _ (subset_closure (S.smul_mem (u₀ / Λ (ev k)) (Submodule.subset_span ⟨k, rfl⟩)))
    simp only [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    exact lt_irrefl u₀ hlt
  intro hsurj
  obtain ⟨f₀, hf₀⟩ := hsurj Λ
  have hf₀_zero : f₀ = 0 := by
    ext k; simpa [NormedSpace.inclusionInDoubleDual, ev] using
      (congrArg (fun Ψ ↦ Ψ (ev k)) hf₀).trans (hΛ_ev k)
  have hΛL₀ : Λ L₀ = 0 := by rw [← hf₀, hf₀_zero, map_zero, zero_apply]
  linarith

/-- Infinite-dimensional non-reflexive real Banach-space witness on
`BoundedContinuousFunction ℕ ℝ` (`ℓ^∞(ℕ, ℝ)`, `main.tex` lines 64 & 68) satisfying all hypotheses
and conclusions of `theorem_6_main` and `theorem_6_biadjoint_orthogonality`. -/
theorem witness_theorem_6_nonreflexive_banach :
    CompleteSpace (BoundedContinuousFunction ℕ ℝ) ∧
      ¬ FiniteDimensional ℝ (BoundedContinuousFunction ℕ ℝ) ∧
      ¬ Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (BoundedContinuousFunction ℕ ℝ)) ∧
      ∃ (Z : Submodule ℝ (BoundedContinuousFunction ℕ ℝ))
        (_ : IsClosed (Z : Set (BoundedContinuousFunction ℕ ℝ)))
        (_ : FiniteDimensional ℝ (BoundedContinuousFunction ℕ ℝ ⧸ Z))
        (P T : BoundedContinuousFunction ℕ ℝ →L[ℝ] BoundedContinuousFunction ℕ ℝ),
        Z ≠ ⊥ ∧ Z ≠ ⊤ ∧ P ≠ 0 ∧ ‖P‖ = 1 ∧ T ≠ 0 ∧
          P.comp P = P ∧ ‖P‖ ≤ 1 ∧ LinearMap.ker P.toLinearMap = Z ∧
          BirkhoffJamesOrthogonalSubspace ℝ T (rangeSubmodule ℝ Z) ∧
          BirkhoffJamesOrthogonalSubspace ℝ (biadjoint T)
            (rangeSubmodule ℝ (bidualAnnihilator ℝ Z)) ∧
          ∃ Λ ∈ (Metric.closedBall
              (0 : StrongDual ℝ (StrongDual ℝ (BoundedContinuousFunction ℕ ℝ)))
              1).extremePoints ℝ,
            ‖T‖ = ‖biadjoint T‖ ∧
              ‖biadjoint T‖ = ‖biadjoint T Λ‖ ∧
              BirkhoffJamesOrthogonalSubspace ℝ (biadjoint T Λ) (bidualAnnihilator ℝ Z) := by
  have hnot_fin : ¬ FiniteDimensional ℝ (BoundedContinuousFunction ℕ ℝ) := by
    intro hfin
    have : Finite ℕ := bcfBasis_linearIndependent.finite
    exact not_finite ℕ
  let Z : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) := LinearMap.ker bcfEvalZeroProj.toLinearMap
  have : IsClosed (Z : Set (BoundedContinuousFunction ℕ ℝ)) :=
    ContinuousLinearMap.isClosed_ker bcfEvalZeroProj
  let ev₀ : BoundedContinuousFunction ℕ ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let qMap : (BoundedContinuousFunction ℕ ℝ ⧸ Z) →ₗ[ℝ] ℝ :=
    Z.liftQ ev₀ fun f hf ↦ by
      rw [LinearMap.mem_ker] at hf
      exact congrArg (fun g : BoundedContinuousFunction ℕ ℝ ↦ g 0) hf
  have hqMap_inj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q
    refine Submodule.Quotient.induction_on Z q fun f hf ↦ ?_
    change ev₀ f = 0 at hf
    rw [Submodule.Quotient.mk_eq_zero]
    ext k
    exact hf
  have : FiniteDimensional ℝ (BoundedContinuousFunction ℕ ℝ ⧸ Z) :=
    FiniteDimensional.of_injective qMap hqMap_inj
  let fOne : BoundedContinuousFunction ℕ ℝ := BoundedContinuousFunction.const ℕ (1 : ℝ)
  have hPfOne : bcfEvalZeroProj fOne = fOne := by ext k; rfl
  obtain ⟨hP_ne, hP_norm, hT_orth⟩ :=
    opNorm_eq_one_and_orth_ker_of_fixed_unit bcfEvalZeroProj opNorm_bcfEvalZeroProj_le_one fOne
      norm_one hPfOne
  have hZ_ne_bot : Z ≠ ⊥ := by
    intro hbot
    have hb1 : bcfBasis 1 ∈ (⊥ : Submodule ℝ (BoundedContinuousFunction ℕ ℝ)) := hbot ▸ by
      change bcfEvalZeroProj (bcfBasis 1) = 0
      ext k
      simp [bcfEvalZeroProj, bcfBasis_apply]
    have h1 :=
      congrArg (fun g : BoundedContinuousFunction ℕ ℝ ↦ g 1) ((Submodule.mem_bot ℝ).mp hb1)
    simp [bcfBasis_apply] at h1
  have hZ_ne_top : Z ≠ ⊤ := by
    intro htop
    have hf1 : fOne ∈ Z := htop ▸ trivial
    change bcfEvalZeroProj fOne = 0 at hf1
    have h0 := congrArg (fun g : BoundedContinuousFunction ℕ ℝ ↦ g 0) (hPfOne ▸ hf1)
    simp [fOne] at h0
  exact ⟨inferInstance, hnot_fin, bcf_not_surjective_inclusionInDoubleDual,
    Z, inferInstance, inferInstance,
    bcfEvalZeroProj, bcfEvalZeroProj, hZ_ne_bot, hZ_ne_top, hP_ne, hP_norm, hP_ne,
    bcfEvalZeroProj_idem, opNorm_bcfEvalZeroProj_le_one, rfl, hT_orth,
    theorem_6_biadjoint_orthogonality Z bcfEvalZeroProj bcfEvalZeroProj_idem
      opNorm_bcfEvalZeroProj_le_one rfl bcfEvalZeroProj hT_orth,
    theorem_6_main Z bcfEvalZeroProj bcfEvalZeroProj_idem opNorm_bcfEvalZeroProj_le_one rfl
      bcfEvalZeroProj hT_orth⟩

end NonVacuityWitness

end Papers.arxiv_2212_05109
