module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01301.FrameNumberErrata
public import Papers.arxiv_2203_01301.BilateralRangeFunctions

/-!
# Extensions of Conjecture 2.13, Full Frame-Number Companions, and Non-Vacuity Witnesses

This module completes the remaining Subsection 2.2 results of *Frames of iterations and
vector-valued model spaces* by Carlos Cabrelli, Ursula Molter, and Daniel Suárez
(`arXiv:2203.01301v3`):

1. **Finite Blaschke × Interpolating Blaschke Case of Conjecture 2.13**: proof that
   `UnilateralFrameNumberConjectureFor Θ` holds whenever $\Theta \in (H^\infty)^{m \times m}$ is
   a rigid matrix whose determinant factors as a finite Blaschke product (allowing repeated zeros)
   times an interpolating Blaschke product
   (`unilateralFrameNumberConjectureFor_of_finiteBlaschke_mul_isInterpolatingBlaschke_det`).
2. **Full `Option ℕ∞` Frame-Number Companions**: `Option ℕ∞` (`unilateralFrameNumber`) statements
   for rank-1 operators (`unilateralFrameNumber_rankOneCLM_le`,
   `unilateralFrameNumber_rankOneCLM_eq_some_top`), model operators with $\Theta(z_n) \to 0$
   (`unilateralFrameNumber_vecCompressedShift_eq_some_of_tendsto_zero`,
   `unilateralFrameNumber_vecCompressedShift_zero`), Remark 2.12 necessity of the Example 2.10
   Corona condition
   (`exists_disk_lowerBound_of_unilateralFrameNumberNat_diagTwoHInftyMatrix_le_one`),
   the unilateral shift of multiplicity $m$ (`unilateralFrameNumber_finHardyShift`), the general
   lower bound (`sSup_matrixKerDim_le_unilateralFrameNumber`), and the interpolating /
   finite-times-interpolating Blaschke determinant cases.
3. **Joint Non-Vacuity Witnesses**: explicit inner and non-inner block-diagonal rigid matrices
   with $K_\Theta \ne 0$ satisfying `UnilateralFrameNumberConjectureFor Θ`
   (`exists_innerMatrix_ne_bot_unilateralFrameNumberConjectureFor`,
   `exists_rigidMatrix_not_inner_blockDiag_unilateralFrameNumberConjectureFor`), together with
   non-vacuity witnesses for Example 2.10 (`exists_diagTwoHInftyMatrix_nonvacuity`) and Section 3
   / Theorem 3.6 (`exists_finDoublyInvariant_nonvacuity`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Topology Matrix
open scoped ENNReal ComplexConjugate Matrix

/-! ### Section 1: Finite Blaschke × Interpolating Blaschke Case of Conjecture 2.13 -/

private lemma eq_evalCharacter_of_single_blaschke_eq_zero {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) {y : HInftyCharacterSpace}
    (hy : y (Complex.finiteBlaschkeHInfty 1 (A := ({a} : Multiset ℂ))
      (fun _ hw ↦ (Multiset.mem_singleton.mp hw).symm ▸ mem_ball_zero_iff.mp ha)) = 0) :
    y = Complex.evalCharacter ⟨a, ha⟩ := by
  let b := Complex.finiteBlaschkeHInfty 1 (A := ({a} : Multiset ℂ))
    (fun _ hw ↦ (Multiset.mem_singleton.mp hw).symm ▸ mem_ball_zero_iff.mp ha)
  ext g
  let h : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    g - algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (g.1 ⟨a, ha⟩)
  have hh0 : h.1 ⟨a, ha⟩ = 0 := by simp [h, Algebra.algebraMap_eq_smul_one]
  obtain ⟨q, _, hq⟩ := Complex.exists_hInfty_div_blaschkeFactor (norm_nonneg h) le_rfl ha hh0
  have hqb : h = q * b := Subtype.ext (BoundedContinuousFunction.ext fun z ↦ (hq z).trans (by
    change q.1 z * ((z.1 - a) / (1 - starRingEnd ℂ a * z.1)) = q.1 z * b.1 z
    rw [Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_singleton,
      Circle.coe_one, one_mul, Complex.blaschkeFactor_def]))
  have hyh := congrArg y hqb
  rw [map_mul, hy, mul_zero] at hyh; dsimp only [h] at hyh
  rwa [map_sub, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_eq_zero] at hyh

private lemma eq_evalCharacter_of_finiteBlaschkeHInfty_eq_zero
    (u : Circle) {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1) {y : HInftyCharacterSpace}
    (hy : y (Complex.finiteBlaschkeHInfty u hA) = 0) :
    ∃ a ∈ A, ∃ ha : a ∈ Metric.ball (0 : ℂ) 1, y = Complex.evalCharacter ⟨a, ha⟩ := by
  induction A using Multiset.induction_on with
  | empty =>
    have hconst : Complex.finiteBlaschkeHInfty u hA =
        algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (u : ℂ) :=
      Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        rw [Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_zero,
          Algebra.algebraMap_eq_smul_one]; simp)
    rw [hconst, AlgHomClass.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hy
    exact absurd hy (Circle.coe_ne_zero u)
  | @cons a A' ih =>
    have ha_norm : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a A')
    have hA' : ∀ b ∈ A', ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have ha_ball : a ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_norm
    have h_sing : ∀ w ∈ ({a} : Multiset ℂ), ‖w‖ < 1 :=
      fun _ hw ↦ (Multiset.mem_singleton.mp hw).symm ▸ ha_norm
    have hprod : Complex.finiteBlaschkeHInfty u hA =
        Complex.finiteBlaschkeHInfty 1 h_sing * Complex.finiteBlaschkeHInfty u hA' :=
      Subtype.ext (BoundedContinuousFunction.ext fun z ↦ by
        change (Complex.finiteBlaschkeHInfty u hA).1 z =
          (Complex.finiteBlaschkeHInfty 1 h_sing).1 z * (Complex.finiteBlaschkeHInfty u hA').1 z
        rw [Complex.coe_finiteBlaschkeHInfty_apply, Complex.coe_finiteBlaschkeHInfty_apply,
          Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_cons,
          Complex.blaschkeProduct_singleton, Circle.coe_one, one_mul])
    rw [hprod, map_mul, mul_eq_zero] at hy
    rcases hy with hy_a | hy_A'
    · exact ⟨a, Multiset.mem_cons_self a A', ha_ball,
        eq_evalCharacter_of_single_blaschke_eq_zero ha_ball hy_a⟩
    · obtain ⟨b, hb, hb_ball, hyb⟩ := ih hA' hy_A'
      exact ⟨b, Multiset.mem_cons_of_mem hb, hb_ball, hyb⟩

private noncomputable def finsetInfOrOne {α : Type*} (s : Finset α) (f : α → ℝ) : ℝ := by
  classical exact if h : s.Nonempty then s.inf' h f else 1

private lemma finsetInfOrOne_pos {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 < f x) : 0 < finsetInfOrOne s f := by
  classical dsimp only [finsetInfOrOne]; split_ifs with h
  · exact (Finset.lt_inf'_iff h).mpr hf
  · exact zero_lt_one

private lemma finsetInfOrOne_le_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, f x ≤ 1) : finsetInfOrOne s f ≤ 1 := by
  classical dsimp only [finsetInfOrOne]; split_ifs with h
  · rcases h with ⟨x, hx⟩; exact (Finset.inf'_le f hx).trans (hf x hx)
  · exact le_rfl

private lemma finsetInfOrOne_le {α : Type*} {s : Finset α} {f : α → ℝ}
    {x : α} (hx : x ∈ s) : finsetInfOrOne s f ≤ f x := by
  classical dsimp only [finsetInfOrOne]; split_ifs with h
  · exact Finset.inf'_le f hx
  · exact absurd ⟨x, hx⟩ h

private lemma tprod_pseudoHyperbolicExpr_le_finset_of_inj
    {ι κ : Type*} {z : ι → ℂ} (hz : ∀ k, z k ∈ Metric.ball (0 : ℂ) 1)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    (hm : Multipliable fun k : ι ↦ TauCeti.pseudoHyperbolicExpr (z k) w)
    (F : Finset κ) (f : κ → ι) (hf : Function.Injective f) :
    (∏' k : ι, TauCeti.pseudoHyperbolicExpr (z k) w) ≤
      ∏ b ∈ F, TauCeti.pseudoHyperbolicExpr (z (f b)) w := by
  classical
  rw [(Finset.prod_image (f := fun k : ι ↦ TauCeti.pseudoHyperbolicExpr (z k) w)
    fun b₁ _ b₂ _ h ↦ hf h).symm]
  refine le_of_tendsto hm.hasProd ?_
  filter_upwards [Filter.eventually_ge_atTop (F.image f)] with t hst
  exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
    (fun j _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
    (fun j _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hz j)) (mem_ball_zero_iff.mp hw)).le)

private lemma pow_le_finset_prod_of_le {α : Type*} {s t : Finset α}
    (hst : s ⊆ t) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {f : α → ℝ} (hf : ∀ b ∈ s, r ≤ f b) :
    r ^ t.card ≤ ∏ b ∈ s, f b := by
  classical
  refine (pow_le_pow_of_le_one hr0 hr1 (Finset.card_le_card hst)).trans ?_
  clear hst
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) (pow_nonneg hr0 _)
      (hr0.trans (hf a (Finset.mem_insert_self a s)))

private lemma exists_finset_prod_ge_union_finset_of_isUniformlySeparatedSeq
    {ι : Type} {z : ι → ℂ} (hz : Complex.IsUniformlySeparatedSeq z)
    (S_fin : Finset ℂ) (hS_fin : ∀ a ∈ S_fin, ‖a‖ < 1) :
    ∃ δ' > (0 : ℝ), ∀ F : Finset ℂ,
      (↑F : Set ℂ) ⊆ (↑S_fin : Set ℂ) ∪ Set.range z →
      ∀ a ∈ F, δ' ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a := by
  classical
  let T : Finset ℂ := S_fin.filter (· ∉ Set.range z)
  have hS_eq : (↑S_fin : Set ℂ) ∪ Set.range z = (↑T : Set ℂ) ∪ Set.range z := by
    ext w; simp only [T, Set.mem_union, Finset.mem_coe, Finset.mem_filter]; tauto
  let B_z := Complex.blaschkeSeqHInfty 1 hz.isBlaschkeSeq
  have hT_ball : ∀ a : T, a.1 ∈ Metric.ball (0 : ℂ) 1 := fun a ↦
    mem_ball_zero_iff.mpr (hS_fin a.1 (Finset.mem_filter.mp a.2).1)
  let c_val : T → ℝ := fun a ↦ ‖B_z.1 ⟨a.1, hT_ball a⟩‖
  have hc_le_prod : ∀ (a : T) (F₂ : Finset ℂ), (↑F₂ : Set ℂ) ⊆ Set.range z →
      c_val a ≤ ∏ b ∈ F₂, TauCeti.pseudoHyperbolicExpr b a.1 := by
    intro a F₂ hF₂
    choose k_of hk_of using fun b : F₂ ↦ (hF₂ b.2 : ∃ k : ι, z k = b.1)
    have hk_inj : Function.Injective k_of := fun b₁ b₂ h ↦
      Subtype.ext (by rw [← hk_of b₁, ← hk_of b₂, h])
    have hm' : Multipliable fun k : ι ↦ TauCeti.pseudoHyperbolicExpr (z k) a.1 := by
      simpa only [TauCeti.pseudoHyperbolicExpr_comm a.1] using
        Complex.multipliable_pseudoHyperbolicExpr hz.isBlaschkeSeq (hT_ball a)
    dsimp only [c_val, B_z]; rw [Complex.norm_blaschkeSeqHInfty_apply]
    rw [tprod_congr fun k ↦ TauCeti.pseudoHyperbolicExpr_comm a.1 (z k)]
    refine (tprod_pseudoHyperbolicExpr_le_finset_of_inj hz.1 (hT_ball a) hm'
      F₂.attach k_of hk_inj).trans_eq ?_
    rw [← Finset.prod_coe_sort F₂]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [hk_of b]
  let η_B : ℝ := finsetInfOrOne Finset.univ c_val
  have hηB_pos : 0 < η_B := finsetInfOrOne_pos fun a _ ↦ norm_pos_iff.mpr fun h0 ↦ by
    obtain ⟨k, hk⟩ := (Complex.coe_blaschkeSeqHInfty_eq_zero_iff 1 hz.isBlaschkeSeq
      ⟨a.1, hT_ball a⟩).mp h0
    exact (Finset.mem_filter.mp a.2).2 ⟨k, hk.symm⟩
  have hηB_le_one : η_B ≤ 1 := finsetInfOrOne_le_one fun a _ ↦
    (BoundedContinuousFunction.norm_coe_le_norm B_z.1 _).trans
      (Complex.norm_blaschkeSeqHInfty_le_one 1 hz.isBlaschkeSeq)
  let P_T : Finset (T × T) := Finset.univ.filter (fun p : T × T ↦ p.1 ≠ p.2)
  let η_T : ℝ := finsetInfOrOne P_T (fun p ↦ TauCeti.pseudoHyperbolicExpr p.2.1 p.1.1)
  have hηT_pos : 0 < η_T := finsetInfOrOne_pos fun p hp ↦ by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
        fun h ↦ (Finset.mem_filter.mp hp).2 (Subtype.ext h.symm)))
      (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp (hT_ball p.2)).le (mem_ball_zero_iff.mp (hT_ball p.1)))
  have hηT_le_one : η_T ≤ 1 := finsetInfOrOne_le_one fun p _ ↦
    (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
      (mem_ball_zero_iff.mp (hT_ball p.2)) (mem_ball_zero_iff.mp (hT_ball p.1))).le
  obtain ⟨δ, hδ_pos, hsep⟩ := hz.2
  have hSz_sep : ∀ F_set : Finset ℂ, (↑F_set : Set ℂ) ⊆ Set.range z → ∀ a ∈ F_set,
      δ ≤ ∏ b ∈ F_set.erase a, TauCeti.pseudoHyperbolicExpr b a := by
    intro F_set hFS a haF
    rcases hFS haF with ⟨k, hzk⟩; obtain ⟨hm_k, hge_k⟩ := hsep k
    have hlift : ∀ b : F_set.erase a, ∃ i : {i : ι // i ≠ k}, z i.1 = b.1 := fun b ↦ by
      rcases hFS (Finset.mem_of_mem_erase b.2) with ⟨i, hi⟩
      exact ⟨⟨i, fun hik ↦ (Finset.ne_of_mem_erase b.2) (by rw [← hi, hik, hzk])⟩, hi⟩
    choose lift hlift_eq using hlift
    refine hge_k.trans ((tprod_pseudoHyperbolicExpr_le_finset_of_inj
      (fun i : {i : ι // i ≠ k} ↦ hz.1 i.1) (hz.1 k) hm_k (F_set.erase a).attach lift
      fun b₁ b₂ h ↦ Subtype.ext (by rw [← hlift_eq b₁, ← hlift_eq b₂, h])).trans_eq ?_)
    rw [← Finset.prod_coe_sort (F_set.erase a)]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [hlift_eq b, hzk]
  let K : ℕ := T.card
  refine ⟨min (η_B ^ K * δ) (η_T ^ K * η_B),
    lt_min (mul_pos (pow_pos hηB_pos K) hδ_pos) (mul_pos (pow_pos hηT_pos K) hηB_pos),
    fun F hF a haF ↦ ?_⟩
  rw [hS_eq] at hF
  let F₁ : Finset ℂ := (F.erase a).filter (· ∈ T)
  let F₂ : Finset ℂ := (F.erase a).filter (· ∉ T)
  have hF₁_sub : F₁ ⊆ T := fun b hb ↦ (Finset.mem_filter.mp hb).2
  have hF₂_sub : (↑F₂ : Set ℂ) ⊆ Set.range z := fun b hb ↦
    (hF (Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).1)).resolve_left
      (Finset.mem_filter.mp hb).2
  have h1_nn : 0 ≤ ∏ b ∈ F₁, TauCeti.pseudoHyperbolicExpr b a :=
    Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _
  rw [← Finset.prod_filter_mul_prod_filter_not (F.erase a) (· ∈ T)
    (fun b ↦ TauCeti.pseudoHyperbolicExpr b a)]
  by_cases haT : a ∈ T
  · have h1 : η_T ^ K ≤ ∏ b ∈ F₁, TauCeti.pseudoHyperbolicExpr b a :=
      pow_le_finset_prod_of_le hF₁_sub hηT_pos.le hηT_le_one fun b hb ↦ finsetInfOrOne_le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ((⟨a, haT⟩ : T), (⟨b, hF₁_sub hb⟩ : T)),
          fun h ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp hb).1
            (congrArg Subtype.val h).symm⟩)
    exact (min_le_right _ _).trans (mul_le_mul h1
      ((finsetInfOrOne_le (Finset.mem_univ (⟨a, haT⟩ : T))).trans
        (hc_le_prod ⟨a, haT⟩ F₂ hF₂_sub)) hηB_pos.le h1_nn)
  · have ha_range : a ∈ Set.range z := (hF haF).resolve_left haT
    have h1 : η_B ^ K ≤ ∏ b ∈ F₁, TauCeti.pseudoHyperbolicExpr b a := by
      refine pow_le_finset_prod_of_le hF₁_sub hηB_pos.le hηB_le_one fun b hb ↦ ?_
      have hsing : (↑({a} : Finset ℂ) : Set ℂ) ⊆ Set.range z := by
        simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using ha_range
      simpa only [Finset.prod_singleton, TauCeti.pseudoHyperbolicExpr_comm a b] using
        (finsetInfOrOne_le (Finset.mem_univ (⟨b, hF₁_sub hb⟩ : T))).trans
          (hc_le_prod ⟨b, hF₁_sub hb⟩ {a} hsing)
    have h2 : δ ≤ ∏ b ∈ F₂, TauCeti.pseudoHyperbolicExpr b a := by
      have hins_sub : (↑(insert a F₂) : Set ℂ) ⊆ Set.range z := by
        rw [Finset.coe_insert]; exact Set.insert_subset ha_range hF₂_sub
      have ha_not_F₂ : a ∉ F₂ := fun ha2 ↦ Finset.notMem_erase a F (Finset.mem_filter.mp ha2).1
      simpa only [Finset.erase_insert ha_not_F₂] using
        hSz_sep (insert a F₂) hins_sub a (Finset.mem_insert_self a F₂)
    exact (min_le_left _ _).trans (mul_le_mul h1 h2 hδ_pos.le h1_nn)

private def frobNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, ‖A i j‖ ^ 2

private lemma norm_toEuclideanLin_sq_le_frobNormSq {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) (x : EuclideanSpace ℂ (Fin k)) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ frobNormSq A * ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, frobNormSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : (Matrix.toEuclideanLin A x).ofLp i = ∑ j : Fin k, A i j * x.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hcoord]
  calc ‖∑ j : Fin k, A i j * x.ofLp j‖ ^ 2
      ≤ (∑ j : Fin k, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr
          ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _))
    _ ≤ (∑ j : Fin k, ‖A i j‖ ^ 2) * ∑ j : Fin k, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)

private lemma norm_apply_sub_apply_le_of_hInfty'
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z a : Metric.ball (0 : ℂ) 1) :
    ‖f.1 z - f.1 a‖ ≤ 2 * (‖f‖ + 1) * TauCeti.pseudoHyperbolicExpr z.1 a.1 := by
  let L : ℝ := ‖f‖ + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [norm_nonneg f]
  let g : ℂ → ℂ := fun w ↦ (L : ℂ)⁻¹ * Complex.bcfZeroExtend f.1 w
  have hg_maps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := fun w _ ↦ by
    rw [Metric.mem_ball, dist_zero_right]; dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hL_pos.le, ← div_eq_inv_mul, div_lt_one hL_pos]
    exact (Complex.norm_bcfZeroExtend_le_norm f w).trans_lt (by dsimp only [L]; linarith)
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le (f.2.const_mul _) hg_maps z.2 a.2
  have hgz : ‖g z.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hg_maps z.2
  have hga : ‖g a.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hg_maps a.2
  have hden_pos :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hgz.le hga
  have hden_le : ‖1 - starRingEnd ℂ (g a.1) * g z.1‖ ≤ 2 :=
    (norm_sub_le 1 _).trans (by
      rw [norm_one, norm_mul, norm_conj]
      linarith [mul_le_mul hga.le hgz.le (norm_nonneg _) zero_le_one])
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_le_iff₀ hden_pos] at hsp
  have hfg : ‖f.1 z - f.1 a‖ = L * ‖g z.1 - g a.1‖ := by
    dsimp only [g]
    rw [Complex.bcfZeroExtend_of_mem f.1 z.2, Complex.bcfZeroExtend_of_mem f.1 a.2, ← mul_sub,
      norm_mul, norm_inv, Complex.norm_of_nonneg hL_pos.le, ← mul_assoc,
      mul_inv_cancel₀ hL_pos.ne', one_mul]
  rw [hfg]
  exact (mul_le_mul_of_nonneg_left (hsp.trans ((mul_le_mul_of_nonneg_left hden_le
    (TauCeti.pseudoHyperbolicExpr_nonneg _ _)).trans_eq (mul_comm _ _))) hL_pos.le).trans_eq
    (by ring)

private lemma norm_char_sub_le_of_blaschkeSubProd_eq_zero {ι : Type*} {z : ι → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) (A : Set ι)
    (a : TauCeti.hardyMultiplierAlgebra) (c : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ k ∈ A, ‖(hardyMultiplierToHInfty a).1 ⟨z k, hz.1 k⟩ - c‖ ≤ M)
    {x : HInftyCharacterSpace}
    (hx : x (Complex.blaschkeSubProd 1 hz.isBlaschkeSeq A) = 0) :
    ‖evalHInftyChar a x - c‖ ≤ M := by
  classical
  let g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    hardyMultiplierToHInfty (a - algebraMap ℂ TauCeti.hardyMultiplierAlgebra c)
  have hxg : ‖x g‖ = ‖evalHInftyChar a x - c‖ := by
    dsimp [g]; rw [← evalHInftyChar_def, evalHInftyChar_sub, evalHInftyChar_algebraMap]
  rw [← hxg]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ', hδ'_pos, hsep'⟩ := hz.2
  let δ : ℝ := min δ' 1
  have hδ0 : 0 < δ := lt_min hδ'_pos zero_lt_one
  have hsep_A : ∀ k : A,
      (Multipliable fun j : {j : A // j ≠ k} ↦
        TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1)) ∧
        δ ≤ ∏' j : {j : A // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1) := by
    intro k
    have hz_sub : Complex.IsBlaschkeSeq (fun j : {j : A // j ≠ k} ↦ z j.1.1) :=
      ⟨fun j ↦ hz.1 j.1.1,
        (hz.isBlaschkeSeq.2.subtype (fun i : ι ↦ i ∈ A)).subtype (fun j : A ↦ j ≠ k)⟩
    have hm_A : Multipliable (fun j : {j : A // j ≠ k} ↦
        TauCeti.pseudoHyperbolicExpr (z j.1.1) (z k.1)) := by
      simpa only [TauCeti.pseudoHyperbolicExpr_comm (z k.1)] using
        Complex.multipliable_pseudoHyperbolicExpr hz_sub (hz.1 k.1)
    refine ⟨hm_A, ge_of_tendsto hm_A.hasProd (Eventually.of_forall fun s ↦ ?_)⟩
    obtain ⟨hm, hge⟩ := hsep' k.1
    let emb : {j : A // j ≠ k} → {j : ι // j ≠ k.1} := fun j ↦
      ⟨j.1.1, fun h ↦ j.2 (Subtype.ext h)⟩
    have hemb : Function.Injective emb := fun j₁ j₂ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun u : {j : ι // j ≠ k.1} ↦ u.1) h))
    exact ((min_le_left δ' 1).trans hge).trans (tprod_pseudoHyperbolicExpr_le_finset_of_inj
      (fun j : {j : ι // j ≠ k.1} ↦ hz.1 j.1) (hz.1 k.1) hm s emb hemb)
  let L : ℝ := ‖g‖ + 1
  have hL_pos : 0 < L := by dsimp only [L]; linarith [norm_nonneg g]
  let r : ℝ := min (1 / 2) (ε / (2 * L))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  let η : ℝ := Real.exp (-((8 + 232 * Real.log (1 / δ)) / r))
  have hη_pos : 0 < η := Real.exp_pos _
  let B_A := Complex.blaschkeSubProd 1 hz.isBlaschkeSeq A
  have hdisk : ∀ w : Metric.ball (0 : ℂ) 1,
      ‖g.1 w‖ ≤ (M + ε) + (‖g‖ / η) * ‖B_A.1 w‖ := fun w ↦ by
    by_cases hnear : ∃ k : A, TauCeti.pseudoHyperbolicExpr w.1 (z k.1) < r
    · rcases hnear with ⟨k, hdist⟩
      have hlip := norm_apply_sub_apply_le_of_hInfty' g w ⟨z k.1, hz.1 k.1⟩
      have h2Lr : 2 * L * r ≤ ε :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))
      have hdiff : ‖g.1 w - g.1 ⟨z k.1, hz.1 k.1⟩‖ ≤ ε :=
        hlip.trans ((mul_le_mul_of_nonneg_left hdist.le (by positivity)).trans h2Lr)
      have htri := norm_sub_norm_le (g.1 w) (g.1 ⟨z k.1, hz.1 k.1⟩)
      have hgk : ‖g.1 ⟨z k.1, hz.1 k.1⟩‖ ≤ M := by
        have hev : g.1 ⟨z k.1, hz.1 k.1⟩ =
            (hardyMultiplierToHInfty a).1 ⟨z k.1, hz.1 k.1⟩ - c := by
          dsimp [g]; rw [map_sub, AlgHomClass.commutes]; rfl
        rw [hev]; exact ha k.1 k.2
      linarith [show (0 : ℝ) ≤ (‖g‖ / η) * ‖B_A.1 w‖ by positivity]
    · push Not at hnear
      have hB_ge : η ≤ ‖B_A.1 w‖ :=
        Complex.exp_le_norm_blaschkeSeqHInfty_of_sep 1 hδ0 (min_le_right _ _) hr_pos
          (fun k : A ↦ hz.1 k.1) hsep_A hnear
      have hg_le : ‖g.1 w‖ ≤ (‖g‖ / η) * ‖B_A.1 w‖ := by
        calc ‖g.1 w‖ ≤ ‖g‖ := BoundedContinuousFunction.norm_coe_le_norm g.1 w
          _ = (‖g‖ / η) * η := (div_mul_cancel₀ ‖g‖ hη_pos.ne').symm
          _ ≤ (‖g‖ / η) * ‖B_A.1 w‖ :=
              mul_le_mul_of_nonneg_left hB_ge (div_nonneg (norm_nonneg g) hη_pos.le)
      linarith [show (0 : ℝ) ≤ M + ε by positivity]
  have hclosed : IsClosed
      {y : HInftyCharacterSpace | ‖y g‖ ≤ (M + ε) + (‖g‖ / η) * ‖y B_A‖} :=
    isClosed_le (((WeakDual.eval_continuous g).comp continuous_subtype_val).norm)
      (continuous_const.add (continuous_const.mul
        (((WeakDual.eval_continuous B_A).comp continuous_subtype_val).norm)))
  have hx_le : ‖x g‖ ≤ (M + ε) + (‖g‖ / η) * ‖x B_A‖ :=
    (Complex.denseRange_evalCharacter_ball.closure_eq ▸
      closure_minimal (Set.range_subset_iff.mpr hdisk) hclosed) (Set.mem_univ x)
  rwa [hx, norm_zero, mul_zero, add_zero] at hx_le

private lemma exists_const_matrix_char_pos_at {m p : ℕ} (hm : 0 < m)
    (Θ : HInftyMatrix m m) (x : HInftyCharacterSpace)
    (hdim : matrixKerDim (evalHInftyMatrixChar Θ x) ≤ p) :
    ∃ (Fx : Matrix (Fin m) (Fin p) ℂ) (βx : ℝ), 0 < βx ∧
      ∀ y : HInftyCharacterSpace,
        frobNormSq (evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) < βx →
        ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
          0 < ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 +
            ‖Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c‖ ^ 2 := by
  let A := evalHInftyMatrixChar Θ x
  let K := LinearMap.ker (Matrix.toEuclideanLin Aᴴ)
  let r := Module.finrank ℂ K
  have hrp : r ≤ p := by
    let e := (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm
    have hfr : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Aᴴ)) = r := LinearEquiv.finrank_eq
      { toFun := fun u ↦ ⟨e u.1, by rw [LinearMap.mem_ker]; ext i; exact congrFun u.2 i⟩
        invFun := fun v ↦ ⟨e.symm v.1, congrArg WithLp.ofLp v.2⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rwa [← hfr, ← matrixKerDim_def, matrixKerDim_conjTranspose]
  let b : OrthonormalBasis (Fin r) ℂ K := stdOrthonormalBasis ℂ K
  let Fx : Matrix (Fin m) (Fin p) ℂ := Matrix.of fun i s ↦
    if hs : s.1 < r then (b ⟨s.1, hs⟩ : K).1.ofLp i else 0
  have hpos_x : ∀ c : EuclideanSpace ℂ (Fin m), c ≠ 0 →
      0 < ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 + ‖Matrix.toEuclideanLin Aᴴ c‖ ^ 2 := by
    intro c hc
    by_cases hAc : Matrix.toEuclideanLin Aᴴ c = 0
    · have hcK : c ∈ K := hAc
      have hex_j : ∃ j : Fin r, ⟪b j, ⟨c, hcK⟩⟫_ℂ ≠ 0 := by
        by_contra! hall
        exact hc (congrArg Subtype.val
          (b.repr.injective (by ext j; rw [b.repr_apply_apply, hall j, map_zero]; rfl) :
            (⟨c, hcK⟩ : K) = 0))
      obtain ⟨j, hj⟩ := hex_j
      let s : Fin p := ⟨j.1, j.2.trans_le hrp⟩
      have hFs_ne : (Matrix.toEuclideanLin Fxᴴ c).ofLp s ≠ 0 := by
        have hcoord : (Matrix.toEuclideanLin Fxᴴ c).ofLp s = ⟪b j, ⟨c, hcK⟩⟫_ℂ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            WithLp.ofLp_toLp, Matrix.conjTranspose_apply, Fx, Matrix.of_apply, s, j.2,
            ↓reduceDIte, Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rwa [hcoord]
      have hF_ne : Matrix.toEuclideanLin Fxᴴ c ≠ 0 := fun h0 ↦
        hFs_ne (congrFun (congrArg WithLp.ofLp h0) s)
      linarith [sq_pos_of_pos (norm_pos_iff.mpr hF_ne),
        sq_nonneg ‖Matrix.toEuclideanLin Aᴴ c‖]
    · linarith [sq_pos_of_pos (norm_pos_iff.mpr hAc),
        sq_nonneg ‖Matrix.toEuclideanLin Fxᴴ c‖]
  let S : Set (EuclideanSpace ℂ (Fin m)) := Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  let φ : EuclideanSpace ℂ (Fin m) → ℝ := fun c ↦
    ‖Matrix.toEuclideanLin Fxᴴ c‖ ^ 2 + ‖Matrix.toEuclideanLin Aᴴ c‖ ^ 2
  have hφ_cont : Continuous φ :=
    (((Matrix.toEuclideanLin Fxᴴ).continuous_of_finiteDimensional.norm).pow 2).add
      (((Matrix.toEuclideanLin Aᴴ).continuous_of_finiteDimensional.norm).pow 2)
  obtain ⟨u_min, hu_mem, hu_min⟩ :=
    (isCompact_sphere 0 1).exists_isMinOn hS_ne hφ_cont.continuousOn
  have hu_ne : u_min ≠ 0 := fun h0 ↦ by
    simp only [h0, Metric.mem_sphere, dist_self, zero_ne_one] at hu_mem
  refine ⟨Fx, φ u_min, hpos_x u_min hu_ne, fun y hy c hc ↦ ?_⟩
  by_contra! hle
  obtain ⟨hFc_n0, hΘyc_n0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (le_antisymm hle (by positivity))
  have hFc0 : Matrix.toEuclideanLin Fxᴴ c = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hFc_n0)
  have hΘyc0 : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hΘyc_n0)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let u : EuclideanSpace ℂ (Fin m) := (‖c‖⁻¹ : ℂ) • c
  have hu_S : u ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg c), inv_mul_cancel₀ hc_pos.ne']
  have hFu0 : Matrix.toEuclideanLin Fxᴴ u = 0 := by dsimp [u]; rw [map_smul, hFc0, smul_zero]
  have hΘyu0 : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ u = 0 := by
    dsimp [u]; rw [map_smul, hΘyc0, smul_zero]
  have hAu_eq : Matrix.toEuclideanLin Aᴴ u =
      -Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y - A)ᴴ u := by
    rw [Matrix.conjTranspose_sub, map_sub, LinearMap.sub_apply, hΘyu0, zero_sub, neg_neg]
  have h1 := norm_toEuclideanLin_sq_le_frobNormSq (evalHInftyMatrixChar Θ y - A)ᴴ u
  have hu1 : ‖u‖ = 1 := by simpa only [S, Metric.mem_sphere, dist_zero_right] using hu_S
  have hfrob_sym : frobNormSq (evalHInftyMatrixChar Θ y - A)ᴴ =
      frobNormSq (evalHInftyMatrixChar Θ y - A) := by
    dsimp [frobNormSq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [norm_conj]
  rw [hfrob_sym, hu1, one_pow, mul_one] at h1
  have hmin_u : φ u_min ≤ φ u := hu_min hu_S
  dsimp [φ] at hmin_u
  rw [hFu0, norm_zero, zero_pow two_ne_zero, zero_add, hAu_eq, norm_neg] at hmin_u
  linarith

private lemma exists_countable_uniformlySeparated_of_isInterpolatingBlaschke'
    {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB : Complex.IsInterpolatingBlaschkeElement B) :
    ∃ (ι : Type) (_ : Countable ι) (u : Circle) (z : ι → ℂ)
      (hz : Complex.IsUniformlySeparatedSeq z),
      B = Complex.blaschkeSeqHInfty u hz.isBlaschkeSeq := by
  rcases hB with ⟨u, s, hs, rfl⟩ | ⟨u, z, hz, rfl⟩
  · classical
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let z : Fin (Fintype.card s) → ℂ := fun i ↦ (e i).1
    have hz_ball : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦
      mem_ball_zero_iff.mpr (hs (e i).1 (Finset.mem_val.mpr (e i).2))
    have hz_inj : Function.Injective z := fun i j hij ↦ e.injective (Subtype.ext hij)
    have hz := Complex.isUniformlySeparatedSeq_of_finite_of_injective hz_ball hz_inj
    obtain ⟨u', _, heq⟩ := Complex.blaschkeSeqHInfty_eq_finiteBlaschkeHInfty 1 hz.isBlaschkeSeq
    have hmap : Finset.univ.val.map z = s.val := by
      have himg : (Finset.univ.image z) = s := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, z]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      rw [← congrArg Finset.val himg, Finset.image_val,
        Multiset.dedup_eq_self.mpr (Finset.univ.nodup.map hz_inj)]
    refine ⟨Fin (Fintype.card s), inferInstance, u * u'⁻¹, z, hz, Subtype.ext ?_⟩
    ext w
    have h1 := congrArg (fun f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ f.1 w) heq
    simp only [Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def, Circle.coe_one,
      one_mul, Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_def, hmap] at h1 ⊢
    rw [h1, ← mul_assoc]; congr 1
    rw [Circle.coe_mul, mul_assoc, Circle.coe_inv_eq_conj, mul_comm (conj (u' : ℂ)),
      Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, mul_one]
  · exact ⟨ℕ, inferInstance, u, z, hz, rfl⟩

/-- **Finite Blaschke × Interpolating Blaschke Case of Conjecture 2.13 (lines 921–923 of
`arXiv:2203.01301v3`)**: if $\Theta \in (H^\infty)^{m \times m}$ is a rigid matrix whose
determinant factors as $B_1 B_2$, where $B_1$ is a finite Blaschke product (allowing repeated
zeros) and $B_2$ is an interpolating Blaschke product, then Conjecture 2.13
(`UnilateralFrameNumberConjectureFor Θ`) holds. -/
theorem unilateralFrameNumberConjectureFor_of_finiteBlaschke_mul_isInterpolatingBlaschke_det
    {m : ℕ} {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    {u₁ : Circle} {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1)
    {B₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB₂ : Complex.IsInterpolatingBlaschkeElement B₂)
    (hdet : hardyMultiplierToHInfty Θ.det = Complex.finiteBlaschkeHInfty u₁ hA * B₂) :
    UnilateralFrameNumberConjectureFor Θ := by
  classical
  rw [unilateralFrameNumberConjectureFor_def]
  let p : ℕ := sSup (Set.range fun x : HInftyCharacterSpace ↦
    matrixKerDim (evalHInftyMatrixChar Θ x))
  refine le_antisymm ?_ (sSup_matrixKerDim_le_unilateralFrameNumberNat hΘ)
  rw [unilateralFrameNumberNat_def]
  refine Nat.sInf_le ((hasUnilateralOrbitFrameOfCard_vecCompressedShift_iff_char_pos hΘ).mpr ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun _ c hc ↦ False.elim (hc (Subsingleton.elim c 0))⟩
  choose Fx βx hβx_pos hFx_pos using fun x : HInftyCharacterSpace ↦
    exists_const_matrix_char_pos_at hm Θ x
      (le_csSup (bddAbove_range_matrixKerDim_evalHInftyMatrixChar Θ) ⟨x, rfl⟩)
  let rx : HInftyCharacterSpace → ℝ := fun x ↦ Real.sqrt (βx x / (2 * ((m : ℝ) ^ 2 + 1)))
  have hrx_pos : ∀ x : HInftyCharacterSpace, 0 < rx x := fun x ↦
    Real.sqrt_pos.mpr (div_pos (hβx_pos x) (by positivity))
  have hrx_sq_lt : ∀ x : HInftyCharacterSpace, (m : ℝ) ^ 2 * rx x ^ 2 < βx x := fun x ↦ by
    dsimp [rx]
    rw [Real.sq_sqrt (div_nonneg (hβx_pos x).le (by positivity)),
      mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm (βx x)]
    exact mul_lt_mul_of_pos_right (by nlinarith) (hβx_pos x)
  let Ux : HInftyCharacterSpace → Set HInftyCharacterSpace := fun x ↦
    {y : HInftyCharacterSpace |
      ∀ i l : Fin m, ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ < rx x}
  have hUx_open : ∀ x : HInftyCharacterSpace, IsOpen (Ux x) := fun x ↦ by
    have heq : Ux x = ⋂ i : Fin m, ⋂ l : Fin m,
        {y : HInftyCharacterSpace |
          ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ < rx x} := by
      ext y; simp only [Ux, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun l ↦
      isOpen_lt (((continuous_evalHInftyChar (Θ i l)).sub continuous_const).norm) continuous_const
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ ↦ by rw [sub_self, norm_zero]; exact hrx_pos x⟩)
  obtain ⟨ι, _, u₂, z, hz, hB₂_eq⟩ :=
    exists_countable_uniformlySeparated_of_isInterpolatingBlaschke' hB₂
  let S_fin : Finset ℂ := A.toFinset
  have hS_fin : ∀ a ∈ S_fin, ‖a‖ < 1 := fun a ha ↦ hA a (Multiset.mem_toFinset.mp ha)
  let S : Set ℂ := (↑S_fin : Set ℂ) ∪ Set.range z
  have hS_ball : S ⊆ Metric.ball (0 : ℂ) 1 := by
    rintro w (hw | ⟨k, rfl⟩)
    · exact mem_ball_zero_iff.mpr (hS_fin w (Finset.mem_coe.mp hw))
    · exact hz.1 k
  obtain ⟨δ', hδ'_pos, hS_sep⟩ :=
    exists_finset_prod_ge_union_finset_of_isUniformlySeparatedSeq hz S_fin hS_fin
  have hex_idx : ∀ ζ : Metric.ball (0 : ℂ) 1, ∃ x ∈ t, Complex.evalCharacter ζ ∈ Ux x :=
    fun ζ ↦ by
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (ht_cov (Set.mem_univ (Complex.evalCharacter ζ)))
      exact ⟨x, (Set.mem_iUnion.mp hx).1, (Set.mem_iUnion.mp hx).2⟩
  choose idxBall hidxBall_mem hidxBall_Ux using hex_idx
  let idxPt : (ζ : ℂ) → ζ ∈ S → HInftyCharacterSpace := fun ζ hζ ↦ idxBall ⟨ζ, hS_ball hζ⟩
  have hex_entry : ∀ (i : Fin m) (s : Fin p),
      ∃ f_is : TauCeti.hardyMultiplierAlgebra,
        ∀ {ζ : ℂ} (hζ : ζ ∈ S),
          (hardyMultiplierToHInfty f_is).1 ⟨ζ, hS_ball hζ⟩ = Fx (idxPt ζ hζ) i s := by
    intro i s
    let w_is : ℂ → ℂ := fun ζ ↦ if hζ : ζ ∈ S then Fx (idxPt ζ hζ) i s else 0
    have hw_eq : ∀ {ζ : ℂ} (hζ : ζ ∈ S), w_is ζ = Fx (idxPt ζ hζ) i s := fun hζ ↦
      dite_eq_left hζ
    obtain ⟨h_is, hh_eq, _⟩ := Complex.exists_hInfty_apply_eq_of_finset_prod_ge hS_ball hδ'_pos
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hS_sep
      (fun ζ hζ ↦ (hw_eq hζ).symm ▸ Finset.single_le_sum (fun x _ ↦ norm_nonneg (Fx x i s))
        (hidxBall_mem ⟨_, hS_ball hζ⟩))
    exact ⟨hardyMultiplierToHInfty.symm h_is, fun hζ ↦ by
      rw [AlgEquiv.apply_symm_apply, hh_eq _ hζ, hw_eq hζ]⟩
  choose F_entry hF_entry using hex_entry
  let F : HInftyMatrix m p := Matrix.of F_entry
  have hfrob_of_entry : ∀ {x y : HInftyCharacterSpace},
      (∀ i l : Fin m, ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ ≤ rx x) →
      frobNormSq (evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) < βx x := by
    intro x y hle
    refine (lt_of_le_of_lt ?_ (hrx_sq_lt x))
    dsimp [frobNormSq]
    calc (∑ i : Fin m, ∑ l : Fin m,
          ‖(evalHInftyMatrixChar Θ y - evalHInftyMatrixChar Θ x) i l‖ ^ 2)
        ≤ ∑ _i : Fin m, ∑ _l : Fin m, rx x ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ by
            simp only [Matrix.sub_apply, evalHInftyMatrixChar_apply]
            exact (sq_le_sq₀ (norm_nonneg _) (hrx_pos x).le).mpr (hle i l)
      _ = (m : ℝ) ^ 2 * rx x ^ 2 := by simp [Finset.sum_const, sq]; ring
  refine ⟨F, fun y c hc ↦ ?_⟩
  by_cases hdet_y : evalHInftyChar Θ.det y = 0
  · have hy_prod : y (hardyMultiplierToHInfty Θ.det) = 0 := by rwa [← evalHInftyChar_def]
    rw [hdet, hB₂_eq, map_mul, mul_eq_zero] at hy_prod
    rcases hy_prod with hy_fin | hy_inf
    · obtain ⟨a, haA, ha_ball, rfl⟩ :=
        eq_evalCharacter_of_finiteBlaschkeHInfty_eq_zero u₁ hA hy_fin
      have haS : a ∈ S := Or.inl (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr haA))
      have hFy_eq : evalHInftyMatrixChar F (Complex.evalCharacter ⟨a, ha_ball⟩) =
          Fx (idxPt a haS) := by
        ext i s; rw [evalHInftyMatrixChar_apply, evalHInftyChar_def, Complex.evalCharacter_apply]
        exact hF_entry i s haS
      rw [hFy_eq]
      exact hFx_pos (idxPt a haS) _
        (hfrob_of_entry fun i l ↦ (hidxBall_Ux ⟨_, hS_ball haS⟩ i l).le) c hc
    · have hzS : ∀ k : ι, z k ∈ S := fun k ↦ Or.inr ⟨k, rfl⟩
      let A_part : HInftyCharacterSpace → Set ι := fun x ↦ {k : ι | idxPt (z k) (hzS k) = x}
      have hA_disj : (t : Set HInftyCharacterSpace).Pairwise
          (Function.onFun Disjoint A_part) := fun x₁ _ x₂ _ hne ↦
        Set.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne (hk₁.symm.trans hk₂)
      have hA_union : (⋃ x ∈ t, A_part x) = Set.univ := by
        ext k; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A_part, Set.mem_ofPred_eq]
        exact ⟨idxPt (z k) (hzS k), hidxBall_mem ⟨_, hS_ball (hzS k)⟩, rfl⟩
      have hinf_prod : Complex.blaschkeSeqHInfty u₂ hz.isBlaschkeSeq =
          algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (u₂ : ℂ) *
            ∏ x ∈ t, Complex.blaschkeSubProd 1 hz.isBlaschkeSeq (A_part x) := by
        rw [← Complex.blaschkeSubProd_univ u₂ hz.isBlaschkeSeq, ← hA_union]
        exact Complex.blaschkeSubProd_finset_biUnion u₂ hz.isBlaschkeSeq t A_part hA_disj
      rw [hinf_prod, map_mul, map_prod, AlgHomClass.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, mul_eq_zero, or_iff_right (Circle.coe_ne_zero u₂),
        Finset.prod_eq_zero_iff] at hy_inf
      rcases hy_inf with ⟨x, _, hy_Ax⟩
      have hFy_eq : evalHInftyMatrixChar F y = Fx x := by
        ext i s; rw [evalHInftyMatrixChar_apply, ← sub_eq_zero, ← norm_eq_zero]
        refine le_antisymm (norm_char_sub_le_of_blaschkeSubProd_eq_zero hz (A_part x)
          (F i s) (Fx x i s) le_rfl (fun k hk ↦ ?_) hy_Ax) (norm_nonneg _)
        have hk_eq : idxPt (z k) (hzS k) = x := hk
        change ‖(hardyMultiplierToHInfty (F_entry i s)).1 ⟨z k, hz.1 k⟩ - Fx x i s‖ ≤ 0
        rw [hF_entry i s (hzS k), hk_eq, sub_self, norm_zero]
      have hentry_le : ∀ i l : Fin m,
          ‖evalHInftyChar (Θ i l) y - evalHInftyChar (Θ i l) x‖ ≤ rx x := fun i l ↦ by
        refine norm_char_sub_le_of_blaschkeSubProd_eq_zero hz (A_part x)
          (Θ i l) (evalHInftyChar (Θ i l) x) (hrx_pos x).le (fun k hk ↦ ?_) hy_Ax
        have hk_eq : idxBall ⟨z k, hS_ball (hzS k)⟩ = x := hk
        have hlt := (hk_eq ▸ hidxBall_Ux ⟨z k, hS_ball (hzS k)⟩) i l
        rw [evalHInftyChar_def (Θ i l) (Complex.evalCharacter ⟨z k, hS_ball (hzS k)⟩),
          Complex.evalCharacter_apply] at hlt
        exact hlt.le
      rw [hFy_eq]; exact hFx_pos x y (hfrob_of_entry hentry_le) c hc
  · rw [evalHInftyChar_det] at hdet_y
    have hΘc_ne : Matrix.toEuclideanLin (evalHInftyMatrixChar Θ y)ᴴ c ≠ 0 := by
      intro h0
      have hv : (evalHInftyMatrixChar Θ y)ᴴ *ᵥ c.ofLp = 0 := congrArg WithLp.ofLp h0
      have hadj := congrArg ((evalHInftyMatrixChar Θ y)ᴴ.adjugate *ᵥ ·) hv
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.det_conjTranspose, smul_eq_zero] at hadj
      rcases hadj with hdet0 | hc0
      · exact hdet_y (star_eq_zero.mp hdet0)
      · exact hc (by ext i; exact congrFun hc0 i)
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hΘc_ne),
      sq_nonneg ‖Matrix.toEuclideanLin (evalHInftyMatrixChar F y)ᴴ c‖]

/-! ### Section 2: Full `Option ℕ∞` Frame-Number Companions & Remark 2.12 Necessity -/

private lemma countable_of_orthonormal_separable {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  rw [Function.onFun]
  refine Metric.ball_disjoint_ball ?_
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij]
    norm_num
  have hnorm : 1 ≤ ‖v i - v j‖ := by
    have hle : (1 : ℝ) ^ 2 ≤ ‖v i - v j‖ ^ 2 := by linarith
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hle
  rw [dist_eq_norm]
  linarith

/-- **Example 2.11 (`exx3`, Infinite-dimensional case, `main.tex:717` and `733–740`)**:
on an infinite-dimensional separable Hilbert space $H$, every rank-1 operator
$T x = \langle g, x \rangle f$ with $\|\langle g, f \rangle\| < 1$ satisfies
$\vartheta_+(T) = \mathrm{some}\, \infty$. -/
theorem unilateralFrameNumber_rankOneCLM_eq_some_top
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {f g : H} (hfg : ‖⟪g, f⟫_ℂ‖ < 1) :
    unilateralFrameNumber (rankOneCLM f g) = some ⊤ := by
  refine unilateralFrameNumber_eq_some_top ?_ ?_
  · rintro ⟨k, hk⟩
    obtain ⟨x, A, B, hx⟩ := hasUnilateralOrbitFrameOfCard_iff.mp hk
    let M : Submodule ℂ H := Submodule.span ℂ (Set.range x ∪ {f})
    have hM_fin : FiniteDimensional ℂ M :=
      FiniteDimensional.span_of_finite ℂ ((Set.finite_range x).union (Set.finite_singleton f))
    have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_of_finiteDimensional M
    have : CompleteSpace M := hM_closed.completeSpace_coe
    have hM_ne_top : M ≠ ⊤ := by
      intro htop
      have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ hM_fin
      exact hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H)))
    have hM_orth_ne_bot : Mᗮ ≠ ⊥ := by
      intro hbot
      exact hM_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_orth_ne_bot
    have horbit_mem : ∀ p : ℕ × Fin k, unilateralOrbit (rankOneCLM f g) x p ∈ M := by
      rintro ⟨n, j⟩
      rw [unilateralOrbit_apply]
      cases n with
      | zero =>
        rw [pow_zero, one_apply_eq_self]
        exact Submodule.subset_span (Or.inl ⟨j, rfl⟩)
      | succ m =>
        rw [rankOneCLM_pow_succ_apply]
        exact M.smul_mem _ (Submodule.subset_span (Or.inr (Set.mem_singleton f)))
    have hinner_zero : ∀ p : ℕ × Fin k, ⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ = 0 :=
      fun p ↦ Submodule.inner_right_of_mem_orthogonal (horbit_mem p) hh_mem
    rw [isHilbertFrame_iff] at hx
    have hlow := (hx.2.2 h).2.1
    have hzero_sum :
        (∑' p : ℕ × Fin k, ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) = 0 := by
      simp [hinner_zero]
    rw [hzero_sum] at hlow
    have hpos : 0 < A * ‖h‖ ^ 2 := mul_pos hx.1 (sq_pos_of_pos (norm_pos_iff.mpr hh_ne))
    linarith
  · obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
    have _ : Countable w := countable_of_orthonormal_separable b.orthonormal
    have _ : Infinite w := by
      rw [← not_finite_iff_infinite]
      intro hw_fin
      let _ : Fintype w := Fintype.ofFinite w
      exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
    let x : ℕ → H := fun n ↦ b (e n)
    have hx_frame : IsHilbertFrame ℂ x 1 1 :=
      (InnerProductSpace.isHilbertFrame_comp_equiv_iff (v := (b : w → H)) e).mpr
        (isParsevalFrame_iff.mp b.isParsevalFrame)
    obtain ⟨B', hB'⟩ := isHilbertFrame_unilateralOrbit_rankOneCLM_of_norm_inner_lt_one hfg hx_frame
    exact hasCountableUnilateralOrbitFrame_iff.mpr ⟨x, 1, B', hB'⟩

/-- **Example 2.11 (`exx3`, Case 3 and Case 1 frame-number bound, lines 733–740)**: if
$\|\langle g, f \rangle\| < 1$ and $\{x_j : j \in \mathrm{Fin}\, k\}$ is a Hilbert frame for $H$,
then $\vartheta_+(T) = \mathrm{some}\,(\vartheta_+^{\mathbb{N}}(T)) \le k$ for
$T x = \langle g, x \rangle f$. -/
theorem unilateralFrameNumber_rankOneCLM_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : ‖⟪g, f⟫_ℂ‖ < 1) {k : ℕ}
    {x : Fin k → H} {A B : ℝ} (hx : IsHilbertFrame ℂ x A B) :
    unilateralFrameNumber (rankOneCLM f g) =
      some (unilateralFrameNumberNat (rankOneCLM f g) : ℕ∞) ∧
      unilateralFrameNumberNat (rankOneCLM f g) ≤ k := by
  have hcard : HasUnilateralOrbitFrameOfCard (rankOneCLM f g) k :=
    hasUnilateralOrbitFrameOfCard_rankOneCLM_of_norm_inner_lt_one hfg ⟨x, A, B, hx⟩
  exact ⟨unilateralFrameNumber_eq_some_nat ⟨k, hcard⟩,
    (unilateralFrameNumberNat_def (rankOneCLM f g)).symm ▸ Nat.sInf_le hcard⟩

/-- **Remark 2.12 (Full `Option ℕ∞` Frame Number, lines 751–759)**: if
$\Theta \in (H^\infty)^{m \times m}$ is rigid and $\Theta(z_n) \to 0$ along $z_n \in \mathbb{D}$,
then $\vartheta_+(S_\Theta) = \mathrm{some}\,(m : \mathbb{N}_\infty)$. -/
theorem unilateralFrameNumber_vecCompressedShift_eq_some_of_tendsto_zero {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    (hz : ∃ z : ℕ → ℂ, (∀ n : ℕ, z n ∈ Metric.ball (0 : ℂ) 1) ∧
      Tendsto (fun n : ℕ ↦ evalHInftyMatrixDisk Θ (z n)) atTop (𝓝 0)) :
    unilateralFrameNumber (H := vecModelSpace Θ) (vecCompressedShift Θ) = some (m : ℕ∞) := by
  rw [unilateralFrameNumber_eq_some_nat
    ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ⟩,
    unilateralFrameNumberNat_vecCompressedShift_eq_of_tendsto_zero hΘ hz]

/-- **Remark 2.12 (`main.tex:759–760`, necessity of the Example 2.10 Corona condition)**:
for inner multipliers $b_1, b_2 \in H^\infty(\mathbb{T})$, if
$\vartheta_+^{\mathbb{N}}(S_{\mathrm{diag}(b_1, b_2)}) \le 1$, then necessarily
$\inf_{z \in \mathbb{D}} (|b_1(z)|^2 + |b_2(z)|^2) \ge \delta^2$ for some $\delta > 0$. -/
theorem exists_disk_lowerBound_of_unilateralFrameNumberNat_diagTwoHInftyMatrix_le_one
    {b₁ b₂ : TauCeti.hardyMultiplierAlgebra}
    (hb₁ : TauCeti.IsInnerMultiplier b₁.1) (hb₂ : TauCeti.IsInnerMultiplier b₂.1)
    (hle : unilateralFrameNumberNat
      (H := vecModelSpace (diagTwoHInftyMatrix b₁ b₂))
      (vecCompressedShift (diagTwoHInftyMatrix b₁ b₂)) ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 := by
  by_contra! hno
  have hstep : ∀ n : ℕ, ∃ z ∈ Metric.ball (0 : ℂ) 1,
      ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 < (((n : ℝ) + 1)⁻¹) ^ 2 :=
    fun n ↦ hno (((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
  choose z hz_ball hz_lt using hstep
  have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hb₁_lim : Tendsto (fun n : ℕ ↦ evalHInftyDisk b₁ (z n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht_inv
    have hsq : ‖evalHInftyDisk b₁ (z n)‖ ^ 2 ≤ (((n : ℝ) + 1)⁻¹) ^ 2 := by
      linarith [hz_lt n, sq_nonneg ‖evalHInftyDisk b₂ (z n)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hb₂_lim : Tendsto (fun n : ℕ ↦ evalHInftyDisk b₂ (z n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht_inv
    have hsq : ‖evalHInftyDisk b₂ (z n)‖ ^ 2 ≤ (((n : ℝ) + 1)⁻¹) ^ 2 := by
      linarith [hz_lt n, sq_nonneg ‖evalHInftyDisk b₁ (z n)‖]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hmat_lim :
      Tendsto (fun n : ℕ ↦ evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) (z n))
        atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · have h00 : (fun n : ℕ ↦ evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) (z n) 0 0) =
          fun n ↦ evalHInftyDisk b₁ (z n) := funext fun n ↦ by
        rw [evalHInftyMatrixDisk_apply]; rfl
      rw [h00, Matrix.zero_apply]
      exact hb₁_lim
    · have h01 : (fun n : ℕ ↦ evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) (z n) 0 1) =
          fun _ ↦ 0 := funext fun n ↦ by
        rw [evalHInftyMatrixDisk_apply, show diagTwoHInftyMatrix b₁ b₂ 0 1 = 0 from rfl,
          evalHInftyDisk_zero]
      rw [h01, Matrix.zero_apply]
      exact tendsto_const_nhds
    · have h10 : (fun n : ℕ ↦ evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) (z n) 1 0) =
          fun _ ↦ 0 := funext fun n ↦ by
        rw [evalHInftyMatrixDisk_apply, show diagTwoHInftyMatrix b₁ b₂ 1 0 = 0 from rfl,
          evalHInftyDisk_zero]
      rw [h10, Matrix.zero_apply]
      exact tendsto_const_nhds
    · have h11 : (fun n : ℕ ↦ evalHInftyMatrixDisk (diagTwoHInftyMatrix b₁ b₂) (z n) 1 1) =
          fun n ↦ evalHInftyDisk b₂ (z n) := funext fun n ↦ by
        rw [evalHInftyMatrixDisk_apply]; rfl
      rw [h11, Matrix.zero_apply]
      exact hb₂_lim
  have h2 := unilateralFrameNumberNat_vecCompressedShift_eq_of_tendsto_zero
    (isRigidMatrix_diagTwoHInftyMatrix hb₁ hb₂) ⟨z, hz_ball, hmat_lim⟩
  linarith

/-- **Remark 2.12 ($\Theta \equiv 0$, lines 749–750)**:
$\vartheta_+(S_0) = \mathrm{some}\,(m : \mathbb{N}_\infty)$. -/
theorem unilateralFrameNumber_vecCompressedShift_zero (m : ℕ) :
    unilateralFrameNumber (H := vecModelSpace (0 : HInftyMatrix m m))
      (vecCompressedShift (0 : HInftyMatrix m m)) = some (m : ℕ∞) := by
  rw [unilateralFrameNumber_eq_some_nat
    ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self _⟩,
    unilateralFrameNumberNat_vecCompressedShift_zero]

/-- Full `Option ℕ∞` frame number of the unilateral shift $S_m$ of multiplicity $m$ on $(H^2)^m$:
$\vartheta_+(S_m) = \mathrm{some}\,(m : \mathbb{N}_\infty)$ (lines 749–750 and 772–774). -/
theorem unilateralFrameNumber_finHardyShift (m : ℕ) :
    unilateralFrameNumber (finHardyShift m) = some (m : ℕ∞) := by
  have hK0 : ∀ h : FinHardySpace m, h ∈ vecModelSpace (0 : HInftyMatrix m m) := fun h ↦ by
    rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    ext1; ext1 j; simp [matrixToeplitzStar_apply]
  let V : (vecModelSpace (0 : HInftyMatrix m m)) ≃L[ℂ] FinHardySpace m :=
    ({ toFun := Subtype.val, invFun := fun h ↦ ⟨h, hK0 h⟩, left_inv := fun _ ↦ Subtype.ext rfl,
       right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
       norm_map' := fun _ ↦ rfl } :
      (vecModelSpace (0 : HInftyMatrix m m)) ≃ₗᵢ[ℂ] FinHardySpace m).toContinuousLinearEquiv
  have hconj : V.symm.toContinuousLinearMap ∘L finHardyShift m ∘L V.toContinuousLinearMap =
      vecCompressedShift (0 : HInftyMatrix m m) := by
    ext1 x; apply Subtype.ext
    change finHardyShift m x.1 = (vecCompressedShift (0 : HInftyMatrix m m) x : FinHardySpace m)
    rw [coe_vecCompressedShift_apply, Submodule.starProjection_eq_self_iff.mpr (hK0 _)]
  rw [← unilateralFrameNumber_conj (H₀ := vecModelSpace (0 : HInftyMatrix m m))
      (H := FinHardySpace m) V (finHardyShift m),
    hconj, unilateralFrameNumber_vecCompressedShift_zero]

/-- **Conjecture 2.13 ($\ge$) in `Option ℕ∞` (line 804)**: for every rigid matrix
$\Theta \in (H^\infty)^{m \times m}$, there exists $k \le m$ such that
$\vartheta_+(S_\Theta) = \mathrm{some}\,(k : \mathbb{N}_\infty)$ and
$\sup_{x \in \mathcal{M}(H^\infty)} \dim \ker \Theta(x) \le k$. -/
theorem sSup_matrixKerDim_le_unilateralFrameNumber {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    ∃ k ≤ m,
      unilateralFrameNumber (H := vecModelSpace Θ) (vecCompressedShift Θ) = some (k : ℕ∞) ∧
        sSup (Set.range fun x : HInftyCharacterSpace ↦
          matrixKerDim (evalHInftyMatrixChar Θ x)) ≤ k :=
  ⟨unilateralFrameNumberNat (H := vecModelSpace Θ) (vecCompressedShift Θ),
    unilateralFrameNumberNat_vecCompressedShift_le Θ,
    unilateralFrameNumber_eq_some_nat
      ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ⟩,
    sSup_matrixKerDim_le_unilateralFrameNumberNat hΘ⟩

/-- **Example 2.14 in `Option ℕ∞` (lines 873–874)**: when $\det \Theta$ is an interpolating
Blaschke product, $\vartheta_+(S_\Theta)$ equals
$\mathrm{some}\,(\sup_{x \in \mathcal{M}(H^\infty)}
\dim \ker \Theta(x))$. -/
theorem unilateralFrameNumber_vecCompressedShift_eq_some_of_isInterpolatingBlaschkeElement_det
    {m : ℕ} {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    (hu : Complex.IsInterpolatingBlaschkeElement (hardyMultiplierToHInfty Θ.det)) :
    unilateralFrameNumber (H := vecModelSpace Θ) (vecCompressedShift Θ) =
      some ((sSup (Set.range fun x : HInftyCharacterSpace ↦
        matrixKerDim (evalHInftyMatrixChar Θ x)) : ℕ) : ℕ∞) := by
  have hconj := (unilateralFrameNumberConjectureFor_def Θ).mp
    (unilateralFrameNumberConjectureFor_of_isInterpolatingBlaschkeElement_det hΘ hu)
  rw [unilateralFrameNumber_eq_some_nat
    ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ⟩, hconj]

/-- **Finite Blaschke × Interpolating Blaschke Case of Conjecture 2.13 in `Option ℕ∞`
(lines 921–923)**: when $\det \Theta = B_1 B_2$ with $B_1$ finite Blaschke and $B_2$
interpolating Blaschke, $\vartheta_+(S_\Theta)$ equals
$\mathrm{some}\,(\sup_{x \in \mathcal{M}(H^\infty)}
\dim \ker \Theta(x))$. -/
theorem
unilateralFrameNumber_vecCompressedShift_eq_some_of_finiteBlaschke_mul_isInterpolatingBlaschke_det
    {m : ℕ} {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ)
    {u₁ : Circle} {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1)
    {B₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB₂ : Complex.IsInterpolatingBlaschkeElement B₂)
    (hdet : hardyMultiplierToHInfty Θ.det = Complex.finiteBlaschkeHInfty u₁ hA * B₂) :
    unilateralFrameNumber (H := vecModelSpace Θ) (vecCompressedShift Θ) =
      some ((sSup (Set.range fun x : HInftyCharacterSpace ↦
        matrixKerDim (evalHInftyMatrixChar Θ x)) : ℕ) : ℕ∞) := by
  have hconj := (unilateralFrameNumberConjectureFor_def Θ).mp
    (unilateralFrameNumberConjectureFor_of_finiteBlaschke_mul_isInterpolatingBlaschke_det
      hΘ hA hB₂ hdet)
  rw [unilateralFrameNumber_eq_some_nat
    ⟨m, hasUnilateralOrbitFrameOfCard_vecCompressedShift_self Θ⟩, hconj]

/-! ### Section 3: Joint Non-Vacuity Witnesses for Examples 2.10 & 2.14, Conjecture 2.13 & §3 -/

private noncomputable def coordMultiplier' : TauCeti.hardyMultiplierAlgebra :=
  ⟨fourierLp (T := 1) ∞ (1 : ℤ),
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one⟩

private lemma evalHInftyDisk_coordMultiplier' (z : ℂ) :
    evalHInftyDisk coordMultiplier' z = z := by
  rw [evalHInftyDisk_def]
  have h1 : TauCeti.toeplitz coordMultiplier'.1 (TauCeti.hardyBasis 0) =
      TauCeti.hardyBasis 1 := by
    change TauCeti.toeplitz (fourierLp (T := 1) ∞ (1 : ℤ)) (TauCeti.hardyBasis 0) = _
    rw [← TauCeti.hardyShift_def]; exact TauCeti.hardyShift_hardyBasis 0
  rw [h1, TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]

private lemma star_fourier_one_mul_self (t : UnitAddCircle) :
    star (fourier (T := 1) (1 : ℤ) t) * fourier (T := 1) (1 : ℤ) t = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    fourier_apply]
  have h1 : ‖(((1 : ℤ) • t).toCircle : ℂ)‖ = 1 := Circle.norm_coe _
  rw [h1, one_pow, Complex.ofReal_one]

private lemma lp_single_hardyBasis_zero_ne_bot {m : ℕ} (i : Fin m)
    {K : Submodule ℂ (FinHardySpace m)}
    (hmem : (lp.single 2 i (TauCeti.hardyBasis 0) : FinHardySpace m) ∈ K) : K ≠ ⊥ := by
  intro hbot; rw [hbot, Submodule.mem_bot] at hmem
  have hnorm := congrArg norm ((lp.single_apply_self 2 i (TauCeti.hardyBasis 0)).symm.trans
    (congrArg (fun u : FinHardySpace m ↦ u i) hmem))
  rw [(TauCeti.hardyBasis.orthonormal).1 0] at hnorm
  change (1 : ℝ) = ‖(0 : TauCeti.HardySpace)‖ at hnorm
  rw [norm_zero] at hnorm; norm_num at hnorm

/-- **Joint Non-Vacuity Witness (Inner Matrix, Example 2.14 & Conjecture 2.13)**: the $1 \times 1$
inner matrix $\Theta(z) = [z]$ has nontrivial model space $K_\Theta \ne 0$ and satisfies
Conjecture 2.13 (`UnilateralFrameNumberConjectureFor Θ`). -/
theorem exists_innerMatrix_ne_bot_unilateralFrameNumberConjectureFor :
    ∃ Θ : HInftyMatrix 1 1,
      IsInnerMatrix Θ ∧ vecModelSpace Θ ≠ ⊥ ∧ UnilateralFrameNumberConjectureFor Θ := by
  let Θ : HInftyMatrix 1 1 := Matrix.of fun _ _ ↦ coordMultiplier'
  have hinner : IsInnerMatrix Θ := by
    rw [isInnerMatrix_iff]
    filter_upwards [coeFn_fourierLp (T := 1) ∞ (1 : ℤ)] with t ht
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, evalHInftyMatrixCircle_apply,
      Matrix.one_apply_eq]
    change star (((fourierLp (T := 1) ∞ (1 : ℤ) : CircleLInfty) : UnitAddCircle → ℂ) t) *
      ((fourierLp (T := 1) ∞ (1 : ℤ) : CircleLInfty) : UnitAddCircle → ℂ) t = 1
    rw [ht]; exact star_fourier_one_mul_self t
  refine ⟨Θ, hinner, lp_single_hardyBasis_zero_ne_bot (0 : Fin 1) ?_, ?_⟩
  · rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    ext1; ext1 j; fin_cases j
    change matrixToeplitzStar Θ (lp.single 2 (0 : Fin 1) (TauCeti.hardyBasis 0)) 0 = 0
    rw [matrixToeplitzStar_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lp.single_apply_self]
    have h00 : (Θ 0 0).1 = fourierLp (T := 1) ∞ (1 : ℤ) := rfl
    rw [h00, ← TauCeti.adjoint_toeplitz, ← TauCeti.hardyShift_def]
    apply TauCeti.hardyBasis.repr.injective; ext n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
      ContinuousLinearMap.adjoint_inner_right, TauCeti.hardyShift_hardyBasis,
      orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (n + 1) 0]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)
  · have hdet_eq : hardyMultiplierToHInfty Θ.det =
        Complex.finiteBlaschkeHInfty 1 (A := ({(0 : ℂ)} : Finset ℂ).val)
          (fun a ha ↦ by rw [Multiset.mem_singleton.mp ha, norm_zero]; exact zero_lt_one) := by
      apply Subtype.ext; ext z
      have hdet1 : Θ.det = coordMultiplier' := Matrix.det_fin_one Θ
      rw [hdet1, ← evalHInftyDisk_mem_ball, evalHInftyDisk_coordMultiplier',
        Complex.coe_finiteBlaschkeHInfty_apply, Finset.singleton_val,
        Complex.blaschkeProduct_singleton, Circle.coe_one, one_mul, Complex.blaschkeFactor_zero]
    exact unilateralFrameNumberConjectureFor_of_isInterpolatingBlaschkeElement_det
      hinner.isRigidMatrix
      (hdet_eq ▸ Complex.isInterpolatingBlaschkeElement_singleton 1 (by norm_num))

/-- **Joint Non-Vacuity Witness (Non-Inner Block-Diagonal Rigid Matrix, Conjecture 2.13)**:
the $2 \times 2$ block-diagonal matrix $\Theta(z) = \mathrm{diag}(z, 0)$ is rigid, not inner, has
nontrivial model space $K_\Theta \ne 0$, and satisfies `UnilateralFrameNumberConjectureFor Θ`
(with $\vartheta_+(S_\Theta) = \sup_{x \in \mathcal{M}(H^\infty)} \dim \ker \Theta(x) = 2$). -/
theorem exists_rigidMatrix_not_inner_blockDiag_unilateralFrameNumberConjectureFor :
    ∃ Θ : HInftyMatrix 2 2,
      IsRigidMatrix Θ ∧ ¬ IsInnerMatrix Θ ∧ vecModelSpace Θ ≠ ⊥ ∧
        UnilateralFrameNumberConjectureFor Θ := by
  let Θ : HInftyMatrix 2 2 :=
    blockDiagHInftyMatrix (Matrix.of fun _ _ ↦ coordMultiplier') (0 : HInftyMatrix 1 1)
  have hΘ00 : Θ 0 0 = coordMultiplier' := blockDiagHInftyMatrix_castAdd_castAdd _ _ 0 0
  have hΘ01 : Θ 0 1 = 0 := blockDiagHInftyMatrix_castAdd_natAdd _ _ 0 0
  have hΘ10 : Θ 1 0 = 0 := blockDiagHInftyMatrix_natAdd_castAdd _ _ 0 0
  have hΘ11 : Θ 1 1 = 0 := blockDiagHInftyMatrix_natAdd_natAdd _ _ 0 0
  have hΘ_rigid : IsRigidMatrix Θ := by
    rw [isRigidMatrix_iff]
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    refine ⟨P, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    · filter_upwards [coeFn_fourierLp (T := 1) ∞ (1 : ℤ),
        Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht h0t
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          evalHInftyMatrixCircle_apply, hΘ00, hΘ01, hΘ10, hΘ11, P, Matrix.diagonal_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte]
      · change star (((fourierLp (T := 1) ∞ (1 : ℤ) : CircleLInfty) : UnitAddCircle → ℂ) t) *
          ((fourierLp (T := 1) ∞ (1 : ℤ) : CircleLInfty) : UnitAddCircle → ℂ) t +
          star ((0 : CircleLInfty) t) * (0 : CircleLInfty) t = 1
        rw [ht, h0t, Pi.zero_apply, star_zero, mul_zero, add_zero]
        exact star_fourier_one_mul_self t
      · change star (((coordMultiplier'.1 : CircleLInfty) : UnitAddCircle → ℂ) t) *
            ((0 : CircleLInfty) t) + star ((0 : CircleLInfty) t) * ((0 : CircleLInfty) t) = 0
        rw [h0t, Pi.zero_apply, star_zero]; ring
      · change star ((0 : CircleLInfty) t) *
            (((coordMultiplier'.1 : CircleLInfty) : UnitAddCircle → ℂ) t) +
          star ((0 : CircleLInfty) t) * ((0 : CircleLInfty) t) = 0
        rw [h0t, Pi.zero_apply, star_zero]; ring
      · change star ((0 : CircleLInfty) t) * ((0 : CircleLInfty) t) +
          star ((0 : CircleLInfty) t) * ((0 : CircleLInfty) t) = 0
        rw [h0t, Pi.zero_apply, star_zero]; ring
  refine ⟨Θ, hΘ_rigid, ?_, lp_single_hardyBasis_zero_ne_bot (1 : Fin 2) ?_, ?_⟩
  · intro hinner
    have hae_false : ∀ᵐ _t ∂AddCircle.haarAddCircle (T := 1), False := by
      filter_upwards [isInnerMatrix_iff.mp hinner,
        Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht h0t
      have h11 := congrFun (congrFun ht 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        evalHInftyMatrixCircle_apply, hΘ01, hΘ11, Matrix.one_apply_eq] at h11
      change star ((0 : CircleLInfty) t) * ((0 : CircleLInfty) t) +
        star ((0 : CircleLInfty) t) * ((0 : CircleLInfty) t) = 1 at h11
      rw [h0t, Pi.zero_apply, star_zero, mul_zero, add_zero] at h11
      exact zero_ne_one h11
    exact (MeasureTheory.ae_neBot.mpr (NeZero.ne _)).ne
      (Filter.eventually_false_iff_eq_bot.mp hae_false)
  · rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    ext1; ext1 j
    change matrixToeplitzStar Θ (lp.single 2 (1 : Fin 2) (TauCeti.hardyBasis 0)) j = 0
    rw [matrixToeplitzStar_apply, Fin.sum_univ_two,
      lp.single_apply_ne 2 (1 : Fin 2) _ (by decide), map_zero, zero_add]
    have hΘ1 : (Θ 1 j).1 = 0 := by fin_cases j <;> simp [hΘ10, hΘ11]
    rw [hΘ1, star_zero, map_zero, zero_apply]
  · rw [unilateralFrameNumberConjectureFor_def]
    have heval0 : evalHInftyMatrixDisk Θ 0 = 0 := by
      ext i j; rw [evalHInftyMatrixDisk_apply, Matrix.zero_apply]
      fin_cases i <;> fin_cases j
      · change evalHInftyDisk (Θ 0 0) 0 = 0; rw [hΘ00]; exact evalHInftyDisk_coordMultiplier' 0
      · change evalHInftyDisk (Θ 0 1) 0 = 0; rw [hΘ01]; exact evalHInftyDisk_zero 0
      · change evalHInftyDisk (Θ 1 0) 0 = 0; rw [hΘ10]; exact evalHInftyDisk_zero 0
      · change evalHInftyDisk (Θ 1 1) 0 = 0; rw [hΘ11]; exact evalHInftyDisk_zero 0
    have hnat : unilateralFrameNumberNat (H := vecModelSpace Θ) (vecCompressedShift Θ) = 2 :=
      unilateralFrameNumberNat_vecCompressedShift_eq_of_tendsto_zero hΘ_rigid
        ⟨fun _ ↦ 0, fun _ ↦ Metric.mem_ball_self zero_lt_one,
          by simpa only [heval0] using tendsto_const_nhds⟩
    have hsup : (sSup (Set.range fun x : HInftyCharacterSpace ↦
        matrixKerDim (evalHInftyMatrixChar Θ x))) = 2 := by
      refine le_antisymm (csSup_le
        ⟨_, ⟨Complex.evalCharacter ⟨0, Metric.mem_ball_self zero_lt_one⟩, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨x, rfl⟩; change matrixKerDim (evalHInftyMatrixChar Θ x) ≤ 2
        rw [matrixKerDim_def]; exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)
      · let x₀ : HInftyCharacterSpace :=
          Complex.evalCharacter ⟨0, Metric.mem_ball_self zero_lt_one⟩
        have hdim0 : matrixKerDim (evalHInftyMatrixChar Θ x₀) = 2 := by
          rw [matrixKerDim_def, evalHInftyMatrixChar_evalCharacter, heval0, map_zero,
            LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun ℂ]
        have hle0 := le_csSup (bddAbove_range_matrixKerDim_evalHInftyMatrixChar Θ) ⟨x₀, rfl⟩
        dsimp only at hle0; linarith
    rw [hnat, hsup]

private lemma isInnerMultiplier_of_isInnerElement_hInfty
    {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} (hB : Complex.IsInnerElement B) :
    TauCeti.IsInnerMultiplier (hardyMultiplierToHInfty.symm B).1 := by
  let a := (hardyMultiplierToHInfty.symm B).1
  have ha_mem : a ∈ TauCeti.hardyMultiplierAlgebra := (hardyMultiplierToHInfty.symm B).2
  have ha_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz a (TauCeti.hardyBasis 0)).diskFunction w =
        Complex.bcfZeroExtend B.1 w := fun w hw ↦ by
    rw [Complex.bcfZeroExtend_of_mem B.1 hw, ← evalHInftyDisk_def,
      evalHInftyDisk_mem_ball (hardyMultiplierToHInfty.symm B) ⟨w, hw⟩,
      AlgEquiv.apply_symm_apply]
  have hmem_rbv : MemLp (Complex.radialBoundaryValue B) ∞
      (AddCircle.haarAddCircle (T := 1)) := by
    refine MeasureTheory.memLp_top_of_bound ?_ ‖B‖
      (Filter.Eventually.of_forall (Complex.norm_radialBoundaryValue_le_norm B))
    have hae_m : AEStronglyMeasurable (Complex.radialBoundaryValue B) volume :=
      (Complex.integrable_radialBoundaryValue_hInfty B).aestronglyMeasurable
    rwa [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hae_m
  let a' : CircleLInfty := hmem_rbv.toLp (Complex.radialBoundaryValue B)
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [r]; linarith
  have hr1 : ∀ n : ℕ, r n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hr_nhdsLT : Tendsto r atTop (nhdsWithin 1 (Set.Iio 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr_lim, Filter.Eventually.of_forall hr1⟩
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle (T := 1) := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  have hfatou : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt B t L := by
    rw [← hvol_eq]; exact Complex.fatouRadialLimitProperty B
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend B).1
    (fun w _ ↦ Complex.norm_bcfZeroExtend_le_norm B w)
    hr0 hr1 hr_lim (a := a') (by
      filter_upwards [hfatou, hmem_rbv.coeFn_toLp] with t ⟨L, hL⟩ ha'
      rw [ha', hL.radialBoundaryValue_eq]
      exact (Complex.hasRadialBoundaryLimitAt_iff.mp hL).comp hr_nhdsLT)
  have ha_a' : a = a' := TauCeti.eq_of_eqOn_diskFunction_toeplitz ha_mem hspec.1 fun w hw ↦
    (ha_eq w hw).trans (hspec.2 w hw).symm
  rw [TauCeti.isInnerMultiplier_iff]
  refine ⟨ha_mem, ?_⟩
  change ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖(a : UnitAddCircle → ℂ) t‖ = 1
  rw [ha_a']
  have hB_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt B t L ∧ ‖L‖ = 1 := by
    rw [← hvol_eq]; exact (Complex.isInnerElement_iff.mp hB).2
  filter_upwards [hB_ae, hmem_rbv.coeFn_toLp] with t ⟨L, hL, hL1⟩ ha'
  rw [ha', hL.radialBoundaryValue_eq, hL1]

private lemma modelSpace_nonempty_of_disk_zero
    (b : TauCeti.hardyMultiplierAlgebra)
    {a : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb0 : evalHInftyDisk b a = 0) :
    vecModelSpace (scalarHInftyMatrix b) ≠ ⊥ := by
  let k : FinHardySpace 1 :=
    lp.single 2 (0 : Fin 1) (TauCeti.HardySpace.reproducingKernel ⟨a, ha⟩)
  have hk_ne : k ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : FinHardySpace 1 ↦ v 0) h0
    dsimp only [k] at h1
    rw [lp.single_apply_self] at h1
    exact TauCeti.HardySpace.reproducingKernel_ne_zero ⟨a, ha⟩ h1
  have hk_mem : k ∈ vecModelSpace (scalarHInftyMatrix b) := by
    rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    ext1; ext1 j; fin_cases j
    change matrixToeplitzStar (scalarHInftyMatrix b)
      (lp.single 2 (0 : Fin 1) (TauCeti.HardySpace.reproducingKernel ⟨a, ha⟩)) 0 = 0
    rw [matrixToeplitzStar_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lp.single_apply_self, scalarHInftyMatrix_apply]
    change TauCeti.toeplitz (star b.1) (TauCeti.HardySpace.reproducingKernel ⟨a, ha⟩) = 0
    rw [← TauCeti.adjoint_toeplitz]
    change (TauCeti.toeplitz b.1).adjoint (TauCeti.HardySpace.reproducingKernel ⟨a, ha⟩) = 0
    rw [TauCeti.adjoint_toeplitz_reproducingKernel b.2 ⟨a, ha⟩,
      ← evalHInftyDisk_def, hb0, map_zero, zero_smul]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hk_mem
  exact hk_ne hk_mem

/-- **Joint Non-Vacuity Witness (Example 2.10, `main.tex:646–692`)**: there exist inner
multipliers $b_1, b_2 \in H^\infty(\mathbb{T})$ with nontrivial scalar model spaces
$K_{b_1} \ne 0$ and $K_{b_2} \ne 0$ and $\delta > 0$ satisfying
$|b_1(z)|^2 + |b_2(z)|^2 \ge \delta^2$ on $\mathbb{D}$, such that
$K_{\mathrm{diag}(b_1, b_2)} \ne 0$ and $S_{\mathrm{diag}(b_1, b_2)}$ admits a single-orbit
frame. -/
theorem exists_diagTwoHInftyMatrix_nonvacuity :
    ∃ (b₁ b₂ : TauCeti.hardyMultiplierAlgebra) (δ : ℝ),
      0 < δ ∧
      TauCeti.IsInnerMultiplier b₁.1 ∧ TauCeti.IsInnerMultiplier b₂.1 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        δ ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2) ∧
      vecModelSpace (scalarHInftyMatrix b₁) ≠ ⊥ ∧
      vecModelSpace (scalarHInftyMatrix b₂) ≠ ⊥ ∧
      vecModelSpace (diagTwoHInftyMatrix b₁ b₂) ≠ ⊥ ∧
      HasUnilateralOrbitFrameOfCard (H := vecModelSpace (diagTwoHInftyMatrix b₁ b₂))
        (vecCompressedShift (diagTwoHInftyMatrix b₁ b₂)) 1 := by
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hhalf_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hhalf_norm
  let B₁ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.finiteBlaschkeHInfty 1 (A := ({(0 : ℂ)} : Multiset ℂ))
      (fun a ha ↦ by rw [Multiset.mem_singleton.mp ha, norm_zero]; exact zero_lt_one)
  let B₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.finiteBlaschkeHInfty 1 (A := ({(1 / 2 : ℂ)} : Multiset ℂ))
      (fun a ha ↦ by rw [Multiset.mem_singleton.mp ha]; exact hhalf_norm)
  let b₁ : TauCeti.hardyMultiplierAlgebra := hardyMultiplierToHInfty.symm B₁
  let b₂ : TauCeti.hardyMultiplierAlgebra := hardyMultiplierToHInfty.symm B₂
  have hb₁ : TauCeti.IsInnerMultiplier b₁.1 :=
    isInnerMultiplier_of_isInnerElement_hInfty (Complex.isInnerElement_finiteBlaschkeHInfty 1 _)
  have hb₂ : TauCeti.IsInnerMultiplier b₂.1 :=
    isInnerMultiplier_of_isInnerElement_hInfty (Complex.isInnerElement_finiteBlaschkeHInfty 1 _)
  have hb₁_eval : ∀ z ∈ Metric.ball (0 : ℂ) 1, evalHInftyDisk b₁ z = z := fun z hz ↦ by
    rw [evalHInftyDisk_mem_ball b₁ ⟨z, hz⟩, AlgEquiv.apply_symm_apply]
    simp [B₁, Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_singleton]
  have hb₂_eval : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      evalHInftyDisk b₂ z = (z - (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ) * z) := fun z hz ↦ by
    rw [evalHInftyDisk_mem_ball b₂ ⟨z, hz⟩, AlgEquiv.apply_symm_apply]
    simp only [B₂, Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_singleton,
      Circle.coe_one, one_mul, Complex.blaschkeFactor_def]
    have hconj : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simpa using Complex.conj_ofReal (1 / 2 : ℝ)
    rw [hconj]
  have hlow : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (1 / 6 : ℝ) ^ 2 ≤ ‖evalHInftyDisk b₁ z‖ ^ 2 + ‖evalHInftyDisk b₂ z‖ ^ 2 := fun z hz ↦ by
    rw [hb₁_eval z hz, hb₂_eval z hz]
    by_cases hz_lt : ‖z‖ ≤ 1 / 4
    · have hnum : (1 / 4 : ℝ) ≤ ‖z - (1 / 2 : ℂ)‖ := by
        have htri := norm_sub_norm_le (1 / 2 : ℂ) z
        rw [norm_sub_rev] at htri
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        linarith
      have hden : ‖1 - (1 / 2 : ℂ) * z‖ ≤ 3 / 2 := by
        calc ‖1 - (1 / 2 : ℂ) * z‖
            ≤ ‖(1 : ℂ)‖ + ‖(1 / 2 : ℂ) * z‖ := norm_sub_le _ _
          _ = 1 + (1 / 2 : ℝ) * ‖z‖ := by rw [norm_one, norm_mul]; norm_num
          _ ≤ 1 + (1 / 2 : ℝ) * 1 := by
              gcongr; exact (mem_ball_zero_iff.mp hz).le
          _ = 3 / 2 := by norm_num
      have hden_pos : 0 < ‖1 - (1 / 2 : ℂ) * z‖ := by
        have h := norm_sub_norm_le (1 : ℂ) ((1 / 2 : ℂ) * z)
        rw [norm_one, norm_mul] at h
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have htri : ‖1 - (1 / 2 : ℂ) * z‖ ≥ 1 - 1 / 2 * ‖z‖ := by
          calc 1 - 1 / 2 * ‖z‖ = 1 - ‖(1 / 2 : ℂ)‖ * ‖z‖ := by rw [hhalf]
            _ ≤ ‖1 - (1 / 2 : ℂ) * z‖ := h
        linarith
      have hdiv : (1 / 6 : ℝ) ≤ ‖(z - (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ) * z)‖ := by
        rw [norm_div, le_div_iff₀ hden_pos]
        calc (1 / 6 : ℝ) * ‖1 - (1 / 2 : ℂ) * z‖ ≤ (1 / 6 : ℝ) * (3 / 2) := by gcongr
          _ = 1 / 4 := by norm_num
          _ ≤ ‖z - (1 / 2 : ℂ)‖ := hnum
      have hsq := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr hdiv
      linarith [sq_nonneg ‖z‖]
    · have hge : (1 / 4 : ℝ) ≤ ‖z‖ := (not_le.mp hz_lt).le
      have hsq : (1 / 6 : ℝ) ^ 2 ≤ ‖z‖ ^ 2 :=
        (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mpr (by linarith)
      linarith [sq_nonneg ‖(z - (1 / 2 : ℂ)) / (1 - (1 / 2 : ℂ) * z)‖]
  have hK₁ : vecModelSpace (scalarHInftyMatrix b₁) ≠ ⊥ :=
    modelSpace_nonempty_of_disk_zero b₁ (Metric.mem_ball_self zero_lt_one)
      (hb₁_eval 0 (Metric.mem_ball_self zero_lt_one))
  have hK₂ : vecModelSpace (scalarHInftyMatrix b₂) ≠ ⊥ :=
    modelSpace_nonempty_of_disk_zero b₂ hhalf_ball (by rw [hb₂_eval _ hhalf_ball, sub_self,
      zero_div])
  have hK12 : vecModelSpace (diagTwoHInftyMatrix b₁ b₂) ≠ ⊥ := by
    obtain ⟨V, _, _⟩ := exists_diagTwoModelEquiv hb₁ hb₂ (by norm_num) hlow
    have hK_prod : vecModelSpace (scalarHInftyMatrix (b₁ * b₂)) ≠ ⊥ :=
      modelSpace_nonempty_of_disk_zero (b₁ * b₂) (Metric.mem_ball_self zero_lt_one) (by
        rw [evalHInftyDisk_mul b₁ b₂ (Metric.mem_ball_self zero_lt_one),
          hb₁_eval 0 (Metric.mem_ball_self zero_lt_one), zero_mul])
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_prod
    have hVu_ne : (V ⟨u, hu_mem⟩).1 ≠ 0 := by
      intro h0
      have hVu0 : V ⟨u, hu_mem⟩ = 0 := Subtype.ext h0
      have hu0 : (⟨u, hu_mem⟩ : vecModelSpace (scalarHInftyMatrix (b₁ * b₂))) = 0 := by
        simpa only [map_zero] using (V.symm_apply_apply ⟨u,
          hu_mem⟩).symm.trans (congrArg V.symm hVu0)
      exact hu_ne (congrArg Subtype.val hu0)
    intro hbot
    exact hVu_ne (by simpa only [hbot, Submodule.mem_bot] using (V ⟨u, hu_mem⟩).2)
  exact ⟨b₁, b₂, 1 / 6, by norm_num, hb₁, hb₂, hlow, hK₁, hK₂, hK12,
    hasUnilateralOrbitFrameOfCard_one_diagTwoHInftyMatrix hb₁ hb₂ (by norm_num) hlow⟩

/-- **Joint Non-Vacuity Witness (Section 3 / Theorem 3.6, `main.tex:972–994, 1142–1152`)**:
there exists a proper nontrivial closed doubly invariant subspace $\mathfrak{M} \subset (L^2)^2$
($\mathfrak{M} \ne 0, (L^2)^2$) represented by a measurable range function $\mathcal{J}$ and a
projection matrix $\Theta \in (L^\infty)^{2 \times 2}$ with $M_\Theta = P_{\mathfrak{M}^\perp}$
such that $\vartheta_-(U|_{\mathfrak{M}}) = \mathrm{some}\, 1$. -/
theorem exists_finDoublyInvariant_nonvacuity :
    ∃ (M : Submodule ℂ (FinL2Space 2)) (hM : IsFinDoublyInvariant M),
      have : CompleteSpace M := hM.isClosed.completeSpace_coe
      M ≠ ⊥ ∧ M ≠ ⊤ ∧
        (∃ J : UnitAddCircle → Submodule ℂ (EuclideanSpace ℂ (Fin 2)),
          IsMeasurableRangeFunction J ∧ M = subspaceOfRangeFunction J) ∧
        ∃ Θ : LInftyMatrix 2 2,
          matrixMulOp Θ = Mᗮ.starProjection ∧
            bilateralFrameNumber (restrictedVecBilateralShift hM) = some 1 := by
  let σ : LInftyMatrix 2 2 := Matrix.diagonal ![1, 0]
  let Θ : LInftyMatrix 2 2 := Matrix.diagonal ![0, 1]
  have hσ_idem : σ * σ = σ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ_sa : σᴴ = σ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ]
  have hσ_add_Θ : σ + Θ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Θ]
  let M : Submodule ℂ (FinL2Space 2) := LinearMap.range (matrixMulOp σ).toLinearMap
  obtain ⟨hM, hmem_iff, _, _⟩ := isFinDoublyInvariant_range_matrixMulOp σ hσ_idem hσ_sa
  have : CompleteSpace M := hM.isClosed.completeSpace_coe
  have hM_ne_bot : M ≠ ⊥ := by
    let v : FinL2Space 2 := lp.single 2 (0 : Fin 2) (fourierBasis (T := 1) 0)
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrArg (fun u : FinL2Space 2 ↦ u 0) h0
      dsimp only [v] at h1
      rw [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1
      have hn := congrArg norm h1
      rw [(fourierBasis (T := 1)).orthonormal.1 0, norm_zero] at hn
      norm_num at hn
    have hv_mem : v ∈ M := by
      rw [hmem_iff]
      refine lp.ext (funext fun i ↦ ?_)
      rw [matrixMulOp_apply, Fin.sum_univ_two]
      have hv0 : v 0 = fourierBasis (T := 1) 0 := lp.single_apply_self 2 (0 : Fin 2) _
      have hv1 : v 1 = 0 := lp.single_apply_ne 2 (0 : Fin 2) _ (by decide)
      fin_cases i
      · rw [hv0, hv1]
        change MeasureTheory.Lp.multiplicationOperator (1 : CircleLInfty)
            (fourierBasis (T := 1) 0) +
          MeasureTheory.Lp.multiplicationOperator (0 : CircleLInfty) 0 =
            fourierBasis (T := 1) 0
        rw [ContinuousLinearMap.map_zero, add_zero,
          ← map_one (algebraMap ℂ CircleLInfty),
          MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
        rfl
      · rw [hv0, hv1]
        change MeasureTheory.Lp.multiplicationOperator (0 : CircleLInfty) _ +
          MeasureTheory.Lp.multiplicationOperator (0 : CircleLInfty) _ = 0
        simp
    intro hbot; rw [hbot, Submodule.mem_bot] at hv_mem; exact hv_ne hv_mem
  have hM_ne_top : M ≠ ⊤ := by
    let w : FinL2Space 2 := lp.single 2 (1 : Fin 2) (fourierBasis (T := 1) 0)
    intro htop
    have hw_mem : w ∈ M := htop ▸ Submodule.mem_top
    rw [hmem_iff] at hw_mem
    have h1 := congrArg (fun u : FinL2Space 2 ↦ u 1) hw_mem
    rw [matrixMulOp_apply, Fin.sum_univ_two, lp.single_apply_self] at h1
    have h0_eq : MeasureTheory.Lp.multiplicationOperator (σ 1 0) (w 0) +
        MeasureTheory.Lp.multiplicationOperator (σ 1 1) (fourierBasis (T := 1) 0) = 0 := by
      change MeasureTheory.Lp.multiplicationOperator (0 : CircleLInfty) (w 0) +
        MeasureTheory.Lp.multiplicationOperator (0 : CircleLInfty) (fourierBasis (T := 1) 0) = 0
      simp
    rw [h0_eq] at h1
    have hn := congrArg norm h1
    rw [norm_zero, (fourierBasis (T := 1)).orthonormal.1 0] at hn
    norm_num at hn
  obtain ⟨J, hJ_meas, hMJ, _⟩ := (isFinDoublyInvariant_iff_exists_measurableRangeFunction M).mp hM
  have hΘ_proj : matrixMulOp Θ = Mᗮ.starProjection := by
    have hΘ_eq : Θ = 1 - σ := eq_sub_of_add_eq' hσ_add_Θ
    rw [hΘ_eq, matrixMulOp_sub, matrixMulOp_one, Submodule.starProjection_orthogonal]
    dsimp only [M]
    rw [starProjection_eq_matrixMulOp_of_range σ hσ_idem hσ_sa]
  have hΘ_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      matrixKerDim (evalLInftyMatrixCircle Θ t) = 1 := by
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t h0t h1t
    have hmat : evalLInftyMatrixCircle Θ t = Matrix.diagonal ![0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [evalLInftyMatrixCircle_apply, Θ, Matrix.diagonal_apply, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · exact h0t
      · exact h0t
      · exact h0t
      · exact h1t
    rw [hmat, matrixKerDim_def]
    let e : LinearMap.ker (Matrix.toLin' (Matrix.diagonal (![0, 1] : Fin 2 → ℂ))) ≃ₗ[ℂ] ℂ :=
      { toFun := fun x ↦ x.1 0
        invFun := fun c ↦ ⟨![c, 0], by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply]
          ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]⟩
        left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
          have hx := x.2
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
          have h1 := congrFun hx 1
          rw [Matrix.mulVec_diagonal, Pi.zero_apply] at h1
          fin_cases i
          · rfl
          · simp at h1; exact h1.symm)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_self]
  have hess : essSup (fun t : UnitAddCircle ↦ matrixKerDim (evalLInftyMatrixCircle Θ t))
      (AddCircle.haarAddCircle (T := 1)) = 1 := by
    rw [essSup_congr_ae hΘ_ae]
    exact essSup_const (1 : ℕ) (NeZero.ne _)
  have hbilat := bilateralFrameNumber_eq_some_essSup_matrixKerDim M hM Θ hΘ_proj
  rw [hess] at hbilat
  exact ⟨M, hM, hM_ne_bot, hM_ne_top, ⟨J, hJ_meas, hMJ⟩, Θ, hΘ_proj, by simpa using hbilat⟩

end Papers.arxiv_2203_01301
