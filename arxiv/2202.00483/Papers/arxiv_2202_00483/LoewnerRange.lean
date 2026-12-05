module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00483.Defs

import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import Papers.arxiv_2202_00483.LoewnerChain
import Papers.arxiv_2202_00483.Osgood

/-!
# Loewner Range Exhaustion, Graham–Kohr–Pfaltzgraff Decomposition, and Runge Images

This module formalizes under standard Lean axioms the exhaustion of $\mathbb{C}^n$ by normal
Loewner chains, the Graham–Kohr–Pfaltzgraff factorization of general Loewner chains, the
characterization of Loewner chains with range $\mathbb{C}^n$, the open-question equivalence on
Loewner embeddability of $S_R(\mathbb{B}^n)$, and the Runge-domain property of mappings embedding
into Loewner chains with range $\mathbb{C}^n$ from the work of Filippo Bracci and Pavel Gumenyuk
(`arXiv:2202.00483v1`).

## Main declarations

* `Papers.arxiv_2202_00483.loewnerRange_eq_univ_of_isNormalLoewnerChain`: every normal Loewner
  chain on $\mathbb{B}^n$ has Loewner range $\mathbb{C}^n$.
* `Papers.arxiv_2202_00483.exists_classU0_and_isNormalLoewnerChain_of_isLoewnerChain`,
  `Papers.arxiv_2202_00483.classS1_eq_entireCompSet_classU0_classS0`: the
  Graham–Kohr–Pfaltzgraff decomposition $f_t = \varphi \circ g_t$ with $\varphi \in
  U_0(\mathbb{C}^n)$ and $(g_t)$ normal, and $S^1(\mathbb{B}^n) = U_0(\mathbb{C}^n) \circ
  S^0(\mathbb{B}^n)$.
* `Papers.arxiv_2202_00483.exists_isLoewnerChain_loewnerRange_eq_univ_iff`,
  `Papers.arxiv_2202_00483.classSR_subset_entireCompSet_classU0_classS0_iff`: characterization
  of mappings embedding into a Loewner chain with range $\mathbb{C}^n$ as
  $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$, and equivalence between
  $S_R(\mathbb{B}^n) \subseteq U_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$ and Loewner
  embeddability of every $f_0 \in S_R(\mathbb{B}^n)$.
* `Papers.arxiv_2202_00483.mem_classSR_of_isLoewnerChain_of_loewnerRange_eq_univ`,
  `Papers.arxiv_2202_00483.classS0_subset_classSR`,
  `Papers.arxiv_2202_00483.entireCompSet_classA0_classS0_subset_classSR`: every Loewner chain
  with Loewner range $\mathbb{C}^n$ has initial map in $S_R(\mathbb{B}^n)$, hence
  $S^0(\mathbb{B}^n) \subseteq S_R(\mathbb{B}^n)$ and
  $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subseteq S_R(\mathbb{B}^n)$.

## Source correspondence

* Section 1 (`main.tex`, lines 142–153): Theorem 1.3, exhaustion of $\mathbb{C}^n$
  by normal Loewner chains, characterization of Loewner chains with range $\mathbb{C}^n$, and
  Runge-image inclusions $S^0(\mathbb{B}^n) \subseteq S_R(\mathbb{B}^n)$ and
  $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n) \subseteq S_R(\mathbb{B}^n)$.
* Section 1 (`main.tex`, lines 191–193): Question 1.7 equivalence via Theorem 1.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_00483

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace NNReal

/-! ### 1. Loewner Range of Normal Chains and Graham–Kohr–Pfaltzgraff Decomposition -/

private lemma koebeKernel_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    r₁ / (1 - r₁) ^ 2 ≤ r₂ / (1 - r₂) ^ 2 := by
  have hd₁ : 0 < (1 - r₁) ^ 2 := sq_pos_of_pos (by linarith)
  have hd₂ : 0 < (1 - r₂) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hid : r₂ * (1 - r₁) ^ 2 - r₁ * (1 - r₂) ^ 2 = (r₂ - r₁) * (1 - r₁ * r₂) := by ring
  have hprod : r₁ * r₂ < 1 := by nlinarith
  nlinarith

/-- **Exhaustion of $\mathbb{C}^n$ by normal Loewner chains**: if $(g_t)_{t \ge 0}$ is a normal
Loewner chain, then its Loewner range $\bigcup_{t \ge 0} g_t(\mathbb{B}^n)$ equals $\mathbb{C}^n$.
-/
theorem loewnerRange_eq_univ_of_isNormalLoewnerChain {n : ℕ}
    {g : ℝ≥0 → HolomorphicBallMap n} (hg : IsNormalLoewnerChain g) :
    loewnerRange g = Set.univ := by
  obtain ⟨hg_chain, hg_norm⟩ := hg
  obtain ⟨M₀, hM₀⟩ := hg_norm.exists_norm_le_on_closedBall (r := 1 / 2) (by norm_num)
  let M : ℝ := max M₀ 0
  obtain ⟨δ, hδ_pos, hδ_cov⟩ := exists_ball_subset_image_of_norm_le (R := 1) (M := M)
    zero_lt_one (le_max_right M₀ 0)
  rw [Set.eq_univ_iff_forall]
  intro w
  by_cases hw0 : w = 0
  · subst hw0
    exact mem_loewnerRange_iff.mpr ⟨0, originBall n, hg_chain.apply_originBall 0⟩
  have hdiv_tend : Tendsto (fun k : ℕ ↦ ‖w‖ * Real.exp (-(k : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      ‖w‖
    simpa using h0
  obtain ⟨k, hk⟩ := (hdiv_tend.eventually (gt_mem_nhds hδ_pos)).exists
  let t : ℝ≥0 := (k : ℝ≥0)
  have ht_coe : (t : ℝ) = (k : ℝ) := rfl
  let gt_norm := Real.exp (-(t : ℝ)) • g t
  have hgt_S : gt_norm ∈ classS n := hg_chain.1 t
  have hgt0 : gt_norm.extend 0 = 0 := by
    rw [gt_norm.extend_of_mem (zero_mem_unitBall n)]; exact hgt_S.2.1
  have hball_mem : (Real.exp (-(t : ℝ)) : ℂ) • w ∈ Metric.ball 0 δ := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ht_coe, mul_comm]
    exact hk
  obtain ⟨z, hz_half, hgz⟩ := hδ_cov (n := n) gt_norm.differentiableOn_extend' hgt0 hgt_S.2.2
    (fun u hu ↦ (hM₀ gt_norm ⟨t, rfl⟩ u hu).trans (le_max_left M₀ 0)) hball_mem
  have hz_ball : z ∈ unitBall n := ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz_half
  rw [gt_norm.extend_of_mem hz_ball, HolomorphicBallMap.smul_real_apply] at hgz
  refine mem_loewnerRange_iff.mpr ⟨t, ⟨z, hz_ball⟩, ?_⟩
  have hmul := congrArg (fun y : EuclideanSpace ℂ (Fin n) ↦ Real.exp (t : ℝ) • y) hgz
  rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at hmul
  rw [hmul, Complex.coe_smul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

private noncomputable def invExtendOfInj {n : ℕ} (f : HolomorphicBallMap n) :
    EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
  Function.invFunOn f.extend (unitBall n)

private lemma invExtendOfInj_differentiableOn {n : ℕ} {f : HolomorphicBallMap n}
    (hf : Function.Injective f) :
    DifferentiableOn ℂ (invExtendOfInj f) (Set.range f) := by
  have hbihol := (isBiholomorphicOn_extend_of_injective hf).1
  obtain ⟨-, -, g, hg_diff, hg_left, -⟩ := Complex.isBiholomorphicOn_iff.mp hbihol
  have hrange : Set.range f = f.extend '' unitBall n := f.range_eq_image_extend
  refine hg_diff.congr fun w hw ↦ ?_
  rw [hrange] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hleft1 : invExtendOfInj f (f.extend z) = z :=
    (f.injOn_extend_iff_injective.mpr hf).leftInvOn_invFunOn hz
  exact hleft1.trans (hg_left hz).symm

private lemma invExtendOfInj_apply_self {n : ℕ} {f : HolomorphicBallMap n}
    (hf : Function.Injective f) (z : unitBall n) :
    invExtendOfInj f (f z) = z.1 := by
  rw [← f.extend_coe z]
  exact (f.injOn_extend_iff_injective.mpr hf).leftInvOn_invFunOn z.2

private lemma transitionMap_eq_invExtendOfInj {n : ℕ} {f : ℝ≥0 → HolomorphicBallMap n}
    (hf : IsLoewnerChain f) {s t : ℝ≥0} (hst : s ≤ t) (z : unitBall n) :
    hf.transitionMap hst z = invExtendOfInj (f t) (f s z) := by
  rw [← hf.apply_transitionMap hst z, invExtendOfInj_apply_self (hf.injective t)]

private lemma diagonalSubseq_tendsto {n : ℕ}
    (hseq : ℕ → ℕ → HolomorphicBallMap n)
    (hnorm : ∀ m : ℕ, IsNormalFamily (Set.range (fun k ↦ hseq m k))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ m : ℕ, ∃ g : HolomorphicBallMap n,
        Filter.Tendsto (fun j ↦ hseq m (ψ j)) atTop (𝓝 g) := by
  classical
  have hstep : ∀ (m : ℕ) (β : ℕ → ℕ), StrictMono β →
      ∃ (γ : ℕ → ℕ), StrictMono γ ∧
        ∃ g : HolomorphicBallMap n,
          Filter.Tendsto (fun j ↦ hseq m (β (γ j))) atTop (𝓝 g) := by
    intro m β _
    obtain ⟨γ, hγ, g, hlim⟩ := hnorm m (fun j ↦ hseq m (β j)) fun j ↦ ⟨β j, rfl⟩
    exact ⟨γ, hγ, g, hlim⟩
  let next : ℕ → (Σ' (β : ℕ → ℕ), StrictMono β) → (Σ' (β : ℕ → ℕ), StrictMono β) :=
    fun m prev ↦
      ⟨prev.1 ∘ Classical.choose (hstep m prev.1 prev.2),
        prev.2.comp (Classical.choose_spec (hstep m prev.1 prev.2)).1⟩
  let build : ℕ → Σ' (β : ℕ → ℕ), StrictMono β :=
    Nat.rec (next 0 ⟨_root_.id, strictMono_id⟩) (fun m prev ↦ next (m + 1) prev)
  have hbuild_succ : ∀ m, build (m + 1) = next (m + 1) (build m) := fun _ ↦ rfl
  have hbuild_conv : ∀ m : ℕ, ∃ g : HolomorphicBallMap n,
      Filter.Tendsto (fun j ↦ hseq m ((build m).1 j)) atTop (𝓝 g) := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 _root_.id strictMono_id)).2
    | succ m =>
      exact (Classical.choose_spec (hstep (m + 1) (build m).1 (build m).2)).2
  have hbuild_comp : ∀ m k : ℕ, m ≤ k →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build k).1 = (build m).1 ∘ τ := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => exact ⟨_root_.id, strictMono_id, rfl⟩
    | succ k _ ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      let σ := Classical.choose (hstep (k + 1) (build k).1 (build k).2)
      have hσ : StrictMono σ :=
        (Classical.choose_spec (hstep (k + 1) (build k).1 (build k).2)).1
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      rw [hbuild_succ]
      change (build k).1 ∘ σ = (build m).1 ∘ (τ ∘ σ)
      rw [heq]; rfl
  let ψ : ℕ → ℕ := fun k ↦ (build k).1 k
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    obtain ⟨σ, hσ, heq⟩ := hbuild_comp k (k + 1) (Nat.le_succ k)
    have h1 : ψ (k + 1) = (build k).1 (σ (k + 1)) := by
      dsimp [ψ]; rw [heq]; rfl
    rw [h1]
    exact (build k).2 (lt_of_le_of_lt (hσ.id_le k) (hσ (Nat.lt_succ_self k)))
  refine ⟨ψ, hψ_mono, fun m ↦ ?_⟩
  obtain ⟨gm, hgm⟩ := hbuild_conv m
  refine ⟨gm, ?_⟩
  let tailIdx : ℕ → ℕ := fun j ↦
    Classical.choose (hbuild_comp m (max j m) (le_max_right j m)) (max j m)
  have htail_eq : ∀ᶠ j in atTop, hseq m (ψ j) = hseq m ((build m).1 (tailIdx j)) := by
    filter_upwards [eventually_ge_atTop m] with j hj
    dsimp [ψ, tailIdx]
    have hmax : max j m = j := max_eq_left hj
    have hspec := (Classical.choose_spec (hbuild_comp m (max j m) (le_max_right j m))).2
    have hpt := congrFun hspec (max j m)
    change hseq m ((build j).1 j) = hseq m ((build m).1 _)
    have hj_eq : (build j).1 j = (build (max j m)).1 (max j m) := by rw [hmax]
    rw [hj_eq, hpt]
    rfl
  have htail_tend : Tendsto tailIdx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun j hj ↦ ?_⟩
    have hj_max : N ≤ max j m := hj.trans (le_max_left j m)
    dsimp [tailIdx]
    exact hj_max.trans
      ((Classical.choose_spec (hbuild_comp m (max j m) (le_max_right j m))).1.id_le (max j m))
  exact (hgm.comp htail_tend).congr' (htail_eq.mono fun _ h ↦ h.symm)

private lemma isNormalFamily_of_forall_closedBall_bdd {n : ℕ}
    {ℱ : Set (HolomorphicBallMap n)}
    (hbd : ∀ r : ℝ, r < 1 → ∃ M : ℝ, ∀ f ∈ ℱ,
      ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r, ‖f.extend z‖ ≤ M) :
    IsNormalFamily ℱ := by
  intro u hu
  let h : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun k ↦ (u k).extend
  have hh_diff : ∀ k, DifferentiableOn ℂ (h k) (unitBall n) :=
    fun k ↦ (u k).differentiableOn_extend'
  have hh_bd : ∀ K ⊆ unitBall n, IsCompact K → ∃ M : ℝ, ∀ k, ∀ z ∈ K, ‖h k z‖ ≤ M := by
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hz ↦ hz.elim⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    let r : ℝ := ‖z₀‖
    have hr : r < 1 := mem_unitBall_iff.mp (hKU hz₀)
    obtain ⟨M, hM⟩ := hbd r hr
    refine ⟨M, fun k z hz ↦ hM (u k) (hu k) z ?_⟩
    rw [mem_closedBall_zero_iff]
    exact hmax hz
  obtain ⟨φ, hφ, g_ext, hg_diff, hconv⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_bounded (isOpen_unitBall n) hh_diff hh_bd
  let g : HolomorphicBallMap n := HolomorphicBallMap.ofDifferentiableOn g_ext hg_diff
  have hg_ext_eq : EqOn g_ext g.extend (unitBall n) := fun z hz ↦ by
    rw [HolomorphicBallMap.extend_of_mem _ hz]; rfl
  have hconv' :
      TendstoLocallyUniformlyOn (fun k ↦ (u (φ k)).extend) g.extend atTop (unitBall n) :=
    hconv.congr_right hg_ext_eq
  exact ⟨φ, hφ, g,
    HolomorphicBallMap.tendsto_holomorphicBallMap_iff_tendstoLocallyUniformlyOn.mpr hconv'⟩

private lemma exists_tendsto_rescaled_transitionMap {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f) :
    ∃ (τ : ℕ → ℕ), StrictMono τ ∧
      ∀ t : ℝ≥0, ∃ g_t : HolomorphicBallMap n,
        Filter.Tendsto (fun j ↦
          let m := τ j
          if htm : t ≤ (m : ℝ≥0) then
            Real.exp ((m : ℝ≥0) : ℝ) • hf.transitionMap htm
          else
            Real.exp (t : ℝ) • HolomorphicBallMap.id n) atTop (𝓝 g_t) := by
  classical
  have hbd_rescaled : ∀ (s : ℝ≥0) (r : ℝ), r < 1 →
      ∃ M : ℝ, ∀ (t : ℝ≥0) (hst : s ≤ t) (z : EuclideanSpace ℂ (Fin n)),
        z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r →
        ‖(Real.exp (t : ℝ) • hf.transitionMap hst).extend z‖ ≤ M := by
    intro s r hr
    refine ⟨Real.exp (s : ℝ) * (max r 0 / (1 - max r 0) ^ 2), fun t hst z hz ↦ ?_⟩
    have hz_ball : z ∈ unitBall n :=
      mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr)
    rw [(Real.exp (t : ℝ) • hf.transitionMap hst).extend_of_mem hz_ball,
      HolomorphicBallMap.smul_real_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpf := hf.pfaltzgraff_distortion_transitionMap hst ⟨z, hz_ball⟩
    have h1_lt : ‖hf.transitionMap hst ⟨z, hz_ball⟩‖ < 1 :=
      mem_unitBall_iff.mp (hf.transitionMap_mem_unitBall hst ⟨z, hz_ball⟩)
    have h1_nn : 0 ≤ ‖hf.transitionMap hst ⟨z, hz_ball⟩‖ := norm_nonneg _
    have h1_le : ‖hf.transitionMap hst ⟨z, hz_ball⟩‖ ≤
        ‖hf.transitionMap hst ⟨z, hz_ball⟩‖ /
          (1 - ‖hf.transitionMap hst ⟨z, hz_ball⟩‖) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h1_lt))]
      exact mul_le_of_le_one_right h1_nn (by nlinarith)
    have hz_le_max : ‖z‖ ≤ max r 0 := (mem_closedBall_zero_iff.mp hz).trans (le_max_left r 0)
    have hK_mono : ‖z‖ / (1 - ‖z‖) ^ 2 ≤ max r 0 / (1 - max r 0) ^ 2 :=
      koebeKernel_mono (norm_nonneg z) hz_le_max (max_lt hr zero_lt_one)
    calc Real.exp (t : ℝ) * ‖hf.transitionMap hst ⟨z, hz_ball⟩‖
        ≤ Real.exp (t : ℝ) * (Real.exp (-((t : ℝ) - (s : ℝ))) *
            (‖z‖ / (1 - ‖z‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1_le.trans hpf) (Real.exp_pos _).le
      _ = (Real.exp (t : ℝ) * Real.exp (-((t : ℝ) - (s : ℝ)))) *
            (‖z‖ / (1 - ‖z‖) ^ 2) := by ring
      _ = Real.exp (s : ℝ) * (‖z‖ / (1 - ‖z‖) ^ 2) := by
          rw [← Real.exp_add, show (t : ℝ) + -((t : ℝ) - (s : ℝ)) = (s : ℝ) by ring]
      _ ≤ Real.exp (s : ℝ) * (max r 0 / (1 - max r 0) ^ 2) :=
          mul_le_mul_of_nonneg_left hK_mono (Real.exp_pos _).le
  let hseq : ℕ → ℕ → HolomorphicBallMap n := fun m k ↦
    Real.exp (((max m k : ℕ) : ℝ≥0) : ℝ) •
      hf.transitionMap (s := (m : ℝ≥0)) (t := ((max m k : ℕ) : ℝ≥0))
        (Nat.cast_le.mpr (le_max_left m k))
  have hnorm_m : ∀ m : ℕ, IsNormalFamily (Set.range fun k ↦ hseq m k) := fun m ↦ by
    refine isNormalFamily_of_forall_closedBall_bdd fun r hr ↦ ?_
    obtain ⟨M, hM⟩ := hbd_rescaled (m : ℝ≥0) r hr
    refine ⟨M, fun g hg z hz ↦ ?_⟩
    rcases hg with ⟨k, rfl⟩
    exact hM ((max m k : ℕ) : ℝ≥0) (Nat.cast_le.mpr (le_max_left m k)) z hz
  obtain ⟨τ, hτ_mono, hτ_conv⟩ := diagonalSubseq_tendsto hseq hnorm_m
  refine ⟨τ, hτ_mono, fun t ↦ ?_⟩
  let m : ℕ := Nat.ceil (t : ℝ)
  have htm : t ≤ (m : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]
    exact Nat.le_ceil (t : ℝ)
  obtain ⟨gm, hgm⟩ := hτ_conv m
  let g_t : HolomorphicBallMap n :=
    HolomorphicBallMap.ofDifferentiableOn
      (gm.extend ∘ (hf.transitionMap htm).extend)
      (gm.differentiableOn_extend'.comp (hf.transitionMap htm).differentiableOn_extend'
        fun w hw ↦ by
          rw [(hf.transitionMap htm).extend_of_mem hw]
          exact hf.transitionMap_mem_unitBall htm ⟨w, hw⟩)
  refine ⟨g_t, ?_⟩
  rw [HolomorphicBallMap.tendsto_holomorphicBallMap_iff_tendstoLocallyUniformlyOn]
  have hgm_loc : TendstoLocallyUniformlyOn (fun j ↦ (hseq m (τ j)).extend) gm.extend atTop
      (unitBall n) :=
    HolomorphicBallMap.tendsto_holomorphicBallMap_iff_tendstoLocallyUniformlyOn.mp hgm
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_unitBall n)]
  intro K hKU hK
  let K' : Set (EuclideanSpace ℂ (Fin n)) := (hf.transitionMap htm).extend '' K
  have hK'U : K' ⊆ unitBall n := by
    rintro _ ⟨w, hw, rfl⟩
    rw [(hf.transitionMap htm).extend_of_mem (hKU hw)]
    exact hf.transitionMap_mem_unitBall htm ⟨w, hKU hw⟩
  have hK'_cpt : IsCompact K' :=
    hK.image_of_continuousOn
      ((hf.transitionMap htm).differentiableOn_extend'.continuousOn.mono hKU)
  have hunif_K' := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_unitBall n)).mp
    hgm_loc K' hK'U hK'_cpt
  rw [Metric.tendstoUniformlyOn_iff] at hunif_K' ⊢
  intro ε hε
  have hlarge : ∀ᶠ j : ℕ in atTop, m ≤ τ j ∧ t ≤ (τ j : ℝ≥0) := by
    have htend_τ : Tendsto τ atTop atTop := hτ_mono.tendsto_atTop
    filter_upwards [htend_τ.eventually (eventually_ge_atTop m)] with j hj
    exact ⟨hj, htm.trans (Nat.cast_le.mpr hj)⟩
  filter_upwards [hunif_K' ε hε, hlarge] with j hj_unif ⟨hm_τ, ht_τ⟩ z hz
  have hz_ball : z ∈ unitBall n := hKU hz
  have hvz_ball : (hf.transitionMap htm).extend z ∈ unitBall n := by
    rw [(hf.transitionMap htm).extend_of_mem hz_ball]
    exact hf.transitionMap_mem_unitBall htm ⟨z, hz_ball⟩
  have hgt_eq : g_t.extend z = gm.extend ((hf.transitionMap htm).extend z) := by
    rw [HolomorphicBallMap.extend_of_mem _ hz_ball]; rfl
  have hlhs_eq : (if h : t ≤ (τ j : ℝ≥0) then
      Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap h
      else Real.exp (t : ℝ) • HolomorphicBallMap.id n).extend z =
      (hseq m (τ j)).extend ((hf.transitionMap htm).extend z) := by
    split_ifs
    rw [HolomorphicBallMap.extend_of_mem _ hz_ball, HolomorphicBallMap.extend_of_mem _ hvz_ball,
      HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply]
    have hmax_eq : max m (τ j) = τ j := max_eq_right hm_τ
    have hcoe_exp : (((max m (τ j) : ℕ) : ℝ≥0) : ℝ) = ((τ j : ℝ≥0) : ℝ) := by rw [hmax_eq]
    rw [hcoe_exp]
    congr 1
    have htrans := hf.transitionMap_trans htm (Nat.cast_le.mpr hm_τ) ⟨z, hz_ball⟩
    have htrans_max : ∀ (a b : ℕ) (_ : a = b) (hma : (m : ℝ≥0) ≤ (a : ℝ≥0))
        (hmb : (m : ℝ≥0) ≤ (b : ℝ≥0)) (w : unitBall n),
        hf.transitionMap hma w = hf.transitionMap hmb w := by
      rintro a b rfl hma hmb w; rfl
    have h1 : hf.transitionMap ht_τ ⟨z, hz_ball⟩ =
        hf.transitionMap (s := (m : ℝ≥0)) (t := (τ j : ℝ≥0)) (Nat.cast_le.mpr hm_τ)
          ⟨hf.transitionMap htm ⟨z, hz_ball⟩,
            hf.transitionMap_mem_unitBall htm ⟨z, hz_ball⟩⟩ :=
      htrans
    have h2 : hf.transitionMap (s := (m : ℝ≥0)) (t := (τ j : ℝ≥0)) (Nat.cast_le.mpr hm_τ)
          ⟨hf.transitionMap htm ⟨z, hz_ball⟩,
            hf.transitionMap_mem_unitBall htm ⟨z, hz_ball⟩⟩ =
        hf.transitionMap (s := (m : ℝ≥0)) (t := ((max m (τ j) : ℕ) : ℝ≥0))
          (Nat.cast_le.mpr (le_max_left m (τ j)))
          ⟨(hf.transitionMap htm).extend z, hvz_ball⟩ := by
      have hw : (⟨hf.transitionMap htm ⟨z, hz_ball⟩,
          hf.transitionMap_mem_unitBall htm ⟨z, hz_ball⟩⟩ : unitBall n) =
          ⟨(hf.transitionMap htm).extend z, hvz_ball⟩ :=
        Subtype.ext ((hf.transitionMap htm).extend_of_mem hz_ball).symm
      rw [hw]
      exact htrans_max (τ j) (max m (τ j)) hmax_eq.symm _ _ _
    exact h1.trans h2
  rw [hgt_eq, hlhs_eq]
  exact hj_unif ((hf.transitionMap htm).extend z) ⟨z, hz, rfl⟩

/-- **Graham–Kohr–Pfaltzgraff decomposition** for general Loewner chains: every Loewner chain
$(f_t)_{t \ge 0}$ factors as $f_t = \varphi \circ g_t$ for all $t \ge 0$, where
$\varphi \in U_0(\mathbb{C}^n)$ has $\varphi(\mathbb{C}^n) = R(f_t)$ and $(g_t)_{t \ge 0}$ is a
normal Loewner chain. -/
theorem exists_classU0_and_isNormalLoewnerChain_of_isLoewnerChain {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f) :
    ∃ (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
      (hφ : Differentiable ℂ φ) (g : ℝ≥0 → HolomorphicBallMap n),
      φ ∈ classU0 n ∧ IsNormalLoewnerChain g ∧
        Set.range φ = loewnerRange f ∧
        ∀ t : ℝ≥0, f t = HolomorphicBallMap.compEntire φ hφ (g t) := by
  classical
  obtain ⟨τ, hτ_mono, hg_lim⟩ := exists_tendsto_rescaled_transitionMap hf
  let g : ℝ≥0 → HolomorphicBallMap n := fun t ↦ Classical.choose (hg_lim t)
  have hg_tend : ∀ t : ℝ≥0, Filter.Tendsto (fun j ↦
      let m := τ j
      if htm : t ≤ (m : ℝ≥0) then
        Real.exp ((m : ℝ≥0) : ℝ) • hf.transitionMap htm
      else
        Real.exp (t : ℝ) • HolomorphicBallMap.id n) atTop (𝓝 (g t)) :=
    fun t ↦ Classical.choose_spec (hg_lim t)
  have hgt_loc : ∀ t : ℝ≥0, TendstoLocallyUniformlyOn
      (fun j ↦ (if htm : t ≤ ((τ j : ℝ≥0)) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
        else Real.exp (t : ℝ) • HolomorphicBallMap.id n).extend)
      (g t).extend atTop (unitBall n) := fun t ↦
    HolomorphicBallMap.tendsto_holomorphicBallMap_iff_tendstoLocallyUniformlyOn.mp (hg_tend t)
  have hlarge_t : ∀ t : ℝ≥0, ∀ᶠ j in atTop, t ≤ (τ j : ℝ≥0) := fun t ↦ by
    have htend : Tendsto τ atTop atTop := hτ_mono.tendsto_atTop
    filter_upwards [htend.eventually (eventually_ge_atTop (Nat.ceil (t : ℝ)))] with j hj
    rw [← NNReal.coe_le_coe]
    exact (Nat.le_ceil (t : ℝ)).trans (Nat.cast_le.mpr hj)
  have hg_origin : ∀ t : ℝ≥0, g t (originBall n) = 0 := fun t ↦ by
    have hev : (fun j ↦ (if htm : t ≤ (τ j : ℝ≥0) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
        else Real.exp (t : ℝ) • HolomorphicBallMap.id n) (originBall n)) =ᶠ[atTop]
        fun _ ↦ (0 : EuclideanSpace ℂ (Fin n)) := by
      filter_upwards [hlarge_t t] with j hj
      split_ifs
      rw [HolomorphicBallMap.smul_real_apply, hf.transitionMap_originBall hj, smul_zero]
    have htend0 : Tendsto (fun j ↦ (if htm : t ≤ (τ j : ℝ≥0) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
        else Real.exp (t : ℝ) • HolomorphicBallMap.id n) (originBall n))
        atTop (𝓝 (g t (originBall n))) :=
      ((HolomorphicBallMap.continuous_eval (originBall n)).tendsto (g t)).comp (hg_tend t)
    exact tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hg_d0 : ∀ t : ℝ≥0, (g t).differential 0 =
      (Real.exp (t : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := fun t ↦ by
    have hfd_tend := Complex.tendstoLocallyUniformlyOn_fderiv (isOpen_unitBall n)
      (Filter.Eventually.of_forall fun j ↦ (if htm : t ≤ (τ j : ℝ≥0) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
        else Real.exp (t : ℝ) • HolomorphicBallMap.id n).differentiableOn_extend')
      (hgt_loc t)
    have hfd_at0 := hfd_tend.tendsto_at (zero_mem_unitBall n)
    have hev_fd : (fun j ↦ fderiv ℂ (if htm : t ≤ (τ j : ℝ≥0) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
        else Real.exp (t : ℝ) • HolomorphicBallMap.id n).extend 0) =ᶠ[atTop]
        fun _ ↦ (Real.exp (t : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
      filter_upwards [hlarge_t t] with j hj
      split_ifs
      change (Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap hj).differential 0 = _
      rw [HolomorphicBallMap.differential_smul_real _ _ (zero_mem_unitBall n)]
      have hd0 : (hf.transitionMap hj).differential 0 =
          (hf.transitionMap hj).differential (originBall n) := rfl
      rw [hd0, hf.differential_transitionMap_originBall hj]
      ext v i
      simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
        Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        show ((τ j : ℝ≥0) : ℝ) + -(((τ j : ℝ≥0) : ℝ) - (t : ℝ)) = (t : ℝ) by ring]
    exact tendsto_nhds_unique hfd_at0 (tendsto_const_nhds.congr' (hev_fd.mono fun _ h ↦ h.symm))
  have hg_inj : ∀ t : ℝ≥0, Function.Injective (g t) := fun t ↦ by
    rw [← (g t).injOn_extend_iff_injective]
    have hdet0 : LinearMap.det (fderiv ℂ (g t).extend 0).toLinearMap ≠ 0 := by
      change LinearMap.det ((g t).differential 0).toLinearMap ≠ 0
      rw [hg_d0 t]
      have hid_eq : ((Real.exp (t : ℝ) : ℂ) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).toLinearMap =
          (Real.exp (t : ℝ) : ℂ) • LinearMap.id := by
        ext v i; simp
      rw [hid_eq, LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    have hpers := injOn_of_tendstoLocallyUniformlyOn_of_det_ne_zero (isOpen_unitBall n)
      (convex_unitBall n).isPreconnected
      (fun j ↦ by
        refine ⟨(if htm : t ≤ (τ j : ℝ≥0) then
          Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
          else Real.exp (t : ℝ) • HolomorphicBallMap.id n).differentiableOn_extend', ?_⟩
        split_ifs with htm
        · rw [HolomorphicBallMap.injOn_extend_iff_injective]
          intro z₁ z₂ heq
          rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply] at heq
          exact hf.injective_transitionMap htm (smul_right_injective _ (Real.exp_pos _).ne' heq)
        · rw [HolomorphicBallMap.injOn_extend_iff_injective]
          intro z₁ z₂ heq
          rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply] at heq
          exact Subtype.ext (smul_right_injective _ (Real.exp_pos _).ne' heq))
      (hgt_loc t) ⟨0, zero_mem_unitBall n, hdet0⟩
    exact hpers.2
  have hg_intertwine : ∀ {s t : ℝ≥0} (hst : s ≤ t) (z : unitBall n),
      g t ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩ = g s z := by
    intro s t hst z
    let w : unitBall n := ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩
    have hev_eq : (fun j ↦ (if h : t ≤ (τ j : ℝ≥0) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap h
        else Real.exp (t : ℝ) • HolomorphicBallMap.id n) w) =ᶠ[atTop]
        (fun j ↦ (if h : s ≤ (τ j : ℝ≥0) then
        Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap h
        else Real.exp (s : ℝ) • HolomorphicBallMap.id n) z) := by
      filter_upwards [hlarge_t t] with j ht_j
      have hs_j : s ≤ (τ j : ℝ≥0) := hst.trans ht_j
      split_ifs
      rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply]
      congr 1
      exact (hf.transitionMap_trans hst ht_j z).symm
    have hlhs := ((HolomorphicBallMap.continuous_eval w).tendsto (g t)).comp (hg_tend t)
    have hrhs := ((HolomorphicBallMap.continuous_eval z).tendsto (g s)).comp (hg_tend s)
    exact tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
  have hg_chain : IsLoewnerChain g := by
    refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro z₁ z₂ heq
        rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply] at heq
        exact hg_inj t (smul_right_injective _ (Real.exp_pos _).ne' heq)
      · rw [HolomorphicBallMap.smul_real_apply, hg_origin t, smul_zero]
      · rw [HolomorphicBallMap.differential_smul_real _ _ (zero_mem_unitBall n), hg_d0 t]
        ext v i
        simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
          Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
    · rintro _ ⟨z, rfl⟩
      exact ⟨⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩, hg_intertwine hst z⟩
  have hg_norm : IsNormalFamily (Set.range fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) • g t) := by
    refine isNormalFamily_of_forall_closedBall_bdd fun r hr ↦ ?_
    refine ⟨max r 0 / (1 - max r 0) ^ 2, ?_⟩
    rintro _ ⟨t, rfl⟩ z hz
    have hz_ball : z ∈ unitBall n :=
      mem_unitBall_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr)
    have hlim_z : Tendsto (fun j ↦ (Real.exp (-(t : ℝ)) •
        (if htm : t ≤ (τ j : ℝ≥0) then
          Real.exp ((τ j : ℝ≥0) : ℝ) • hf.transitionMap htm
          else Real.exp (t : ℝ) • HolomorphicBallMap.id n)) ⟨z, hz_ball⟩)
        atTop (𝓝 ((Real.exp (-(t : ℝ)) • g t).extend z)) := by
      rw [(Real.exp (-(t : ℝ)) • g t).extend_of_mem hz_ball, HolomorphicBallMap.smul_real_apply]
      exact (continuous_const_smul (Real.exp (-(t : ℝ)))).continuousAt.tendsto.comp
        (((HolomorphicBallMap.continuous_eval ⟨z, hz_ball⟩).tendsto (g t)).comp (hg_tend t))
    refine le_of_tendsto hlim_z.norm ?_
    filter_upwards [hlarge_t t] with j ht_j
    rw [HolomorphicBallMap.smul_real_apply]
    split_ifs
    rw [HolomorphicBallMap.smul_real_apply, smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hpf := hf.pfaltzgraff_distortion_transitionMap ht_j ⟨z, hz_ball⟩
    have h1_lt : ‖hf.transitionMap ht_j ⟨z, hz_ball⟩‖ < 1 :=
      mem_unitBall_iff.mp (hf.transitionMap_mem_unitBall ht_j ⟨z, hz_ball⟩)
    have h1_nn : 0 ≤ ‖hf.transitionMap ht_j ⟨z, hz_ball⟩‖ := norm_nonneg _
    have h1_le : ‖hf.transitionMap ht_j ⟨z, hz_ball⟩‖ ≤
        ‖hf.transitionMap ht_j ⟨z, hz_ball⟩‖ /
          (1 - ‖hf.transitionMap ht_j ⟨z, hz_ball⟩‖) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr h1_lt))]
      exact mul_le_of_le_one_right h1_nn (by nlinarith)
    have hz_le_max : ‖z‖ ≤ max r 0 := (mem_closedBall_zero_iff.mp hz).trans (le_max_left r 0)
    have hK_mono : ‖z‖ / (1 - ‖z‖) ^ 2 ≤ max r 0 / (1 - max r 0) ^ 2 :=
      koebeKernel_mono (norm_nonneg z) hz_le_max (max_lt hr zero_lt_one)
    calc (Real.exp (-(t : ℝ)) * Real.exp ((τ j : ℝ≥0) : ℝ)) *
            ‖hf.transitionMap ht_j ⟨z, hz_ball⟩‖
        ≤ (Real.exp (-(t : ℝ)) * Real.exp ((τ j : ℝ≥0) : ℝ)) *
            (Real.exp (-(((τ j : ℝ≥0) : ℝ) - (t : ℝ))) * (‖z‖ / (1 - ‖z‖) ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1_le.trans hpf) (by positivity)
      _ = (Real.exp (-(t : ℝ)) * Real.exp ((τ j : ℝ≥0) : ℝ) *
            Real.exp (-(((τ j : ℝ≥0) : ℝ) - (t : ℝ)))) * (‖z‖ / (1 - ‖z‖) ^ 2) := by ring
      _ = 1 * (‖z‖ / (1 - ‖z‖) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add,
            show -(t : ℝ) + ((τ j : ℝ≥0) : ℝ) + -(((τ j : ℝ≥0) : ℝ) - (t : ℝ)) = 0 by ring,
            Real.exp_zero]
      _ ≤ max r 0 / (1 - max r 0) ^ 2 := by linarith
  have hg_normal : IsNormalLoewnerChain g := ⟨hg_chain, hg_norm⟩
  have hg_univ : loewnerRange g = Set.univ :=
    loewnerRange_eq_univ_of_isNormalLoewnerChain hg_normal
  have hg_trans_eq : ∀ {s t : ℝ≥0} (hst : s ≤ t) (z : unitBall n),
      hg_chain.transitionMap hst z = hf.transitionMap hst z := fun {s t} hst z ↦
    (hg_chain.transitionMap_eq_iff hst
      (w := ⟨hf.transitionMap hst z, hf.transitionMap_mem_unitBall hst z⟩)).mpr
      (hg_intertwine hst z).symm
  have hwell_def : ∀ {s t : ℝ≥0} {z₁ z₂ : unitBall n}, g s z₁ = g t z₂ → f s z₁ = f t z₂ := by
    intro s t z₁ z₂ heq
    rcases le_total s t with hst | hts
    · have h1 : hg_chain.transitionMap hst z₁ = z₂.1 :=
        (hg_chain.transitionMap_eq_iff hst).mpr heq
      rw [hg_trans_eq hst z₁] at h1
      exact (hf.transitionMap_eq_iff hst).mp h1
    · have h1 : hg_chain.transitionMap hts z₂ = z₁.1 :=
        (hg_chain.transitionMap_eq_iff hts).mpr heq.symm
      rw [hg_trans_eq hts z₂] at h1
      exact ((hf.transitionMap_eq_iff hts).mp h1).symm
  let chooseTime : EuclideanSpace ℂ (Fin n) → ℝ≥0 := fun w ↦
    Classical.choose (mem_loewnerRange_iff.mp (hg_univ ▸ Set.mem_univ w))
  have hchooseTime_spec : ∀ w, w ∈ Set.range (g (chooseTime w)) := fun w ↦
    Classical.choose_spec (mem_loewnerRange_iff.mp (hg_univ ▸ Set.mem_univ w))
  let φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun w ↦
    f (chooseTime w) ⟨invExtendOfInj (g (chooseTime w)) w, by
      obtain ⟨z, hz⟩ := hchooseTime_spec w
      have hinv : invExtendOfInj (g (chooseTime w)) w = z.1 :=
        (congrArg (invExtendOfInj (g (chooseTime w))) hz.symm).trans
          (invExtendOfInj_apply_self (hg_inj (chooseTime w)) z)
      rw [hinv]
      exact z.2⟩
  have hφ_on_slice : ∀ (t : ℝ≥0) (z : unitBall n), φ (g t z) = f t z := fun t z ↦ by
    obtain ⟨z₀, hz₀⟩ := hchooseTime_spec (g t z)
    have hinv : invExtendOfInj (g (chooseTime (g t z))) (g t z) = z₀.1 :=
      (congrArg (invExtendOfInj (g (chooseTime (g t z)))) hz₀.symm).trans
        (invExtendOfInj_apply_self (hg_inj (chooseTime (g t z))) z₀)
    exact (congrArg (f (chooseTime (g t z))) (Subtype.ext hinv)).trans (hwell_def hz₀)
  have hφ_extend_on :
      ∀ t : ℝ≥0, EqOn φ ((f t).extend ∘ invExtendOfInj (g t)) (Set.range (g t)) := by
    rintro t _ ⟨z, rfl⟩
    rw [Function.comp_apply, invExtendOfInj_apply_self (hg_inj t), (f t).extend_coe z]
    exact hφ_on_slice t z
  have hφ_diff : Differentiable ℂ φ := by
    rw [← differentiableOn_univ]
    intro w _
    let t := chooseTime w
    have hw_in : w ∈ Set.range (g t) := hchooseTime_spec w
    have hopen : IsOpen (Set.range (g t)) := hg_chain.isOpen_range t
    have hmaps : MapsTo (invExtendOfInj (g t)) (Set.range (g t)) (unitBall n) := by
      rintro _ ⟨z, rfl⟩
      rw [invExtendOfInj_apply_self (hg_inj t)]
      exact z.2
    have hdiff_on : DifferentiableOn ℂ ((f t).extend ∘ invExtendOfInj (g t)) (Set.range (g t)) :=
      (f t).differentiableOn_extend'.comp (invExtendOfInj_differentiableOn (hg_inj t)) hmaps
    have hev_nhds : φ =ᶠ[𝓝 w] ((f t).extend ∘ invExtendOfInj (g t)) := by
      filter_upwards [hopen.mem_nhds hw_in] with y hy
      exact hφ_extend_on t hy
    exact ((hdiff_on.differentiableAt (hopen.mem_nhds hw_in)).congr_of_eventuallyEq
      hev_nhds).differentiableWithinAt
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ heq
    obtain ⟨t₁, z₁, hz₁⟩ := mem_loewnerRange_iff.mp (hg_univ ▸ Set.mem_univ w₁)
    obtain ⟨t₂, z₂, hz₂⟩ := mem_loewnerRange_iff.mp (hg_univ ▸ Set.mem_univ w₂)
    rw [← hz₁, ← hz₂, hφ_on_slice t₁ z₁, hφ_on_slice t₂ z₂] at heq
    rw [← hz₁, ← hz₂]
    rcases le_total t₁ t₂ with h12 | h21
    · have h1 : hf.transitionMap h12 z₁ = z₂.1 := (hf.transitionMap_eq_iff h12).mpr heq
      rw [← hg_trans_eq h12 z₁] at h1
      exact (hg_chain.transitionMap_eq_iff h12).mp h1
    · have h1 : hf.transitionMap h21 z₂ = z₁.1 := (hf.transitionMap_eq_iff h21).mpr heq.symm
      rw [← hg_trans_eq h21 z₂] at h1
      exact ((hg_chain.transitionMap_eq_iff h21).mp h1).symm
  have hφ_0 : φ 0 = 0 := by
    calc φ 0 = φ (g 0 (originBall n)) := by rw [hg_origin 0]
      _ = f 0 (originBall n) := hφ_on_slice 0 (originBall n)
      _ = 0 := hf.apply_originBall 0
  have hφ_d0 : fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
    have hev_comp : (f 0).extend =ᶠ[𝓝 (0 : EuclideanSpace ℂ (Fin n))] (φ ∘ (g 0).extend) := by
      filter_upwards [(isOpen_unitBall n).mem_nhds (zero_mem_unitBall n)] with z hz
      simp only [Function.comp_apply, (g 0).extend_of_mem hz, (f 0).extend_of_mem hz]
      exact (hφ_on_slice 0 ⟨z, hz⟩).symm
    have hg0_val : (g 0).extend 0 = 0 := by
      rw [(g 0).extend_of_mem (zero_mem_unitBall n)]; exact hg_origin 0
    have hcomp : HasFDerivAt (φ ∘ (g 0).extend)
        ((fderiv ℂ φ ((g 0).extend 0)).comp ((g 0).differential 0)) 0 :=
      (hφ_diff ((g 0).extend 0)).hasFDerivAt.comp 0
        ((g 0).hasFDerivAt_extend (zero_mem_unitBall n))
    have heq_fd : (fderiv ℂ φ ((g 0).extend 0)).comp ((g 0).differential 0) =
        (f 0).differential 0 :=
      (hcomp.congr_of_eventuallyEq hev_comp).unique
        ((f 0).hasFDerivAt_extend (zero_mem_unitBall n))
    rw [hg0_val, hg_d0 0, hf.differential_zero 0, NNReal.coe_zero, Real.exp_zero,
      Complex.ofReal_one, one_smul, ContinuousLinearMap.comp_id] at heq_fd
    exact heq_fd
  have hφ_range : Set.range φ = loewnerRange f := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨t, z, rfl⟩ := mem_loewnerRange_iff.mp (hg_univ ▸ Set.mem_univ w)
      rw [hφ_on_slice t z]
      exact mem_loewnerRange_iff.mpr ⟨t, z, rfl⟩
    · intro hy
      obtain ⟨t, z, rfl⟩ := mem_loewnerRange_iff.mp hy
      exact ⟨g t z, hφ_on_slice t z⟩
  refine ⟨φ, hφ_diff, g, ⟨hφ_diff, hφ_inj, hφ_0, hφ_d0⟩, hg_normal, hφ_range, fun t ↦ ?_⟩
  exact HolomorphicBallMap.ext fun z ↦ by
    rw [HolomorphicBallMap.compEntire_apply, hφ_on_slice t z]

/-- Post-composition decomposition of the Loewner-embeddable class:
$S^1(\mathbb{B}^n) = U_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$. -/
theorem classS1_eq_entireCompSet_classU0_classS0 (n : ℕ) :
    classS1 n = entireCompSet (classU0 n) (classS0 n) := by
  ext f₀
  constructor
  · rintro ⟨hf₀_S, f, hf_chain, rfl⟩
    obtain ⟨φ, hφ_diff, g, hφ_U0, hg_normal, -, hfac⟩ :=
      exists_classU0_and_isNormalLoewnerChain_of_isLoewnerChain hf_chain
    have hg0_S0 : g 0 ∈ classS0 n :=
      ⟨hg_normal.1.zero_mem_classS, g, hg_normal, rfl⟩
    refine ⟨φ, hφ_U0, g 0, hg0_S0, fun z ↦ ?_⟩
    rw [hfac 0, HolomorphicBallMap.compEntire_apply]
  · rintro ⟨φ, hφ_U0, g₀, ⟨hg₀_S, g, hg_normal, rfl⟩, heq⟩
    have hφ_diff : Differentiable ℂ φ := hφ_U0.1
    have hf₀_eq : f₀ = HolomorphicBallMap.compEntire φ hφ_diff (g 0) :=
      eq_compEntire_of_forall_apply_eq hφ_diff heq
    let f : ℝ≥0 → HolomorphicBallMap n := fun t ↦ HolomorphicBallMap.compEntire φ hφ_diff (g t)
    have hf_chain : IsLoewnerChain f := by
      refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro z₁ z₂ h12
          rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply] at h12
          have h12' := smul_right_injective _ (Real.exp_pos _).ne' h12
          dsimp only [f] at h12'
          rw [HolomorphicBallMap.compEntire_apply, HolomorphicBallMap.compEntire_apply] at h12'
          exact hg_normal.1.injective t (hφ_U0.2.1 h12')
        · rw [HolomorphicBallMap.smul_real_apply]
          simp only [f, HolomorphicBallMap.compEntire_apply, hg_normal.1.apply_originBall t,
            hφ_U0.2.2.1, smul_zero]
        · rw [HolomorphicBallMap.differential_smul_real _ _ (zero_mem_unitBall n)]
          dsimp only [f]
          rw [HolomorphicBallMap.differential_compEntire φ hφ_diff (g t) (zero_mem_unitBall n)]
          change ((Real.exp (-(t : ℝ)) : ℝ) •
              ((fderiv ℂ φ (g t (originBall n))).comp ((g t).differential 0))) =
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
          rw [hg_normal.1.apply_originBall t, hφ_U0.2.2.2, ContinuousLinearMap.id_comp,
            hg_normal.1.differential_zero t]
          ext v i
          simp only [smul_apply, ContinuousLinearMap.id_apply,
            PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            Complex.ofReal_one, one_mul]
      · rintro _ ⟨z, rfl⟩
        obtain ⟨w, hw⟩ := hg_normal.1.2 hst ⟨z, rfl⟩
        exact ⟨w, by simp only [f, HolomorphicBallMap.compEntire_apply, hw]⟩
    refine ⟨?_, f, hf_chain, hf₀_eq.symm⟩
    have h0 := hf_chain.zero_mem_classS
    rw [hf₀_eq]; exact h0

/-- **Characterization of mappings embedding into a Loewner chain with range $\mathbb{C}^n$**:
$f_0 \in H(\mathbb{B}^n)$ embeds into a Loewner chain with Loewner range $\mathbb{C}^n$ if and
only if $f_0 \in A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$. -/
theorem exists_isLoewnerChain_loewnerRange_eq_univ_iff {n : ℕ}
    {f₀ : HolomorphicBallMap n} :
    (∃ f : ℝ≥0 → HolomorphicBallMap n,
        EmbedsIntoLoewnerChain f₀ f ∧ loewnerRange f = Set.univ) ↔
      f₀ ∈ entireCompSet (classA0 n) (classS0 n) := by
  constructor
  · rintro ⟨f, ⟨hf_chain, rfl⟩, hrange⟩
    obtain ⟨φ, hφ_diff, g, hφ_U0, hg_normal, hφ_range, hfac⟩ :=
      exists_classU0_and_isNormalLoewnerChain_of_isLoewnerChain hf_chain
    have hφ_surj : Function.Surjective φ :=
      Set.range_eq_univ.mp (hφ_range.trans hrange)
    have hg0_S0 : g 0 ∈ classS0 n := ⟨hg_normal.1.zero_mem_classS, g, hg_normal, rfl⟩
    refine ⟨φ, ⟨hφ_U0, hφ_surj⟩, g 0, hg0_S0, fun z ↦ ?_⟩
    rw [hfac 0, HolomorphicBallMap.compEntire_apply]
  · rintro ⟨φ, hφ_A0, g₀, ⟨hg₀_S, g, hg_normal, rfl⟩, heq⟩
    have hφ_diff : Differentiable ℂ φ := hφ_A0.1.1
    have hf₀_eq : f₀ = HolomorphicBallMap.compEntire φ hφ_diff (g 0) :=
      eq_compEntire_of_forall_apply_eq hφ_diff heq
    let f : ℝ≥0 → HolomorphicBallMap n := fun t ↦ HolomorphicBallMap.compEntire φ hφ_diff (g t)
    have hf_chain : IsLoewnerChain f := by
      refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro z₁ z₂ h12
          rw [HolomorphicBallMap.smul_real_apply, HolomorphicBallMap.smul_real_apply] at h12
          have h12' := smul_right_injective _ (Real.exp_pos _).ne' h12
          dsimp only [f] at h12'
          rw [HolomorphicBallMap.compEntire_apply, HolomorphicBallMap.compEntire_apply] at h12'
          exact hg_normal.1.injective t (hφ_A0.1.2.1 h12')
        · rw [HolomorphicBallMap.smul_real_apply]
          simp only [f, HolomorphicBallMap.compEntire_apply, hg_normal.1.apply_originBall t,
            hφ_A0.1.2.2.1, smul_zero]
        · rw [HolomorphicBallMap.differential_smul_real _ _ (zero_mem_unitBall n)]
          dsimp only [f]
          rw [HolomorphicBallMap.differential_compEntire φ hφ_diff (g t) (zero_mem_unitBall n)]
          change ((Real.exp (-(t : ℝ)) : ℝ) •
              ((fderiv ℂ φ (g t (originBall n))).comp ((g t).differential 0))) =
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))
          rw [hg_normal.1.apply_originBall t, hφ_A0.1.2.2.2, ContinuousLinearMap.id_comp,
            hg_normal.1.differential_zero t]
          ext v i
          simp only [smul_apply, ContinuousLinearMap.id_apply,
            PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
            Complex.ofReal_one, one_mul]
      · rintro _ ⟨z, rfl⟩
        obtain ⟨w, hw⟩ := hg_normal.1.2 hst ⟨z, rfl⟩
        exact ⟨w, by simp only [f, HolomorphicBallMap.compEntire_apply, hw]⟩
    have hf_range : loewnerRange f = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro y
      obtain ⟨w, rfl⟩ := hφ_A0.2 y
      have hw_g := loewnerRange_eq_univ_of_isNormalLoewnerChain hg_normal ▸ Set.mem_univ w
      obtain ⟨t, z, rfl⟩ := mem_loewnerRange_iff.mp hw_g
      exact mem_loewnerRange_iff.mpr ⟨t, z, by simp [f]⟩
    exact ⟨f, ⟨hf_chain, hf₀_eq.symm⟩, hf_range⟩

/-- Equivalence between the inclusion
$S_R(\mathbb{B}^n) \subseteq U_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$ and every mapping in
$S_R(\mathbb{B}^n)$ embedding into some Loewner chain. -/
theorem classSR_subset_entireCompSet_classU0_classS0_iff (n : ℕ) :
    classSR n ⊆ entireCompSet (classU0 n) (classS0 n) ↔
      ∀ f₀ ∈ classSR n, ∃ f : ℝ≥0 → HolomorphicBallMap n, EmbedsIntoLoewnerChain f₀ f := by
  rw [← classS1_eq_entireCompSet_classU0_classS0 n]
  constructor
  · intro hsub f₀ hf₀
    obtain ⟨_, f, hf_chain, hf0⟩ := mem_classS1_iff.mp (hsub hf₀)
    exact ⟨f, hf_chain, hf0⟩
  · intro h f₀ hf₀
    obtain ⟨f, hf_chain, hf0⟩ := h f₀ hf₀
    exact mem_classS1_iff.mpr ⟨classSR_subset_classS n hf₀, f, hf_chain, hf0⟩

/-! ### 2. Runge Images and Loewner Chains with Range $\mathbb{C}^n$ -/

private lemma isOpen_union_chain_compact_subset {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f)
    (hrange : loewnerRange f = Set.univ) {K : Set (EuclideanSpace ℂ (Fin n))}
    (hK : IsCompact K) :
    ∃ t : ℝ≥0, K ⊆ Set.range (f t) := by
  have hcov : K ⊆ ⋃ t : ℝ≥0, Set.range (f t) := by
    rw [← loewnerRange_def f, hrange]; exact Set.subset_univ K
  obtain ⟨I, hI_cov⟩ := hK.elim_finite_subcover (fun t : ℝ≥0 ↦ Set.range (f t))
    (fun t ↦ hf.isOpen_range t) hcov
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · refine ⟨0, fun w hw ↦ ?_⟩
    have := hI_cov hw
    simp at this
  let T : ℝ≥0 := I.sup' hI_ne _root_.id
  refine ⟨T, fun w hw ↦ ?_⟩
  obtain ⟨t, htI, hwt⟩ := Set.mem_iUnion₂.mp (hI_cov hw)
  exact hf.2 (Finset.le_sup' _root_.id htI) hwt

private lemma ball_subset_image_of_norm_sub_le {n : ℕ} {r₂ r₃ : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_lt_r₃ : r₂ < r₃) (hr₃_lt : r₃ < 1)
    {v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hv : DifferentiableOn ℂ v (unitBall n))
    (hinj : Set.InjOn v (unitBall n))
    (hv0 : v 0 = 0)
    (hsub : ∀ z ∈ closedBall 0 r₃, ‖v z - z‖ ≤ (r₃ - r₂) / 2) :
    ball 0 r₂ ⊆ v '' ball 0 r₃ := by
  have hr₃_pos : 0 < r₃ := hr₂_pos.trans hr₂_lt_r₃
  let S : Set (EuclideanSpace ℂ (Fin n)) := closedBall 0 r₂
  let U : Set (EuclideanSpace ℂ (Fin n)) := v '' ball 0 r₃
  let C : Set (EuclideanSpace ℂ (Fin n)) := v '' closedBall 0 r₃
  let V : Set (EuclideanSpace ℂ (Fin n)) := Cᶜ
  have hball_sub : ball (0 : EuclideanSpace ℂ (Fin n)) r₃ ⊆ unitBall n :=
    ball_subset_ball hr₃_lt.le
  have hcb_sub : closedBall (0 : EuclideanSpace ℂ (Fin n)) r₃ ⊆ unitBall n :=
    closedBall_subset_ball hr₃_lt
  have hU_open : IsOpen U :=
    isOpen_image_of_injOn isOpen_ball (hv.mono hball_sub) (hinj.mono hball_sub)
  have hC_cpt : IsCompact C :=
    (isCompact_closedBall 0 r₃).image_of_continuousOn (hv.continuousOn.mono hcb_sub)
  have hV_open : IsOpen V := hC_cpt.isClosed.isOpen_compl
  have hS_cov : S ⊆ U ∪ V := by
    intro y hy
    by_cases hyV : y ∈ V
    · exact Or.inr hyV
    · refine Or.inl ?_
      have hyC : y ∈ C := not_not.mp hyV
      obtain ⟨z, hz_cb, rfl⟩ := hyC
      refine ⟨z, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      by_contra hge
      push Not at hge
      have h1 : ‖v z‖ ≤ r₂ := mem_closedBall_zero_iff.mp hy
      have h2 : ‖v z - z‖ ≤ (r₃ - r₂) / 2 := hsub z hz_cb
      have htri : ‖z‖ ≤ ‖v z - z‖ + ‖v z‖ := by
        calc ‖z‖ = ‖(z - v z) + v z‖ := by abel_nf
          _ ≤ ‖z - v z‖ + ‖v z‖ := norm_add_le _ _
          _ = ‖v z - z‖ + ‖v z‖ := by rw [norm_sub_rev]
      linarith
  have hUV_disj : U ∩ V = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨z, hz, rfl⟩, hyV⟩
    exact hyV ⟨z, ball_subset_closedBall hz, rfl⟩
  have hS_U_ne : (S ∩ U).Nonempty :=
    ⟨0, mem_closedBall_self hr₂_pos.le, 0, mem_ball_self hr₃_pos, hv0⟩
  have hS_sub_U : S ⊆ U := by
    intro y hy
    by_contra hyU
    have hyV : y ∈ V := (hS_cov hy).resolve_left hyU
    have hSV_ne : (S ∩ V).Nonempty := ⟨y, hy, hyV⟩
    obtain ⟨x, -, hxUV⟩ :=
      (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) r₂).isPreconnected U V hU_open hV_open
        hS_cov hS_U_ne hSV_ne
    rw [hUV_disj] at hxUV
    exact hxUV
  exact ball_subset_closedBall.trans hS_sub_U

private lemma differentiable_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ
      (fun u : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.eval (WithLp.ofLp u) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.eval_C]
  | add p q hp hq =>
    simp only [MvPolynomial.eval_add]
    exact fun u ↦ (hp u).add (hq u)
  | mul_X p i hp =>
    have hxi : Differentiable ℂ (fun u : EuclideanSpace ℂ (Fin n) ↦ (WithLp.ofLp u) i) :=
      (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact fun u ↦ (hp u).mul (hxi u)

private lemma one_step_holomorphic_propagation {n : ℕ} {r₁ r₂ r₃ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_lt_r₂ : r₁ < r₂) (hr₂_lt_r₃ : r₂ < r₃) (hr₃_lt : r₃ < 1)
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f)
    {K : Set (EuclideanSpace ℂ (Fin n))}
    (hK_pre : ∀ s : ℝ≥0, ∀ w ∈ K, w ∈ Set.range (f s) ∧ ‖invExtendOfInj (f s) w‖ ≤ r₁)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hstep : r₃ * Real.sqrt (6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) / (1 - r₃)) ≤
      (r₃ - r₂) / 2)
    {g : EuclideanSpace ℂ (Fin n) → ℂ} (hg : DifferentiableOn ℂ g (Set.range (f s)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : EuclideanSpace ℂ (Fin n) → ℂ,
      DifferentiableOn ℂ G (Set.range (f t)) ∧ ∀ w ∈ K, ‖G w - g w‖ < δ := by
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans hr₁_lt_r₂
  have hr₂_lt : r₂ < 1 := hr₂_lt_r₃.trans hr₃_lt
  let v := hf.transitionMap hst
  have hv_inj : Set.InjOn v.extend (unitBall n) :=
    v.injOn_extend_iff_injective.mpr (hf.injective_transitionMap hst)
  have hv0 : v.extend 0 = 0 := by
    rw [v.extend_of_mem (zero_mem_unitBall n)]; exact hf.transitionMap_originBall hst
  have hv_sub : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r₃,
      ‖v.extend z - z‖ ≤ (r₃ - r₂) / 2 := by
    intro z hz
    have hz_le : ‖z‖ ≤ r₃ := mem_closedBall_zero_iff.mp hz
    have hz_ball : z ∈ unitBall n := mem_unitBall_iff.mpr (hz_le.trans_lt hr₃_lt)
    rw [v.extend_of_mem hz_ball]
    have h1 := hf.norm_transitionMap_sub_le hst ⟨z, hz_ball⟩
    have ha_nn : 0 ≤ 6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) := by
      have hexp_le : Real.exp (-((t : ℝ) - (s : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [NNReal.coe_le_coe.mpr hst])
      linarith
    have hdiv_le :
        6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) / (1 - ‖z‖) ≤
          6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) / (1 - r₃) :=
      div_le_div_of_nonneg_left ha_nn (sub_pos.mpr hr₃_lt) (by linarith)
    have hmul_le :
        ‖z‖ * Real.sqrt (6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) / (1 - ‖z‖)) ≤
          r₃ * Real.sqrt (6 * (1 - Real.exp (-((t : ℝ) - (s : ℝ)))) / (1 - r₃)) :=
      mul_le_mul hz_le (Real.sqrt_le_sqrt hdiv_le) (Real.sqrt_nonneg _)
        (hr₂_pos.trans hr₂_lt_r₃).le
    exact (h1.trans hmul_le).trans hstep
  have hcov : ball 0 r₂ ⊆ v.extend '' ball 0 r₃ :=
    ball_subset_image_of_norm_sub_le hr₂_pos hr₂_lt_r₃ hr₃_lt
      v.differentiableOn_extend' hv_inj hv0 hv_sub
  have hmaps : MapsTo (f t).extend (ball 0 r₂) (Set.range (f s)) := by
    intro u hu
    obtain ⟨z, hz_r₃, rfl⟩ := hcov hu
    have hz_ball : z ∈ unitBall n := ball_subset_ball hr₃_lt.le hz_r₃
    have hvz_ball : v ⟨z, hz_ball⟩ ∈ unitBall n := hf.transitionMap_mem_unitBall hst ⟨z, hz_ball⟩
    rw [v.extend_of_mem hz_ball, (f t).extend_of_mem hvz_ball]
    exact ⟨⟨z, hz_ball⟩, (hf.apply_transitionMap hst ⟨z, hz_ball⟩).symm⟩
  have hg_comp : DifferentiableOn ℂ (g ∘ (f t).extend) (ball 0 r₂) :=
    hg.comp ((f t).differentiableOn_extend'.mono (ball_subset_ball hr₂_lt.le)) hmaps
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_approx_on_closedBall hr₁_pos hr₁_lt_r₂ hg_comp hδ
  let G : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun w ↦ MvPolynomial.eval (WithLp.ofLp (invExtendOfInj (f t) w)) Q
  have hG_diff : DifferentiableOn ℂ G (Set.range (f t)) :=
    (differentiable_eval_mvPolynomial Q).comp_differentiableOn
      (invExtendOfInj_differentiableOn (hf.injective t))
  refine ⟨G, hG_diff, fun w hw ↦ ?_⟩
  obtain ⟨⟨zt, rfl⟩, hnorm_le⟩ := hK_pre t w hw
  have hu_eq : invExtendOfInj (f t) (f t zt) = zt.1 :=
    invExtendOfInj_apply_self (hf.injective t) zt
  have hu_cb : zt.1 ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r₁ := by
    rw [mem_closedBall_zero_iff, ← hu_eq]; exact hnorm_le
  have hft_ext : (f t).extend zt.1 = f t zt := (f t).extend_coe zt
  simpa only [G, hu_eq, Function.comp_apply, hft_ext] using hQ zt.1 hu_cb

/-- **Runge property for Loewner chains with range $\mathbb{C}^n$**: if $(f_t)_{t \ge 0}$ is a
Loewner chain with $\bigcup_{t \ge 0} f_t(\mathbb{B}^n) = \mathbb{C}^n$, then $f_0 \in
S_R(\mathbb{B}^n)$. -/
theorem mem_classSR_of_isLoewnerChain_of_loewnerRange_eq_univ {n : ℕ}
    {f : ℝ≥0 → HolomorphicBallMap n} (hf : IsLoewnerChain f)
    (hrange : loewnerRange f = Set.univ) :
    f 0 ∈ classSR n := by
  refine ⟨hf.zero_mem_classS, hf.isOpen_range 0, ⟨f 0 (originBall n), originBall n, rfl⟩,
    ?_, fun h hh K hK_sub hK_cpt ε hε ↦ ?_⟩
  · rw [(f 0).range_eq_image_extend]
    exact IsPreconnected.image (convex_unitBall n).isPreconnected _
      (f 0).differentiableOn_extend'.continuousOn
  · let K₀ : Set (EuclideanSpace ℂ (Fin n)) := invExtendOfInj (f 0) '' K
    have hK₀_sub : K₀ ⊆ unitBall n := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, rfl⟩ := hK_sub hw
      rw [invExtendOfInj_apply_self (hf.injective 0)]
      exact z.2
    have hK₀_cpt : IsCompact K₀ :=
      hK_cpt.image_of_continuousOn
        ((invExtendOfInj_differentiableOn (hf.injective 0)).continuousOn.mono hK_sub)
    obtain ⟨r₀, hr₀_pos, hr₀_lt, hK₀_cb⟩ :
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ K₀ ⊆ closedBall (0 : EuclideanSpace ℂ (Fin n)) r₀ := by
      rcases K₀.eq_empty_or_nonempty with hK₀_emp | hK₀_ne
      · refine ⟨1 / 2, by norm_num, by norm_num, fun z hz ↦ ?_⟩
        rw [hK₀_emp] at hz; exact hz.elim
      · obtain ⟨z₀, hz₀, hmax⟩ := hK₀_cpt.exists_isMaxOn hK₀_ne continuous_norm.continuousOn
        have hz₀_lt : ‖z₀‖ < 1 := mem_unitBall_iff.mp (hK₀_sub hz₀)
        let r₀ : ℝ := max (‖z₀‖) (1 / 2)
        refine ⟨r₀, by positivity, max_lt hz₀_lt (by norm_num), fun z hz ↦ ?_⟩
        rw [mem_closedBall_zero_iff]
        exact (hmax hz).trans (le_max_left _ _)
    let r₁ : ℝ := r₀
    let r₂ : ℝ := (2 * r₀ + 1) / 3
    let r₃ : ℝ := (r₀ + 2) / 3
    let η : ℝ := (r₃ - r₂) / 2
    have hr₁_pos : 0 < r₁ := hr₀_pos
    have hr₁_lt_r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
    have hr₂_lt_r₃ : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
    have hr₃_lt : r₃ < 1 := by dsimp [r₃]; linarith
    have hr₃_pos : 0 < r₃ := (hr₁_pos.trans hr₁_lt_r₂).trans hr₂_lt_r₃
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hK_pre :
        ∀ s : ℝ≥0, ∀ w ∈ K, w ∈ Set.range (f s) ∧ ‖invExtendOfInj (f s) w‖ ≤ r₁ := by
      intro s w hw
      have h0s : (0 : ℝ≥0) ≤ s := zero_le
      refine ⟨hf.2 h0s (hK_sub hw), ?_⟩
      obtain ⟨z₀, rfl⟩ := hK_sub hw
      have hz₀_mem : z₀.1 ∈ K₀ := by
        rw [← invExtendOfInj_apply_self (hf.injective 0) z₀]
        exact ⟨f 0 z₀, hw, rfl⟩
      have hz₀_le : ‖z₀.1‖ ≤ r₁ := mem_closedBall_zero_iff.mp (hK₀_cb hz₀_mem)
      rw [← transitionMap_eq_invExtendOfInj hf h0s z₀]
      exact (hf.norm_transitionMap_le h0s z₀).trans hz₀_le
    obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin n))
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
    have hK_cbR : K ⊆ closedBall 0 R :=
      hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
    obtain ⟨T, hT_cov⟩ :=
      isOpen_union_chain_compact_subset hf hrange (isCompact_closedBall 0 (R + 1))
    let N : ℕ := Nat.ceil (6 * r₃ ^ 2 * (T : ℝ) / ((1 - r₃) * η ^ 2)) + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let Δ : ℝ := (T : ℝ) / (N : ℝ)
    have hΔ_nn : 0 ≤ Δ := div_nonneg T.2 hN_pos.le
    have hΔ_step :
        r₃ * Real.sqrt (6 * (1 - Real.exp (-Δ)) / (1 - r₃)) ≤ η := by
      have h1_r₃ : 0 < 1 - r₃ := sub_pos.mpr hr₃_lt
      have hexp_sub_nn : 0 ≤ 1 - Real.exp (-Δ) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hexp_sub_le : 1 - Real.exp (-Δ) ≤ Δ := by
        linarith [Real.add_one_le_exp (-Δ)]
      have hN_ge : 6 * r₃ ^ 2 * (T : ℝ) / ((1 - r₃) * η ^ 2) ≤ (N : ℝ) := by
        have hceil := Nat.le_ceil (6 * r₃ ^ 2 * (T : ℝ) / ((1 - r₃) * η ^ 2))
        dsimp [N]
        push_cast
        linarith
      have hmul_le : 6 * r₃ ^ 2 * (T : ℝ) ≤ (N : ℝ) * ((1 - r₃) * η ^ 2) :=
        (div_le_iff₀ (mul_pos h1_r₃ (sq_pos_of_pos hη_pos))).mp hN_ge
      have hΔ_sq_le : r₃ ^ 2 * (6 * Δ / (1 - r₃)) ≤ η ^ 2 := by
        dsimp [Δ]
        have heq : r₃ ^ 2 * (6 * ((T : ℝ) / (N : ℝ)) / (1 - r₃)) =
            6 * r₃ ^ 2 * (T : ℝ) / ((N : ℝ) * (1 - r₃)) := by
          field_simp [hN_pos.ne', h1_r₃.ne']
        rw [heq, div_le_iff₀ (mul_pos hN_pos h1_r₃)]
        linarith
      have hsq_le :
          (r₃ * Real.sqrt (6 * (1 - Real.exp (-Δ)) / (1 - r₃))) ^ 2 ≤ η ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) h1_r₃.le)]
        have h1 : 6 * (1 - Real.exp (-Δ)) / (1 - r₃) ≤ 6 * Δ / (1 - r₃) :=
          div_le_div_of_nonneg_right (by linarith) h1_r₃.le
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg r₃)).trans hΔ_sq_le
      exact (sq_le_sq₀ (by positivity) hη_pos.le).mp hsq_le
    let τ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * Δ, by positivity⟩
    have hτ0 : τ 0 = 0 := Subtype.ext (by simp [τ])
    have hτN : τ N = T := Subtype.ext (mul_div_cancel₀ (T : ℝ) hN_pos.ne')
    have hτ_mono : ∀ k : ℕ, τ k ≤ τ (k + 1) := fun k ↦ by
      rw [← NNReal.coe_le_coe]
      change (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ
      push_cast; linarith
    have hτ_diff : ∀ k : ℕ, ((τ (k + 1) : ℝ) - (τ k : ℝ)) = Δ := fun k ↦ by
      change ((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ
      push_cast; ring
    let δ : ℝ := ε / (2 * ((N : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    have hind : ∀ k : ℕ, ∃ G : EuclideanSpace ℂ (Fin n) → ℂ,
        DifferentiableOn ℂ G (Set.range (f (τ k))) ∧
          ∀ w ∈ K, ‖G w - h w‖ ≤ (k : ℝ) * δ := by
      intro k
      induction k with
      | zero =>
        refine ⟨h, ?_, fun _ _ ↦ by simp⟩
        rwa [hτ0]
      | succ k ih =>
        obtain ⟨Gk, hGk_diff, hGk_err⟩ := ih
        have hstep_k :
            r₃ * Real.sqrt
              (6 * (1 - Real.exp (-((τ (k + 1) : ℝ) - (τ k : ℝ)))) / (1 - r₃)) ≤
              (r₃ - r₂) / 2 := by
          rwa [hτ_diff k]
        obtain ⟨Gk1, hGk1_diff, hGk1_err⟩ :=
          one_step_holomorphic_propagation hr₁_pos hr₁_lt_r₂ hr₂_lt_r₃ hr₃_lt hf hK_pre
            (hτ_mono k) hstep_k hGk_diff hδ_pos
        refine ⟨Gk1, hGk1_diff, fun w hw ↦ ?_⟩
        have h1 : ‖Gk1 w - Gk w‖ ≤ δ := (hGk1_err w hw).le
        have h2 : ‖Gk w - h w‖ ≤ (k : ℝ) * δ := hGk_err w hw
        have htri : ‖Gk1 w - h w‖ ≤ ‖Gk1 w - Gk w‖ + ‖Gk w - h w‖ := by
          calc ‖Gk1 w - h w‖ = ‖(Gk1 w - Gk w) + (Gk w - h w)‖ := by abel_nf
            _ ≤ ‖Gk1 w - Gk w‖ + ‖Gk w - h w‖ := norm_add_le _ _
        push_cast
        linarith
    obtain ⟨GN, hGN_diff, hGN_err⟩ := hind N
    rw [hτN] at hGN_diff
    have hGN_ball : DifferentiableOn ℂ GN (ball 0 (R + 1)) :=
      hGN_diff.mono (ball_subset_closedBall.trans hT_cov)
    obtain ⟨P, hP⟩ := exists_mvPolynomial_approx_on_closedBall hR_pos (lt_add_one R)
      hGN_ball (half_pos hε)
    refine ⟨P, fun w hw ↦ ?_⟩
    have hP_w : ‖MvPolynomial.eval (WithLp.ofLp w) P - GN w‖ < ε / 2 := hP w (hK_cbR hw)
    have hGN_w : ‖GN w - h w‖ ≤ (N : ℝ) * δ := hGN_err w hw
    have hNδ_le : (N : ℝ) * δ ≤ ε / 2 := by
      dsimp [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have htri : ‖MvPolynomial.eval (WithLp.ofLp w) P - h w‖ ≤
        ‖MvPolynomial.eval (WithLp.ofLp w) P - GN w‖ + ‖GN w - h w‖ := by
      calc ‖MvPolynomial.eval (WithLp.ofLp w) P - h w‖
          = ‖(MvPolynomial.eval (WithLp.ofLp w) P - GN w) + (GN w - h w)‖ := by abel_nf
        _ ≤ ‖MvPolynomial.eval (WithLp.ofLp w) P - GN w‖ + ‖GN w - h w‖ := norm_add_le _ _
    linarith

/-- Every mapping in $S^0(\mathbb{B}^n)$ belongs to $S_R(\mathbb{B}^n)$. -/
theorem classS0_subset_classSR (n : ℕ) : classS0 n ⊆ classSR n := by
  rintro f₀ ⟨hf₀_S, f, hf_normal, rfl⟩
  exact mem_classSR_of_isLoewnerChain_of_loewnerRange_eq_univ hf_normal.1
    (loewnerRange_eq_univ_of_isNormalLoewnerChain hf_normal)

/-- Every mapping in $A_0(\mathbb{C}^n) \circ S^0(\mathbb{B}^n)$ belongs to $S_R(\mathbb{B}^n)$. -/
theorem entireCompSet_classA0_classS0_subset_classSR (n : ℕ) :
    entireCompSet (classA0 n) (classS0 n) ⊆ classSR n := by
  intro f₀ hf₀
  obtain ⟨f, ⟨hf_chain, rfl⟩, hrange⟩ :=
    exists_isLoewnerChain_loewnerRange_eq_univ_iff.mpr hf₀
  exact mem_classSR_of_isLoewnerChain_of_loewnerRange_eq_univ hf_chain hrange

end Papers.arxiv_2202_00483
