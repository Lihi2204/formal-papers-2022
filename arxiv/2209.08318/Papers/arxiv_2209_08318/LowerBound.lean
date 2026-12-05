module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Hiroki Takahasi, "Hausdorff
   dimension of sets with restricted, slowly growing partial quotients in semi-regular continued
   fractions", arXiv:2209.08318, https://arxiv.org/abs/2209.08318. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_08318.LowerBoundNCIFS
public import Mathlib.MeasureTheory.Measure.Hausdorff

import PaperLib.Dynamics.ConformalIFS.NonAutonomous.Bowen
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lower Bound on Hausdorff Dimension for SRCF Slowly Growing Partial Quotients

Completes Section 3.1 (Proposition `lower` and the lower pressure estimate) of Nakajima and
Takahasi (`arXiv:2209.08318`), under the repaired pointwise admissibility condition ensuring each
coordinate admits an admissible digit in `B` below `f n`. Also constructs a compiling
counterexample (`counterexample_lower_prop`) demonstrating that Proposition `lower` fails under
the un-repaired `f : ℕ → [min B, ∞)` hypothesis when `1 ∈ B` and `σ n = -1`.

All declarations live in `namespace Papers.arxiv_2209_08318` under the standard Lean axioms.
-/

namespace Papers.arxiv_2209_08318
open Filter Topology Dynamics
public section

/-! ### Lower Pressure Estimate and Repaired Proposition `\ref{lower}` -/

private lemma prod_rpow_fin {n : ℕ} (g : Fin n → ℝ) (hg : ∀ j, 0 ≤ g j) (s : ℝ) :
    (∏ j : Fin n, g j) ^ s = ∏ j : Fin n, g j ^ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      Real.mul_rpow (Finset.prod_nonneg fun j _ ↦ hg j.castSucc) (hg (Fin.last n)),
      ih (fun j ↦ g j.castSucc) (fun j ↦ hg j.castSucc)]

private lemma norm_fderiv_eq_abs_deriv_lb {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ g x‖ = |deriv g x| := by
  rw [hg.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]

private lemma abs_deriv_srcfExtBranch_ge_bdp_inv {s : ℤ} {k : ℕ} (hs : s = 1 ∨ s = -1)
    (hk : 3 ≤ k) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bdpConst⁻¹ * (k : ℝ) ^ (-2 : ℝ) ≤ |deriv (srcfExtBranch s k) x| := by
  have hadm : IsAdmissibleStep s k := by
    rcases hs with rfl | rfl
    · exact (isAdmissibleStep_one_iff k).2 (by omega)
    · exact (isAdmissibleStep_neg_one_iff k).2 (by omega)
  have hne : ¬ (s = -1 ∧ k = 2) := by omega
  have hfn : srcfExtBranch s k = srcfBranch s k := funext (srcfExtBranch_eq_srcfBranch_of_ne hne)
  have hbdp := bdp_ge_three (σ := fun _ ↦ s) (a := fun _ ↦ k) (by simp [hs]) (fun _ ↦ hk) 1
    (Icc_subset_extDomain ⟨le_rfl, zero_le_one⟩) (Icc_subset_extDomain hx)
  have hword : srcfWordMap (fun _ : ℕ ↦ s) (fun _ : ℕ ↦ k) 1 = srcfExtBranch s k := by
    ext z; rw [srcfWordMap_succ, srcfWordMap_zero, hfn]
  rw [hword, abs_deriv_srcfBranch_zero hs hadm] at hbdp
  have hpos : 0 < bdpConst := zero_lt_one.trans_le one_le_bdpConst
  rw [inv_mul_le_iff₀ hpos, Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_two, ← one_div]
  exact hbdp

/-- Nonnegativity of lower topological pressure for the lower-bound NCIFS at exponent
`α / (2 + δ)` whenever `0 < α < τ(B)` and `0 < δ`. -/
theorem ncifsLowerPressure_srcfLower_nonneg {σ : ℕ → ℤ} (hσ : IsSignSeq σ)
    {B : Set ℕ} (hB : B.Infinite) {f : ℕ → ℝ}
    (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) {α δ : ℝ} (hα0 : 0 < α)
    (hα : α < exponentOfConvergence B) (hδ : 0 < δ) :
    0 ≤ ncifsLowerPressure (srcfLowerMaps σ B f α) (Set.Icc (0 : ℝ) 1) (α / (2 + δ)) := by
  classical
  let Φ := srcfLowerMaps σ B f α
  have hΦ_eq (n : ℕ) (i : srcfLowerAlphabet σ B f α n) : Φ n i = srcfExtBranch (σ n) i.1 :=
    funext (srcfLowerMaps_apply σ B f α n i)
  let X : Set ℝ := Set.Icc 0 1
  have hΦ : IsNonAutonomousCIFS Φ X extDomain :=
    srcfLower_isNonAutonomousCIFS hσ hB hf_adm hf_tend hα
  let s : ℝ := α / (2 + δ)
  have hs_pos : 0 < s := div_pos hα0 (by positivity)
  have hpow_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hpow_atTop.eventually (eventually_ge_atTop bdpConst))
  let N_blk : ℕ := max 1 K₀
  let M_cut : ℕ := srcfLowerCutoffSeq B f α N_blk
  have hN_le_M : srcfLowerCutoffSeq B f α 0 ≤ M_cut :=
    (srcfLowerCutoffSeq_strictMono B f α).monotone (Nat.zero_le N_blk)
  have hctrl2 : ∀ k : ℕ, N_blk ≤ k →
      (k : ℝ) ^ (-(2 + δ)) ≤ bdpConst⁻¹ * (k : ℝ) ^ (-2 : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < k := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 K₀).trans hk)
    have hpow : bdpConst ≤ (k : ℝ) ^ δ := hK₀ k ((le_max_right 1 K₀).trans hk)
    have hCpos : 0 < bdpConst := zero_lt_one.trans_le one_le_bdpConst
    have hinv : (k : ℝ) ^ (-δ) ≤ bdpConst⁻¹ := by
      rw [Real.rpow_neg hk_pos.le]; exact inv_anti₀ hCpos hpow
    calc
      (k : ℝ) ^ (-(2 + δ)) = (k : ℝ) ^ (-δ + (-2 : ℝ)) := by congr 1; ring
      _ = (k : ℝ) ^ (-δ) * (k : ℝ) ^ (-2 : ℝ) := Real.rpow_add hk_pos _ _
      _ ≤ bdpConst⁻¹ * (k : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hk_pos.le _)
  have hpref_ex : ∀ j : Fin M_cut, ∃ c : ℝ, 0 < c ∧
      ∀ (i : srcfLowerAlphabet σ B f α j.1) (x : ℝ), x ∈ extDomain →
        c ≤ |deriv (Φ j.1 i) x| := fun j ↦ by
    have hbranch : ∀ i : srcfLowerAlphabet σ B f α j.1, ∃ c : ℝ, 0 < c ∧
        ∀ x ∈ extDomain, c ≤ |deriv (Φ j.1 i) x| := fun i ↦ by
      obtain ⟨c, _, hc_pos, hbd⟩ := srcfExtBranch_deriv_pos_bound ((isSignSeq_iff σ).1 hσ j.1)
        (mem_srcfLowerLevel_spec hσ hf_adm hf_tend i.2).2.1
      exact ⟨c, hc_pos, fun x hx ↦ by rw [hΦ_eq]; exact (hbd x hx).1⟩
    choose c_fn hc_pos hc_le using hbranch
    have _ : Nonempty (srcfLowerAlphabet σ B f α j.1) := hΦ.nonempty_index j.1
    refine ⟨Finset.univ.inf' Finset.univ_nonempty c_fn, ?_, fun i x hx ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hc_pos i
    · exact (Finset.inf'_le c_fn (Finset.mem_univ i)).trans (hc_le i x hx)
  choose c_pref hc_pref_pos hc_pref_le using hpref_ex
  let stepLower : ℕ → ℕ → ℝ := fun j k ↦
    if h : j < M_cut then c_pref ⟨j, h⟩ else (k : ℝ) ^ (-(2 + δ))
  have hstep_pos : ∀ (j : ℕ) (i : srcfLowerAlphabet σ B f α j), 0 < stepLower j i.1 := fun j i ↦ by
    dsimp only [stepLower]; split_ifs with hj
    · exact hc_pref_pos ⟨j, hj⟩
    · have hjM : M_cut ≤ j := not_lt.1 hj
      have h3 : 3 ≤ i.1 := three_le_of_mem_srcfLowerLevel (hN_le_M.trans hjM) i.2
      exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < i.1)) _
  have hstep_le : ∀ (j : ℕ) (i : srcfLowerAlphabet σ B f α j) (x : ℝ),
      x ∈ X → stepLower j i.1 ≤ |deriv (Φ j i) x| := fun j i x hx ↦ by
    dsimp only [stepLower]; split_ifs with hj
    · exact hc_pref_le ⟨j, hj⟩ i x (Icc_subset_extDomain hx)
    · have hjM : M_cut ≤ j := not_lt.1 hj
      have hj0 : srcfLowerCutoffSeq B f α 0 ≤ j := hN_le_M.trans hjM
      have h3 : 3 ≤ i.1 := three_le_of_mem_srcfLowerLevel hj0 i.2
      have hidx : N_blk ≤ srcfLowerBlockIdx B f α j := le_srcfLowerBlockIdx_of_cutoff_le hjM
      have hmem : i.1 ∈ srcfLowerBlock B α (srcfLowerBlockIdx B f α j) := by
        rw [← srcfLowerLevel_ge σ B f α hj0]; exact i.2
      have hblk_le : N_blk ≤ i.1 :=
        ((srcfLowerBoundSeq_strictMono B α).id_le N_blk).trans
          (((srcfLowerBoundSeq_strictMono B α).monotone hidx).trans
            (mem_srcfLowerBlock_iff.1 hmem).1)
      rw [hΦ_eq]
      exact (hctrl2 i.1 hblk_le).trans
        (abs_deriv_srcfExtBranch_ge_bdp_inv ((isSignSeq_iff σ).1 hσ j) h3 hx)
  have hword_lower : ∀ (m len : ℕ) (w : SegWord (srcfLowerAlphabet σ B f α) m len) (x : ℝ),
      x ∈ X →
      ∏ j : Fin len, stepLower (m + j.1) (w j).1 ≤ ‖fderiv ℝ (segWordMap Φ w) x‖ := by
    intro m len w x hx
    induction len generalizing x with
    | zero => simp [segWordMap_zero']
    | succ len ih =>
      have hcomp : segWordMap Φ w =
          segWordMap Φ w.init ∘ Φ (m + len) (w (Fin.last len)) := funext (segWordMap_succ _ w)
      have hy : Φ (m + len) (w (Fin.last len)) x ∈ X :=
        hΦ.mapsTo_X (m + len) (w (Fin.last len)) hx
      have hdi : DifferentiableAt ℝ (segWordMap Φ w.init) (Φ (m + len) (w (Fin.last len)) x) :=
        (hΦ.segWordMap_conformalAt_V w.init (Icc_subset_extDomain hy)).differentiableAt
      have hdl : DifferentiableAt ℝ (Φ (m + len) (w (Fin.last len))) x :=
        (hΦ.conformalAt_V (m + len) (w (Fin.last len)) x
          (Icc_subset_extDomain hx)).differentiableAt
      rw [hcomp, norm_fderiv_eq_abs_deriv_lb (hdi.comp x hdl), deriv_comp x hdi hdl, abs_mul,
        ← norm_fderiv_eq_abs_deriv_lb hdi, Fin.prod_univ_castSucc]
      have hinit_le : ∏ j : Fin len, stepLower (m + j.1) (w.init j).1 ≤
          ‖fderiv ℝ (segWordMap Φ w.init) (Φ (m + len) (w (Fin.last len)) x)‖ :=
        ih w.init _ hy
      have hlast_le := hstep_le (m + len) (w (Fin.last len)) x hx
      have hstep_nn : 0 ≤ stepLower (m + len) (w (Fin.last len)).1 :=
        (hstep_pos (m + len) (w (Fin.last len))).le
      simpa only [SegWord.init_apply, Fin.val_castSucc, Fin.val_last] using
        mul_le_mul hinit_le hlast_le hstep_nn (norm_nonneg _)
  let C_const : ℝ := ∏ j : Fin M_cut, (c_pref j) ^ s
  have hC_pos : 0 < C_const := Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hc_pref_pos j) s
  have hpart_ge : ∀ n : ℕ, M_cut ≤ n → C_const ≤ (ncifsPartition Φ X 0 n s).toReal := by
    intro n hn
    let _ : ∀ k, Fintype (srcfLowerAlphabet σ B f α k) := fun _ ↦ inferInstance
    let _ : Fintype (SegWord (srcfLowerAlphabet σ B f α) 0 n) := inferInstance
    have h0X : (0 : ℝ) ∈ X := ⟨le_rfl, zero_le_one⟩
    have hterm_le : ∀ w : SegWord (srcfLowerAlphabet σ B f α) 0 n,
        ∏ j : Fin n, (stepLower (0 + j.1) (w j).1) ^ s ≤ ncifsDerivSupNorm Φ X w ^ s :=
      fun w ↦ by
        have h1 : ∏ j : Fin n, stepLower (0 + j.1) (w j).1 ≤ ncifsDerivSupNorm Φ X w :=
          (hword_lower 0 n w 0 h0X).trans (hΦ.le_ncifsDerivSupNorm_X w h0X)
        have hnn : ∀ j : Fin n, 0 ≤ stepLower (0 + j.1) (w j).1 :=
          fun j ↦ (hstep_pos (0 + j.1) (w j)).le
        have h2 := Real.rpow_le_rpow (Finset.prod_nonneg fun j _ ↦ hnn j) h1 hs_pos.le
        rwa [prod_rpow_fin _ hnn] at h2
    have hsum_le : ∑ w : SegWord (srcfLowerAlphabet σ B f α) 0 n,
        ∏ j : Fin n, (stepLower (0 + j.1) (w j).1) ^ s ≤ (ncifsPartition Φ X 0 n s).toReal := by
      rw [ncifsPartition_def, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦
          Real.rpow_nonneg (ncifsDerivSupNorm_nonneg Φ X w) s),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun w _ ↦
          Real.rpow_nonneg (ncifsDerivSupNorm_nonneg Φ X w) s)]
      exact Finset.sum_le_sum fun w _ ↦ hterm_le w
    have hsum_eq : ∑ w : SegWord (srcfLowerAlphabet σ B f α) 0 n,
          ∏ j : Fin n, (stepLower (0 + j.1) (w j).1) ^ s =
        ∏ j : Fin n,
          ∑ i : srcfLowerAlphabet σ B f α (0 + j.1), (stepLower (0 + j.1) i.1) ^ s :=
      calc ∑ w : SegWord (srcfLowerAlphabet σ B f α) 0 n,
              ∏ j : Fin n, (stepLower (0 + j.1) (w j).1) ^ s
          = ∑ f : ((j : Fin n) → srcfLowerAlphabet σ B f α (0 + j.1)),
              ∏ j : Fin n, (stepLower (0 + j.1) (f j).1) ^ s :=
              Fintype.sum_equiv (SegWord.equivFun (srcfLowerAlphabet σ B f α) 0 n) _ _
                fun _ ↦ by simp
        _ = ∏ j : Fin n,
              ∑ i : srcfLowerAlphabet σ B f α (0 + j.1), (stepLower (0 + j.1) i.1) ^ s :=
              (Fintype.prod_sum fun (j : Fin n) (i : srcfLowerAlphabet σ B f α (0 + j.1)) ↦
                (stepLower (0 + j.1) i.1) ^ s).symm
    let factorLower : ℕ → ℝ := fun j ↦ if h : j < M_cut then (c_pref ⟨j, h⟩) ^ s else 1
    have hfac_le : ∀ j : Fin n,
        factorLower (0 + j.1) ≤
          ∑ i : srcfLowerAlphabet σ B f α (0 + j.1), (stepLower (0 + j.1) i.1) ^ s := by
      intro j
      dsimp only [factorLower]
      split_ifs with hj
      · obtain ⟨i₀⟩ := hΦ.nonempty_index (0 + j.1)
        refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦
          Real.rpow_nonneg (hstep_pos (0 + j.1) i).le s) (Finset.mem_univ i₀))
        have hj' : j.1 < M_cut := by omega
        simp [stepLower, hj']
      · have hjM : M_cut ≤ 0 + j.1 := not_lt.1 hj
        have hj0 : srcfLowerCutoffSeq B f α 0 ≤ 0 + j.1 := hN_le_M.trans hjM
        have hstep_rpow : ∀ i : srcfLowerAlphabet σ B f α (0 + j.1),
            (stepLower (0 + j.1) i.1) ^ s = (i.1 : ℝ) ^ (-α) := fun i ↦ by
          have hi_nn : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
          dsimp only [stepLower]; rw [dite_eq_right_iff.2 fun h ↦ absurd h hj]
          rw [← Real.rpow_mul hi_nn]
          congr 1; dsimp only [s]; field_simp [(by positivity : (2 + δ) ≠ 0)]
        simp_rw [hstep_rpow]
        let e : srcfLowerAlphabet σ B f α (0 + j.1) ≃
            {k : ℕ // k ∈ srcfLowerBlock B α (srcfLowerBlockIdx B f α (0 + j.1))} :=
          Equiv.subtypeEquiv (Equiv.refl ℕ) fun k ↦ by
            dsimp only [Equiv.refl_apply]; rw [srcfLowerLevel_ge σ B f α hj0]
        have hsum_blk :
            ∑ i : srcfLowerAlphabet σ B f α (0 + j.1), (i.1 : ℝ) ^ (-α) =
              ∑ k ∈ srcfLowerBlock B α (srcfLowerBlockIdx B f α (0 + j.1)), (k : ℝ) ^ (-α) := by
          rw [← Finset.sum_coe_sort (srcfLowerBlock B α (srcfLowerBlockIdx B f α (0 + j.1)))
            (fun k ↦ (k : ℝ) ^ (-α))]
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [hsum_blk]
        exact one_le_sum_srcfLowerBlock hB hα _
    have hfac_prod : C_const ≤ ∏ j : Fin n, factorLower (0 + j.1) := by
      simp_rw [Nat.zero_add]
      rw [Fin.prod_univ_eq_prod_range factorLower n]
      have hun : Finset.range M_cut ∪ Finset.Ico M_cut n = Finset.range n := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range M_cut) (Finset.Ico M_cut n) :=
        Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
          rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      have hico_one : ∏ j ∈ Finset.Ico M_cut n, factorLower j = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hjM : ¬ j < M_cut := not_lt.2 (Finset.mem_Ico.1 hj).1
          dsimp only [factorLower]; rw [dite_eq_right_iff.2 fun h ↦ absurd h hjM]
      have hrange_eq : ∏ j ∈ Finset.range M_cut, factorLower j = C_const := by
        rw [← Fin.prod_univ_eq_prod_range factorLower M_cut]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [factorLower]
        split_ifs with h
        · rfl
        · exact absurd j.2 h
      rw [← hun, Finset.prod_union hdisj, hico_one, mul_one, hrange_eq]
    have hprod_le : ∏ j : Fin n, factorLower (0 + j.1) ≤
        ∏ j : Fin n, ∑ i : srcfLowerAlphabet σ B f α (0 + j.1),
          (stepLower (0 + j.1) i.1) ^ s :=
      Finset.prod_le_prod₀ (fun j _ ↦ by
        dsimp only [factorLower]; split_ifs
        · exact Real.rpow_nonneg (hc_pref_pos _).le s
        · exact zero_le_one) fun j _ ↦ hfac_le j
    exact hfac_prod.trans (hprod_le.trans (hsum_eq ▸ hsum_le))
  have hlim_zero : Tendsto (fun n : ℕ ↦ ((Real.log C_const / (n : ℝ) : ℝ) : EReal))
      atTop (𝓝 (0 : EReal)) := by
    rw [← EReal.coe_zero]
    exact EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [ncifsLowerPressure_def, ← hlim_zero.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [(eventually_ge_atTop M_cut).and (eventually_ge_atTop 1)] with n ⟨hnM, hn1⟩
  rw [ite_eq_right_iff.2 fun h ↦ absurd h (hΦ.ncifsPartition_lt_top X 0 n s).ne,
    ite_eq_right_iff.2 fun h ↦ absurd h (hΦ.ncifsPartition_X_pos 0 n s).ne',
    EReal.coe_le_coe_iff]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact Real.log_le_log hC_pos (hpart_ge n hnM)

/-- Repaired Proposition `\ref{lower}` of Nakajima–Takahasi: assuming every coordinate admits an
admissible digit in `B` below `f n` and `f n → ∞`, `τ(B) / 2 ≤ dimH G_σ(B, f)`. -/
theorem dimH_srcfSlowGrowthSet_ge {σ : ℕ → ℤ} (hσ : IsSignSeq σ) {B : Set ℕ} (hB : B.Infinite)
    {f : ℕ → ℝ} (hf_adm : ∀ n : ℕ, ∃ k ∈ B, IsAdmissibleStep (σ n) k ∧ (k : ℝ) ≤ f n)
    (hf_tend : Tendsto f atTop atTop) :
    ENNReal.ofReal (exponentOfConvergence B / 2) ≤ dimH (srcfSlowGrowthSet σ B f) := by
  rcases (exponentOfConvergence_nonneg B).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have h_alpha : ∀ α : ℝ, 0 < α → α < exponentOfConvergence B →
        ENNReal.ofReal (α / 2) ≤ dimH (srcfSlowGrowthSet σ B f) := by
      intro α hα0 hα
      let hΦ := srcfLower_isNonAutonomousCIFS hσ hB hf_adm hf_tend hα
      have h_delta : ∀ k : ℕ, ENNReal.ofReal (α / (2 + 1 / ((k : ℝ) + 1))) ≤
          dimH (srcfSlowGrowthSet σ B f) := fun k ↦ by
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hP := ncifsLowerPressure_srcfLower_nonneg hσ hB hf_adm hf_tend hα0 hα hk_pos
        have hdim_ncifs : ENNReal.ofReal (α / (2 + 1 / ((k : ℝ) + 1))) ≤ dimH hΦ.limitSet :=
          hΦ.ofReal_le_dimH_limitSet_of_nonneg_ncifsLowerPressure
            (srcfLower_subexponentiallyBounded σ hB f hf_tend hα) (by positivity) hP
        exact hdim_ncifs.trans (dimH_mono (srcfLower_limitSet_subset hσ hB hf_adm hf_tend hα))
      have htend_d : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (α / (2 + 1 / ((k : ℝ) + 1))))
          atTop (𝓝 (ENNReal.ofReal (α / 2))) := by
        have hreal : Tendsto (fun k : ℕ ↦ α / (2 + 1 / ((k : ℝ) + 1))) atTop (𝓝 (α / 2)) := by
          have hm : Tendsto (fun k : ℕ ↦ α * (2 + 1 / ((k : ℝ) + 1))⁻¹)
              atTop (𝓝 (α * (2 + (0 : ℝ))⁻¹)) :=
            (tendsto_const_nhds (x := α)).mul
              (((tendsto_const_nhds (x := (2 : ℝ))).add
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).inv₀ (by norm_num))
          simpa [div_eq_mul_inv] using hm
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      exact le_of_tendsto htend_d (Eventually.of_forall h_delta)
    have htend_a :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((exponentOfConvergence B - 1 / ((k : ℝ) + 1)) / 2))
          atTop (𝓝 (ENNReal.ofReal (exponentOfConvergence B / 2))) := by
      have hreal :
          Tendsto (fun k : ℕ ↦ (exponentOfConvergence B - 1 / ((k : ℝ) + 1)) / 2)
            atTop (𝓝 (exponentOfConvergence B / 2)) := by
        simpa using ((tendsto_const_nhds (x := exponentOfConvergence B)).sub
          tendsto_one_div_add_atTop_nhds_zero_nat).div_const 2
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hev : ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal ((exponentOfConvergence B - 1 / ((k : ℝ) + 1)) / 2) ≤
          dimH (srcfSlowGrowthSet σ B f) := by
      have hlt : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < exponentOfConvergence B :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hpos)
      refine hlt.mono fun k hk ↦ h_alpha (exponentOfConvergence B - 1 / ((k : ℝ) + 1))
        (sub_pos.2 hk) (sub_lt_self _ (by positivity))
    exact le_of_tendsto htend_a hev

/-! ### Source Erratum Counterexample for Proposition `\ref{lower}` -/

/-- Counterexample showing Proposition `\ref{lower}` fails under the un-repaired hypothesis
`f : ℕ → [min B, ∞)`: taking `B = [1, ∞)`, `σ ≡ -1`, and `f n = n + 1` gives `f 0 = 1`, while
admissibility for `σ 0 = -1` forces `a_{σ, 0}(x) ≥ 2`, so `G_σ(B, f) = ∅` and
`dimH G_σ(B, f) = 0 < 1/2 = τ(B)/2`. -/
theorem counterexample_lower_prop :
    ∃ (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ),
      IsSignSeq σ ∧ B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ sInf B ∈ B ∧
        (∀ n : ℕ, ((sInf B : ℕ) : ℝ) ≤ f n) ∧ Tendsto f atTop atTop ∧
        dimH (srcfSlowGrowthSet σ B f) < ENNReal.ofReal (exponentOfConvergence B / 2) := by
  let B : Set ℕ := Set.Ici 1
  let σ : ℕ → ℤ := fun _ ↦ -1
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hσ_seq : IsSignSeq σ := (isSignSeq_iff σ).2 fun _ ↦ Or.inr rfl
  have h1_mem : (1 : ℕ) ∈ B := show (1 : ℕ) ≤ 1 from le_rfl
  have hinf : sInf B = (1 : ℕ) :=
    le_antisymm (Nat.sInf_le h1_mem) (le_csInf ⟨1, h1_mem⟩ fun _ h ↦ h)
  refine ⟨σ, B, f, hσ_seq, Set.Ici_infinite 1, fun _ hb ↦ hb, ?_, ?_, ?_, ?_⟩
  · rw [hinf]; exact h1_mem
  · intro n
    rw [hinf, Nat.cast_one]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · have hemp : srcfSlowGrowthSet σ B f = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      rw [mem_srcfSlowGrowthSet_iff, mem_srcfRestrictedSet_iff] at hx
      have hadm := (isAdmissibleSeq_iff σ _).1 (srcfDigit_admissible hσ_seq hx.1.1) 0
      rw [show σ 0 = -1 from rfl, isAdmissibleStep_neg_one_iff] at hadm
      have hle := hx.2 0
      dsimp only [f] at hle
      rw [Nat.cast_zero, zero_add] at hle
      have hle_nat : srcfDigit σ x 0 ≤ 1 := by exact_mod_cast hle
      omega
    rw [hemp, dimH_empty, exponentOfConvergence_Ici_one, ENNReal.ofReal_pos]
    norm_num

/-- Sharpness counterexample: even strengthening `min B ≤ f n` to `2 ≤ f n` is insufficient when
`B` omits `2` and `σ 0 = -1`: for `B = {1} ∪ [10, ∞)`, `σ ≡ -1`, and `f n = n + 2`, any
admissible partial quotient at `n = 0` in `B` is at least `10 > f 0 = 2`, so `G_σ(B, f) = ∅`
while `τ(B) = 1`. -/
theorem counterexample_lower_prop_gap :
    ∃ (σ : ℕ → ℤ) (B : Set ℕ) (f : ℕ → ℝ),
      IsSignSeq σ ∧ B.Infinite ∧ (∀ b ∈ B, 1 ≤ b) ∧ (∀ n : ℕ, (2 : ℝ) ≤ f n) ∧
        Tendsto f atTop atTop ∧
        dimH (srcfSlowGrowthSet σ B f) < ENNReal.ofReal (exponentOfConvergence B / 2) := by
  let B : Set ℕ := {1} ∪ Set.Ici 10
  let σ : ℕ → ℤ := fun _ ↦ -1
  let f : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hσ_seq : IsSignSeq σ := (isSignSeq_iff σ).2 fun _ ↦ Or.inr rfl
  have hB_inf : B.Infinite := (Set.Ici_infinite 10).mono Set.subset_union_right
  have hτ : exponentOfConvergence B = 1 := by
    refine le_antisymm (exponentOfConvergence_le_one B) ?_
    by_contra hlt; push Not at hlt
    let s : ℝ := (exponentOfConvergence B + 1) / 2
    have hsum := summable_rpow_of_gt_exponentOfConvergence (show exponentOfConvergence B < s by
      dsimp only [s]; linarith)
    have h1 : Summable (fun n : ℕ ↦ (((n + 10 : ℕ) : ℝ) ^ s)⁻¹) := by
      have hsub := hsum.comp_injective
        (i := fun n : ℕ ↦ (⟨n + 10, Set.mem_union_right _ (Set.mem_Ici.2 (by omega))⟩ : B))
        fun _ _ h ↦ Nat.add_right_cancel (Subtype.ext_iff.1 h)
      simpa [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _)] using hsub
    have h1lt : 1 < s := Real.summable_nat_rpow_inv.1 ((summable_nat_add_iff 10).1 h1)
    dsimp only [s] at h1lt; linarith
  refine ⟨σ, B, f, hσ_seq, hB_inf, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases hb with rfl | hb
    · exact le_rfl
    · exact le_trans (by decide : 1 ≤ 10) (Set.mem_Ici.1 hb)
  · intro n; dsimp only [f]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · have hemp : srcfSlowGrowthSet σ B f = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      rw [mem_srcfSlowGrowthSet_iff, mem_srcfRestrictedSet_iff] at hx
      have hadm := (isAdmissibleSeq_iff σ _).1 (srcfDigit_admissible hσ_seq hx.1.1) 0
      rw [show σ 0 = -1 from rfl, isAdmissibleStep_neg_one_iff] at hadm
      have hmem : srcfDigit σ x 0 ∈ B := hx.1.2.1 0
      have hle := hx.2 0
      dsimp only [f] at hle
      rw [Nat.cast_zero, zero_add] at hle
      have hle_nat : srcfDigit σ x 0 ≤ 2 := by exact_mod_cast hle
      simp only [B, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici] at hmem
      omega
    rw [hemp, dimH_empty, hτ, ENNReal.ofReal_pos]
    norm_num

end
end Papers.arxiv_2209_08318
