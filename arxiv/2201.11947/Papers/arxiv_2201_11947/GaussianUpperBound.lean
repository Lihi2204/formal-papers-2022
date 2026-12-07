module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v2),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11947.GaussianLowerBound

/-!
# Centered Chernoff Exit Bounds and Gaussian Upper Bound on $\mathbb{Z}^d$

This module establishes the centered maximal exponential exit-time bounds, the off-center
boundary counterexample, and the off-diagonal Gaussian heat-kernel upper bound (Proposition 2.1(b))
for the simple symmetric random walk on $\mathbb{Z}^d$ (`Fin d → ℤ`) for all $d \ge 1$:
1. **Centered Chernoff exit-time bounds**: maximal exponential inequalities
   `prob_boxExitTime_latticeBall_le_exp` and `prob_boxExitTime_latticeBall_lt_le_exp`, together
   with the off-center refutation `not_forall_prob_boxExitTime_latticeBall_lt_le_exp`.
2. **Gaussian upper bound and combined Proposition 2.1**: off-diagonal Gaussian upper bound
   `exists_srwProb_gaussian_upper`, combined two-sided Proposition 2.1
   `exists_srwProb_gaussian_bounds`, and planar non-vacuity witness
   `srwProb_two_gaussian_witness`.

## Main declarations

- `Papers.«arxiv-2201.11947».prob_boxExitTime_latticeBall_le_exp`,
  `Papers.«arxiv-2201.11947».prob_boxExitTime_latticeBall_lt_le_exp`,
  `Papers.«arxiv-2201.11947».not_forall_prob_boxExitTime_latticeBall_lt_le_exp`
- `Papers.«arxiv-2201.11947».exists_srwProb_gaussian_upper`,
  `Papers.«arxiv-2201.11947».exists_srwProb_gaussian_bounds`,
  `Papers.«arxiv-2201.11947».srwProb_two_gaussian_witness`

## Source correspondence

- `arXiv:2201.11947v2` (`arxiv_submissionv3.tex`): Proposition 2.1
  (`\label{p:gb}`, `\label{eq:uhkb}`) and Section 3.3 (`\label{l:hbound}`).

See `README.md` (`## Formalization Notes`) for details on the centered starting-point formulation
of Lemma 3.3.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_11947

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

/-! ### 1. Centered Chernoff Exit Bounds (`\label{l:hbound}`) and Off-Center Refutation -/

section ChernoffExit

private lemma one_le_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

private lemma cosh_sub_one_le_sq {t : ℝ} (ht : |t| ≤ 1) : Real.cosh t - 1 ≤ t ^ 2 := by
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_neg] : |-t| ≤ 1))).2
  rw [Real.cosh_eq]; linarith

private lemma latticeWalk_coord_step_exp_integral (d : ℕ) [NeZero d] (i : Fin d) (lam : ℝ)
    (x : Fin d → ℤ) :
    ∫ y, Real.exp (lam * (y i : ℝ)) ∂(latticeWalk d x) =
      Real.exp (lam * (x i : ℝ)) * (1 + (Real.cosh lam - 1) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [latticeWalk_apply_eq_sum, integral_smul_measure,
    integral_finsetSum_measure fun _ _ ↦
      (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))]
  simp only [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast]
  have hterm (j : Fin d) :
      Real.exp (lam * ((((x + (Pi.single j (1 : ℤ) : Fin d → ℤ)) i) : ℤ) : ℝ)) +
        Real.exp (lam * ((((x - (Pi.single j (1 : ℤ) : Fin d → ℤ)) i) : ℤ) : ℝ)) =
        2 * Real.exp (lam * (x i : ℝ)) +
          if j = i then 2 * Real.exp (lam * (x i : ℝ)) * (Real.cosh lam - 1) else 0 := by
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_add, Int.cast_sub,
        Int.cast_one, ↓reduceIte]
      rw [show lam * ((x j : ℝ) + 1) = lam * (x j : ℝ) + lam by ring,
        show lam * ((x j : ℝ) - 1) = lam * (x j : ℝ) + (-lam) by ring,
        Real.exp_add, Real.exp_add, Real.cosh_eq]; ring
    · simp [Pi.add_apply, Pi.sub_apply, hj, Ne.symm hj]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

private lemma latticeWalk_coord_exp_integrable_and_integral (d : ℕ) [NeZero d] (i : Fin d)
    (lam : ℝ) (m : ℕ) :
    Integrable (fun ω : ℕ → (Fin d → ℤ) ↦ Real.exp (lam * (ω m i : ℝ)))
        (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) ∧
      ∫ ω, Real.exp (lam * (ω m i : ℝ))
        ∂(markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) =
        (1 + (Real.cosh lam - 1) / (d : ℝ)) ^ m := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  induction m with
  | zero =>
    have h0 : (fun ω : ℕ → (Fin d → ℤ) ↦ Real.exp (lam * (ω 0 i : ℝ))) =ᵐ[P] fun _ ↦ 1 := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) (0 : Fin d → ℤ)]
        with ω hω; simp [hω]
    exact ⟨(integrable_const (1 : ℝ)).congr h0.symm, by rw [integral_congr_ae h0]; simp⟩
  | succ m ih =>
    have hpair := markovChainLaw_map_pair_succ (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) m
    have hmp : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ (ω m, ω (m + 1)) :=
      (measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))
    let f : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦ Real.exp (lam * (p.2 i : ℝ))
    have hint_cp : Integrable f ((P.map fun ω ↦ ω m) ⊗ₘ latticeWalk d) := by
      refine (Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable).mpr
        ⟨Filter.Eventually.of_forall fun x ↦ by
          rw [latticeWalk_apply_eq_sum]
          exact (integrable_finsetSum_measure.mpr fun _ _ ↦
            (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).smul_measure
              (ENNReal.inv_ne_top.mpr (mul_ne_zero (by norm_num)
                (Nat.cast_ne_zero.mpr (NeZero.ne d)))), ?_⟩
      simp_rw [show ∀ x : Fin d → ℤ, ∫ y, ‖f (x, y)‖ ∂(latticeWalk d x) =
          Real.exp (lam * (x i : ℝ)) * (1 + (Real.cosh lam - 1) / (d : ℝ)) from fun x ↦ by
        simpa [f, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
          latticeWalk_coord_step_exp_integral d i lam x]
      exact ((integrable_map_measure (g := fun x : Fin d → ℤ ↦ Real.exp (lam * (x i : ℝ)))
        Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply m).aemeasurable).mpr ih.1).mul_const _
    refine ⟨(integrable_map_measure (g := f) Measurable.of_discrete.aestronglyMeasurable
      hmp.aemeasurable).mp (hpair ▸ hint_cp), ?_⟩
    rw [(integral_map (f := f) hmp.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm,
      hpair, Measure.integral_compProd hint_cp]
    simp_rw [f, latticeWalk_coord_step_exp_integral]
    rw [integral_map (measurable_pi_apply m).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, integral_mul_const, ih.2, pow_succ]

private lemma latticeWalk_coord_exp_setIntegral_le (d : ℕ) [NeZero d] (i : Fin d) (lam : ℝ)
    (k : ℕ) {A : Set (ℕ → (Fin d → ℤ))} (hA : MeasurableSet[Filtration.piLE k] A) (m : ℕ)
    (hkm : k ≤ m) :
    ∫ ω in A, Real.exp (lam * (ω k i : ℝ))
        ∂(markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) ≤
      ∫ ω in A, Real.exp (lam * (ω m i : ℝ))
        ∂(markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)) := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
  clear hkm
  induction r with
  | zero => simp
  | succ r ih =>
    refine ih.trans ?_
    have hA' : MeasurableSet[Filtration.piLE (k + r)] A :=
      Filtration.piLE.mono (Nat.le_add_right k r) _ hA
    rw [Filtration.piLE_eq_comap_prefix] at hA'
    obtain ⟨B, hB, rfl⟩ := hA'
    let n := k + r
    have hpre : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ fun j : Fin (n + 1) ↦ ω j.1 := by fun_prop
    have hpm : Measurable fun ω : ℕ → (Fin d → ℤ) ↦
        ((fun j : Fin (n + 1) ↦ ω j.1), ω (n + 1)) := hpre.prodMk (measurable_pi_apply (n + 1))
    have hcomp := markovChainLaw_map_prefix_succ_eq_compProd
      (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d) n
    let g2 : (Fin (n + 1) → Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p ↦ Real.exp (lam * (p.2 i : ℝ))
    let g1 : (Fin (n + 1) → Fin d → ℤ) → ℝ := fun w ↦ Real.exp (lam * (w (Fin.last n) i : ℝ))
    have hint_n1 : Integrable g2
        ((P.map fun ω (j : Fin (n + 1)) ↦ ω j.1) ⊗ₘ
          (latticeWalk d).comap (fun w : Fin (n + 1) → Fin d → ℤ ↦ w (Fin.last n))
            (measurable_pi_apply _)) := by
      rw [← hcomp]
      exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        hpm.aemeasurable).mpr (latticeWalk_coord_exp_integrable_and_integral d i lam (n + 1)).1
    have hmap := setIntegral_map (f := g2) (hB.prod MeasurableSet.univ)
      (by rw [hcomp]; exact hint_n1.1) hpm.aemeasurable
    rw [show (fun ω : ℕ → (Fin d → ℤ) ↦ ((fun j : Fin (n + 1) ↦ ω j.1), ω (n + 1))) ⁻¹'
        (B ×ˢ Set.univ) = (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B by ext; simp] at hmap
    have hlhs : ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B, Real.exp (lam * (ω n i : ℝ)) ∂P =
        ∫ w in B, g1 w ∂(P.map fun ω (j : Fin (n + 1)) ↦ ω j.1) :=
      (setIntegral_map (f := g1) hB Measurable.of_discrete.aestronglyMeasurable
        hpre.aemeasurable).symm
    have hrhs : ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B,
          Real.exp (lam * (ω (n + 1) i : ℝ)) ∂P =
        ∫ w in B, ∫ y, Real.exp (lam * (y i : ℝ)) ∂(latticeWalk d (w (Fin.last n)))
          ∂(P.map fun ω (j : Fin (n + 1)) ↦ ω j.1) := by
      rw [← hmap, hcomp, Measure.setIntegral_compProd hB MeasurableSet.univ hint_n1.integrableOn]
      simp [g2, Kernel.comap_apply]
    change ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B, Real.exp (lam * (ω n i : ℝ)) ∂P ≤
      ∫ ω in (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B, Real.exp (lam * (ω (n + 1) i : ℝ)) ∂P
    rw [hlhs, hrhs]
    have hcosh_nn : 0 ≤ (Real.cosh lam - 1) / (d : ℝ) :=
      div_nonneg (by linarith [one_le_cosh lam]) (Nat.cast_nonneg d)
    refine setIntegral_mono_on
      ((integrable_map_measure (g := g1) Measurable.of_discrete.aestronglyMeasurable
        hpre.aemeasurable).mpr
          (latticeWalk_coord_exp_integrable_and_integral d i lam n).1).integrableOn
      (by simpa [g2, Kernel.comap_apply] using hint_n1.integral_compProd.integrableOn (s := B))
      hB fun w _ ↦ by
        dsimp [g1]; rw [latticeWalk_coord_step_exp_integral]
        exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)

private lemma latticeWalk_coord_chernoff_upper_max (d : ℕ) [NeZero d] (i : Fin d) (n : ℕ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (S : ℝ) :
    (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
        {ω | ∃ k ≤ n, S < (ω k i : ℝ)} ≤
      Real.exp ((n : ℝ) * lam ^ 2 / (d : ℝ) - lam * S) := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let A (k : ℕ) : Set (ℕ → (Fin d → ℤ)) := {ω | S < (ω k i : ℝ) ∧ ∀ j < k, (ω j i : ℝ) ≤ S}
  have hA_piLE (k : ℕ) : MeasurableSet[Filtration.piLE k] (A k) := by
    rw [Filtration.piLE_eq_comap_prefix]
    refine ⟨{w : Fin (k + 1) → Fin d → ℤ |
      S < (w (Fin.last k) i : ℝ) ∧ ∀ j : Fin (k + 1), j.1 < k → (w j i : ℝ) ≤ S},
      MeasurableSet.of_discrete, ?_⟩
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last, A]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, by omega⟩ hj⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 j.1 hj⟩⟩
  have hA_meas (k : ℕ) : MeasurableSet (A k) := Filtration.le _ k _ (hA_piLE k)
  have hdisj : PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) A := fun k₁ _ k₂ _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h1.1, h2.2 k₁ hlt]
    · linarith [h2.1, h1.2 k₂ hgt]
  have hunion : {ω : ℕ → (Fin d → ℤ) | ∃ k ≤ n, S < (ω k i : ℝ)} =
      ⋃ k ∈ Finset.range (n + 1), A k := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
    refine ⟨fun hex ↦ by
      classical
      have hspec := Nat.find_spec hex
      refine ⟨Nat.find hex, hspec.1, hspec.2, fun j hj ↦ ?_⟩
      by_contra hlt; push Not at hlt; exact Nat.find_min hex hj ⟨le_trans hj.le hspec.1, hlt⟩,
      fun ⟨k, hkn, hk, _⟩ ↦ ⟨k, hkn, hk⟩⟩
  have hcosh_le : Real.cosh lam - 1 ≤ lam ^ 2 :=
    cosh_sub_one_le_sq (by rw [abs_of_nonneg hlam0]; exact hlam1)
  have hbase_nn : 0 ≤ 1 + (Real.cosh lam - 1) / (d : ℝ) :=
    add_nonneg zero_le_one (div_nonneg (by linarith [one_le_cosh lam]) (Nat.cast_nonneg d))
  have hbase_exp : 1 + (Real.cosh lam - 1) / (d : ℝ) ≤ Real.exp (lam ^ 2 / (d : ℝ)) := by
    linarith [div_le_div_of_nonneg_right hcosh_le (Nat.cast_nonneg d),
      Real.add_one_le_exp (lam ^ 2 / (d : ℝ))]
  have hpow_exp : (1 + (Real.cosh lam - 1) / (d : ℝ)) ^ n ≤
      Real.exp ((n : ℝ) * lam ^ 2 / (d : ℝ)) :=
    (pow_le_pow_left₀ hbase_nn hbase_exp n).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have htotal : Real.exp (lam * S) * P.real {ω | ∃ k ≤ n, S < (ω k i : ℝ)} ≤
      Real.exp ((n : ℝ) * lam ^ 2 / (d : ℝ)) :=
    calc Real.exp (lam * S) * P.real {ω | ∃ k ≤ n, S < (ω k i : ℝ)}
        = ∑ k ∈ Finset.range (n + 1), Real.exp (lam * S) * P.real (A k) := by
          rw [hunion, measureReal_biUnion_finset hdisj fun k _ ↦ hA_meas k, Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.range (n + 1), ∫ ω in A k, Real.exp (lam * (ω n i : ℝ)) ∂P :=
          Finset.sum_le_sum fun k hk ↦
            calc Real.exp (lam * S) * P.real (A k)
                = ∫ _ in A k, Real.exp (lam * S) ∂P := by
                    rw [setIntegral_const, smul_eq_mul, mul_comm]
              _ ≤ ∫ ω in A k, Real.exp (lam * (ω k i : ℝ)) ∂P :=
                    setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                      (latticeWalk_coord_exp_integrable_and_integral d i lam k).1.integrableOn
                      (hA_meas k) fun ω hω ↦
                        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.1.le hlam0)
              _ ≤ ∫ ω in A k, Real.exp (lam * (ω n i : ℝ)) ∂P :=
                    latticeWalk_coord_exp_setIntegral_le d i lam k (hA_piLE k) n
                      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = ∫ ω in (⋃ k ∈ Finset.range (n + 1), A k), Real.exp (lam * (ω n i : ℝ)) ∂P := by
          rw [integral_biUnion_finset _ (fun k _ ↦ hA_meas k) hdisj
            (fun _ _ ↦ (latticeWalk_coord_exp_integrable_and_integral d i lam n).1.integrableOn)]
      _ ≤ ∫ ω, Real.exp (lam * (ω n i : ℝ)) ∂P :=
          setIntegral_le_integral (latticeWalk_coord_exp_integrable_and_integral d i lam n).1
            (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      _ ≤ Real.exp ((n : ℝ) * lam ^ 2 / (d : ℝ)) :=
          (latticeWalk_coord_exp_integrable_and_integral d i lam n).2.trans_le hpow_exp
  rw [Real.exp_sub]; exact (le_div_iff₀' (Real.exp_pos _)).mpr htotal

private lemma latticeWalk_coord_chernoff_abs_max (d : ℕ) [NeZero d] (i : Fin d) (n : ℕ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (S : ℝ) :
    (markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)).real
        {ω | ∃ k ≤ n, S < |(ω k i : ℝ)|} ≤
      2 * Real.exp ((n : ℝ) * lam ^ 2 / (d : ℝ) - lam * S) := by
  let P := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let Upos : Set (ℕ → (Fin d → ℤ)) := {ω | ∃ k ≤ n, S < (ω k i : ℝ)}
  let Uneg : Set (ℕ → (Fin d → ℤ)) := {ω | ∃ k ≤ n, S < -(ω k i : ℝ)}
  have hmeas_pos : MeasurableSet Upos := by
    rw [show Upos = ⋃ k ∈ Finset.range (n + 1),
        (fun ω : ℕ → (Fin d → ℤ) ↦ ω k) ⁻¹' {z : Fin d → ℤ | S < (z i : ℝ)} by ext ω; simp [Upos]]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
  have hm_flip : Measurable fun (ω : ℕ → (Fin d → ℤ)) (m : ℕ) ↦
      flipCoords (fun _ ↦ true) (ω m) :=
    measurable_pi_iff.mpr fun m ↦ Measurable.of_discrete.comp (measurable_pi_apply m)
  have hpre : (fun (ω : ℕ → (Fin d → ℤ)) (m : ℕ) ↦ flipCoords (fun _ ↦ true) (ω m)) ⁻¹' Upos =
      Uneg := by ext ω; simp [Upos, Uneg]
  have hneg_eq : P.real Uneg = P.real Upos := by
    rw [← hpre, measureReal_def, ← Measure.map_apply hm_flip hmeas_pos,
      latticeWalk_markovChainLaw_map_flipCoords, ← measureReal_def]
  have hunion : {ω : ℕ → (Fin d → ℤ) | ∃ k ≤ n, S < |(ω k i : ℝ)|} = Upos ∪ Uneg := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Upos, Uneg, lt_abs]
    exact ⟨fun ⟨k, hk, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨k, hk, h1⟩) (fun h2 ↦ Or.inr ⟨k, hk, h2⟩),
      fun h ↦ h.elim (fun ⟨k, hk, h1⟩ ↦ ⟨k, hk, Or.inl h1⟩) (fun ⟨k, hk, h2⟩ ↦ ⟨k, hk, Or.inr h2⟩)⟩
  calc P.real {ω | ∃ k ≤ n, S < |(ω k i : ℝ)|}
      ≤ P.real Upos + P.real Uneg := hunion ▸ measureReal_union_le Upos Uneg
    _ = 2 * P.real Upos := by rw [hneg_eq]; ring
    _ ≤ 2 * Real.exp ((n : ℝ) * lam ^ 2 / (d : ℝ) - lam * S) :=
        mul_le_mul_of_nonneg_left (latticeWalk_coord_chernoff_upper_max d i n hlam0 hlam1 S)
          zero_le_two

/-- **Centered Chernoff exit-time bound (`≤ n`)**: for $d \ge 1$, $x_0 \in \mathbb{Z}^d$,
$R \ge 0$, and $n \ge 1$, the probability under $\mathbb{P}^{x_0}$ of exiting $B(x_0, R)$ by step
$n$ is at most $2d \exp(-R^2 / (4 d n))$. -/
theorem prob_boxExitTime_latticeBall_le_exp {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ)
    {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    (srwLaw d x₀).real {ω | boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω ≤ n} ≤
      2 * (d : ℝ) * Real.exp (-R ^ 2 / (4 * (d : ℝ) * (n : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let P₀ := markovChainLaw (Measure.dirac (0 : Fin d → ℤ)) (latticeWalk d)
  let E (c : Fin d → ℤ) : Set (ℕ → (Fin d → ℤ)) :=
    {ω | boxExitTime (latticeBall c R : Set (Fin d → ℤ)) ω ≤ n}
  have hE_meas (c : Fin d → ℤ) : MeasurableSet (E c) := by
    rw [show E c = ⋃ k ∈ Finset.range (n + 1),
        (fun ω : ℕ → (Fin d → ℤ) ↦ ω k) ⁻¹' (latticeBall c R : Set (Fin d → ℤ))ᶜ by ext ω; simp [E]]
    exact Finset.measurableSet_biUnion _ fun k _ ↦
      MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
  have hm_add : Measurable fun (ω : ℕ → (Fin d → ℤ)) (k : ℕ) ↦ x₀ + ω k :=
    measurable_pi_iff.mpr fun k ↦ Measurable.of_discrete.comp (measurable_pi_apply k)
  have hpre_add : (fun (ω : ℕ → (Fin d → ℤ)) (k : ℕ) ↦ x₀ + ω k) ⁻¹' E x₀ = E 0 := by
    ext ω; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, boxExitTime_le_iff, Finset.mem_coe]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ not_congr
      (by simpa [add_zero] using mem_latticeBall_add_left x₀ 0 (ω k) R)
  have htrans : (srwLaw d x₀).real (E x₀) = P₀.real (E 0) := by
    rw [srwLaw_eq_markovChainLaw, ← latticeWalk_markovChainLaw_map_add d x₀, measureReal_def,
      Measure.map_apply hm_add (hE_meas x₀), hpre_add, ← measureReal_def]
  change (srwLaw d x₀).real (E x₀) ≤ _; rw [htrans]
  by_cases hnR : (n : ℝ) ≤ R
  · have hnull : P₀ (E 0) = 0 := by
      rw [show E 0 = ⋃ k ∈ Finset.range (n + 1),
          {ω : ℕ → (Fin d → ℤ) | ω k ∉ (latticeBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))} by
        ext ω; simp only [E, Set.mem_ofPred_eq, boxExitTime_le_iff, Set.mem_iUnion,
          Finset.mem_range, Nat.lt_succ_iff, exists_prop]]
      refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k hk ↦ ?_
      rw [show {ω : ℕ → (Fin d → ℤ) | ω k ∉ (latticeBall (0 : Fin d → ℤ) R : Set (Fin d → ℤ))} =
          ⋃ y : {y : Fin d → ℤ // y ∉ latticeBall (0 : Fin d → ℤ) R}, {ω | ω k = y.1} by
        ext ω; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_iUnion, Subtype.exists]
        exact ⟨fun h ↦ ⟨ω k, h, rfl⟩, fun ⟨y, hy, hEq⟩ ↦ hEq ▸ hy⟩]
      refine measure_iUnion_null fun ⟨y, hy⟩ ↦ ?_
      rw [mem_latticeBall, not_le, intL1Dist_comm] at hy
      have hkR : (k : ℝ) ≤ R :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans hnR
      have hzero : srwProb d k 0 y = 0 :=
        srwProb_eq_zero_of_lt_intL1Dist (Nat.cast_lt.mp (hkR.trans_lt hy))
      rw [srwProb_def, srwLaw_eq_markovChainLaw] at hzero
      exact (measureReal_eq_zero_iff (h := measure_ne_top P₀ _)).mp hzero
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · push Not at hnR
    let S : ℝ := R / (d : ℝ)
    let lam : ℝ := R / (2 * (n : ℝ))
    have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one (by positivity)]; linarith
    have hsub_coords : E 0 ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin d)), {ω | ∃ k ≤ n, S < |(ω k i : ℝ)|} := by
      intro ω hω; dsimp only [E] at hω; rw [Set.mem_ofPred_eq, boxExitTime_le_iff] at hω
      obtain ⟨k, hkn, hnot⟩ := hω; rw [Finset.mem_coe, mem_latticeBall, not_le] at hnot
      have hl1_eq : (intL1Dist (ω k) 0 : ℝ) = ∑ i : Fin d, |(ω k i : ℝ)| := by
        rw [intL1Dist_zero_right, intL1Norm_def, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hsum_S : ∑ _i : Fin d, S = R := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ R hd_pos.ne'
      rw [hl1_eq, ← hsum_S] at hnot
      obtain ⟨i, hi_univ, hi_lt⟩ := Finset.exists_lt_of_sum_lt hnot
      exact Set.mem_biUnion hi_univ ⟨k, hkn, hi_lt⟩
    have hexp_eq : (n : ℝ) * lam ^ 2 / (d : ℝ) - lam * S =
        -R ^ 2 / (4 * (d : ℝ) * (n : ℝ)) := by dsimp only [lam, S]; field_simp; ring
    calc P₀.real (E 0)
        ≤ ∑ i : Fin d, P₀.real {ω | ∃ k ≤ n, S < |(ω k i : ℝ)|} :=
          (measureReal_mono hsub_coords (measure_ne_top _ _)).trans
            (measureReal_biUnion_finset_le Finset.univ _)
      _ ≤ ∑ _i : Fin d, 2 * Real.exp (-R ^ 2 / (4 * (d : ℝ) * (n : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦
            hexp_eq ▸ latticeWalk_coord_chernoff_abs_max d i n hlam0 hlam1 S
      _ = 2 * (d : ℝ) * Real.exp (-R ^ 2 / (4 * (d : ℝ) * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Centered Chernoff exit-time bound (`< n`)**: for $d \ge 1$, $x_0 \in \mathbb{Z}^d$,
$R \ge 0$, and $n \ge 1$, the probability under $\mathbb{P}^{x_0}$ of exiting $B(x_0, R)$ strictly
before step $n$ is at most $2d \exp(-R^2 / (4 d n))$. -/
theorem prob_boxExitTime_latticeBall_lt_le_exp {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ)
    {R : ℝ} (hR : 0 ≤ R) {n : ℕ} (hn : 1 ≤ n) :
    (srwLaw d x₀).real {ω | boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω < n} ≤
      2 * (d : ℝ) * Real.exp (-R ^ 2 / (4 * (d : ℝ) * (n : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  have hsub : {ω : ℕ → (Fin d → ℤ) |
      boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω < n} ⊆
      {ω | boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω ≤ n} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred.mp h)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (prob_boxExitTime_latticeBall_le_exp hd x₀ hR hn)

/-- **Off-center refutation of the uncentered exit-time bound**: the upper bound
$2d \exp(-R^2 / (4 d n))$ on $\mathbb{P}^x(\tau_{B(x_0, R)} < n)$ does not hold uniformly over
arbitrary starting points $x \in B(x_0, R)$, since a walk started on the boundary exits in one step
with probability at least $(2d)^{-1}$. -/
theorem not_forall_prob_boxExitTime_latticeBall_lt_le_exp :
    ¬ ∀ {d : ℕ}, 1 ≤ d → ∀ (x₀ x : Fin d → ℤ) {R : ℝ}, 0 ≤ R →
      x ∈ latticeBall x₀ R → ∀ {n : ℕ}, 1 ≤ n →
      (srwLaw d x).real {ω | boxExitTime (latticeBall x₀ R : Set (Fin d → ℤ)) ω < n} ≤
        2 * (d : ℝ) * Real.exp (-R ^ 2 / (4 * (d : ℝ) * (n : ℝ))) := by
  intro hall
  let x : Fin 1 → ℤ := fun _ ↦ 10
  let y : Fin 1 → ℤ := fun _ ↦ 11
  have hx_mem : x ∈ latticeBall (0 : Fin 1 → ℤ) 10 := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_one]; dsimp [x]; norm_num
  have hbound := hall (le_refl 1) 0 x (by norm_num : (0 : ℝ) ≤ 10) hx_mem (by omega : 1 ≤ 2)
  have hy_notMem : y ∉ (latticeBall (0 : Fin 1 → ℤ) 10 : Set (Fin 1 → ℤ)) := by
    rw [Finset.mem_coe, mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_one]
    dsimp [y]; norm_num
  have hsub : {ω : ℕ → (Fin 1 → ℤ) | ω 1 = y} ⊆
      {ω | boxExitTime (latticeBall (0 : Fin 1 → ℤ) 10 : Set (Fin 1 → ℤ)) ω < (2 : ℕ)} :=
    fun ω hω ↦ (boxExitTime_lt_iff _ ω 2).mpr ⟨1, by omega, hω ▸ hy_notMem⟩
  have hp_ge : srwProb 1 1 x y ≤
      (srwLaw 1 x).real
        {ω | boxExitTime (latticeBall (0 : Fin 1 → ℤ) 10 : Set (Fin 1 → ℤ)) ω < (2 : ℕ)} := by
    rw [srwProb_def]; exact measureReal_mono hsub (measure_ne_top _ _)
  have hadj : (SimpleGraph.latticeGraph 1).Adj x y := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      intL1Dist_def, intL1Norm_def, Fin.sum_univ_one]
    dsimp [x, y]
  have hp_val : srwProb 1 1 x y = 1 / 2 := by rw [srwProb_one, ite_eq_left hadj]; norm_num
  have hexp_le : 2 * ((1 : ℕ) : ℝ) *
      Real.exp (-(10 : ℝ) ^ 2 / (4 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) ≤ 1 / 8 := by
    have h2 : Real.exp (-(10 : ℝ) ^ 2 / (4 * ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by norm_num)
    have he4 : (16 : ℝ) ≤ Real.exp 4 :=
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.exp 1) ^ 4 :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hprod : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    have he_neg4 : Real.exp (-4) ≤ 1 / 16 := by nlinarith [Real.exp_pos (-4 : ℝ)]
    have h1_cast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    linarith
  have hbad : (1 / 2 : ℝ) ≤ 1 / 8 := (hp_val ▸ hp_ge).trans (hbound.trans hexp_le)
  norm_num at hbad

end ChernoffExit

/-! ### 2. Gaussian Upper Bound (`\label{p:gb}`(b)) and Planar Witness -/

section GaussianUpper

private lemma sum_srwProb_le_prob_boxExitTime (d m : ℕ) (x : Fin d → ℤ) (r : ℝ)
    (S : Finset (Fin d → ℤ)) (hS : ∀ z ∈ S, z ∉ latticeBall x r) :
    ∑ z ∈ S, srwProb d m x z ≤
      (srwLaw d x).real {ω | boxExitTime (latticeBall x r : Set (Fin d → ℤ)) ω ≤ m} := by
  by_cases hd : d = 0
  · subst hd; simp [srwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (Fin d → ℤ))
        (fun z ↦ {ω : ℕ → (Fin d → ℤ) | ω m = z}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hunion_sub : (⋃ z ∈ S, {ω : ℕ → (Fin d → ℤ) | ω m = z}) ⊆
        {ω | boxExitTime (latticeBall x r : Set (Fin d → ℤ)) ω ≤ m} := by
      intro ω hω
      rcases Set.mem_iUnion₂.mp hω with ⟨z, hzS, hz_eq⟩
      rw [Set.mem_ofPred_eq] at hz_eq
      exact (boxExitTime_le_iff _ ω m).mpr ⟨m, le_rfl, hz_eq ▸ hS z hzS⟩
    calc ∑ z ∈ S, srwProb d m x z
        = (srwLaw d x).real (⋃ z ∈ S, {ω : ℕ → (Fin d → ℤ) | ω m = z}) := by
            rw [measureReal_biUnion_finset hdisj
              (fun z _ ↦ (measurableSet_singleton z).preimage (measurable_pi_apply m))
              (fun _ _ ↦ measure_ne_top _ _)]
            simp_rw [srwProb_def]
      _ ≤ (srwLaw d x).real {ω | boxExitTime (latticeBall x r : Set (Fin d → ℤ)) ω ≤ m} :=
            measureReal_mono hunion_sub (measure_ne_top _ _)

/-- **Gaussian upper bound**: for every $d \ge 1$, there exist constants $U_1, U_2 > 0$ such that
for all $x, y \in \mathbb{Z}^d$ and $n \in \mathbb{N}$,
$p_n(x, y) \le U_1 (\max\{n, 1\})^{-d/2} \exp(-U_2 d(x, y)^2 / \max\{n, 1\})$. -/
theorem exists_srwProb_gaussian_upper {d : ℕ} (hd : 1 ≤ d) :
    ∃ U₁ > 0, ∃ U₂ > 0, ∀ (x y : Fin d → ℤ) (n : ℕ),
      srwProb d n x y ≤
        U₁ / ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-U₂ * (intL1Dist x y : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  obtain ⟨N₁, hN₁, hnear⟩ := exists_srwProb_nearDiag_upper hd
  let U₁ : ℝ := max (N₁ * Real.exp 1) (4 * (d : ℝ) * N₁ * (3 : ℝ) ^ ((d : ℝ) / 2))
  let U₂ : ℝ := 1 / (36 * (d : ℝ))
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hU₂_pos : 0 < U₂ := by positivity
  have hU₂_le1 : U₂ ≤ 1 := by dsimp [U₂]; rw [div_le_one (by positivity)]; linarith
  refine ⟨U₁, hU₁_pos, U₂, hU₂_pos, fun x y n ↦ ?_⟩
  let u : ℕ := intL1Dist x y
  by_cases hnu : n < u
  · rw [srwProb_eq_zero_of_lt_intL1Dist hnu]; positivity
  · by_cases husq : u ^ 2 ≤ n
    · have hRatio : (u : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)))]
        exact ((by exact_mod_cast husq : (u : ℝ) ^ 2 ≤ (n : ℝ))).trans
          (Nat.cast_le.mpr (le_max_left n 1))
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-U₂ * (u : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : U₂ * ((u : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ)) ≤ 1 :=
          (mul_le_of_le_one_right hU₂_pos.le hRatio).trans hU₂_le1
        rw [neg_mul, neg_div]; linarith [mul_div_assoc U₂ ((u : ℝ) ^ 2) (((max n 1 : ℕ) : ℝ))]
      have hprod1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
      have hrpow_pos : 0 < ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) :=
        Real.rpow_pos_of_pos
          (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1))) _
      calc srwProb d n x y
          ≤ (N₁ * Real.exp 1) / ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-1) := by
            simpa [mul_div_right_comm, mul_assoc, hprod1] using hnear x y n
        _ ≤ U₁ / ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
              Real.exp (-U₂ * (u : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hrpow_pos.le) hexp_ge
              (Real.exp_pos _).le (by positivity)
    · push Not at hnu husq
      have hu_ge2 : 2 ≤ u := by by_contra! hu1; interval_cases u <;> simp_all
      have hn_ge2 : 2 ≤ n := hu_ge2.trans hnu
      rw [max_eq_left (by omega : 1 ≤ n)]
      let m : ℕ := n / 2; let m' : ℕ := n - m
      have hm1 : 1 ≤ m := by omega
      have hm'1 : 1 ≤ m' := by omega
      have hsum_m : m + m' = n := by omega
      have hm_le_n : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
      have hm'_le_n : (m' : ℝ) ≤ n := by exact_mod_cast (by omega : m' ≤ n)
      have hn3_le_m : (n : ℝ) / 3 ≤ m := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ m * 3)
      have hn3_le_m' : (n : ℝ) / 3 ≤ m' := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ m' * 3)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr (by omega)
      let r' : ℝ := (u : ℝ) / 3
      have hr'_nn : 0 ≤ r' := by positivity
      classical
      let F := latticeBall x (m : ℝ)
      let F₁ := {z ∈ F | z ∉ latticeBall x r'}
      let F₂ := {z ∈ F | z ∈ latticeBall x r'}
      have hF_split : srwProb d n x y =
          (∑ z ∈ F₁, srwProb d m x z * srwProb d m' z y) +
            (∑ z ∈ F₂, srwProb d m x z * srwProb d m' z y) := by
        rw [← hsum_m, srwProb_add_eq_sum_latticeBall]
        exact (Finset.sum_filter_add_sum_filter_not F (fun z ↦ z ∉ latticeBall x r')
          (fun z ↦ srwProb d m x z * srwProb d m' z y)).symm.trans
          (by congr 2; ext z; simp only [F₂, Finset.mem_filter, not_not])
      have hF₂_not_y : ∀ z ∈ F₂, z ∉ latticeBall y r' := fun z hz hyz ↦ by
        have hxz : (intL1Dist z x : ℝ) ≤ (u : ℝ) / 3 :=
          mem_latticeBall.mp (Finset.mem_filter.mp hz).2
        have hyz' : (intL1Dist z y : ℝ) ≤ (u : ℝ) / 3 := mem_latticeBall.mp hyz
        have htri : (u : ℝ) ≤ (intL1Dist z x : ℝ) + (intL1Dist z y : ℝ) := by
          rw [intL1Dist_comm z x]; exact_mod_cast intL1Dist_triangle x z y
        linarith [show (0 : ℝ) < u from Nat.cast_pos.mpr (by omega)]
      have hrpow_bound {k : ℕ} (hk1 : 1 ≤ k) (hk_ge : (n : ℝ) / 3 ≤ k) :
          N₁ / ((max k 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) ≤
            (N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) := by
        rw [max_eq_left hk1]
        have hrpow_ge : ((n : ℝ) / 3) ^ ((d : ℝ) / 2) ≤ (k : ℝ) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hk_ge (by positivity)
        have hdiv_rpow : N₁ / ((n : ℝ) / 3) ^ ((d : ℝ) / 2) =
            (N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) := by
          rw [Real.div_rpow hn_pos.le (by norm_num)]; field_simp
        exact (div_le_div_of_nonneg_left hN₁.le
          (Real.rpow_pos_of_pos (by positivity) _) hrpow_ge).trans_eq hdiv_rpow
      have hexp_bound {k : ℕ} (hk_pos : (0 : ℝ) < k) (hk_le : (k : ℝ) ≤ n) :
          Real.exp (-r' ^ 2 / (4 * (d : ℝ) * (k : ℝ))) ≤
            Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (u : ℝ) ^ 2 / (36 * (d : ℝ) * (n : ℝ)) ≤ r' ^ 2 / (4 * (d : ℝ) * (k : ℝ)) := by
          rw [show r' ^ 2 / (4 * (d : ℝ) * (k : ℝ)) =
              (u : ℝ) ^ 2 / (36 * (d : ℝ) * (k : ℝ)) by dsimp [r']; ring]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hk_le (by positivity))
        have h2 : U₂ * (u : ℝ) ^ 2 / (n : ℝ) = (u : ℝ) ^ 2 / (36 * (d : ℝ) * (n : ℝ)) := by
          dsimp [U₂]; ring
        rw [neg_div, neg_mul, neg_div]; linarith
      have hsum1 : ∑ z ∈ F₁, srwProb d m x z * srwProb d m' z y ≤
          (2 * (d : ℝ) * N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ)) :=
        calc ∑ z ∈ F₁, srwProb d m x z * srwProb d m' z y
            ≤ (∑ z ∈ F₁, srwProb d m x z) *
                ((N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                ((hnear z y m').trans (hrpow_bound hm'1 hn3_le_m')) (srwProb_nonneg _ _ _ _)
          _ ≤ (2 * (d : ℝ) * Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ))) *
                ((N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right
                ((sum_srwProb_le_prob_boxExitTime d m x r' F₁
                  (fun _ hz ↦ (Finset.mem_filter.mp hz).2)).trans
                  ((prob_boxExitTime_latticeBall_le_exp hd x hr'_nn hm1).trans
                    (mul_le_mul_of_nonneg_left (hexp_bound hm_pos hm_le_n) (by positivity))))
                (by positivity)
          _ = (2 * (d : ℝ) * N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) *
                Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ)) := by ring
      have hsum2 : ∑ z ∈ F₂, srwProb d m x z * srwProb d m' z y ≤
          (2 * (d : ℝ) * N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ)) :=
        calc ∑ z ∈ F₂, srwProb d m x z * srwProb d m' z y
            = ∑ z ∈ F₂, srwProb d m x z * srwProb d m' y z :=
              Finset.sum_congr rfl fun z _ ↦ by rw [srwProb_symm d m' z y]
          _ ≤ ((N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) *
                (∑ z ∈ F₂, srwProb d m' y z) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
                ((hnear x z m).trans (hrpow_bound hm1 hn3_le_m)) (srwProb_nonneg _ _ _ _)
          _ ≤ ((N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) *
                (2 * (d : ℝ) * Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left
                ((sum_srwProb_le_prob_boxExitTime d m' y r' F₂ hF₂_not_y).trans
                  ((prob_boxExitTime_latticeBall_le_exp hd y hr'_nn hm'1).trans
                    (mul_le_mul_of_nonneg_left (hexp_bound hm'_pos hm'_le_n) (by positivity))))
                (by positivity)
          _ = (2 * (d : ℝ) * N₁ * (3 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) *
                Real.exp (-U₂ * (u : ℝ) ^ 2 / (n : ℝ)) := by ring
      rw [hF_split]
      exact ((add_le_add hsum1 hsum2).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hn_pos _).le)
          (Real.exp_pos _).le)

/-- **Two-sided Gaussian heat-kernel bounds** (`\label{p:gb}`): for every
dimension $d \ge 1$, there exist constants $c_1, c_2, c_3, c_4 > 0$ such that for all
$x, y \in \mathbb{Z}^d$,
(a) $c_1 n^{-d/2} \exp(-c_2 d(x, y)^2 / n) \le p_n(x, y) + p_{n+1}(x, y)$ whenever
    $n \ge \max\{1, d(x, y)\}$, and
(b) $p_n(x, y) \le c_3 (\max\{n, 1\})^{-d/2} \exp(-c_4 d(x, y)^2 / \max\{n, 1\})$ for all
    $n \in \mathbb{N}$. -/
theorem exists_srwProb_gaussian_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ c₄ > 0,
      (∀ (x y : Fin d → ℤ) ⦃n : ℕ⦄, max 1 (intL1Dist x y) ≤ n →
        c₁ / (n : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-c₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
          srwProb d n x y + srwProb d (n + 1) x y) ∧
      (∀ (x y : Fin d → ℤ) (n : ℕ),
        srwProb d n x y ≤
          c₃ / ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-c₄ * (intL1Dist x y : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ))) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hlow⟩ := exists_srwProb_gaussian_lower hd
  obtain ⟨c₃, hc₃, c₄, hc₄, hupp⟩ := exists_srwProb_gaussian_upper hd
  exact ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, hlow, hupp⟩

/-- Concrete planar non-vacuity witness at $d = 2$, $x = 0$, $y = (1, 1) \in \mathbb{Z}^2$, and
$n = 2$, jointly satisfying $1 \le 2$ and $\max\{1, d(0, y)\} \le 2$ with
$p_2(0, y) = 1 / 8$ and $p_2(0, y) + p_3(0, y) > 0$. -/
theorem srwProb_two_gaussian_witness :
    let y : Fin 2 → ℤ := ![1, 1]
    (1 ≤ (2 : ℕ)) ∧ max 1 (intL1Dist 0 y) ≤ 2 ∧
      srwProb 2 2 0 y = 1 / 8 ∧ 0 < srwProb 2 2 0 y + srwProb 2 3 0 y := by
  intro y
  have hy_eq : y = intAxisPoint 2 0 1 + intAxisPoint 2 1 1 := by ext i; fin_cases i <;> rfl
  obtain ⟨_, _, hprob, _, _⟩ := latticeWalk_two_local_clt_diag_witness
  have hl1 : intL1Dist 0 y = 2 := by
    rw [intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]
  have hp2 : srwProb 2 2 0 y = 1 / 8 := by rw [srwProb_eq_latticeWalk_pow, hy_eq]; exact hprob
  exact ⟨by omega, by rw [hl1]; omega, hp2, by linarith [hp2, srwProb_nonneg 2 3 0 y]⟩

end GaussianUpper

end Papers.arxiv_2201_11947
end
end
