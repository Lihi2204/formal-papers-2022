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

public import Papers.arxiv_2201_11947.GaussianUpperBound
public import Papers.arxiv_2201_11947.Defs

/-!
# Killed-Gaussian Transition Probability Bounds on Lattice Balls

Gaussian transition bounds for the simple symmetric random walk killed upon exiting an $\ell^1$
lattice ball $B(x_0, R) \subseteq \mathbb{Z}^d$ (`arXiv:2201.11947v2`), proved under standard
Lean axioms:
1. **Domain monotonicity, parity vanishing, and first-exit decomposition**: set-inclusion
   monotonicity `killedSrwProb_mono_set`, bipartite parity vanishing
   `killedSrwProb_eq_zero_of_not_even`, first-exit splitting `srwProb_eq_killedSrwProb_add_exit`,
   and the exterior-boundary reflection inequalities `exit_prob_le_of_extBoundary_bound` and
   `srwProb_sub_sup_le_killedSrwProb_latticeBall`.
2. **Unimodality and small-displacement killed lower bound**: monotonicity of
   $m \mapsto c_1 m^{-p} \exp(-a / m)$ on $(0, a / p]$ and the small-displacement killed two-step
   lower bound on $B(x_0, R)$ for $d(x, y) \le \delta R$ and
   $\max\{1, d(x, y)\} \le n \le \gamma R^2$.
3. **Full killed-Gaussian lower bound via parity-sliced ball chaining**: two-step Gaussian lower
   bound `exists_killedSrwProb_gaussian_lower` on $B(x_0, R)$ for all $R \ge 2$,
   $x, y \in B(x_0, R / 2)$, and $\max\{1, d(x, y)\} \le n \le R^2$, together with a concrete
   planar witness at $d = 2$.

## Main declarations

- `Papers.«arxiv-2201.11947».killedSrwProb_mono_set`,
  `Papers.«arxiv-2201.11947».killedSrwProb_eq_zero_of_not_even`,
  `Papers.«arxiv-2201.11947».srwProb_eq_killedSrwProb_add_exit`,
  `Papers.«arxiv-2201.11947».exit_prob_le_of_extBoundary_bound`,
  `Papers.«arxiv-2201.11947».srwProb_sub_sup_le_killedSrwProb_latticeBall`
- `Papers.«arxiv-2201.11947».exists_killedSrwProb_gaussian_lower`,
  `Papers.«arxiv-2201.11947».killedSrwProb_two_gaussian_witness`

## Source correspondence

- `arXiv:2201.11947v2` (`arxiv_submissionv3.tex`): Section 4
  (lines 680–777), `\label{l:kdb}`, `\label{eq:kldb}`, `\label{eq:baB}`, `\label{eq:delta}`,
  `\label{eq:kudbr0}`, `\label{eq:kudb}`, `\label{eqa:kbstep1}`, `\label{eqa:kbstep2}`. To prove
  `\label{l:kdb}` uniformly across $d(x, y) \le R$ (including $d(x, y) < \delta R$ with
  $\gamma R^2 < n \le R^2$), the formalization chooses a fixed step count
  $m \ge \max\{64 / \delta, 64 / \gamma\}$, slices intermediate balls by parity inside $B(x_0, R)$,
  and applies `\label{eq:delta}` on local balls $B(w, R / 4) \subseteq B(x_0, R)$.

-/

public section
noncomputable section

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

namespace Papers.arxiv_2201_11947

/-! ### 1. Monotonicity, Parity Vanishing, and First-Exit Decomposition (`\label{eq:baB}`) -/

/-- Domain monotonicity of `killedSrwProb`: if $D_1 \subseteq D_2$, then
$p_n^{D_1}(x, y) \le p_n^{D_2}(x, y)$. -/
theorem killedSrwProb_mono_set (d : ℕ) {D₁ D₂ : Set (Fin d → ℤ)} (hD : D₁ ⊆ D₂) (n : ℕ)
    (x y : Fin d → ℤ) : killedSrwProb d D₁ n x y ≤ killedSrwProb d D₂ n x y := by
  by_cases hd : d = 0
  · subst hd; simp [killedSrwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    rw [killedSrwProb_def, killedSrwProb_def]
    refine measureReal_mono (fun ω hω ↦ ⟨hω.1, ?_⟩) (measure_ne_top _ _)
    rw [lt_boxExitTime_iff]
    exact fun k hk ↦ hD ((lt_boxExitTime_iff D₁ ω n).mp hω.2 k hk)

/-- Bipartite parity vanishing for `killedSrwProb`: for $d \ge 1$, if $n + d(x, y)$ is not even,
then `killedSrwProb d D n x y = 0`. -/
theorem killedSrwProb_eq_zero_of_not_even {d : ℕ} (hd : 1 ≤ d) (D : Set (Fin d → ℤ)) (n : ℕ)
    (x y : Fin d → ℤ) (h : ¬ Even (n + intL1Dist x y)) : killedSrwProb d D n x y = 0 := by
  have : NeZero d := ⟨by omega⟩
  have hsrw : srwProb d n x y = 0 := by
    rw [srwProb_eq_latticeWalk_pow]
    exact latticeWalk_pow_real_singleton_eq_zero_of_not_even d n x y h
  exact le_antisymm ((killedSrwProb_le_srwProb d D n x y).trans_eq hsrw)
    (killedSrwProb_nonneg d D n x y)

/-- First-exit decomposition of $p_n(x, y)$ into the killed transition probability $p_n^D(x, y)$
and the probability of reaching $y$ at step $n$ after exiting $D$ by step $n$. -/
theorem srwProb_eq_killedSrwProb_add_exit (d : ℕ) (D : Set (Fin d → ℤ)) (n : ℕ)
    (x y : Fin d → ℤ) : srwProb d n x y = killedSrwProb d D n x y +
      (srwLaw d x).real {ω | ω n = y ∧ boxExitTime D ω ≤ n} := by
  by_cases hd : d = 0
  · subst hd; simp [srwProb_def, killedSrwProb_def, srwLaw_def]
  · have : NeZero d := ⟨hd⟩
    let S₁ : Set (ℕ → (Fin d → ℤ)) := {ω | ω n = y ∧ (n : ℕ∞) < boxExitTime D ω}
    let S₂ : Set (ℕ → (Fin d → ℤ)) := {ω | ω n = y ∧ boxExitTime D ω ≤ n}
    have hunion : {ω : ℕ → (Fin d → ℤ) | ω n = y} = S₁ ∪ S₂ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂]
      exact ⟨fun h ↦ (lt_or_ge (n : ℕ∞) (boxExitTime D ω)).elim
        (fun hlt ↦ Or.inl ⟨h, hlt⟩) (fun hle ↦ Or.inr ⟨h, hle⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint S₁ S₂ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge h2.2) h1.2
    have hmeas_exit : MeasurableSet {ω : ℕ → (Fin d → ℤ) | boxExitTime D ω ≤ n} := by
      rw [show {ω : ℕ → (Fin d → ℤ) | boxExitTime D ω ≤ n} =
          ⋃ k ∈ Finset.range (n + 1), (fun ω : ℕ → (Fin d → ℤ) ↦ ω k) ⁻¹' Dᶜ by
        ext ω; simp [boxExitTime_le_iff]]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        MeasurableSet.of_discrete.preimage (measurable_pi_apply k)
    have hmeas₂ : MeasurableSet S₂ :=
      ((measurableSet_singleton y).preimage (measurable_pi_apply n)).inter hmeas_exit
    rw [srwProb_def, killedSrwProb_def, hunion]
    exact measureReal_union hdisj hmeas₂ (measure_ne_top _ _) (measure_ne_top _ _)

private lemma latticeWalk_eq_sum_neighborFinset' (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    latticeWalk d x =
      (2 * (d : ℝ≥0∞))⁻¹ •
        ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, Measure.dirac y := by
  apply Measure.ext_iff_singleton.mpr; intro z
  simp only [smul_apply, sum_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton z)]
  rw [← SimpleGraph.transitionKernelOfMatrix_srwMatrix_latticeGraph d,
    Kernel.transitionKernelOfMatrix_apply_singleton]
  by_cases hz : z ∈ (SimpleGraph.latticeGraph d).neighborFinset x
  · have hadj : (SimpleGraph.latticeGraph d).Adj x z :=
      ((SimpleGraph.latticeGraph d).mem_neighborFinset x z).mp hz
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d)); positivity
    rw [(SimpleGraph.latticeGraph d).srwMatrix_of_adj hadj, SimpleGraph.degree_latticeGraph,
      Nat.cast_mul, Nat.cast_ofNat, ENNReal.ofReal_inv_of_pos hd_pos,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
      Finset.sum_eq_single z
        (fun y _ hyz ↦ Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyz) _)
        (fun hnot ↦ (hnot hz).elim),
      Set.indicator_of_mem (Set.mem_singleton z) _, Pi.one_apply, mul_one]
  · have hnot : ¬ (SimpleGraph.latticeGraph d).Adj x z := by
      rwa [← (SimpleGraph.latticeGraph d).mem_neighborFinset]
    rw [(SimpleGraph.latticeGraph d).srwMatrix_of_not_adj hnot, ENNReal.ofReal_zero,
      Finset.sum_eq_zero fun y hy ↦
        Set.indicator_of_notMem (fun hzy : y ∈ ({z} : Set _) ↦ hz (hzy ▸ hy)) _, mul_zero]

private lemma srwLaw_not_adj_succ_null (d : ℕ) [NeZero d] (x : Fin d → ℤ) (k : ℕ) :
    srwLaw d x {ω | ¬ (SimpleGraph.latticeGraph d).Adj (ω k) (ω (k + 1))} = 0 := by
  rw [srwLaw_eq_markovChainLaw]
  let S : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | ¬ (SimpleGraph.latticeGraph d).Adj p.1 p.2}
  have hmp : Measurable fun ω : ℕ → Fin d → ℤ ↦ (ω k, ω (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hpre : {ω : ℕ → Fin d → ℤ | ¬ (SimpleGraph.latticeGraph d).Adj (ω k) (ω (k + 1))} =
      (fun ω ↦ (ω k, ω (k + 1))) ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply hmp MeasurableSet.of_discrete,
    markovChainLaw_map_pair_succ (Measure.dirac x) (latticeWalk d) k,
    Measure.compProd_apply MeasurableSet.of_discrete]
  have hstep (y : Fin d → ℤ) : latticeWalk d y (Prod.mk y ⁻¹' S) = 0 := by
    rw [latticeWalk_eq_sum_neighborFinset' d y]
    simp only [smul_apply, sum_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [Finset.sum_eq_zero fun z hz ↦ Set.indicator_of_notMem
      (fun hmem : z ∈ Prod.mk y ⁻¹' S ↦
        hmem (((SimpleGraph.latticeGraph d).mem_neighborFinset y z).mp hz)) _, mul_zero]
  simp [hstep]

private lemma firstExit_prefix_mul_srwProb (d : ℕ) [NeZero d] (B : Finset (Fin d → ℤ))
    {k n : ℕ} (hkn : k ≤ n) (x y z : Fin d → ℤ) :
    (srwLaw d x).real ({ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} ∩ {ω | ω n = y}) =
      (srwLaw d x).real {ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} * srwProb d (n - k) z y := by
  let A : Set (Fin (k + 1) → Fin d → ℤ) :=
    {w | (∀ j : Fin (k + 1), j.1 < k → w j ∈ B) ∧ w (Fin.last k) = z}
  let H : Set (ℕ → (Fin d → ℤ)) := (fun (ω : ℕ → (Fin d → ℤ)) (j : Fin (k + 1)) ↦ ω j.1) ⁻¹' A
  have hH : H = {ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} := by
    ext ω; simp only [H, A, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, by omega⟩ hj, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 j.1 hj, h2⟩⟩
  let G : Set (ℕ → (Fin d → ℤ)) := {η | η (n - k) = y}
  have hG : MeasurableSet G := (measurableSet_singleton y).preimage (measurable_pi_apply (n - k))
  have hshift_G : {ω : ℕ → (Fin d → ℤ) | ω n = y} = (shift (Fin d → ℤ))^[k] ⁻¹' G := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, G, shift_iterate_apply]
    rw [show n - k + k = n by omega]
  have hmarkov : (((srwLaw d x).restrict H).map (shift (Fin d → ℤ))^[k]) =
      markovChainLaw ((((srwLaw d x).restrict H).map fun ω ↦ ω k)) (latticeWalk d) := by
    rw [srwLaw_eq_markovChainLaw]; exact Measure.markovChainLaw_restrict_map_shift_iterate
      (Measure.dirac x) (latticeWalk d) k (A := A) MeasurableSet.of_discrete
  have henn : srwLaw d x ({ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} ∩ {ω | ω n = y}) =
      srwLaw d x {ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} * srwLaw d z G :=
    calc srwLaw d x ({ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} ∩ {ω | ω n = y})
        = (((srwLaw d x).restrict H).map (shift (Fin d → ℤ))^[k]) G := by
          rw [← hH, hshift_G, Measure.map_apply (measurable_shift_iterate k) hG,
            Measure.restrict_apply (hG.preimage (measurable_shift_iterate k)), Set.inter_comm]
      _ = ∫⁻ ω in H, srwLaw d (ω k) G ∂(srwLaw d x) := by
          rw [hmarkov, Measure.markovChainLaw_eq_comp,
            Measure.bind_apply hG (Kernel.aemeasurable _),
            lintegral_map (Kernel.measurable_coe _ hG) (measurable_pi_apply k)]
          exact lintegral_congr fun ω ↦ by
            simp [srwLaw_eq_markovChainLaw, Measure.markovChainLaw_eq_comp]
      _ = ∫⁻ _ω in H, srwLaw d z G ∂(srwLaw d x) :=
          setLIntegral_congr_fun (MeasurableSet.of_discrete.preimage (by fun_prop))
            fun ω hω ↦ by rw [hH] at hω; rw [hω.2]
      _ = srwLaw d x {ω | (∀ j < k, ω j ∈ B) ∧ ω k = z} * srwLaw d z G := by
          rw [setLIntegral_const, hH, mul_comm]
  rw [measureReal_def, henn, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← srwProb_def]

/-- **First-exit exterior-boundary bound**: for $d \ge 1$, finite $B \subseteq \mathbb{Z}^d$,
$x, y \in B$, and $n \in \mathbb{N}$, if $0 \le M$ bounds $p_m(z, y)$ over all $z \in \partial B$
and $1 \le m \le n$, then $\mathbb{P}^x(X_n = y,\, \tau_B \le n) \le M$. -/
theorem exit_prob_le_of_extBoundary_bound {d : ℕ} (hd : 1 ≤ d) {B : Finset (Fin d → ℤ)}
    {x y : Fin d → ℤ} (hx : x ∈ B) (hy : y ∈ B) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ finsetExtBoundary B, ∀ m, 1 ≤ m → m ≤ n → srwProb d m z y ≤ M) :
    (srwLaw d x).real {ω | ω n = y ∧ boxExitTime (B : Set (Fin d → ℤ)) ω ≤ n} ≤ M := by
  have : NeZero d := ⟨by omega⟩
  let F (p : ℕ × (Fin d → ℤ)) : Set (ℕ → (Fin d → ℤ)) :=
    {ω | (∀ j < p.1, ω j ∈ B) ∧ ω p.1 = p.2}
  let I : Finset (ℕ × (Fin d → ℤ)) := Finset.Icc 1 (n - 1) ×ˢ finsetExtBoundary B
  have hF_meas (p : ℕ × (Fin d → ℤ)) : MeasurableSet (F p) := by
    let A : Set (Fin (p.1 + 1) → Fin d → ℤ) :=
      {w | (∀ j : Fin (p.1 + 1), j.1 < p.1 → w j ∈ B) ∧ w (Fin.last p.1) = p.2}
    have hpre : F p = (fun (ω : ℕ → (Fin d → ℤ)) (j : Fin (p.1 + 1)) ↦ ω j.1) ⁻¹' A := by
      ext ω; simp only [F, A, Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 j.1 hj, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun j hj ↦ h1 ⟨j, by omega⟩ hj, h2⟩⟩
    rw [hpre]; exact MeasurableSet.of_discrete.preimage (by fun_prop)
  have hF_disj : Set.PairwiseDisjoint (I : Set (ℕ × (Fin d → ℤ))) F := by
    intro p hp q hq hne
    change Disjoint (F p) (F q)
    rw [Set.disjoint_left]; intro ω hpω hqω
    have hp_not : p.2 ∉ B := (mem_finsetExtBoundary.mp (Finset.mem_product.mp hp).2).1
    have hq_not : q.2 ∉ B := (mem_finsetExtBoundary.mp (Finset.mem_product.mp hq).2).1
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact hp_not (hpω.2 ▸ hqω.1 p.1 hlt)
    · exact hne (Prod.ext heq (hpω.2.symm.trans (heq ▸ hqω.2)))
    · exact hq_not (hqω.2 ▸ hpω.1 q.1 hgt)
  have hFY_disj : Set.PairwiseDisjoint (I : Set (ℕ × (Fin d → ℤ)))
      (fun p ↦ F p ∩ {ω | ω n = y}) := fun p hp q hq hne ↦
    (hF_disj hp hq hne).mono Set.inter_subset_left Set.inter_subset_left
  have hFY_meas (p : ℕ × (Fin d → ℤ)) : MeasurableSet (F p ∩ {ω | ω n = y}) :=
    (hF_meas p).inter ((measurableSet_singleton y).preimage (measurable_pi_apply n))
  let N : Set (ℕ → (Fin d → ℤ)) :=
    {ω | ¬ ω 0 = x} ∪ ⋃ j : ℕ, {ω | ¬ (SimpleGraph.latticeGraph d).Adj (ω j) (ω (j + 1))}
  have hN_null : srwLaw d x N = 0 := by
    have h0 : srwLaw d x {ω | ¬ ω 0 = x} = 0 :=
      srwLaw_eq_markovChainLaw d x ▸
        ae_iff.mp (markovChainLaw_dirac_ae_apply_zero (latticeWalk d) x)
    exact measure_union_null h0 (measure_iUnion_null (srwLaw_not_adj_succ_null d x))
  have hsub : {ω : ℕ → (Fin d → ℤ) | ω n = y ∧ boxExitTime (B : Set (Fin d → ℤ)) ω ≤ n} ⊆
      (⋃ p ∈ I, (F p ∩ {ω | ω n = y})) ∪ N := by
    intro ω ⟨hωn, hexit⟩
    by_cases hbad : ω ∈ N
    · exact Or.inr hbad
    · refine Or.inl ?_
      have hgood : ω 0 = x ∧ ∀ j : ℕ, (SimpleGraph.latticeGraph d).Adj (ω j) (ω (j + 1)) := by
        simp only [N, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
          not_not] at hbad
        exact hbad
      rw [boxExitTime_le_iff] at hexit
      classical
      let k : ℕ := Nat.find hexit
      have hk_spec : k ≤ n ∧ ω k ∉ (B : Set (Fin d → ℤ)) := Nat.find_spec hexit
      have hk_min : ∀ j < k, ω j ∈ B := fun j hj ↦ by
        by_contra hnot
        exact Nat.find_min hexit hj ⟨hj.le.trans hk_spec.1, by simpa using hnot⟩
      have hk_ne0 : k ≠ 0 := fun h0 ↦ hk_spec.2 (by simpa [h0, hgood.1] using hx)
      have hk_nen : k ≠ n := fun hn ↦ hk_spec.2 (by simpa [hn, hωn] using hy)
      have hk_Icc : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hk_ext : ω k ∈ finsetExtBoundary B := mem_finsetExtBoundary.mpr
        ⟨by simpa using hk_spec.2, ω (k - 1), hk_min (k - 1) (by omega),
          by simpa [show k - 1 + 1 = k by omega] using hgood.2 (k - 1)⟩
      exact Set.mem_biUnion (Finset.mem_product.mpr ⟨hk_Icc, hk_ext⟩)
        (show ω ∈ F (k, ω k) ∩ {ω | ω n = y} from ⟨⟨hk_min, rfl⟩, hωn⟩)
  have hle_union : (srwLaw d x).real
      {ω | ω n = y ∧ boxExitTime (B : Set (Fin d → ℤ)) ω ≤ n} ≤
      (srwLaw d x).real (⋃ p ∈ I, (F p ∩ {ω | ω n = y})) := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    exact (measure_mono hsub).trans
      ((measure_union_le _ N).trans_eq (by rw [hN_null, add_zero]))
  have hsum_F_le_one : ∑ p ∈ I, (srwLaw d x).real (F p) ≤ 1 := by
    rw [← measureReal_biUnion_finset hF_disj (fun p _ ↦ hF_meas p)
      (fun _ _ ↦ measure_ne_top _ _)]
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  calc (srwLaw d x).real {ω | ω n = y ∧ boxExitTime (B : Set (Fin d → ℤ)) ω ≤ n}
      ≤ (srwLaw d x).real (⋃ p ∈ I, (F p ∩ {ω | ω n = y})) := hle_union
    _ = ∑ p ∈ I, (srwLaw d x).real (F p ∩ {ω | ω n = y}) :=
        measureReal_biUnion_finset hFY_disj (fun p _ ↦ hFY_meas p)
          (fun _ _ ↦ measure_ne_top _ _)
    _ = ∑ p ∈ I, (srwLaw d x).real (F p) * srwProb d (n - p.1) p.2 y := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hk_Icc := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
        exact firstExit_prefix_mul_srwProb d B (by omega) x y p.2
    _ ≤ ∑ p ∈ I, (srwLaw d x).real (F p) * M := by
        refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        obtain ⟨hk_Icc, hz_ext⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_Icc] at hk_Icc
        exact hbound p.2 hz_ext (n - p.1) (by omega) (by omega)
    _ = (∑ p ∈ I, (srwLaw d x).real (F p)) * M := (Finset.sum_mul _ _ M).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hsum_F_le_one hM
    _ = M := one_mul M

/-- Lower bound $p_n^B(x, y) \ge p_n(x, y) - M$ for $x, y \in B$ whenever $M \ge 0$ dominates
$p_m(z, y)$ over $z \in \partial B$ and $1 \le m \le n$. -/
theorem srwProb_sub_le_killedSrwProb {d : ℕ} (hd : 1 ≤ d) {B : Finset (Fin d → ℤ)}
    {x y : Fin d → ℤ} (hx : x ∈ B) (hy : y ∈ B) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ finsetExtBoundary B, ∀ m, 1 ≤ m → m ≤ n → srwProb d m z y ≤ M) :
    srwProb d n x y - M ≤ killedSrwProb d (B : Set (Fin d → ℤ)) n x y := by
  linarith [srwProb_eq_killedSrwProb_add_exit d (B : Set (Fin d → ℤ)) n x y,
    exit_prob_le_of_extBoundary_bound hd hx hy n hM hbound]

/-- Nonemptiness of the exterior boundary `finsetExtBoundary (latticeBall x₀ R)` for $d \ge 1$ and
$R \ge 0$. -/
theorem finsetExtBoundary_latticeBall_nonempty {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ)
    {R : ℝ} (hR : 0 ≤ R) : (finsetExtBoundary (latticeBall x₀ R)).Nonempty := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let k : ℕ := ⌊R⌋₊
  let w : Fin d → ℤ := x₀ + intAxisPoint d i₀ (k : ℤ)
  let z : Fin d → ℤ := x₀ + intAxisPoint d i₀ ((k + 1 : ℕ) : ℤ)
  have hw : w ∈ latticeBall x₀ R := by
    rw [mem_latticeBall, intL1Dist_def,
      show w - x₀ = intAxisPoint d i₀ (k : ℤ) by simp [w],
      intL1Norm_intAxisPoint, Int.natAbs_natCast]
    exact Nat.floor_le hR
  have hz : z ∉ latticeBall x₀ R := by
    rw [mem_latticeBall, intL1Dist_def,
      show z - x₀ = intAxisPoint d i₀ ((k + 1 : ℕ) : ℤ) by simp [z],
      intL1Norm_intAxisPoint, Int.natAbs_natCast, not_le]
    push_cast
    exact Nat.lt_floor_add_one R
  have hadj : (SimpleGraph.latticeGraph d).Adj w z := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
      intL1Dist_def,
      show w - z = intAxisPoint d i₀ (-1) by
        ext j; simp [w, z, intAxisPoint_apply]; split_ifs <;> ring,
      intL1Norm_intAxisPoint]; rfl
  exact ⟨z, mem_finsetExtBoundary.mpr ⟨hz, w, hw, hadj⟩⟩

/-- **First-exit reflection inequality on lattice balls**: for $d \ge 1$, $R \ge 0$,
$x, y \in B = B(x_0, R)$, and $n \ge 1$,
$p_n^B(x, y) \ge p_n(x, y) - \max_{(z, m) \in \partial B \times [1, n]} p_m(z, y)$. -/
theorem srwProb_sub_sup_le_killedSrwProb_latticeBall {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ)
    {R : ℝ} (hR : 0 ≤ R) {x y : Fin d → ℤ} (hx : x ∈ latticeBall x₀ R)
    (hy : y ∈ latticeBall x₀ R) {n : ℕ} (hn : 1 ≤ n) :
    let I := finsetExtBoundary (latticeBall x₀ R) ×ˢ Finset.Icc 1 n
    srwProb d n x y -
        I.sup' ((finsetExtBoundary_latticeBall_nonempty hd x₀ hR).product
          (Finset.nonempty_Icc.mpr hn)) (fun p ↦ srwProb d p.2 p.1 y) ≤
      killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y := by
  intro I
  obtain ⟨p₀, hp₀⟩ :=
    (finsetExtBoundary_latticeBall_nonempty hd x₀ hR).product (Finset.nonempty_Icc.mpr hn)
  have hM_nn : 0 ≤ I.sup' _ (fun p ↦ srwProb d p.2 p.1 y) :=
    (srwProb_nonneg d p₀.2 p₀.1 y).trans
      (Finset.le_sup' (s := I) (f := fun p ↦ srwProb d p.2 p.1 y) hp₀)
  exact srwProb_sub_le_killedSrwProb hd hx hy n hM_nn fun z hz m hm1 hmn ↦
    Finset.le_sup' (s := I) (f := fun p ↦ srwProb d p.2 p.1 y) (b := (z, m))
      (Finset.mem_product.mpr ⟨hz, Finset.mem_Icc.mpr ⟨hm1, hmn⟩⟩)

/-! ### 2. Unimodality and Small-Displacement Killed Lower Bound (`\label{eq:delta}`) -/

private lemma half_radius_lt_intL1Dist_of_notMem {d : ℕ} {x₀ y z : Fin d → ℤ} {R : ℝ}
    (hy : y ∈ latticeBall x₀ (R / 2)) (hz : z ∉ latticeBall x₀ R) :
    R / 2 < (intL1Dist z y : ℝ) := by
  have hy_le : (intL1Dist y x₀ : ℝ) ≤ R / 2 := mem_latticeBall.mp hy
  have hz_gt : R < (intL1Dist z x₀ : ℝ) := not_le.mp ( hz ∘ mem_latticeBall.mpr )
  have htri : (intL1Dist z x₀ : ℝ) ≤ (intL1Dist z y : ℝ) + (intL1Dist y x₀ : ℝ) := by
    exact_mod_cast intL1Dist_triangle z y x₀
  linarith

private lemma rpow_neg_mul_exp_neg_div_mono {c₁ p a m t : ℝ} (hc₁ : 0 ≤ c₁) (hp : 0 < p)
    (hm : 0 < m) (hmt : m ≤ t) (hpt : p * t ≤ a) :
    c₁ / m ^ p * Real.exp (-a / m) ≤ c₁ / t ^ p * Real.exp (-a / t) := by
  have ht : 0 < t := hm.trans_le hmt
  have hdiv_pos : 0 < t / m := div_pos ht hm
  have hlog_le : Real.log (t / m) ≤ t / m - 1 :=
    (Real.log_le_iff_le_exp hdiv_pos).mpr (by linarith [Real.add_one_le_exp (t / m - 1)])
  have hlog_diff : p * (Real.log t - Real.log m) ≤ a / m - a / t := by
    have h1 : p * (Real.log t - Real.log m) ≤ p * (t / m - 1) := by
      rw [← Real.log_div ht.ne' hm.ne']
      exact mul_le_mul_of_nonneg_left hlog_le hp.le
    have h2 : p * (t / m - 1) = (p * t) * (t - m) / (m * t) := by field_simp
    have h3 : (p * t) * (t - m) / (m * t) ≤ a * (t - m) / (m * t) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpt (by linarith)) (by positivity)
    have h4 : a * (t - m) / (m * t) = a / m - a / t := by field_simp
    linarith
  have hexp_le : Real.exp (-a / m) / m ^ p ≤ Real.exp (-a / t) / t ^ p := by
    rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos ht, ← Real.exp_sub, ← Real.exp_sub]
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]
    have h1 : p * (Real.log t - Real.log m) = p * Real.log t - p * Real.log m := by ring
    have h2 : Real.log m * p = p * Real.log m := by ring
    have h3 : Real.log t * p = p * Real.log t := by ring
    linarith [hlog_diff, h1, h2, h3]
  simpa [div_mul_eq_mul_div, mul_div_assoc] using mul_le_mul_of_nonneg_left hexp_le hc₁

private lemma exists_killedSrwProb_small_disp_lower_of_bounds {d : ℕ} (hd : 1 ≤ d)
    (hlower : ∃ L₁ > 0, ∃ L₂ > 0, ∀ (x y : Fin d → ℤ) ⦃n : ℕ⦄,
      max 1 (intL1Dist x y) ≤ n →
      L₁ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
        srwProb d n x y + srwProb d (n + 1) x y)
    (hupper : ∃ U₁ > 0, ∃ U₂ > 0, ∀ (x y : Fin d → ℤ) (n : ℕ),
      srwProb d n x y ≤
        U₁ / ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-U₂ * (intL1Dist x y : ℝ) ^ 2 / ((max n 1 : ℕ) : ℝ))) :
    ∃ δ > 0, ∃ γ > 0, δ < γ ∧ γ < 1 ∧ ∃ c₆ > 0, ∃ c₇ > 0,
      ∀ ⦃R : ℝ⦄ (x₀ : Fin d → ℤ) {x y : Fin d → ℤ},
        x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
        (intL1Dist x y : ℝ) ≤ δ * R →
        ∀ ⦃n : ℕ⦄, max 1 (intL1Dist x y) ≤ n → (n : ℝ) ≤ γ * R ^ 2 →
        c₆ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₇ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
          killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
            killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y := by
  obtain ⟨L₁, hL₁_pos, L₂, hL₂_pos, hlow⟩ := hlower
  obtain ⟨U₁, hU₁_pos, U₂, hU₂_pos, hupp⟩ := hupper
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let c₂ : ℝ := U₂ / 4
  let c₅ : ℝ := c₂ / 2
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₅_pos : 0 < c₅ := by positivity
  let Mrat : ℝ := max 1 (4 * U₁ / L₁)
  have hMrat_ge1 : 1 ≤ Mrat := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log Mrat := Real.log_nonneg hMrat_ge1
  let γ : ℝ := min (1 / 2) (min (c₅ / (d : ℝ)) ((c₅ / 2) / (Real.log Mrat + 1)))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hγ_lt1 : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let δ : ℝ := min (γ / 2) (Real.sqrt (c₅ / (2 * L₂)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ_lt_γ : δ < γ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, hδ_pos, γ, hγ_pos, hδ_lt_γ, hγ_lt1, L₁ / 2, by positivity, L₂, hL₂_pos,
    fun R x₀ x y hx hy hxy_δ n hn_ge hn_γ ↦ ?_⟩
  have hR_nn : 0 ≤ R := by
    have : (0 : ℝ) ≤ intL1Dist x x₀ := Nat.cast_nonneg _
    linarith [mem_latticeBall.mp hx]
  have hx_B : x ∈ latticeBall x₀ R := latticeBall_mono x₀ (by linarith) hx
  have hy_B : y ∈ latticeBall x₀ R := latticeBall_mono x₀ (by linarith) hy
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := by
    by_contra! hR0
    have hR_eq0 : R = 0 := le_antisymm hR0 hR_nn
    linarith [show (n : ℝ) ≤ 0 by simpa [hR_eq0] using hn_γ]
  have hd_half_pos : 0 < (d : ℝ) / 2 := by positivity
  have hγ_d : γ ≤ c₅ / (d : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have hdn_c₂ : ((d : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ≤ c₂ * R ^ 2 := by
    have hn1_2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast; linarith
    have hdγ : (d : ℝ) * γ ≤ c₅ := by
      linarith [(le_div_iff₀ hd_pos).mp hγ_d, mul_comm (d : ℝ) γ]
    have hstep1 : ((d : ℝ) / 2) * ((n + 1 : ℕ) : ℝ) ≤ (d : ℝ) * (n : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hn1_2n hd_pos.le,
        show ((d : ℝ) / 2) * (2 * (n : ℝ)) = (d : ℝ) * (n : ℝ) by ring]
    calc ((d : ℝ) / 2) * ((n + 1 : ℕ) : ℝ)
        ≤ (d : ℝ) * (n : ℝ) := hstep1
      _ ≤ (d : ℝ) * (γ * R ^ 2) := mul_le_mul_of_nonneg_left hn_γ hd_pos.le
      _ = ((d : ℝ) * γ) * R ^ 2 := by ring
      _ ≤ c₂ * R ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [c₅] at hdγ; linarith) (sq_nonneg R)
  let Bbound : ℝ := U₁ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₅ * R ^ 2 / (n : ℝ))
  have hBbound_nn : 0 ≤ Bbound := by positivity
  have hstep_bd (t : ℕ) (ht_ge : n ≤ t) (ht_le : t ≤ n + 1) :
      ∀ z ∈ finsetExtBoundary (latticeBall x₀ R), ∀ m, 1 ≤ m → m ≤ t →
        srwProb d m z y ≤ Bbound := by
    intro z hz m hm1 hmt
    have hz_not : z ∉ latticeBall x₀ R := (mem_finsetExtBoundary.mp hz).1
    have hzy_gt : R / 2 < (intL1Dist z y : ℝ) := half_radius_lt_intL1Dist_of_notMem hy hz_not
    have hzy_sq : R ^ 2 / 4 ≤ (intL1Dist z y : ℝ) ^ 2 := by
      have : (R / 2) ^ 2 ≤ (intL1Dist z y : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hzy_gt.le 2
      linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have hexp_zy : Real.exp (-U₂ * (intL1Dist z y : ℝ) ^ 2 / (m : ℝ)) ≤
        Real.exp (-c₂ * R ^ 2 / (m : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : c₂ * R ^ 2 ≤ U₂ * (intL1Dist z y : ℝ) ^ 2 := by
        dsimp [c₂]; linarith [mul_le_mul_of_nonneg_left hzy_sq hU₂_pos.le]
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have hpt_le : ((d : ℝ) / 2) * (t : ℝ) ≤ c₂ * R ^ 2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht_le) hd_half_pos.le).trans hdn_c₂
    have hunim : U₁ / (m : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₂ * R ^ 2 / (m : ℝ)) ≤
        U₁ / (t : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₂ * R ^ 2 / (t : ℝ)) := by
      simpa only [neg_mul] using
        rpow_neg_mul_exp_neg_div_mono hU₁_pos.le hd_half_pos hm_pos (Nat.cast_le.mpr hmt) hpt_le
    have ht_2n : (t : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : (t : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr ht_le
      push_cast at h1; linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1]
    have hexp_tn : Real.exp (-c₂ * R ^ 2 / (t : ℝ)) ≤ Real.exp (-c₅ * R ^ 2 / (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : c₅ * R ^ 2 / (n : ℝ) ≤ c₂ * R ^ 2 / (t : ℝ) := by
        rw [show c₅ * R ^ 2 / (n : ℝ) = c₂ * R ^ 2 / (2 * (n : ℝ)) by dsimp [c₅]; ring]
        exact div_le_div_of_nonneg_left (by positivity) ht_pos ht_2n
      rw [neg_mul, neg_div, neg_mul, neg_div]; linarith
    have hrpow_nt : U₁ / (t : ℝ) ^ ((d : ℝ) / 2) ≤ U₁ / (n : ℝ) ^ ((d : ℝ) / 2) :=
      div_le_div_of_nonneg_left hU₁_pos.le (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr ht_ge) hd_half_pos.le)
    calc srwProb d m z y
        ≤ U₁ / (m : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-U₂ * (intL1Dist z y : ℝ) ^ 2 / (m : ℝ)) := by
          simpa [max_eq_left hm1] using hupp z y m
      _ ≤ U₁ / (m : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₂ * R ^ 2 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_zy (by positivity)
      _ ≤ U₁ / (t : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₂ * R ^ 2 / (t : ℝ)) := hunim
      _ ≤ Bbound :=
          mul_le_mul hrpow_nt hexp_tn (Real.exp_pos _).le (by positivity)
  have hk_n := srwProb_sub_le_killedSrwProb hd hx_B hy_B n hBbound_nn
    (hstep_bd n le_rfl (Nat.le_succ n))
  have hk_n1 := srwProb_sub_le_killedSrwProb hd hx_B hy_B (n + 1) hBbound_nn
    (hstep_bd (n + 1) (Nat.le_succ n) le_rfl)
  have hδ_sq : L₂ * δ ^ 2 ≤ c₅ / 2 := by
    have hle : δ ≤ Real.sqrt (c₅ / (2 * L₂)) := min_le_right _ _
    have hsq : δ ^ 2 ≤ c₅ / (2 * L₂) :=
      (pow_le_pow_left₀ hδ_pos.le hle 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith [mul_le_mul_of_nonneg_left hsq hL₂_pos.le,
      show L₂ * (c₅ / (2 * L₂)) = c₅ / 2 by field_simp]
  have hu_sq_le : L₂ * (intL1Dist x y : ℝ) ^ 2 ≤ (c₅ / 2) * R ^ 2 := by
    have h1 : (intL1Dist x y : ℝ) ^ 2 ≤ δ ^ 2 * R ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hxy_δ 2).trans_eq (mul_pow δ R 2)
    calc L₂ * (intL1Dist x y : ℝ) ^ 2
        ≤ (L₂ * δ ^ 2) * R ^ 2 := by linarith [mul_le_mul_of_nonneg_left h1 hL₂_pos.le]
      _ ≤ (c₅ / 2) * R ^ 2 := mul_le_mul_of_nonneg_right hδ_sq (sq_nonneg R)
  have hγ_log : γ ≤ (c₅ / 2) / (Real.log Mrat + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hlog_le_div : Real.log Mrat ≤ (c₅ / 2) * R ^ 2 / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    have h1 : γ * (Real.log Mrat + 1) ≤ c₅ / 2 :=
      (le_div_iff₀ (by positivity)).mp hγ_log
    calc Real.log Mrat * (n : ℝ)
        ≤ (Real.log Mrat + 1) * (γ * R ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hn_γ (by positivity : 0 ≤ Real.log Mrat + 1)]
      _ = (γ * (Real.log Mrat + 1)) * R ^ 2 := by ring
      _ ≤ (c₅ / 2) * R ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg R)
  have habsorb : 2 * Bbound ≤
      (L₁ / 2) / (n : ℝ) ^ ((d : ℝ) / 2) *
        Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := by
    have hexp_arg : -c₅ * R ^ 2 / (n : ℝ) ≤
        -L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ) - Real.log Mrat := by
      have hdiff : (c₅ / 2) * R ^ 2 / (n : ℝ) ≤
          (c₅ * R ^ 2 - L₂ * (intL1Dist x y : ℝ) ^ 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hsplit : (c₅ * R ^ 2 - L₂ * (intL1Dist x y : ℝ) ^ 2) / (n : ℝ) =
          c₅ * R ^ 2 / (n : ℝ) - L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ) := sub_div _ _ _
      rw [neg_mul, neg_div, neg_mul, neg_div]; linarith [hlog_le_div.trans hdiff]
    have hexp_le : Real.exp (-c₅ * R ^ 2 / (n : ℝ)) ≤
        (L₁ / (4 * U₁)) * Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := by
      have h1 := (Real.exp_le_exp.mpr hexp_arg).trans_eq
        (by rw [Real.exp_sub, Real.exp_log (lt_of_lt_of_le zero_lt_one hMrat_ge1)])
      have h2 : 1 / Mrat ≤ L₁ / (4 * U₁) := by
        rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left (le_max_right 1 (4 * U₁ / L₁)) hL₁_pos.le
        rw [mul_div_cancel₀ _ hL₁_pos.ne'] at this; linarith
      calc Real.exp (-c₅ * R ^ 2 / (n : ℝ))
          ≤ Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) * (1 / Mrat) := by
            simpa [div_eq_mul_inv] using h1
        _ ≤ Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) * (L₁ / (4 * U₁)) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (L₁ / (4 * U₁)) * Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := mul_comm _ _
    dsimp only [Bbound]
    calc 2 * (U₁ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₅ * R ^ 2 / (n : ℝ)))
        ≤ 2 * (U₁ / (n : ℝ) ^ ((d : ℝ) / 2) *
            ((L₁ / (4 * U₁)) * Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) zero_le_two
      _ = (L₁ / 2) / (n : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := by field_simp; ring
  have hhalf_eq : (L₁ / 2) / (n : ℝ) ^ ((d : ℝ) / 2) *
      Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) =
    (1 / 2) * (L₁ / (n : ℝ) ^ ((d : ℝ) / 2) *
      Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ))) := by ring
  linarith [hlow x y hn_ge, hk_n, hk_n1, habsorb, hhalf_eq]

/-! ### 3. Parity-Sliced Ball Chaining and Full Killed-Gaussian Lower Bound (`\label{l:kdb}`) -/

private lemma two_dvd_natAbs_sub_self' (a : ℤ) : (2 : ℤ) ∣ (a.natAbs : ℤ) - a := by
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · simp
  · exact ⟨(m : ℤ), by simp only [Int.natAbs_neg, Int.natAbs_natCast]; ring⟩

private lemma even_intL1Dist_add_iff' {d : ℕ} (x y : Fin d → ℤ) (k : ℕ) :
    Even (intL1Dist x y + k) ↔ (2 : ℤ) ∣ (∑ j : Fin d, (x j - y j)) + (k : ℤ) := by
  rw [even_iff_two_dvd, ← Int.natCast_dvd_natCast, Nat.cast_add, intL1Dist_def]
  have hdvd : (2 : ℤ) ∣ (intL1Norm (x - y) : ℤ) - ∑ j : Fin d, (x j - y j) := by
    rw [intL1Norm_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ ↦ two_dvd_natAbs_sub_self' (x j - y j)
  constructor <;> intro h
  · have hsub := dvd_sub h hdvd
    rwa [show (intL1Norm (x - y) : ℤ) + (k : ℤ) -
      ((intL1Norm (x - y) : ℤ) - ∑ j : Fin d, (x j - y j)) =
      (∑ j : Fin d, (x j - y j)) + (k : ℤ) by ring] at hsub
  · have hadd := dvd_add h hdvd
    rwa [show (∑ j : Fin d, (x j - y j)) + (k : ℤ) +
      ((intL1Norm (x - y) : ℤ) - ∑ j : Fin d, (x j - y j)) =
      (intL1Norm (x - y) : ℤ) + (k : ℤ) by ring] at hadd

private lemma even_step_of_even_parity' {d : ℕ} {o w v : Fin d → ℤ} {p s : ℕ}
    (hw : Even (intL1Dist o w + p)) (hv : Even (intL1Dist o v + (p + s))) :
    Even (s + intL1Dist w v) := by
  rw [add_comm, even_intL1Dist_add_iff']
  rw [even_intL1Dist_add_iff'] at hw hv
  rw [Nat.cast_add] at hv
  have hdiff := dvd_sub hv hw
  have hrew : ((∑ j : Fin d, (o j - v j)) + ((p : ℤ) + (s : ℤ))) -
      ((∑ j : Fin d, (o j - w j)) + (p : ℤ)) = (∑ j : Fin d, (w j - v j)) + (s : ℤ) := by
    have hsum : (∑ j : Fin d, (o j - v j)) - (∑ j : Fin d, (o j - w j)) =
        ∑ j : Fin d, (w j - v j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rwa [hrew] at hdiff

private lemma card_parityBall_ge' {d : ℕ} (hd : 1 ≤ d) (z₀ o : Fin d → ℤ) (k : ℕ)
    {r : ℕ} (hr : 2 ≤ r) :
    (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (r : ℝ) ^ d ≤
      (#{w ∈ latticeBall z₀ (r : ℝ) | Even (intL1Dist o w + k)} : ℝ) := by
  classical
  let S := latticeBall z₀ ((r : ℝ) - 1)
  let T := {w ∈ latticeBall z₀ (r : ℝ) | Even (intL1Dist o w + k)}
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun w ↦ Even (intL1Dist o w + k))
  have heven_sub : {w ∈ S | Even (intL1Dist o w + k)} ⊆ T := fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢; exact ⟨latticeBall_mono z₀ (by linarith) hw.1, hw.2⟩
  let e₀ : Fin d → ℤ := latticeSignedBasis d (⟨0, by omega⟩, true)
  let emb : (Fin d → ℤ) ↪ (Fin d → ℤ) := ⟨fun w ↦ w + e₀, fun _ _ h ↦ add_right_cancel h⟩
  have hodd_sub : ({w ∈ S | ¬ Even (intL1Dist o w + k)}).map emb ⊆ T := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw ⊢
    have hadj : (SimpleGraph.latticeGraph d).Adj w (w + e₀) := ⟨(⟨0, by omega⟩, true), rfl⟩
    have hstep1 : intL1Dist (w + e₀) w = 1 := by
      rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
        ← latticeGraph_eq_intLatticeGraph]
      exact hadj.symm
    have hball : w + e₀ ∈ latticeBall z₀ (r : ℝ) := by
      rw [mem_latticeBall] at hw ⊢
      have htri : (intL1Dist (w + e₀) z₀ : ℝ) ≤ 1 + (intL1Dist w z₀ : ℝ) := by
        exact_mod_cast (intL1Dist_triangle (w + e₀) w z₀).trans (by rw [hstep1])
      linarith [hw.1]
    have hpar : Even (intL1Dist o (w + e₀) + k) := by
      rw [even_intL1Dist_add_iff'] at hw ⊢
      have hsum_e : ∑ j : Fin d, e₀ j = 1 := by simp [e₀]
      have hrew : (∑ j : Fin d, (o j - (w + e₀) j)) + (k : ℤ) =
          ((∑ j : Fin d, (o j - w j)) + (k : ℤ)) - 1 := by
        simp_rw [Pi.add_apply, show ∀ j, o j - (w j + e₀ j) = (o j - w j) - e₀ j from
          fun _ ↦ by ring, Finset.sum_sub_distrib, hsum_e]; ring
      rw [hrew]; omega
    exact ⟨hball, hpar⟩
  have hc1 : #{w ∈ S | Even (intL1Dist o w + k)} ≤ #T := Finset.card_le_card heven_sub
  have hc2 : #{w ∈ S | ¬ Even (intL1Dist o w + k)} ≤ #T :=
    (Finset.card_map emb).symm ▸ Finset.card_le_card hodd_sub
  have hcard_S : (#S : ℝ) ≤ 2 * (#T : ℝ) := by exact_mod_cast (show #S ≤ 2 * #T by omega)
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hvol := card_latticeBall_ge hd z₀ (by linarith : (1 : ℝ) ≤ (r : ℝ) - 1)
  have hpow : ((r : ℝ) / 2) ^ d ≤ ((r : ℝ) - 1) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have halg : (2 * (d : ℝ)) ^ (-(d : ℤ)) * (r : ℝ) ^ d =
      (d : ℝ) ^ (-(d : ℤ)) * ((r : ℝ) / 2) ^ d := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow, div_pow]; field_simp
  linarith [halg.trans_le ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hvol)]

private lemma killedSrwProb_add_ge_card_mul {d m n : ℕ} {B S : Finset (Fin d → ℤ)}
    (hSB : S ⊆ B) {x y : Fin d → ℤ} {a b : ℝ} (hb : 0 ≤ b)
    (ha_le : ∀ w ∈ S, a ≤ killedSrwProb d (B : Set (Fin d → ℤ)) m x w)
    (hb_le : ∀ w ∈ S, b ≤ killedSrwProb d (B : Set (Fin d → ℤ)) n w y) :
    (#S : ℝ) * a * b ≤ killedSrwProb d (B : Set (Fin d → ℤ)) (m + n) x y := by
  have hsum : ∑ _w ∈ S, a * b ≤
      ∑ w ∈ S, killedSrwProb d (B : Set (Fin d → ℤ)) m x w *
        killedSrwProb d (B : Set (Fin d → ℤ)) n w y :=
    Finset.sum_le_sum fun w hw ↦ mul_le_mul (ha_le w hw) (hb_le w hw) hb
      (killedSrwProb_nonneg d _ m x w)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  rw [killedSrwProb_add_eq_sum]
  exact hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hSB
    fun _ _ _ ↦ mul_nonneg (killedSrwProb_nonneg _ _ _ _ _) (killedSrwProb_nonneg _ _ _ _ _))

private lemma rpow_four_mul_sq_half (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (4 * R ^ 2) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ d * R ^ d := by
  have h4 : 4 * R ^ 2 = (2 * R) ^ 2 := by ring
  rw [h4, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast, mul_pow]

private lemma killedSrwProb_chain_step_bound {d : ℕ} (hd : 1 ≤ d) {δ γ c₆ c₇ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hγ_pos : 0 < γ) (hc₆_pos : 0 < c₆) (hc₇_pos : 0 < c₇)
    (hsmall : ∀ ⦃R' : ℝ⦄ (z₀ : Fin d → ℤ) {w v : Fin d → ℤ},
      w ∈ latticeBall z₀ (R' / 2) → v ∈ latticeBall z₀ (R' / 2) →
      (intL1Dist w v : ℝ) ≤ δ * R' →
      ∀ ⦃s : ℕ⦄, max 1 (intL1Dist w v) ≤ s → (s : ℝ) ≤ γ * R' ^ 2 →
      c₆ / (s : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₇ * (intL1Dist w v : ℝ) ^ 2 / (s : ℝ)) ≤
        killedSrwProb d (latticeBall z₀ R' : Set (Fin d → ℤ)) s w v +
          killedSrwProb d (latticeBall z₀ R' : Set (Fin d → ℤ)) (s + 1) w v)
    {m : ℕ} (hm_ge2 : 2 ≤ m) (hm_δ : 64 / δ ≤ (m : ℝ)) (hm_γ : 64 / γ ≤ (m : ℝ))
    {R : ℝ} (hR_gt : 32 * (m : ℝ) < R) (x₀ : Fin d → ℤ) {u n n' r s : ℕ}
    (hu_le_R : (u : ℝ) ≤ R) (hn_gt : 16 * (m : ℝ) * R < (n : ℝ))
    (hnn' : n ≤ n') (hn'_le_2R2 : (n' : ℝ) ≤ 2 * R ^ 2)
    (hr_le_R4m : (r : ℝ) ≤ R / (4 * (m : ℝ))) (hr_le_R8 : (r : ℝ) ≤ R / 8)
    (hs_step : s = n' / m ∨ s = n' / m + 1)
    {z₁ z₂ : Fin d → ℤ} (hz₁ : z₁ ∈ latticeBall x₀ (R / 2))
    (hdz_nat : intL1Dist z₁ z₂ ≤ u / m + 1)
    {w v : Fin d → ℤ} (hw : w ∈ latticeBall z₁ (r : ℝ)) (hv : v ∈ latticeBall z₂ (r : ℝ))
    (heven : Even (s + intL1Dist w v)) :
    let Estep : ℝ := Real.exp (-c₇ * (32 / (m : ℝ)) * (R ^ 2 / (n : ℝ)))
    c₆ / (s : ℝ) ^ ((d : ℝ) / 2) * Estep ≤
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) s w v ∧
      (c₆ / (2 : ℝ) ^ d) / R ^ d * Estep ≤
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) s w v := by
  intro Estep
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hR_ge2 : 2 ≤ R := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm_ge2]
  have hn_pos : (0 : ℝ) < n := by linarith [hn_gt, mul_pos hm_pos_r (by linarith : (0 : ℝ) < R)]
  have hEstep_pos : 0 < Estep := Real.exp_pos _
  let R' : ℝ := R / 4
  have hw_x₀ : (intL1Dist w x₀ : ℝ) ≤ 5 * R / 8 := by
    have htri : (intL1Dist w x₀ : ℝ) ≤ (intL1Dist w z₁ : ℝ) + (intL1Dist z₁ x₀ : ℝ) := by
      exact_mod_cast intL1Dist_triangle w z₁ x₀
    linarith [mem_latticeBall.mp hw, mem_latticeBall.mp hz₁, hr_le_R8]
  have hBw_sub : (latticeBall w R' : Set (Fin d → ℤ)) ⊆
      (latticeBall x₀ R : Set (Fin d → ℤ)) := fun p hp ↦ by
    rw [Finset.mem_coe, mem_latticeBall] at hp ⊢
    have htri : (intL1Dist p x₀ : ℝ) ≤ (intL1Dist p w : ℝ) + (intL1Dist w x₀ : ℝ) := by
      exact_mod_cast intL1Dist_triangle p w x₀
    dsimp [R'] at hp; linarith
  have hdz_le : (intL1Dist z₁ z₂ : ℝ) ≤ 2 * R / (m : ℝ) := by
    have h1 : ((u / m : ℕ) : ℝ) ≤ R / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos_r]
      exact ((by exact_mod_cast Nat.div_mul_le_self u m :
        ((u / m : ℕ) : ℝ) * (m : ℝ) ≤ (u : ℝ))).trans hu_le_R
    have h2 : (1 : ℝ) ≤ R / (m : ℝ) := by rw [le_div_iff₀ hm_pos_r]; linarith
    have hcast : (intL1Dist z₁ z₂ : ℝ) ≤ ((u / m : ℕ) : ℝ) + 1 := by exact_mod_cast hdz_nat
    linarith [show 2 * R / (m : ℝ) = R / (m : ℝ) + R / (m : ℝ) by ring]
  have hdwv : (intL1Dist w v : ℝ) ≤ 4 * R / (m : ℝ) := by
    have ht1_nat : intL1Dist w v ≤ intL1Dist w z₁ + intL1Dist z₁ z₂ + intL1Dist z₂ v := by
      have h1 := intL1Dist_triangle w z₁ v
      have h2 := intL1Dist_triangle z₁ z₂ v
      omega
    have ht1 : (intL1Dist w v : ℝ) ≤
        (intL1Dist w z₁ : ℝ) + (intL1Dist z₁ z₂ : ℝ) + (intL1Dist z₂ v : ℝ) := by
      exact_mod_cast ht1_nat
    have hdv : (intL1Dist z₂ v : ℝ) ≤ r := by
      rw [intL1Dist_comm]; exact mem_latticeBall.mp hv
    have hRm_pos : 0 < R / (m : ℝ) := div_pos (by linarith) hm_pos_r
    linarith [mem_latticeBall.mp hw, hr_le_R4m,
      show R / (4 * (m : ℝ)) = (1 / 4) * (R / (m : ℝ)) by ring,
      show 2 * R / (m : ℝ) = 2 * (R / (m : ℝ)) by ring,
      show 4 * R / (m : ℝ) = 4 * (R / (m : ℝ)) by ring]
  have h4m_δ : 4 / (m : ℝ) ≤ δ / 16 :=
    calc 4 / (m : ℝ) ≤ 4 / (64 / δ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_δ
      _ = δ / 16 := by field_simp; norm_num
  have hdwv_δR' : (intL1Dist w v : ℝ) ≤ δ * R' :=
    calc (intL1Dist w v : ℝ) ≤ (4 / (m : ℝ)) * R := by
          linarith [show (4 / (m : ℝ)) * R = 4 * R / (m : ℝ) by ring]
      _ ≤ (δ / 16) * R := mul_le_mul_of_nonneg_right h4m_δ (by positivity)
      _ ≤ δ * R' := by dsimp [R']; linarith [mul_pos hδ_pos (by linarith [hR_ge2] : (0 : ℝ) < R)]
  have hw_R' : w ∈ latticeBall w (R' / 2) := self_mem_latticeBall w (by dsimp [R']; positivity)
  have hv_R' : v ∈ latticeBall w (R' / 2) := by
    rw [mem_latticeBall, intL1Dist_comm]
    calc (intL1Dist w v : ℝ) ≤ (4 / (m : ℝ)) * R := by
          linarith [show (4 / (m : ℝ)) * R = 4 * R / (m : ℝ) by ring]
      _ ≤ (δ / 16) * R := mul_le_mul_of_nonneg_right h4m_δ (by positivity)
      _ ≤ R' / 2 := by dsimp [R']; nlinarith [mul_pos hδ_pos (by linarith [hR_ge2] : (0 : ℝ) < R)]
  have hnm_ge32 : 32 ≤ n' / m := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have : (32 * (m : ℝ)) < (n' : ℝ) := by nlinarith [(Nat.cast_le (α := ℝ)).mpr hnn']
    exact_mod_cast this.le
  have hsi_ge : (n' : ℝ) / (2 * (m : ℝ)) ≤ (s : ℝ) := by
    have hsi : n' / m ≤ s := by rcases hs_step with h | h <;> omega
    rw [div_le_iff₀ (by positivity)]
    have hdiv := Nat.lt_div_mul_add (a := n') (b := m) (by omega)
    exact_mod_cast (show n' ≤ s * (2 * m) by nlinarith)
  have hsi_gt_8R : 8 * R < (s : ℝ) := by
    have : 8 * R < (n' : ℝ) / (2 * (m : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [(Nat.cast_le (α := ℝ)).mpr hnn']
    exact this.trans_le hsi_ge
  have hsi_pos : (0 : ℝ) < s := by linarith [hsi_gt_8R, hR_ge2]
  have hmax_le_si : max 1 (intL1Dist w v) ≤ s := by
    refine max_le (by exact_mod_cast (show (1 : ℝ) < (s : ℝ) by linarith).le) ?_
    have : (intL1Dist w v : ℝ) < (s : ℝ) := by
      have h4m_le2 : 4 * R / (m : ℝ) ≤ 2 * R := by
        rw [div_le_iff₀ hm_pos_r]
        nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm_ge2]
      linarith
    exact (Nat.cast_lt.mp this).le
  have hsi_le_4R2m : (s : ℝ) ≤ 4 * R ^ 2 / (m : ℝ) := by
    have hsi2 : s ≤ 2 * (n' / m) := by rcases hs_step with h | h <;> omega
    have h1 : (s : ℝ) ≤ 2 * ((n' / m : ℕ) : ℝ) := by exact_mod_cast hsi2
    have h2 : ((n' / m : ℕ) : ℝ) ≤ (n' : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos_r]; exact_mod_cast Nat.div_mul_le_self n' m
    calc (s : ℝ) ≤ 2 * ((n' : ℝ) / (m : ℝ)) := by linarith
      _ ≤ 2 * ((2 * R ^ 2) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn'_le_2R2 hm_pos_r.le) zero_le_two
      _ = 4 * R ^ 2 / (m : ℝ) := by ring
  have hsi_γR' : (s : ℝ) ≤ γ * R' ^ 2 := by
    have h4m_γ : 4 / (m : ℝ) ≤ γ / 16 :=
      calc 4 / (m : ℝ) ≤ 4 / (64 / γ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_γ
        _ = γ / 16 := by field_simp; norm_num
    calc (s : ℝ) ≤ (4 / (m : ℝ)) * R ^ 2 := by
          linarith [show (4 / (m : ℝ)) * R ^ 2 = 4 * R ^ 2 / (m : ℝ) by ring]
      _ ≤ (γ / 16) * R ^ 2 := mul_le_mul_of_nonneg_right h4m_γ (sq_nonneg R)
      _ = γ * R' ^ 2 := by dsimp [R']; ring
  have hodd : ¬ Even ((s + 1) + intL1Dist w v) := by
    obtain ⟨t, ht⟩ := heven; rw [even_iff_two_dvd]; omega
  have hloc := hsmall w hw_R' hv_R' hdwv_δR' hmax_le_si hsi_γR'
  rw [killedSrwProb_eq_zero_of_not_even hd _ (s + 1) w v hodd, add_zero] at hloc
  have hloc_B := hloc.trans (killedSrwProb_mono_set d hBw_sub s w v)
  have hexp_ge : Estep ≤ Real.exp (-c₇ * (intL1Dist w v : ℝ) ^ 2 / (s : ℝ)) := by
    dsimp only [Estep]
    refine Real.exp_le_exp.mpr ?_
    have hn_si : (n : ℝ) / (2 * (m : ℝ)) ≤ (s : ℝ) :=
      (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hnn') (by positivity)).trans hsi_ge
    have hsq_le : (intL1Dist w v : ℝ) ^ 2 ≤ 16 * R ^ 2 / (m : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hdwv 2).trans_eq (by ring)
    have hquo : (intL1Dist w v : ℝ) ^ 2 / (s : ℝ) ≤ (32 / (m : ℝ)) * (R ^ 2 / (n : ℝ)) :=
      calc (intL1Dist w v : ℝ) ^ 2 / (s : ℝ)
          ≤ (16 * R ^ 2 / (m : ℝ) ^ 2) / ((n : ℝ) / (2 * (m : ℝ))) :=
            div_le_div₀ (by positivity) hsq_le (by positivity) hn_si
        _ = (32 / (m : ℝ)) * (R ^ 2 / (n : ℝ)) := by field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hquo hc₇_pos.le
    linarith [show -(c₇ * (32 / (m : ℝ))) * (R ^ 2 / (n : ℝ)) =
        -(c₇ * (32 / (m : ℝ) * (R ^ 2 / (n : ℝ)))) by ring,
      show -c₇ * (intL1Dist w v : ℝ) ^ 2 / (s : ℝ) =
        -(c₇ * ((intL1Dist w v : ℝ) ^ 2 / (s : ℝ))) by ring]
  have h1_step : c₆ / (s : ℝ) ^ ((d : ℝ) / 2) * Estep ≤
      killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) s w v :=
    (mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans hloc_B
  refine ⟨h1_step, ?_⟩
  have hsi_4R2 : (s : ℝ) ≤ 4 * R ^ 2 :=
    hsi_le_4R2m.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr (by omega)))
  have hrpow_si : (s : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ d * R ^ d :=
    (Real.rpow_le_rpow hsi_pos.le hsi_4R2 (by positivity)).trans_eq
      (rpow_four_mul_sq_half d (by positivity))
  have hdiv_le : (c₆ / (2 : ℝ) ^ d) / R ^ d ≤ c₆ / (s : ℝ) ^ ((d : ℝ) / 2) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hc₆_pos.le (Real.rpow_pos_of_pos hsi_pos _) hrpow_si
  exact (mul_le_mul_of_nonneg_right hdiv_le hEstep_pos.le).trans h1_step

private lemma killedSrwProb_chain_large_radius {d : ℕ} (hd : 1 ≤ d)
    {δ γ c₆ c₇ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hγ_pos : 0 < γ)
    (hc₆_pos : 0 < c₆) (hc₇_pos : 0 < c₇)
    (hsmall : ∀ ⦃R' : ℝ⦄ (z₀ : Fin d → ℤ) {w v : Fin d → ℤ},
      w ∈ latticeBall z₀ (R' / 2) → v ∈ latticeBall z₀ (R' / 2) →
      (intL1Dist w v : ℝ) ≤ δ * R' →
      ∀ ⦃s : ℕ⦄, max 1 (intL1Dist w v) ≤ s → (s : ℝ) ≤ γ * R' ^ 2 →
      c₆ / (s : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₇ * (intL1Dist w v : ℝ) ^ 2 / (s : ℝ)) ≤
        killedSrwProb d (latticeBall z₀ R' : Set (Fin d → ℤ)) s w v +
          killedSrwProb d (latticeBall z₀ R' : Set (Fin d → ℤ)) (s + 1) w v)
    {m : ℕ} (hm_ge2 : 2 ≤ m) (hm_δ : 64 / δ ≤ (m : ℝ)) (hm_γ : 64 / γ ≤ (m : ℝ))
    {R : ℝ} (hR_gt : 32 * (m : ℝ) < R) (x₀ : Fin d → ℤ) {x y : Fin d → ℤ}
    (hx : x ∈ latticeBall x₀ (R / 2)) (hy : y ∈ latticeBall x₀ (R / 2))
    {n : ℕ} (hn1 : 1 ≤ n) (hn_gt : 16 * (m : ℝ) * R < (n : ℝ)) (hn_R2 : (n : ℝ) ≤ R ^ 2) :
    let cvol : ℝ := (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (8 * (m : ℝ)) ^ (-(d : ℤ))
    let q : ℝ := cvol * (c₆ / (2 : ℝ) ^ d)
    q ^ (m - 1) * ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) *
        Real.exp (-32 * c₇ * (R ^ 2 / (n : ℝ))) ≤
      killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y := by
  intro cvol q
  let B := latticeBall x₀ R
  let u : ℕ := intL1Dist x y
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hR_ge2 : 2 ≤ R := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm_ge2]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hu_le_R : (u : ℝ) ≤ R := by
    have htri : (u : ℝ) ≤ (intL1Dist x x₀ : ℝ) + (intL1Dist y x₀ : ℝ) := by
      rw [intL1Dist_comm y x₀]; exact_mod_cast intL1Dist_triangle x x₀ y
    linarith [mem_latticeBall.mp hx, mem_latticeBall.mp hy]
  obtain ⟨n', hn'_even, hn'_le_sum, hnn', hn'2n⟩ : ∃ n' : ℕ, Even (u + n') ∧
      killedSrwProb d (B : Set (Fin d → ℤ)) n' x y ≤
        killedSrwProb d (B : Set (Fin d → ℤ)) n x y +
          killedSrwProb d (B : Set (Fin d → ℤ)) (n + 1) x y ∧
      n ≤ n' ∧ n' ≤ 2 * n ∧ n' ≤ n + 1 := by
    by_cases he : Even (n + u)
    · exact ⟨n, by rwa [add_comm],
        by linarith [killedSrwProb_nonneg d (B : Set _) (n + 1) x y], le_rfl, ⟨by omega, by omega⟩⟩
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      exact ⟨n + 1, ⟨k + 1, by omega⟩,
        by linarith [killedSrwProb_nonneg d (B : Set _) n x y], by omega, ⟨by omega, le_rfl⟩⟩
  rcases hn'2n with ⟨hn'2n, hn'_le_succ⟩
  have hn'_le_2R2 : (n' : ℝ) ≤ 2 * R ^ 2 := by
    have h1 : (n' : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn'_le_succ
    nlinarith
  let r : ℕ := ⌊R / (4 * (m : ℝ))⌋₊
  have hdiv_gt8 : 8 < R / (4 * (m : ℝ)) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hr_ge8 : 8 ≤ r := (Nat.le_floor_iff (by positivity)).mpr hdiv_gt8.le
  have hr_le_R4m : (r : ℝ) ≤ R / (4 * (m : ℝ)) := Nat.floor_le (by positivity)
  have hr_ge_R8m : R / (8 * (m : ℝ)) ≤ (r : ℝ) := by
    have hfl := Nat.lt_floor_add_one (R / (4 * (m : ℝ)))
    have hr8 : (8 : ℝ) ≤ r := by exact_mod_cast hr_ge8
    change R / (4 * (m : ℝ)) < (r : ℝ) + 1 at hfl
    linarith [show R / (8 * (m : ℝ)) = (1 / 2) * (R / (4 * (m : ℝ))) by ring]
  have hr_le_R8 : (r : ℝ) ≤ R / 8 :=
    hr_le_R4m.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm_ge2]))
  obtain ⟨z, hz0, hzlast, hz_mem, hz_step⟩ :=
    exists_chain_points_in_latticeBall hx hy (by omega : 1 ≤ m)
  have hmn' : m ≤ n' := by
    have : (m : ℝ) < (n' : ℝ) := by
      linarith [(Nat.cast_le (α := ℝ)).mpr hnn', show (m : ℝ) < 16 * (m : ℝ) * R by nlinarith]
    exact (Nat.cast_lt.mp this).le
  obtain ⟨s, hs_step, hs_sum⟩ := exists_chain_steps (by omega : 1 ≤ m) hmn'
  let Estep : ℝ := Real.exp (-c₇ * (32 / (m : ℝ)) * (R ^ 2 / (n : ℝ)))
  have hEstep_pos : 0 < Estep := Real.exp_pos _
  have hball_sub_B (k : Fin (m + 1)) : latticeBall (z k) (r : ℝ) ⊆ B := fun w hw ↦ by
    rw [mem_latticeBall]
    have htri : (intL1Dist w x₀ : ℝ) ≤ (intL1Dist w (z k) : ℝ) + (intL1Dist (z k) x₀ : ℝ) := by
      exact_mod_cast intL1Dist_triangle w (z k) x₀
    linarith [mem_latticeBall.mp hw, mem_latticeBall.mp (hz_mem k)]
  have hstep_bound (i : Fin m) {w v : Fin d → ℤ}
      (hw : w ∈ latticeBall (z i.castSucc) (r : ℝ)) (hv : v ∈ latticeBall (z i.succ) (r : ℝ))
      (heven : Even (s i + intL1Dist w v)) :
      c₆ / (s i : ℝ) ^ ((d : ℝ) / 2) * Estep ≤
          killedSrwProb d (B : Set (Fin d → ℤ)) (s i) w v ∧
        (c₆ / (2 : ℝ) ^ d) / R ^ d * Estep ≤
          killedSrwProb d (B : Set (Fin d → ℤ)) (s i) w v :=
    killedSrwProb_chain_step_bound hd hδ_pos hδ_lt1 hγ_pos hc₆_pos hc₇_pos hsmall hm_ge2 hm_δ
      hm_γ hR_gt x₀ hu_le_R hn_gt hnn' hn'_le_2R2 hr_le_R4m hr_le_R8 (hs_step i)
      (hz_mem i.castSucc) (by dsimp only [u]; rcases hz_step i with h | h <;> omega) hw hv heven
  classical
  let P (k : ℕ) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), s j
  have hP_succ {k : ℕ} (hk : k < m) : P (k + 1) = P k + s ⟨k, hk⟩ := by
    have hflt : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k) := by simp
    dsimp only [P]; rw [hflt, Finset.sum_insert hnot, add_comm]
  have hP_m : P m = n' := by
    have hflt : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < m) = Finset.univ := by ext j; simp
    simp only [P, hflt, hs_sum]
  let Bstar (k : ℕ) (hk : k ≤ m) : Finset (Fin d → ℤ) :=
    {w ∈ latticeBall (z ⟨k, Nat.lt_succ_of_le hk⟩) (r : ℝ) | Even (intL1Dist x w + P k)}
  have hBstar_sub (k : ℕ) (hk : k ≤ m) : Bstar k hk ⊆ B :=
    (Finset.filter_subset _ _).trans (hball_sub_B ⟨k, Nat.lt_succ_of_le hk⟩)
  have hcard_q (k : ℕ) (hk : k ≤ m) :
      q ≤ (#(Bstar k hk) : ℝ) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) := by
    have hcard := card_parityBall_ge' (r := r) hd (z ⟨k, Nat.lt_succ_of_le hk⟩) x (P k) (by omega)
    have hr_pow : (8 * (m : ℝ)) ^ (-(d : ℤ)) * R ^ d ≤ (r : ℝ) ^ d := by
      rw [zpow_neg, zpow_natCast, inv_mul_eq_div, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) hr_ge_R8m d
    have hcvol_le : cvol * R ^ d ≤ (#(Bstar k hk) : ℝ) := by
      dsimp only [cvol]
      calc (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (8 * (m : ℝ)) ^ (-(d : ℤ)) * R ^ d
          = (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * ((8 * (m : ℝ)) ^ (-(d : ℤ)) * R ^ d) := by ring
        _ ≤ (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (r : ℝ) ^ d :=
            mul_le_mul_of_nonneg_left hr_pow (by positivity)
        _ ≤ (#(Bstar k hk) : ℝ) := hcard
    have hmul := mul_le_mul_of_nonneg_right hcvol_le
      (by positivity : 0 ≤ (c₆ / (2 : ℝ) ^ d) / R ^ d)
    have hR_ne : R ^ d ≠ 0 := pow_ne_zero d (by positivity)
    have hcancel : cvol * R ^ d * ((c₆ / (2 : ℝ) ^ d) / R ^ d) = q := by
      dsimp only [q]; field_simp [hR_ne]
    exact hcancel ▸ hmul
  have hq_pos : 0 < q := by dsimp [q, cvol]; positivity
  have hchain : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k < m) → ∀ v ∈ Bstar k hkm.le,
      q ^ (k - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ k ≤
        killedSrwProb d (B : Set (Fin d → ℤ)) (P k) x v := by
    intro k hk1; induction k, hk1 using Nat.le_induction with
    | base =>
      intro h1m v hv; rw [Nat.sub_self, pow_zero, one_mul, pow_one]
      have h0m : 0 < m := by omega
      have hP1 : P 1 = s ⟨0, h0m⟩ := by rw [hP_succ h0m]; simp [P]
      rw [Finset.mem_filter] at hv
      have hx_z0 : x ∈ latticeBall (z (⟨0, h0m⟩ : Fin m).castSucc) (r : ℝ) := by
        have hz0' : z (⟨0, h0m⟩ : Fin m).castSucc = x := hz0
        rw [hz0']; exact self_mem_latticeBall x (by positivity)
      rw [hP1]; exact (hstep_bound ⟨0, h0m⟩ hx_z0 hv.1 (by rw [add_comm, ← hP1]; exact hv.2)).2
    | succ k hk1 ih =>
      intro hk1m v hv; have hkm : k < m := by omega
      rw [Nat.add_sub_cancel, hP_succ hkm]; rw [Finset.mem_filter] at hv
      have hstep_sum := killedSrwProb_add_ge_card_mul (hBstar_sub k hkm.le)
        (a := q ^ (k - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ k)
        (b := (c₆ / (2 : ℝ) ^ d) / R ^ d * Estep) (by positivity)
        (fun w hw ↦ ih hkm w hw) fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          exact (hstep_bound ⟨k, hkm⟩ hw.1 hv.1
            (even_step_of_even_parity' hw.2 (hP_succ hkm ▸ hv.2))).2
      have hk_pow : q ^ k * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ (k + 1) ≤
          (#(Bstar k hkm.le) : ℝ) * (q ^ (k - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ k) *
            ((c₆ / (2 : ℝ) ^ d) / R ^ d * Estep) := by
        rw [show q ^ k = q ^ (k - 1) * q by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ],
          pow_succ Estep k,
          show (#(Bstar k hkm.le) : ℝ) *
              (q ^ (k - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ k) *
              ((c₆ / (2 : ℝ) ^ d) / R ^ d * Estep) =
            q ^ (k - 1) * ((#(Bstar k hkm.le) : ℝ) * ((c₆ / (2 : ℝ) ^ d) / R ^ d)) *
              (((c₆ / (2 : ℝ) ^ d) / R ^ d) * (Estep ^ k * Estep)) by ring,
          show q ^ (k - 1) * q * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * (Estep ^ k * Estep) =
            q ^ (k - 1) * q * (((c₆ / (2 : ℝ) ^ d) / R ^ d) * (Estep ^ k * Estep)) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcard_q k hkm.le) (by positivity)) (by positivity)
      exact hk_pow.trans hstep_sum
  obtain ⟨km1, hkm1_def⟩ : ∃ km1 : ℕ, km1 = m - 1 := ⟨m - 1, rfl⟩
  have hkm1_ge1 : 1 ≤ km1 := by omega
  have hkm1_lt : km1 < m := by omega
  have hn'_split : n' = P km1 + s ⟨km1, hkm1_lt⟩ :=
    (show n' = P (km1 + 1) by rw [← hP_m]; congr 1; omega).trans (hP_succ hkm1_lt)
  have hsm_le_2n : (s ⟨km1, hkm1_lt⟩ : ℝ) ≤ 2 * (n : ℝ) := by
    have hle : s ⟨km1, hkm1_lt⟩ ≤ n' :=
      hs_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    exact (Nat.cast_le.mpr hle).trans (by exact_mod_cast hn'2n)
  have hsm_pos : (0 : ℝ) < s ⟨km1, hkm1_lt⟩ := by
    have hm1 : 1 ≤ m := by omega
    have hsi : n' / m ≤ s ⟨km1, hkm1_lt⟩ := by
      rcases hs_step ⟨km1, hkm1_lt⟩ with h | h
      · exact h.ge
      · exact h ▸ Nat.le_succ _
    have h32 : 32 ≤ n' / m := by
      refine (Nat.le_div_iff_mul_le hm1).mpr ?_
      have : (32 * (m : ℝ)) < (n' : ℝ) := by nlinarith [(Nat.cast_le (α := ℝ)).mpr hnn']
      exact (Nat.cast_lt (α := ℝ)).mp (by push_cast; exact this) |>.le
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 32) (h32.trans hsi))
  have hlast_step : ∀ w ∈ Bstar km1 hkm1_lt.le,
      ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * Estep ≤
        killedSrwProb d (B : Set (Fin d → ℤ)) (s ⟨km1, hkm1_lt⟩) w y := fun w hw ↦ by
    rw [Finset.mem_filter] at hw
    have hy_zm : y ∈ latticeBall (z (⟨km1, hkm1_lt⟩ : Fin m).succ) (r : ℝ) := by
      have hzm : z (⟨km1, hkm1_lt⟩ : Fin m).succ = y := by
        rw [show (⟨km1, hkm1_lt⟩ : Fin m).succ = Fin.last m by ext; simp; omega]; exact hzlast
      rw [hzm]; exact self_mem_latticeBall y (by positivity)
    have hprob := (hstep_bound ⟨km1, hkm1_lt⟩ hw.1 hy_zm
      (even_step_of_even_parity' hw.2 (by rwa [← hn'_split]))).1
    have hrpow_sm : (s ⟨km1, hkm1_lt⟩ : ℝ) ^ ((d : ℝ) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) :=
      (Real.rpow_le_rpow hsm_pos.le hsm_le_2n (by positivity)).trans_eq
        (Real.mul_rpow zero_le_two hn_pos.le)
    have hdiv_le : (c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) ≤
        c₆ / (s ⟨km1, hkm1_lt⟩ : ℝ) ^ ((d : ℝ) / 2) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hc₆_pos.le (Real.rpow_pos_of_pos hsm_pos _) hrpow_sm
    exact (mul_le_mul_of_nonneg_right hdiv_le hEstep_pos.le).trans hprob
  have hfinal := killedSrwProb_add_ge_card_mul (hBstar_sub km1 hkm1_lt.le)
    (a := q ^ (km1 - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ km1)
    (b := ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * Estep) (by positivity)
    (fun w hw ↦ hchain km1 hkm1_ge1 hkm1_lt w hw) hlast_step
  have hEstep_m : Estep ^ m = Real.exp (-32 * c₇ * (R ^ 2 / (n : ℝ))) := by
    dsimp only [Estep]; rw [← Real.exp_nat_mul]
    congr 1; field_simp [hm_pos_r.ne']
  have hest_succ : Estep ^ m = Estep ^ km1 * Estep := by
    rw [show m = km1 + 1 by omega, pow_succ]
  have hpow : q ^ km1 * ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * Estep ^ m ≤
      (#(Bstar km1 hkm1_lt.le) : ℝ) *
        (q ^ (km1 - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ km1) *
        (((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * Estep) := by
    rw [hest_succ,
      show q ^ km1 = q ^ (km1 - 1) * q by
        conv_lhs => rw [show km1 = (km1 - 1) + 1 by omega, pow_succ],
      show (#(Bstar km1 hkm1_lt.le) : ℝ) *
          (q ^ (km1 - 1) * ((c₆ / (2 : ℝ) ^ d) / R ^ d) * Estep ^ km1) *
          (((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * Estep) =
        q ^ (km1 - 1) * ((#(Bstar km1 hkm1_lt.le) : ℝ) * ((c₆ / (2 : ℝ) ^ d) / R ^ d)) *
          (((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * (Estep ^ km1 * Estep))
        by ring,
      show q ^ (km1 - 1) * q * ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) *
          (Estep ^ km1 * Estep) =
        q ^ (km1 - 1) * q *
          (((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) * (Estep ^ km1 * Estep))
        by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcard_q km1 hkm1_lt.le) (by positivity)) (by positivity)
  rw [← hkm1_def, ← hEstep_m]
  exact (hpow.trans (hn'_split ▸ hfinal)).trans hn'_le_sum

private lemma exists_killedSrwProb_gaussian_lower_of_small_disp {d : ℕ} (hd : 1 ≤ d)
    (hsmall_ex : ∃ δ > 0, ∃ γ > 0, δ < γ ∧ γ < 1 ∧ ∃ c₆ > 0, ∃ c₇ > 0,
      ∀ ⦃R : ℝ⦄ (x₀ : Fin d → ℤ) {x y : Fin d → ℤ},
        x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
        (intL1Dist x y : ℝ) ≤ δ * R →
        ∀ ⦃n : ℕ⦄, max 1 (intL1Dist x y) ≤ n → (n : ℝ) ≤ γ * R ^ 2 →
        c₆ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-c₇ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
          killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
            killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y) :
    ∃ A > 0, ∃ C > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin d → ℤ) {x y : Fin d → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      ∀ ⦃n : ℕ⦄, max 1 (intL1Dist x y) ≤ n → (n : ℝ) ≤ R ^ 2 →
      A / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
          killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  obtain ⟨δ, hδ_pos, γ, hγ_pos, hδ_lt_γ, hγ_lt1, c₆, hc₆_pos, c₇, hc₇_pos, hsmall⟩ := hsmall_ex
  have hδ_lt1 : δ < 1 := hδ_lt_γ.trans hγ_lt1
  let m : ℕ := max 2 (max ⌈64 / δ⌉₊ ⌈64 / γ⌉₊)
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hm_δ : 64 / δ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have hm_γ : 64 / γ ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  let Klin : ℝ := 16 * (m : ℝ) / δ
  have hKlin_pos : 0 < Klin := by positivity
  let R₀ : ℝ := max (32 * (m : ℝ) / δ) (16 * (m : ℝ) / γ)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let β : ℝ := 2 * Real.log (2 * (d : ℝ))
  have hβ_pos : 0 < β := mul_pos zero_lt_two (Real.log_pos (by linarith))
  let cvol : ℝ := (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (8 * (m : ℝ)) ^ (-(d : ℤ))
  let q : ℝ := cvol * (c₆ / (2 : ℝ) ^ d)
  let A_r0 : ℝ := (2 * (d : ℝ)) ^ (-((⌊R₀ ^ 2⌋₊ + 1 : ℕ) : ℤ))
  let A_ch : ℝ := q ^ (m - 1) * (c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) * Real.exp (-32 * c₇ / γ)
  let A : ℝ := min (min 1 A_r0) (min c₆ A_ch)
  let C : ℝ := max c₇ (max (β * Klin ^ 2) (32 * c₇ / δ ^ 2))
  have hA_pos : 0 < A := by
    refine lt_min (lt_min zero_lt_one (by dsimp [A_r0]; positivity))
      (lt_min hc₆_pos ?_)
    dsimp [A_ch, q, cvol]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hc₇_pos (le_max_left _ _)
  refine ⟨A, hA_pos, C, hC_pos, fun R hR2 x₀ x y hx hy n hn_ge hn_R2 ↦ ?_⟩
  let u : ℕ := intL1Dist x y
  have hn1 : 1 ≤ n := (le_max_left 1 u).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_ge1 : 1 ≤ (n : ℝ) ^ ((d : ℝ) / 2) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by positivity)
  have hexp_le1 : Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (u : ℝ)]) hn_pos.le)
  by_cases hR_le : R ≤ R₀
  · have hn_le_R0 : n ≤ ⌊R₀ ^ 2⌋₊ := (Nat.le_floor_iff (by positivity)).mpr
      (hn_R2.trans (pow_le_pow_left₀ (by positivity) hR_le 2))
    have hwalk := killedSrwProb_add_succ_ge_of_mem_half_latticeBall d hR2 hx hy hn_ge
    have hzpow : A_r0 ≤ (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    have hA_le : A / (n : ℝ) ^ ((d : ℝ) / 2) ≤ A_r0 :=
      (div_le_self hA_pos.le hrpow_ge1).trans ((min_le_left _ _).trans (min_le_right _ _))
    exact (mul_le_of_le_one_right (by positivity) hexp_le1).trans
      (hA_le.trans (hzpow.trans hwalk))
  · push Not at hR_le
    by_cases hsd : (u : ℝ) ≤ δ * R ∧ (n : ℝ) ≤ γ * R ^ 2
    · have hexp_c₇ : Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ)) ≤
          Real.exp (-c₇ * (u : ℝ) ^ 2 / (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hle : c₇ * (u : ℝ) ^ 2 / (n : ℝ) ≤ C * (u : ℝ) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hn_pos.le
        rw [neg_mul, neg_div, neg_mul, neg_div]; linarith
      have hA_c₆ : A / (n : ℝ) ^ ((d : ℝ) / 2) ≤ c₆ / (n : ℝ) ^ ((d : ℝ) / 2) :=
        div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hrpow_pos.le
      exact (mul_le_mul hA_c₆ hexp_c₇ (Real.exp_pos _).le (by positivity)).trans
        (hsmall x₀ hx hy hsd.1 hn_ge hsd.2)
    · by_cases hlin : (n : ℝ) ≤ Klin * (u : ℝ)
      · have hwalk := killedSrwProb_add_succ_ge_of_mem_half_latticeBall d hR2 hx hy hn_ge
        have hn_sq : (n : ℝ) ≤ Klin ^ 2 * ((u : ℝ) ^ 2 / (n : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hn_pos]
          nlinarith [mul_le_mul hlin hlin hn_pos.le (by positivity)]
        have hzpow : Real.exp (-β * (n : ℝ)) ≤ (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) := by
          have h1 : (2 * (d : ℝ)) ^ (-((2 * n : ℕ) : ℤ)) ≤
              (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ (by linarith) (by omega)
          have h2 : Real.exp (-β * (n : ℝ)) = (2 * (d : ℝ)) ^ (-((2 * n : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * d), ← Real.exp_neg]
            congr 1; dsimp [β]; push_cast; ring
          exact h2.trans_le h1
        have hexp_β : Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ)) ≤ Real.exp (-β * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hC_ge : β * Klin ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
          have h1 : β * (n : ℝ) ≤ (β * Klin ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left hn_sq hβ_pos.le,
              show β * (Klin ^ 2 * ((u : ℝ) ^ 2 / (n : ℝ))) =
                (β * Klin ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) by ring]
          have h2 : (β * Klin ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) ≤ C * (u : ℝ) ^ 2 / (n : ℝ) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hC_ge (by positivity)
          rw [neg_mul, neg_mul, neg_div]; linarith
        have hA_1 : A / (n : ℝ) ^ ((d : ℝ) / 2) ≤ 1 :=
          (div_le_self hA_pos.le hrpow_ge1).trans ((min_le_left _ _).trans (min_le_left _ _))
        exact ((mul_le_mul hA_1 hexp_β (Real.exp_pos _).le zero_le_one).trans_eq
          (one_mul _)).trans (hzpow.trans hwalk)
      · push Not at hlin
        have hR_32m : 32 * (m : ℝ) < R := by
          have h1 : 32 * (m : ℝ) / δ < R := (le_max_left _ _).trans_lt hR_le
          have h2 : 32 * (m : ℝ) ≤ 32 * (m : ℝ) / δ :=
            (le_div_iff₀ hδ_pos).mpr
              (by nlinarith [show (0 : ℝ) < m from Nat.cast_pos.mpr (by omega)])
          exact h2.trans_lt h1
        have hn_gt_16mR : 16 * (m : ℝ) * R < (n : ℝ) := by
          by_cases hu_δ : (u : ℝ) ≤ δ * R
          · have hn_γR2 : γ * R ^ 2 < (n : ℝ) := by
              by_contra! hle; exact hsd ⟨hu_δ, hle⟩
            have hR_γ : 16 * (m : ℝ) / γ < R := (le_max_right _ _).trans_lt hR_le
            have h16m : 16 * (m : ℝ) < γ * R := by
              have := (div_lt_iff₀ hγ_pos).mp hR_γ; linarith
            nlinarith
          · push Not at hu_δ
            have h16 : 16 * (m : ℝ) * R < Klin * (u : ℝ) := by
              dsimp [Klin]
              have := mul_lt_mul_of_pos_left hu_δ (by positivity : 0 < 16 * (m : ℝ) / δ)
              rwa [show (16 * (m : ℝ) / δ) * (δ * R) = 16 * (m : ℝ) * R by
                field_simp [hδ_pos.ne']] at this
            exact h16.trans hlin
        have hR2_n_ub : R ^ 2 / (n : ℝ) ≤ 1 / γ + (1 / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
          by_cases hu_δ : (u : ℝ) ≤ δ * R
          · have hn_γR2 : γ * R ^ 2 < (n : ℝ) := by
              by_contra! hle; exact hsd ⟨hu_δ, hle⟩
            have h1 : R ^ 2 / (n : ℝ) ≤ 1 / γ := by
              rw [div_le_div_iff₀ hn_pos hγ_pos]; linarith
            linarith [show 0 ≤ (1 / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) by positivity]
          · push Not at hu_δ
            have hR_u : R ≤ (u : ℝ) / δ :=
              (le_div_iff₀ hδ_pos).mpr (by linarith [mul_comm R δ])
            have hR2_u2 : R ^ 2 ≤ (1 / δ ^ 2) * (u : ℝ) ^ 2 :=
              (pow_le_pow_left₀ (by positivity) hR_u 2).trans_eq (by ring)
            have h1 : R ^ 2 / (n : ℝ) ≤ (1 / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
              rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hR2_u2 hn_pos.le
            linarith [show 0 ≤ 1 / γ by positivity]
        have hch := killedSrwProb_chain_large_radius hd hδ_pos hδ_lt1 hγ_pos hc₆_pos hc₇_pos
          hsmall hm_ge2 hm_δ hm_γ hR_32m x₀ hx hy hn1 hn_gt_16mR hn_R2
        have hexp_split : Real.exp (-32 * c₇ / γ) * Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ)) ≤
            Real.exp (-32 * c₇ * (R ^ 2 / (n : ℝ))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hC_ge : 32 * c₇ / δ ^ 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
          have h1 : 32 * c₇ * (R ^ 2 / (n : ℝ)) ≤
              32 * c₇ / γ + (32 * c₇ / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hR2_n_ub (by positivity : 0 ≤ 32 * c₇)
            linarith [show 32 * c₇ * (1 / γ + (1 / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ))) =
              32 * c₇ / γ + (32 * c₇ / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) by ring]
          have h2 : (32 * c₇ / δ ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) ≤ C * (u : ℝ) ^ 2 / (n : ℝ) := by
            have hm := mul_le_mul_of_nonneg_right hC_ge (div_nonneg (sq_nonneg (u : ℝ)) hn_pos.le)
            linarith [show C * ((u : ℝ) ^ 2 / (n : ℝ)) = C * (u : ℝ) ^ 2 / (n : ℝ) by ring]
          rw [neg_mul, neg_div, neg_mul, neg_div, neg_mul]; linarith
        have hA_ch : A ≤ A_ch := (min_le_right _ _).trans (min_le_right _ _)
        calc A / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ))
            ≤ A_ch / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hA_ch hrpow_pos.le) (Real.exp_pos _).le
          _ = q ^ (m - 1) * ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) *
                (Real.exp (-32 * c₇ / γ) * Real.exp (-C * (u : ℝ) ^ 2 / (n : ℝ))) := by
              dsimp only [A_ch]; ring
          _ ≤ q ^ (m - 1) * ((c₆ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) *
                Real.exp (-32 * c₇ * (R ^ 2 / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_split (by dsimp [q, cvol]; positivity)
          _ ≤ killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
                killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y := hch

/-- **Killed-Gaussian transition lower bound on lattice balls** (`\label{l:kdb}`,
`\label{eq:kldb}`): for every dimension $d \ge 1$, there exist constants $A, C > 0$ such that
for all $R \ge 2$, $x_0 \in \mathbb{Z}^d$, $x, y \in B(x_0, R / 2)$, and
$\max\{1, d(x, y)\} \le n \le R^2$,
$A n^{-d/2} \exp(-C d(x, y)^2 / n) \le p_n^{B(x_0, R)}(x, y) + p_{n+1}^{B(x_0, R)}(x, y)$. -/
theorem exists_killedSrwProb_gaussian_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ A > 0, ∃ C > 0, ∀ ⦃R : ℝ⦄, 2 ≤ R → ∀ (x₀ : Fin d → ℤ) {x y : Fin d → ℤ},
      x ∈ latticeBall x₀ (R / 2) → y ∈ latticeBall x₀ (R / 2) →
      ∀ ⦃n : ℕ⦄, max 1 (intL1Dist x y) ≤ n → (n : ℝ) ≤ R ^ 2 →
      A / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-C * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
        killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) n x y +
          killedSrwProb d (latticeBall x₀ R : Set (Fin d → ℤ)) (n + 1) x y :=
  exists_killedSrwProb_gaussian_lower_of_small_disp hd
    (exists_killedSrwProb_small_disp_lower_of_bounds hd
      (exists_srwProb_gaussian_lower hd) (exists_srwProb_gaussian_upper hd))

/-! ### 4. Concrete Planar Witness -/

/-- Concrete planar non-vacuity witness at $d = 2$, $R = 2$, $x_0 = 0$, $x = 0$,
$y = (1, 0) \in \mathbb{Z}^2$, and $n = 1$, jointly satisfying all hypotheses of the killed
Gaussian lower bound with $p_1^{B(0, 2)}(0, y) = 1 / 4$ and
$p_1^{B(0, 2)}(0, y) + p_2^{B(0, 2)}(0, y) = 1 / 4 > 0$. -/
theorem killedSrwProb_two_gaussian_witness :
    let y : Fin 2 → ℤ := ![1, 0]
    let B : Finset (Fin 2 → ℤ) := latticeBall 0 2
    (1 ≤ (2 : ℕ)) ∧ ((2 : ℝ) ≤ 2) ∧
      (0 : Fin 2 → ℤ) ∈ latticeBall 0 ((2 : ℝ) / 2) ∧
      y ∈ latticeBall 0 ((2 : ℝ) / 2) ∧
      max 1 (intL1Dist 0 y) ≤ 1 ∧ ((1 : ℝ) ≤ (2 : ℝ) ^ 2) ∧
      killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 1 0 y = 1 / 4 ∧
      killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 1 0 y +
        killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 2 0 y = 1 / 4 := by
  intro y B
  have hl1 : intL1Dist 0 y = 1 := by
    rw [intL1Dist_zero_left, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]
  have hx_half : (0 : Fin 2 → ℤ) ∈ latticeBall 0 ((2 : ℝ) / 2) :=
    self_mem_latticeBall 0 (by norm_num)
  have hy_half : y ∈ latticeBall 0 ((2 : ℝ) / 2) := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; dsimp [y]; norm_num
  have hx_B : (0 : Fin 2 → ℤ) ∈ B := latticeBall_mono 0 (by norm_num) hx_half
  have hy_B : y ∈ B := latticeBall_mono 0 (by norm_num) hy_half
  have hadj : (SimpleGraph.latticeGraph 2).Adj 0 y := by
    rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]
    exact hl1
  have hp1 : killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 1 0 y = 1 / 4 := by
    classical
    rw [killedSrwProb_one, ite_eq_left ⟨hx_B, hy_B⟩, srwProb_one, ite_eq_left hadj]; norm_num
  have hp2 : killedSrwProb 2 (B : Set (Fin 2 → ℤ)) 2 0 y = 0 :=
    killedSrwProb_eq_zero_of_not_even (by omega) _ 2 0 y (by rw [hl1]; decide)
  exact ⟨by omega, le_rfl, hx_half, hy_half, by rw [hl1]; simp, by norm_num, hp1,
    by rw [hp1, hp2]; ring⟩

end Papers.arxiv_2201_11947
end
end
