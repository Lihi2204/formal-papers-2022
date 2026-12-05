module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Higuchi, Mohamed Sabri, Etsuo
   Segawa, "Toward fixed point and pulsation quantum search on graphs driven by quantum walks
   with in- and out-flows: a trial to the complete graph", arXiv:2207.10633 (v1),
   https://arxiv.org/abs/2207.10633. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_10633.MixingTime
public import Papers.arxiv_2207_10633.Pulsation
public import Papers.arxiv_2207_10633.Counterexamples
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete-Graph Embedding, Step 3–4 Spectral Bridges, Asymptotic Disproof, and Summary

Completes the end-to-end formalization of Higuchi–Sabri–Segawa (`arXiv:2207.10633v1`) under
standard Lean axioms:

1. **Canonical complete-graph embedding (`completeGraphEmbedding`)**: exhibits the induced subgraph
   embedding `SimpleGraph.completeGraph (Fin N) ↪g hedgehogGraph N` mapping `u ↦ (u, 0)` onto the
   internal core of $\tilde{K}_N$.
2. **Step 3–4 spectral bridge identities (`alphaVec_eq_geom_sum`,
   `vecC_alphaVec_eq_spectral_bVec`, `PMinusOne_mulVec_bVec_zero`,
   `neg_two_im_POnePlus_bVec_zero`, `tendsto_eps_smul_alphaInf`)**: formalizes the geometric sum
   $\bs{\alpha}_t = (\sum_{k < t} T(\epsilon)^k)\bs{b}_\epsilon$, the fractional spectral expansion
   `eq:alpha` in terms of $P_j(\epsilon)\bs{b}_\epsilon$, the annihilation $P_{-1}\bs{b}_0 = 0$,
   and the Step 4 limit $\lim_{N\to\infty} \epsilon_N \bs{\alpha}_\infty =
   [\sqrt{2}, -\sqrt{2}, 0]^\top = -2\mathrm{Im}(P_{1,+}\bs{b}_0)$.
3. **Uniform Theorem 1 limit (`tendsto_limitDist_marked_atTop`)** matching the `0 < N` family
   signature of `mixingTime_isTheta` and `findingProb_isEquivalent_pulsationProfile`.
4. **Asymptotic counterexample to the printed pulsation peak formula
   (`not_findingProb_isEquivalent_printedPulsationPeak`)**: proves that along `peakTime N ~
   π √(N/2)`, the true finding probability converges to `1 / 2` while the displayed expression
   `(1/2)(1 + e^{-5π/(2√(2N))})^2 / (1 + e^{-5π/√(2N)})` converges to `1`.
5. **Joint intended-domain non-vacuity (`intended_domain_joint_witness`)**: verifies that all
   definitions and theorem hypotheses hold jointly on concrete complete graphs (`N = 4` and
   `N = 10`).

## Main declarations

- `Papers.arxiv_2207_10633.completeGraphEmbedding`: canonical induced embedding
  `SimpleGraph.completeGraph (Fin N) ↪g hedgehogGraph N`.
- `Papers.arxiv_2207_10633.alphaVec_eq_geom_sum`: Neumann partial-sum formula for `alphaVec`.
- `Papers.arxiv_2207_10633.vecC_alphaVec_eq_spectral_bVec`: fractional spectral decomposition of
  `vecC (alphaVec N t)` in terms of `projZero`, `projPlus`, `projMinus` applied to `bVec`.
- `Papers.arxiv_2207_10633.PMinusOne_mulVec_bVec_zero`,
  `Papers.arxiv_2207_10633.neg_two_im_POnePlus_bVec_zero`,
  `Papers.arxiv_2207_10633.tendsto_eps_smul_alphaInf`: Step 3–4 asymptotic limit of
  $\epsilon_N \bs{\alpha}_\infty$.
- `Papers.arxiv_2207_10633.tendsto_limitDist_marked_atTop`: $\lim_{N\to\infty}\mu_N(u_*) = 1/2$
  for any family `uStar : (N : ℕ) → 0 < N → Fin N`.
- `Papers.arxiv_2207_10633.printedPulsationPeak`,
  `Papers.arxiv_2207_10633.tendsto_findingProb_peakTime_half`,
  `Papers.arxiv_2207_10633.tendsto_printedPulsationPeak_one`,
  `Papers.arxiv_2207_10633.not_findingProb_isEquivalent_printedPulsationPeak`: asymptotic
  refutation of the displayed Theorem 3 formula along `peakTime N ~ π √(N/2)`.
- `Papers.arxiv_2207_10633.intended_domain_joint_witness`: concrete joint non-vacuity check on
  $K_4$ and $K_{10}$.

## Source correspondence

- `main01.tex:93-96`: `completeGraphEmbedding`.
- `main01.tex:166-169`, `main01.tex:367-381`: `tendsto_limitDist_marked_atTop`,
  `neg_two_im_POnePlus_bVec_zero`, `tendsto_eps_smul_alphaInf`.
- `main01.tex:347-363` (`eq:alpha`): `alphaVec_eq_geom_sum`, `vecC_alphaVec_eq_spectral_bVec`,
  `PMinusOne_mulVec_bVec_zero`.
- `main01.tex:197-200`, `main01.tex:457-460`: `printedPulsationPeak`,
  `not_findingProb_isEquivalent_printedPulsationPeak`.

## Formalization Notes

- Along `peakTime N ~ π √(N/2)`, the finding probability converges to `1/2` while the displayed
  expression `(1/2)(1 + e^{-5π/(2√(2N))})^2 / (1 + e^{-5π/√(2N)})` at `main01.tex:200,460`
  converges to `1` (`not_findingProb_isEquivalent_printedPulsationPeak`), owing to the omitted
  `-2 c_t cos(ε t)` cross term in the normalization denominator.
-/

namespace Papers.arxiv_2207_10633

public section

open Filter Topology Asymptotics
open scoped Matrix

@[elab_as_elim]
private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ### 1. Canonical Complete-Graph Core Embedding -/

/-- Canonical induced subgraph embedding of `SimpleGraph.completeGraph (Fin N)` into the base core
`{(u, 0) | u : Fin N}` of `hedgehogGraph N`. -/
def completeGraphEmbedding (N : ℕ) :
    SimpleGraph.completeGraph (Fin N) ↪g hedgehogGraph N where
  toFun u := (u, 0)
  inj' _ _ h := congrArg Prod.fst h
  map_rel_iff' {u v} := by
    rw [hedgehogGraph_adj, SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    constructor
    · rintro (⟨_, _, hne⟩ | ⟨_, h | h⟩)
      · exact hne
      · simp at h
      · simp at h
    · intro hne
      exact Or.inl ⟨rfl, rfl, hne⟩

@[simp]
theorem completeGraphEmbedding_apply (N : ℕ) (u : Fin N) :
    completeGraphEmbedding N u = (u, 0) := by
  rfl

/-! ### 2. Step 3–4 Spectral Bridge Identities and Fixed-Point Scaling -/

/-- Neumann partial-sum representation
$\bs{\alpha}_t = \left(\sum_{k=0}^{t-1} T(\epsilon_N)^k\right) \bs{b}_{\epsilon_N}$ for $N \ge 2$.
-/
theorem alphaVec_eq_geom_sum {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    alphaVec N t = (∑ k ∈ Finset.range t, TMat (eps N) ^ k) *ᵥ bVec (eps N) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [alphaVec_succ hN, ih, Matrix.mulVec_mulVec, Finset.sum_range_succ', pow_zero,
      Matrix.add_mulVec, Matrix.one_mulVec]
    congr 1
    have hsum : TMat (eps N) * ∑ k ∈ Finset.range t, TMat (eps N) ^ k =
        ∑ k ∈ Finset.range t, TMat (eps N) ^ (k + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (pow_succ' (TMat (eps N)) k).symm
    rw [hsum]

private lemma one_sub_eigZero_ne_zero {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (1 : ℂ) - (eigZero ε : ℂ) ≠ 0 := by
  have hz := (eigZero_bounds hε0 hε1).2
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma one_sub_eigPlus_ne_zero {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (1 : ℂ) - eigPlus ε ≠ 0 := by
  have him : 0 < (eigPlus ε).im := by
    rw [eigPlus_im]
    exact Real.sqrt_pos.mpr (by linarith [(eigDisc_bounds hε0 hε1).1])
  intro h
  have h0 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.zero_im] at h0
  linarith

private lemma one_sub_eigMinus_ne_zero {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    (1 : ℂ) - eigMinus ε ≠ 0 := by
  have him : (eigMinus ε).im < 0 := by
    rw [eigMinus_eq_star, Complex.star_def, Complex.conj_im, eigPlus_im]
    linarith [Real.sqrt_pos.mpr (by linarith [(eigDisc_bounds hε0 hε1).1] : 0 < eigDisc ε)]
  intro h
  have h0 := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.zero_im] at h0
  linarith

private lemma proj_mul_TMatC_all {ε : ℝ} (hε0 : 0 < ε ^ 2) (hε1 : ε ^ 2 ≤ 1 / 2) :
    projZero ε * TMatC ε = (eigZero ε : ℂ) • projZero ε ∧
      projPlus ε * TMatC ε = eigPlus ε • projPlus ε ∧
      projMinus ε * TMatC ε = eigMinus ε • projMinus ε := by
  obtain ⟨h0, hp, hm⟩ := TMatC_mul_proj hε0 hε1
  have hlp := projPlus_mul_TMatC hε0 hε1
  have hlm : projMinus ε * TMatC ε = eigMinus ε • projMinus ε := by
    have hT : ∀ r s, star (TMatC ε r s) = TMatC ε r s := fun r s ↦ by
      rw [TMatC_apply]; exact Complex.conj_ofReal _
    ext i j
    have hij := congrArg star (congrFun (congrFun hlp i) j)
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
      star_add, star_mul', hT, ← projMinus_apply_eq_star, ← eigMinus_eq_star] at hij ⊢
    simpa [mul_comm] using hij
  have hl0 : projZero ε * TMatC ε = (eigZero ε : ℂ) • projZero ε := by
    have hsum := proj_sum_eq_one hε0 hε1
    have hleft : (projZero ε + projPlus ε + projMinus ε) * TMatC ε = TMatC ε := by
      rw [hsum, one_mul]
    have hright : TMatC ε * (projZero ε + projPlus ε + projMinus ε) = TMatC ε := by
      rw [hsum, mul_one]
    rw [add_mul, add_mul, hlp, hlm] at hleft
    rw [mul_add, mul_add, h0, hp, hm] at hright
    ext i j
    have h1 := congrFun (congrFun hleft i) j
    have h2 := congrFun (congrFun hright i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 - h2
  exact ⟨hl0, hlp, hlm⟩

/-- Fractional spectral decomposition of $\bs{\alpha}_t$ in terms of the projected forcing vectors
$P_{-1}(\epsilon_N)\bs{b}_{\epsilon_N}$ and $P_{1,\pm}(\epsilon_N)\bs{b}_{\epsilon_N}$ for all
$N \ge 4$ and $t \in \mathbb{N}$. -/
theorem vecC_alphaVec_eq_spectral_bVec {N : ℕ} (hN : 4 ≤ N) (t : ℕ) :
    vecC (alphaVec N t) =
      (((1 : ℂ) - (eigZero (eps N) : ℂ) ^ t) / ((1 : ℂ) - (eigZero (eps N) : ℂ))) •
          (projZero (eps N) *ᵥ vecC (bVec (eps N))) +
        (((1 : ℂ) - eigPlus (eps N) ^ t) / ((1 : ℂ) - eigPlus (eps N))) •
          (projPlus (eps N) *ᵥ vecC (bVec (eps N))) +
        (((1 : ℂ) - eigMinus (eps N) ^ t) / ((1 : ℂ) - eigMinus (eps N))) •
          (projMinus (eps N) *ᵥ vecC (bVec (eps N))) := by
  set ε := eps N
  obtain ⟨_, hε0, hε1⟩ := eps_bounds_of_four_le hN
  obtain ⟨hl0, hlp, hlm⟩ := proj_mul_TMatC_all hε0 hε1
  have hfixC : vecC (bVec ε) = ((1 : Matrix (Fin 3) (Fin 3) ℂ) - TMatC ε) *ᵥ vecC (alphaInf N) := by
    have hstep : TMatC ε *ᵥ vecC (alphaInf N) = vecC (TMat ε *ᵥ alphaInf N) := by
      ext j; simp [vecC_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, TMatC_apply]
    have hfix := alphaInf_fixed (N := N) (by omega)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hstep]
    ext i
    have hi := congrFun hfix i
    simp only [Pi.add_apply] at hi
    simp only [Pi.sub_apply, vecC_apply]
    exact Complex.ext (by simp; linarith) (by simp)
  have hp_b : ∀ (P : Matrix (Fin 3) (Fin 3) ℂ) (μ : ℂ), P * TMatC ε = μ • P →
      P *ᵥ vecC (bVec ε) = ((1 : ℂ) - μ) • (P *ᵥ vecC (alphaInf N)) := by
    intro P μ hP
    rw [hfixC, Matrix.mulVec_mulVec, mul_sub, mul_one, hP, Matrix.sub_mulVec, Matrix.smul_mulVec,
      sub_smul, one_smul]
  rw [hp_b _ _ hl0, hp_b _ _ hlp, hp_b _ _ hlm, smul_smul, smul_smul, smul_smul,
    div_mul_cancel₀ _ (one_sub_eigZero_ne_zero hε0 hε1),
    div_mul_cancel₀ _ (one_sub_eigPlus_ne_zero hε0 hε1),
    div_mul_cancel₀ _ (one_sub_eigMinus_ne_zero hε0 hε1)]
  have hpow := vecC_alphaInf_sub_alphaVec (N := N) (by omega) t
  have hsum1 := proj_sum_eq_one hε0 hε1
  have hId : vecC (alphaInf N) =
      (projZero ε + projPlus ε + projMinus ε) *ᵥ vecC (alphaInf N) := by
    rw [hsum1, Matrix.one_mulVec]
  rw [TMatC_pow_eq hε0 hε1 t] at hpow
  ext i
  have hi := congrFun hpow i
  have hid_i := congrFun hId i
  simp only [vecC_apply, Pi.sub_apply, Complex.ofReal_sub, Matrix.add_mulVec,
    Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hid_i ⊢
  linear_combination hid_i - hi

/-- Unperturbed forcing annihilation $P_{-1} \bs{b}_0 = 0$. -/
theorem PMinusOne_mulVec_bVec_zero : PMinusOne *ᵥ bVec 0 = 0 := by
  ext i
  induction i using fin3_cases <;>
    simp [PMinusOne_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Unperturbed spectral vector identity
$-2\,\mathrm{Im}(P_{1,+}\bs{b}_0) = [\sqrt{2}, -\sqrt{2}, 0]^\top$. -/
theorem neg_two_im_POnePlus_bVec_zero (i : Fin 3) :
    -2 * ((POnePlus *ᵥ vecC (bVec 0)) i).im = ![Real.sqrt 2, -Real.sqrt 2, 0] i := by
  have hsq4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hb0 : vecC (bVec 0) = ![0, 0, 2] := by
    ext j
    induction j using fin3_cases <;> simp [vecC_apply, hsq4]
  rw [POnePlus_eq, hb0]
  induction i using fin3_cases <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Fixed-point scaling limit $\lim_{N\to\infty} \epsilon_N \bs{\alpha}_\infty(N) =
[\sqrt{2}, -\sqrt{2}, 0]^\top$. -/
theorem tendsto_eps_smul_alphaInf :
    Tendsto (fun N : ℕ ↦ eps N • alphaInf N) atTop
      (𝓝 ![Real.sqrt 2, -Real.sqrt 2, 0]) := by
  rw [tendsto_pi_nhds]
  intro i
  have hlim : Tendsto (fun N : ℕ ↦ Real.sqrt (2 - 2 / (N : ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
    have hdiv : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun N : ℕ ↦ (2 : ℝ) - 2 / (N : ℝ)) atTop (𝓝 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv
    exact (Real.continuous_sqrt.tendsto 2).comp hsub
  have heq : ∀ᶠ N : ℕ in atTop, eps N * Real.sqrt ((N : ℝ) - 1) =
      Real.sqrt (2 - 2 / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    calc
      eps N * Real.sqrt ((N : ℝ) - 1)
        = Real.sqrt ((eps N) ^ 2) * Real.sqrt ((N : ℝ) - 1) := by
          rw [Real.sqrt_sq (eps_pos (by omega)).le]
      _ = Real.sqrt ((eps N) ^ 2 * ((N : ℝ) - 1)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (2 - 2 / (N : ℝ)) := by
          congr 1; rw [eps_sq (by omega)]; field_simp
  induction i using fin3_cases
  · simp only [Pi.smul_apply, smul_eq_mul, alphaInf_zero, Matrix.cons_val_zero]
    exact hlim.congr' (heq.mono fun _ h ↦ h.symm)
  · simp only [Pi.smul_apply, smul_eq_mul, alphaInf_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_neg]
    exact hlim.neg.congr' (heq.mono fun _ h ↦ congrArg Neg.neg h.symm)
  · simp only [Pi.smul_apply, smul_eq_mul, alphaInf_two, mul_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    exact tendsto_const_nhds

/-- Stationary marked-vertex finding limit $\lim_{N\to\infty} \mu_N(u_*(N)) = 1/2$ for any family
of marked vertices `uStar : (N : ℕ) → 0 < N → Fin N`. -/
theorem tendsto_limitDist_marked_atTop (uStar : (N : ℕ) → 0 < N → Fin N) :
    Tendsto (fun N : ℕ ↦ if h : 0 < N then limitDist N (uStar N h) (uStar N h) else 0)
      atTop (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN0 : 0 < N := by omega
  rw [dite_eq_left hN0, limitDist_eq_half hN (uStar N hN0)]

/-! ### 3. Asymptotic Refutation of the Displayed Peak Formula Along `peakTime N ~ π √(N/2)` -/

/-- Displayed peak expression
$\frac{1}{2}\frac{(1 + e^{-5\pi/(2\sqrt{2N})})^2}{1 + e^{-5\pi/\sqrt{2N}}}$ evaluated at graph
size `N`. -/
noncomputable def printedPulsationPeak (N : ℕ) : ℝ :=
  (1 / 2) * (1 + Real.exp (-5 * Real.pi / (2 * Real.sqrt (2 * (N : ℝ))))) ^ 2 /
    (1 + Real.exp (-5 * Real.pi / Real.sqrt (2 * (N : ℝ))))

theorem printedPulsationPeak_def (N : ℕ) :
    printedPulsationPeak N =
      (1 / 2) * (1 + Real.exp (-5 * Real.pi / (2 * Real.sqrt (2 * (N : ℝ))))) ^ 2 /
        (1 + Real.exp (-5 * Real.pi / Real.sqrt (2 * (N : ℝ)))) := by
  rfl

/-- Along `peakTime N ~ π √(N/2)`, the marked-vertex finding probability converges to `1 / 2` as
`N → ∞`. -/
theorem tendsto_findingProb_peakTime_half (uStar : (N : ℕ) → 0 < N → Fin N) :
    Tendsto (fun N : ℕ ↦ if h : 0 < N then
        findingProb N (uStar N h) (peakTime N) (uStar N h) else 0)
      atTop (𝓝 (1 / 2)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_ne : Real.cos Real.pi ≠ 1 := by rw [Real.cos_pi]; norm_num
  have heq := findingProb_isEquivalent_pulsationProfile hpi_pos hcos_ne peakTime_isEquivalent uStar
  have hprof : Tendsto (fun N : ℕ ↦ pulsationProfile N (peakTime N)) atTop (𝓝 (1 / 2)) := by
    have hv_ne : ∀ᶠ N : ℕ in atTop, Real.pi * Real.sqrt ((N : ℝ) / 2) ≠ 0 :=
      (eventually_ge_atTop 1).mono fun N hN ↦ by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        exact (mul_pos hpi_pos (Real.sqrt_pos.mpr (by positivity))).ne'
    have hphase : Tendsto (fun N : ℕ ↦ (peakTime N : ℝ) * eps N) atTop (𝓝 Real.pi) := by
      have hm := ((isEquivalent_iff_tendsto_one hv_ne).mp peakTime_isEquivalent).mul_const Real.pi
      rw [one_mul] at hm
      refine hm.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
      simp only [Pi.div_apply]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hs_ne := (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) / 2)).ne'
      have h1 : Real.sqrt ((N : ℝ) / 2) * eps N = 1 := by
        rw [eps_def, ← Real.sqrt_mul (by positivity),
          show (N : ℝ) / 2 * (2 / (N : ℝ)) = 1 by field_simp, Real.sqrt_one]
      have hp_ne := hpi_pos.ne'
      field_simp
      linear_combination -(peakTime N : ℝ) * h1
    have heps_tend : Tendsto eps atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hcomp : Tendsto (fun N : ℕ ↦ Real.sqrt (2 / (N : ℝ))) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
      exact hcomp.congr fun N ↦ (eps_def N).symm
    have hc_tend : Tendsto (fun N : ℕ ↦ Real.exp (-3 * (peakTime N : ℝ) / (2 * (N : ℝ))))
        atTop (𝓝 1) := by
      have harg : Tendsto (fun N : ℕ ↦ -(3 / 4 : ℝ) * ((peakTime N : ℝ) * eps N * eps N))
          atTop (𝓝 0) := by
        simpa using (hphase.mul heps_tend).const_mul (-(3 / 4 : ℝ))
      have harg' : Tendsto (fun N : ℕ ↦ -3 * (peakTime N : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) :=
        harg.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          rw [show -(3 / 4 : ℝ) * ((peakTime N : ℝ) * eps N * eps N) =
            -(3 / 4 : ℝ) * (peakTime N : ℝ) * (eps N) ^ 2 by ring, eps_sq hN]
          ring)
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg'
    have hcos_tend : Tendsto (fun N : ℕ ↦ Real.cos ((peakTime N : ℝ) * eps N)) atTop (𝓝 (-1)) := by
      simpa [Function.comp_def, Real.cos_pi] using (Real.continuous_cos.tendsto Real.pi).comp hphase
    have hdiv := ((tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ)).sub (hc_tend.mul hcos_tend)).pow 2)).div
      ((tendsto_const_nhds (x := (1 : ℝ)).sub ((tendsto_const_nhds (x := (2 : ℝ)).mul
        hc_tend).mul hcos_tend)).add (hc_tend.pow 2)) (by norm_num))
    have hlim_eq : ((1 / 2 : ℝ) * (1 - 1 * (-1 : ℝ)) ^ 2) /
        (1 - 2 * 1 * (-1 : ℝ) + (1 : ℝ) ^ 2) = 1 / 2 := by norm_num
    rw [hlim_eq] at hdiv
    exact hdiv.congr fun N ↦ (pulsationProfile_def N (peakTime N)).symm
  exact heq.symm.tendsto_nhds hprof

/-- The displayed peak expression `printedPulsationPeak N` converges to `1` as `N → ∞`. -/
theorem tendsto_printedPulsationPeak_one :
    Tendsto printedPulsationPeak atTop (𝓝 1) := by
  have hsqrt_atTop : Tendsto (fun N : ℕ ↦ Real.sqrt (2 * (N : ℝ))) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (max 0 b ^ 2)
    refine ⟨M + 1, fun N hN ↦ ?_⟩
    have hN1 : (M : ℝ) ≤ 2 * (N : ℝ) := by
      have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : M ≤ N)
      linarith
    have hb_le : b ≤ max 0 b := le_max_right 0 b
    exact hb_le.trans (Real.le_sqrt_of_sq_le (hM.trans hN1))
  have hexp1 : Tendsto (fun N : ℕ ↦ Real.exp (-5 * Real.pi / (2 * Real.sqrt (2 * (N : ℝ)))))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun N : ℕ ↦ (-5 * Real.pi / 2) / Real.sqrt (2 * (N : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt_atTop
    have harg' := harg.congr fun (N : ℕ) ↦
      div_div (-5 * Real.pi) 2 (Real.sqrt (2 * (N : ℝ)))
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg'
  have hexp2 : Tendsto (fun N : ℕ ↦ Real.exp (-5 * Real.pi / Real.sqrt (2 * (N : ℝ))))
      atTop (𝓝 1) := by
    have harg : Tendsto (fun N : ℕ ↦ (-5 * Real.pi) / Real.sqrt (2 * (N : ℝ)))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt_atTop
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  have hdiv := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
    ((tendsto_const_nhds (x := (1 : ℝ)).add hexp1).pow 2)).div
    (tendsto_const_nhds (x := (1 : ℝ)).add hexp2) (by norm_num)
  have hlim_eq : ((1 / 2 : ℝ) * (1 + (1 : ℝ)) ^ 2) / (1 + (1 : ℝ)) = 1 := by norm_num
  rw [hlim_eq] at hdiv
  exact hdiv.congr fun N ↦ (printedPulsationPeak_def N).symm

/-- Along `peakTime N ~ π √(N/2)`, the marked-vertex finding probability is NOT asymptotically
equivalent to `printedPulsationPeak N` (ratio converges to `1 / 2 ≠ 1`). -/
theorem not_findingProb_isEquivalent_printedPulsationPeak
    (uStar : (N : ℕ) → 0 < N → Fin N) :
    ¬ ((fun N : ℕ ↦ if h : 0 < N then
          findingProb N (uStar N h) (peakTime N) (uStar N h) else 0)
        ~[Filter.atTop] printedPulsationPeak) := by
  intro heq
  have h1 := heq.tendsto_nhds (tendsto_findingProb_peakTime_half uStar)
  have heq_lim : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique h1 tendsto_printedPulsationPeak_one
  norm_num at heq_lim

/-! ### 4. Joint Non-Vacuity Witness on Concrete Complete Graphs -/

/-- Concrete intended-domain witness verifying that the graph construction, stationary finding
distribution, positive mixing time, repaired pulsation profile, and odd-step counterexample all
instantiate jointly on non-degenerate complete graphs $K_4$ and $K_{10}$. -/
theorem intended_domain_joint_witness :
    (hedgehogGraph 4).degree (completeGraphEmbedding 4 0) = 4 ∧
      limitDist 4 0 0 = 1 / 2 ∧
      0 < mixingTime 4 0 1 ∧
      0 < ∑ v : Fin 4, unnormProb 4 0 1 v ∧
      0 < pulsationProfile 4 1 ∧
      findingProb 10 0 7 0 < 1 / 2 := by
  refine ⟨by rw [completeGraphEmbedding_apply]; exact degree_hedgehogGraph_base (by omega) 0,
    limitDist_eq_half (by omega) 0,
    (mixingTime_spec (by omega) 0 1).1,
    sum_unnormProb_pos (by omega) 0 (by omega), ?_,
    findingProb_ten_seven_lt_half 0⟩
  rw [pulsationProfile_def]
  dsimp only
  have hden := pulsationProfile_denom_pos (N := 4) (t := 1) (by omega) (by omega)
  dsimp only at hden
  set c := Real.exp (-3 * ((1 : ℕ) : ℝ) / (2 * ((4 : ℕ) : ℝ)))
  have hc_lt1 : c < 1 := by
    dsimp [c]; rw [Real.exp_lt_one_iff]; norm_num
  have hc_pos : 0 < c := Real.exp_pos _
  have hcos_le1 : Real.cos (((1 : ℕ) : ℝ) * eps 4) ≤ 1 := Real.cos_le_one _
  have hnum_pos : 0 < 1 - c * Real.cos (((1 : ℕ) : ℝ) * eps 4) := by
    have := mul_le_of_le_one_right hc_pos.le hcos_le1
    linarith
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hnum_pos)) hden

end

end Papers.arxiv_2207_10633
