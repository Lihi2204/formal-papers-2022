module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Alexeev and A. A. Khartov,
   "A criterion and a Cramér–Wold device for quasi-infinite divisibility for discrete
   multivariate probability laws", arXiv:2210.12313, https://arxiv.org/abs/2210.12313
   (Electronic Journal of Probability, 2023; DOI: 10.1214/23-ejp1032). Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.AlmostPeriodic.BohrWiener
public import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisible
public import Papers.arxiv_2210_12313.CoordModule

import PaperLib.Analysis.Fourier.AlmostPeriodic.TorusWiener
import TauCeti.Analysis.Complex.ContinuousLog.Basic

/-!
# Lévy-Type Representations for Multivariate Almost Periodic Functions

Formalizes Section 3 (`Tools`) and its proofs in Section 4 (pp. 3–7, lines 192–495) of
`arXiv:2210.12313` for multivariate almost periodic functions with absolutely convergent Fourier
series $h(t) = \sum_{y \in Y} q_y e^{i \langle t, y \rangle}$ ($t \in \mathbb{R}^d$), where
$Y \subseteq \mathbb{R}^d$ is nonempty and countable, $0 < \sum_{y \in Y} |q_y| < \infty$, and
$h(\bar{0}) = 1$.

1. **Sufficient positive-infimum criterion**: if
   $\inf_{t \in \mathbb{R}^d} |h(t)| > 0$, then $h$ admits the discrete Lévy-type exponential
   representation over $\langle Y \rangle \setminus \{\bar{0}\}$, proved via the $\mathbb{Z}^d$
   torus Wiener logarithm theorem, coordinatewise $\mathbb{Z}$-bases with Kronecker simultaneous
   phase approximation for finite supports, and normalized finite truncations with the Wiener–Bohr
   logarithm near $1$ and Parseval's $\ell^2$ bound on `BohrEuc d` for countable supports
   (`Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_pos_iInf`,
   `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_apFourierEval`).
2. **Four-way characterization**: equivalence of
   `(i)` $\inf_{t \in \mathbb{R}^d} |h(t)| > 0$,
   `(ii)` absolutely convergent Fourier series representation of $1 / h(t)$ (both with explicit
   zero-freeness and unconditionally under $h(\bar{0}) = 1$ via connectedness of $\mathbb{R}^d$),
   `(iii)` the $\langle Y \rangle$-supported discrete Lévy representation, and
   `(iv)` the general complex-measure Lévy–Khintchine-type representation
   (`Papers.arxiv_2210_12313.tfae_almostPeriodic_levy_characterization` and pairwise
   equivalences), together with
   `Papers.arxiv_2210_12313.pos_iInf_norm_of_quasiLevyExponent_of_apFourierEval`.

## Main declarations

* `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_pos_iInf`,
  `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_exists_pos_le_norm`,
  `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_apFourierEval`: discrete $\langle Y \rangle$
  Lévy-type representation for almost periodic Fourier series bounded away from zero.
* `Papers.arxiv_2210_12313.pos_iInf_norm_of_quasiLevyExponent_of_apFourierEval`: positive
  infimum of `‖apFourierEval a t‖` whenever `apFourierEval a` is the exponential of a quasi-Lévy
  exponent.
* `Papers.arxiv_2210_12313.forall_ne_zero_and_pos_iInf_of_inv_series`,
  `Papers.arxiv_2210_12313.exists_complexMeasure_levy_of_coordZSpan_levy`: automatic
  nonvanishing from reciprocal Fourier series and conversion of discrete $\langle Y \rangle$ Lévy
  representations into complex-measure Lévy–Khintchine form.
* `Papers.arxiv_2210_12313.tfae_almostPeriodic_levy_characterization`,
  `Papers.arxiv_2210_12313.pos_iInf_norm_iff_exists_inv_series`,
  `Papers.arxiv_2210_12313.pos_iInf_norm_iff_exists_inv_series_uncond`,
  `Papers.arxiv_2210_12313.pos_iInf_norm_iff_exists_coordZSpan_levy`,
  `Papers.arxiv_2210_12313.pos_iInf_norm_iff_exists_complexMeasure_levy`,
  `Papers.arxiv_2210_12313.exists_coordZSpan_levy_iff_exists_complexMeasure_levy`: four-way
  `TFAE` and pairwise equivalences characterizing separated-from-zero almost periodic Fourier
  series.

## Source correspondence

* Section 3, `\label{suf_cond_discr}` (`\label{alm_per_Levy}`, lines 196–206) and Section 4,
  Steps 1–3 (lines 243–432): `exists_coordZSpan_levy_of_pos_iInf`,
  `exists_coordZSpan_levy_of_exists_pos_le_norm`, `exists_coordZSpan_levy_of_apFourierEval`.
* Section 3, `\label{alper_mainres}` (`\label{QID_fol_general_case}`, lines 215–238) and Section 4,
  Steps I–V (lines 435–495): `tfae_almostPeriodic_levy_characterization`,
  `forall_ne_zero_and_pos_iInf_of_inv_series`,
  `exists_complexMeasure_levy_of_coordZSpan_levy`, `pos_iInf_norm_iff_exists_inv_series`,
  `pos_iInf_norm_iff_exists_inv_series_uncond`, `pos_iInf_norm_iff_exists_coordZSpan_levy`,
  `pos_iInf_norm_iff_exists_complexMeasure_levy`,
  `exists_coordZSpan_levy_iff_exists_complexMeasure_levy`,
  `pos_iInf_norm_of_quasiLevyExponent_of_apFourierEval`.

## Formalization Notes

None (beyond the coordinate-basis refinements in `Papers/arxiv_2210_12313/CoordModule.lean`).
-/

@[expose] public section
noncomputable section

open DiscreteConvolution Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

namespace Papers.arxiv_2210_12313

/-! ### 1. Finite and countable-support discrete Lévy representation -/

section DiscreteLevyRepresentation

private lemma ofConv_finset_sum_apply {G ι : Type*} [AddGroup G] (s : Finset ι)
    (f : ι → AddLpOneAlgebra G) (g : G) :
    (∑ i ∈ s, f i).ofConv g = ∑ i ∈ s, (f i).ofConv g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma apFourierEval_sub {d : ℕ} (a b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    apFourierEval (a - b) t = apFourierEval a t - apFourierEval b t := by
  rw [sub_eq_add_neg, apFourierEval_add, ← neg_one_smul ℂ, apFourierEval_smul]; ring

private lemma eq_of_continuous_of_zero_eq_of_exp_eq {d : ℕ}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) (h₁0 : ψ₁ 0 = 0) (h₂0 : ψ₂ 0 = 0)
    (hexp : ∀ t : EuclideanSpace ℝ (Fin d), Complex.exp (ψ₁ t) = Complex.exp (ψ₂ t)) :
    ψ₁ = ψ₂ := by
  obtain ⟨k, hk⟩ := TauCeti.exists_int_forall_eq_add_of_exp_eq h₁ h₂ hexp
  have hk0 : (k : ℂ) * (2 * Real.pi * Complex.I) = 0 := by simpa [h₁0, h₂0] using (hk 0).symm
  funext t; rw [hk t, hk0, add_zero]

private lemma exists_coordZSpan_log_of_finite_support {d : ℕ}
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} (hfin : (Function.support a.ofConv).Finite)
    (ha0 : apFourierEval a 0 = 1)
    (hainf : 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval a t‖) :
    ∃ (γ : EuclideanSpace ℝ (Fin d)) (b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))),
      γ ∈ coordZSpan (Function.support a.ofConv) ∧
      Function.support b.ofConv ⊆ coordZSpan (Function.support a.ofConv) ∧
      apFourierEval b 0 = 0 ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        apFourierEval a t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) + apFourierEval b t) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Function.support a.ofConv
  obtain ⟨m, β, hβ_li, -, hβ_span, -⟩ := exists_coord_int_basis_of_finite hfin
  let M : ℕ := ∑ j : Fin d, m j
  let Φ : (Fin M → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ coordBasisVec β ((piFinIntAddEquiv m).symm w)
  have hΦ_inj : Function.Injective Φ :=
    (coordBasisVec_injective hβ_li).comp (piFinIntAddEquiv m).symm.injective
  have hΦ_range : Set.range Φ = coordZSpan S := by
    rw [← range_coordBasisVec_eq_coordZSpan hβ_span]; ext u; simp only [Set.mem_range, Φ]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨(piFinIntAddEquiv m).symm w, hw⟩,
      fun ⟨z, hz⟩ ↦ ⟨piFinIntAddEquiv m z, by simpa using hz⟩⟩
  let aM : AddLpOneAlgebra (Fin M → ℤ) :=
    AddLpOneAlgebra.toConv ⟨fun w ↦ a.ofConv (Φ w), memℓp_gen (by
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact a.summable_norm_ofConv.comp_injective hΦ_inj)⟩
  have haM_ofConv (w : Fin M → ℤ) : aM.ofConv w = a.ofConv (Φ w) := rfl
  let liftMap : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M) := fun s ↦
    WithLp.toLp 2 (fun i : Fin M ↦
      β ((sigmaFinEquiv m).symm i).1 ((sigmaFinEquiv m).symm i).2 *
        s ((sigmaFinEquiv m).symm i).1)
  have hinner_lift (w : Fin M → ℤ) (s : EuclideanSpace ℝ (Fin d)) :
      ⟪intVec w, liftMap s⟫_ℝ = ⟪s, Φ w⟫_ℝ := by
    rw [inner_intVec, sum_sigmaFinEquiv m, inner_coordBasisVec_right]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [liftMap, Φ]; rw [Equiv.symm_apply_apply, piFinIntAddEquiv_symm_apply]; ring
  have heval_lift (s : EuclideanSpace ℝ (Fin d)) :
      torusFourierEval aM (liftMap s) = apFourierEval a s := by
    rw [torusFourierEval_def, apFourierEval_def]; simp_rw [haM_ofConv, hinner_lift]
    refine ((hΦ_inj.hasSum_iff ?_).mpr (summable_apFourierEval_term a s).hasSum).tsum_eq
    intro y hy
    have hy0 : a.ofConv y = 0 := by
      by_contra hne; exact hy (hΦ_range.symm ▸ subset_coordZSpan hne)
    rw [hy0, zero_mul]
  have haM0 : torusFourierEval aM 0 = 1 := by
    have hlift0 : liftMap 0 = 0 := by ext i; simp [liftMap]
    rw [← hlift0, heval_lift 0, ha0]
  obtain ⟨μ, hμ_pos, hμ_le⟩ := (pos_iInf_norm_iff (apFourierEval a)).mp hainf
  have haM_ne : ∀ ξ : EuclideanSpace ℝ (Fin M), torusFourierEval aM ξ ≠ 0 := by
    intro ξ hξ0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      ((continuous_torusFourierEval aM).continuousAt (x := ξ)) (μ / 2) (half_pos hμ_pos)
    have htol_pos : 0 < δ / ((M : ℝ) + 1) := div_pos hδ_pos (by positivity)
    choose s_coord n_coord hsn using fun j : Fin d ↦
      exists_real_kronecker_approx (hβ_li j) (fun l ↦ ξ (sigmaFinEquiv m ⟨j, l⟩)) htol_pos
    let s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 s_coord
    let nM : Fin M → ℤ := piFinIntAddEquiv m n_coord
    let ξ' : EuclideanSpace ℝ (Fin M) := liftMap s + (2 * Real.pi) • intVec (-nM)
    have hcoord_lt : ∀ i : Fin M, ‖(ξ' - ξ) i‖ < δ / ((M : ℝ) + 1) := by
      intro i; obtain ⟨⟨j, l⟩, rfl⟩ := (sigmaFinEquiv m).surjective i
      have heq : (ξ' - ξ) (sigmaFinEquiv m ⟨j, l⟩) =
          β j l * s_coord j - ξ (sigmaFinEquiv m ⟨j, l⟩) - 2 * Real.pi * (n_coord j l : ℝ) := by
        simp only [ξ', liftMap, s, nM, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, intVec_neg, PiLp.neg_apply, intVec_apply]
        rw [Equiv.symm_apply_apply, piFinIntAddEquiv_apply, Equiv.symm_apply_apply]; ring
      rw [Real.norm_eq_abs, heq]; exact hsn j l
    have hdist_lt : dist ξ' ξ < δ := by
      rw [dist_eq_norm]
      have hsq : ‖ξ' - ξ‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum_le : ∑ i : Fin M, ‖(ξ' - ξ) i‖ ^ 2 ≤ (M : ℝ) * (δ / ((M : ℝ) + 1)) ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hcoord_lt i).le 2).trans_eq (by simp)
        have hstrict : (M : ℝ) * (δ / ((M : ℝ) + 1)) ^ 2 <
            (((M : ℝ) + 1) ^ 2) * (δ / ((M : ℝ) + 1)) ^ 2 :=
          mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos htol_pos)
        have hcancel : (((M : ℝ) + 1) ^ 2) * (δ / ((M : ℝ) + 1)) ^ 2 = δ ^ 2 := by field_simp
        linarith
      nlinarith [norm_nonneg (ξ' - ξ)]
    have hclose := hδ hdist_lt
    rw [show torusFourierEval aM ξ' = apFourierEval a s by
      rw [torusFourierEval_periodic, heval_lift], hξ0, dist_zero_right] at hclose
    linarith [hμ_le s]
  obtain ⟨ψM, γM, bM, -, -, hψM_exp, -, hψM_rep⟩ :=
    exists_log_intVec_eq_of_torusFourierEval_ne_zero haM0 haM_ne
  let hCZ_cnt : (coordZSpan S).Countable := countable_coordZSpan hfin.countable
  let eΦ : (Fin M → ℤ) ≃ coordZSpan S :=
    Equiv.ofBijective (fun w ↦ ⟨Φ w, hΦ_range ▸ ⟨w, rfl⟩⟩)
      ⟨fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h), fun u ↦ by
        have hmem : u.1 ∈ Set.range Φ := by rw [hΦ_range]; exact u.2
        obtain ⟨w, hw⟩ := hmem; exact ⟨w, Subtype.ext hw⟩⟩
  have heΦ_coe (w : Fin M → ℤ) : (eΦ w : EuclideanSpace ℝ (Fin d)) = Φ w := rfl
  let qb : coordZSpan S → ℂ := fun u ↦ bM.ofConv (eΦ.symm u)
  have hqb_sum : Summable fun u : coordZSpan S ↦ ‖qb u‖ :=
    eΦ.symm.summable_iff.mpr bM.summable_norm_ofConv
  let b₀ : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) := ofCountableSummable hCZ_cnt qb hqb_sum
  let b : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) :=
    b₀ - AddLpOneAlgebra.single 0 (∑' k : Fin M → ℤ, bM.ofConv k)
  have hb_supp : Function.support b.ofConv ⊆ coordZSpan S := by
    intro u hu; rw [Function.mem_support] at hu; by_contra hu_not
    have hu0 : u ≠ 0 := fun h0 ↦ hu_not (h0 ▸ zero_mem_coordZSpan)
    rw [AddLpOneAlgebra.ofConv_sub_apply, ofConv_ofCountableSummable_notMem _ _ _ hu_not,
      AddLpOneAlgebra.ofConv_single_of_ne _ hu0, sub_zero] at hu
    exact hu rfl
  have hb_eval (t : EuclideanSpace ℝ (Fin d)) :
      apFourierEval b t =
        ∑' k : Fin M → ℤ, bM.ofConv k * (Complex.exp (Complex.I * (⟪t, Φ k⟫_ℝ : ℂ)) - 1) := by
    have hb₀_eval : apFourierEval b₀ t =
        ∑' k : Fin M → ℤ, bM.ofConv k * Complex.exp (Complex.I * (⟪t, Φ k⟫_ℝ : ℂ)) := by
      rw [apFourierEval_ofCountableSummable]
      refine (eΦ.tsum_eq (fun u : coordZSpan S ↦
        qb u * Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)))).symm.trans (tsum_congr fun k ↦ ?_)
      simp only [qb, Equiv.symm_apply_apply, heΦ_coe]
    have hs1 : Summable fun k : Fin M → ℤ ↦
        bM.ofConv k * Complex.exp (Complex.I * (⟪t, Φ k⟫_ℝ : ℂ)) := Summable.of_norm <| by
      simpa only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one] using bM.summable_norm_ofConv
    rw [apFourierEval_sub, apFourierEval_single, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hb₀_eval, ← hs1.tsum_sub bM.summable_norm_ofConv.of_norm]
    exact tsum_congr fun k ↦ (mul_sub_one (bM.ofConv k) _).symm
  refine ⟨Φ γM, b, hΦ_range ▸ ⟨γM, rfl⟩, hb_supp, by simp [hb_eval 0], fun t ↦ ?_⟩
  rw [← heval_lift t, ← hψM_exp (liftMap t), hψM_rep (liftMap t), hinner_lift, hb_eval]
  congr 2; exact tsum_congr fun k ↦ by rw [hinner_lift]

private lemma exists_normalized_truncation_step {d : ℕ}
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (y_base : EuclideanSpace ℝ (Fin d)) (ha_supp : Function.support a.ofConv ⊆ Y)
    (ha0 : apFourierEval a 0 = 1) (ha_pos : 0 < ‖a‖) {μ : ℝ} (hμ_pos : 0 < μ)
    (ha_le : ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖apFourierEval a t‖)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 4) :
    ∃ (γ_e : EuclideanSpace ℝ (Fin d))
      (b_e r_e : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))),
      γ_e ∈ coordZSpan (insert y_base Y) ∧
      Function.support b_e.ofConv ⊆ coordZSpan (insert y_base Y) ∧
      apFourierEval b_e 0 = 0 ∧ apFourierEval r_e 0 = 0 ∧
      (∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval r_e t‖ ≤ 2 * ε) ∧
      (∀ t : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (⟪t, γ_e⟫_ℝ : ℂ) + apFourierEval (b_e + r_e) t) =
          apFourierEval a t) := by
  classical
  let δ : ℝ := min (1 / 4) (min (ε * μ / 2) (ε * μ / (4 * ‖a‖)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos (mul_pos hε hμ_pos))
    (div_pos (mul_pos hε hμ_pos) (mul_pos (by norm_num) ha_pos)))
  obtain ⟨F₀, hF₀⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (AddLpOneAlgebra.hasSum_single a) δ hδ_pos)
  let F : Finset (EuclideanSpace ℝ (Fin d)) := insert y_base F₀
  let pF : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) :=
    ∑ x ∈ F, AddLpOneAlgebra.single x (a.ofConv x)
  have hpF_dist : ‖pF - a‖ < δ := by
    simpa only [dist_eq_norm] using hF₀ F (Finset.subset_insert y_base F₀)
  have hpF_mem : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ F → pF.ofConv x = a.ofConv x := fun hx ↦ by
    rw [ofConv_finset_sum_apply, Finset.sum_eq_single _
      (fun z _ hz ↦ AddLpOneAlgebra.ofConv_single_of_ne _ hz.symm) (fun h ↦ (h hx).elim),
      AddLpOneAlgebra.ofConv_single_self]
  have hpF_notMem : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∉ F → pF.ofConv x = 0 := fun hx ↦ by
    rw [ofConv_finset_sum_apply]
    exact Finset.sum_eq_zero fun z hz ↦
      AddLpOneAlgebra.ofConv_single_of_ne _ (fun hEq ↦ hx (hEq ▸ hz))
  have hpF_norm_le : ‖pF‖ ≤ ‖a‖ := by
    rw [← AddLpOneAlgebra.tsum_norm_ofConv pF, ← AddLpOneAlgebra.tsum_norm_ofConv a]
    refine pF.summable_norm_ofConv.tsum_le_tsum (fun x ↦ ?_) a.summable_norm_ofConv
    by_cases hx : x ∈ F
    · rw [hpF_mem hx]
    · rw [hpF_notMem hx, norm_zero]; exact norm_nonneg _
  let sF : ℂ := apFourierEval pF 0
  have hsF_sub : ‖sF - 1‖ < δ := by
    have heq : sF - 1 = apFourierEval (pF - a) 0 := by rw [apFourierEval_sub, ha0]
    rw [heq]; exact (norm_apFourierEval_le (pF - a) 0).trans_lt hpF_dist
  have hsF_half : (1 / 2 : ℝ) ≤ ‖sF‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (1 - sF)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
    linarith [min_le_left (1 / 4) (min (ε * μ / 2) (ε * μ / (4 * ‖a‖)))]
  have hsF_ne : sF ≠ 0 := norm_pos_iff.mp (by linarith)
  let aF : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) := sF⁻¹ • pF
  have haF0 : apFourierEval aF 0 = 1 := by rw [apFourierEval_smul, inv_mul_cancel₀ hsF_ne]
  have haF_supp_fin : (Function.support aF.ofConv).Finite :=
    F.finite_toSet.subset fun x hx ↦ by by_contra hxF; exact hx (by simp [aF, hpF_notMem hxF])
  have haF_supp_Y : Function.support aF.ofConv ⊆ insert y_base Y := by
    intro x hx; by_cases hxy : x = y_base
    · exact hxy ▸ Set.mem_insert y_base Y
    · refine Set.mem_insert_of_mem y_base (ha_supp fun ha0x ↦ hx ?_)
      by_cases hxF : x ∈ F <;> simp [aF, hxF, hpF_mem, hpF_notMem, ha0x]
  have haF_err : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖apFourierEval a t - apFourierEval aF t‖ ≤ ε * μ := by
    intro t
    have hsplit : a - aF = (a - pF) + ((sF - 1) / sF) • pF := by
      ext x; simp only [aF, AddLpOneAlgebra.ofConv_sub_apply, AddLpOneAlgebra.ofConv_add_apply,
        AddLpOneAlgebra.ofConv_smul_apply]; field_simp [hsF_ne]; ring
    have h1 : ‖a - pF‖ ≤ ε * μ / 2 := by
      rw [norm_sub_rev]; exact hpF_dist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : ‖((sF - 1) / sF) • pF‖ ≤ ε * μ / 2 := by
      rw [norm_smul, norm_div]
      have hdiv_le : ‖sF - 1‖ / ‖sF‖ ≤ 2 * δ := by rw [div_le_iff₀ (by linarith)]; nlinarith
      have hδ_b : δ ≤ ε * μ / (4 * ‖a‖) := (min_le_right _ _).trans (min_le_right _ _)
      calc (‖sF - 1‖ / ‖sF‖) * ‖pF‖
          ≤ (2 * δ) * ‖a‖ := mul_le_mul hdiv_le hpF_norm_le (norm_nonneg _) (by positivity)
        _ ≤ (2 * (ε * μ / (4 * ‖a‖))) * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
        _ = ε * μ / 2 := by field_simp [ha_pos.ne']; ring
    rw [← apFourierEval_sub]
    exact (norm_apFourierEval_le (a - aF) t).trans (hsplit ▸ (norm_add_le _ _).trans (by linarith))
  have haF_lower : ∀ t : EuclideanSpace ℝ (Fin d), (1 - ε) * μ ≤ ‖apFourierEval aF t‖ := fun t ↦ by
    have htri := norm_sub_norm_le (apFourierEval a t) (apFourierEval a t - apFourierEval aF t)
    rw [sub_sub_cancel] at htri; nlinarith [haF_err t, ha_le t]
  have haF_pos_lb : 0 < (1 - ε) * μ := mul_pos (by linarith) hμ_pos
  obtain ⟨γ_e, b_e, hγ_e, hb_e_supp, hb_e0, hb_e_exp⟩ := exists_coordZSpan_log_of_finite_support
    haF_supp_fin haF0 ((pos_iInf_norm_iff _).mpr ⟨(1 - ε) * μ, haF_pos_lb, haF_lower⟩)
  obtain ⟨uF, huF⟩ := isUnit_iff_exists_pos_le_norm_apFourierEval.mpr
    ⟨(1 - ε) * μ, haF_pos_lb, haF_lower⟩
  let w_e : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) := a * (uF⁻¹ : _)
  have hw_eval : ∀ t : EuclideanSpace ℝ (Fin d),
      apFourierEval w_e t = apFourierEval a t / apFourierEval aF t := fun t ↦ by
    have hmul1 : aF * (uF⁻¹ : _) = 1 := by rw [← huF, Units.mul_inv]
    have hev1 : apFourierEval aF t * apFourierEval (uF⁻¹ : _) t = 1 := by
      rw [← apFourierEval_mul, hmul1, apFourierEval_one]
    rw [apFourierEval_mul, ← inv_eq_of_mul_eq_one_right hev1, div_eq_mul_inv]
  have hw_sub : ∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval w_e t - 1‖ ≤ ε / (1 - ε) := by
    intro t
    have haF_ne : apFourierEval aF t ≠ 0 := norm_pos_iff.mp (haF_pos_lb.trans_le (haF_lower t))
    rw [hw_eval t, div_sub_one haF_ne, norm_div]
    exact (div_le_div₀ (by positivity) (haF_err t) haF_pos_lb (haF_lower t)).trans_eq
      (mul_div_mul_right ε (1 - ε) hμ_pos.ne')
  have hr_half : ε / (1 - ε) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨r_e, -, hr_log⟩ := exists_exp_eq_of_norm_apFourierEval_sub_one_le
    ⟨ε / (1 - ε), hr_half.trans_lt (by norm_num), hw_sub⟩
  have hr_e0 : apFourierEval r_e 0 = 0 := by
    rw [hr_log 0, hw_eval 0, ha0, haF0, div_one, Complex.log_one]
  have hr_bound : ∀ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval r_e t‖ ≤ 2 * ε := fun t ↦
    (norm_apFourierEval_le_of_eq_log_of_sub_one_le hr_half hw_sub hr_log t).trans <| by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨γ_e, b_e, r_e, coordZSpan_mono haF_supp_Y hγ_e,
    hb_e_supp.trans (coordZSpan_mono haF_supp_Y), hb_e0, hr_e0, hr_bound, fun t ↦ ?_⟩
  have haF_ne : apFourierEval aF t ≠ 0 := norm_pos_iff.mp (haF_pos_lb.trans_le (haF_lower t))
  have hw_ne : apFourierEval w_e t ≠ 0 := fun h0 ↦ by
    have h1 := (hw_sub t).trans hr_half; rw [h0] at h1; norm_num at h1
  rw [apFourierEval_add, ← add_assoc, Complex.exp_add, ← hb_e_exp t, hr_log t,
    Complex.exp_log hw_ne, hw_eval t, mul_div_cancel₀ _ haF_ne]

/-- **Sufficient positive-infimum criterion for the discrete Lévy representation**: if
$Y \subseteq \mathbb{R}^d$ is nonempty and countable, $0 < \sum_{y \in Y} |q_y| < \infty$,
$h(t) = \sum_{y \in Y} q_y e^{i \langle t, y \rangle}$ satisfies $h(0) = 1$, and
$\inf_{t \in \mathbb{R}^d} |h(t)| > 0$, then $h$ admits the $\langle Y \rangle$-supported Lévy
representation with $\gamma \in \langle Y \rangle$ and absolutely summable weights $\lambda_u$ on
$\langle Y \rangle \setminus \{0\}$. -/
theorem exists_coordZSpan_levy_of_pos_iInf {d : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin d))) (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    (q : Y → ℂ) (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t : EuclideanSpace ℝ (Fin d),
      h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ)))
    (hh0 : h 0 = 1) (hinf : 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖) :
    ∃ (γ : EuclideanSpace ℝ (Fin d))
      (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
      γ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        h t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
          ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
            lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) := by
  let a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) := ofCountableSummable hY_cnt q hq_sum
  have ha_eval : ∀ t : EuclideanSpace ℝ (Fin d), apFourierEval a t = h t :=
    fun t ↦ (apFourierEval_ofCountableSummable hY_cnt q hq_sum t).trans (hh t).symm
  have ha0 : apFourierEval a 0 = 1 := (ha_eval 0).trans hh0
  have ha_pos : 0 < ‖a‖ := by rwa [norm_ofCountableSummable hY_cnt q hq_sum]
  have ha_supp : Function.support a.ofConv ⊆ Y := fun x hx ↦ by
    by_contra hxY; exact hx (ofConv_ofCountableSummable_notMem hY_cnt q hq_sum hxY)
  obtain ⟨y_base, hy_base⟩ := hY_ne
  obtain ⟨μ, hμ_pos, hμ_le⟩ := (pos_iInf_norm_iff h).mp hinf
  have ha_le : ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖apFourierEval a t‖ :=
    fun t ↦ (ha_eval t).symm ▸ hμ_le t
  have hinsert_eq : insert y_base Y = Y := Set.insert_eq_of_mem hy_base
  obtain ⟨γ, b₀, r₀, hγ_mem₀, -, hb₀0, hr₀0, -, hexp₀⟩ :=
    exists_normalized_truncation_step y_base ha_supp ha0 ha_pos hμ_pos ha_le
      (ε := 1 / 8) (by norm_num) (by norm_num)
  have hγ_mem : γ ∈ coordZSpan Y := hinsert_eq ▸ hγ_mem₀
  let c : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) := b₀ + r₀
  have hc0 : apFourierEval c 0 = 0 := by rw [apFourierEval_add, hb₀0, hr₀0, add_zero]
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun t ↦ Complex.I * (⟪t, γ⟫_ℝ : ℂ) + apFourierEval c t
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).add (continuous_apFourierEval c)
  have hc_vanish : ∀ u : EuclideanSpace ℝ (Fin d), u ∉ coordZSpan Y → c.ofConv u = 0 := by
    intro u hu_not; by_contra hcu_ne
    have hcu_pos : 0 < ‖c.ofConv u‖ := norm_pos_iff.mpr hcu_ne
    let ε : ℝ := min (1 / 8) (‖c.ofConv u‖ / 4)
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨γ_e, b_e, r_e, -, hb_e_supp, hb_e0, hr_e0, hr_bound, hexp_e⟩ :=
      exists_normalized_truncation_step y_base ha_supp ha0 ha_pos hμ_pos ha_le hε_pos
        ((min_le_left _ _).trans_lt (by norm_num))
    let ψ_e : EuclideanSpace ℝ (Fin d) → ℂ :=
      fun t ↦ Complex.I * (⟪t, γ_e⟫_ℝ : ℂ) + apFourierEval (b_e + r_e) t
    have hψ_e_cont : Continuous ψ_e :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))).add (continuous_apFourierEval (b_e + r_e))
    have hψ_eq : ψ_e = ψ := eq_of_continuous_of_zero_eq_of_exp_eq hψ_e_cont hψ_cont
      (by simp [ψ_e, hb_e0, hr_e0]) (by simp [ψ, hc0]) fun t ↦ (hexp_e t).trans (hexp₀ t).symm
    have hγ_eq : γ_e = γ := by
      by_contra hne_γ
      let v : EuclideanSpace ℝ (Fin d) := γ_e - γ
      have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_γ))
      let M_diff : ℝ := ‖c - (b_e + r_e)‖
      let T : ℝ := (M_diff + 1) / ‖v‖ ^ 2
      have hpt := congrFun hψ_eq (T • v)
      have hlin : Complex.I * (⟪T • v, v⟫_ℝ : ℂ) = apFourierEval (c - (b_e + r_e)) (T • v) := by
        dsimp only [ψ_e, ψ] at hpt
        rw [apFourierEval_sub, show v = γ_e - γ from rfl, inner_sub_right, Complex.ofReal_sub]
        linear_combination hpt
      have hlhs : ‖Complex.I * (⟪T • v, v⟫_ℝ : ℂ)‖ = M_diff + 1 := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (div_pos (by positivity) hv_pos).le
            hv_pos.le)]
        exact div_mul_cancel₀ (M_diff + 1) hv_pos.ne'
      have hrhs := norm_apFourierEval_le (c - (b_e + r_e)) (T • v)
      rw [hlin] at hlhs; linarith
    have hc_eq : b_e + r_e = c := apFourierEval_injective <| funext fun t ↦ by
      have hpt := congrFun hψ_eq t; dsimp only [ψ_e, ψ] at hpt; rw [hγ_eq] at hpt
      exact add_left_cancel hpt
    have hbe_u : b_e.ofConv u = 0 := by
      by_contra hne_u; exact hu_not ((hinsert_eq ▸ hb_e_supp) hne_u)
    have hcu_eq_re : c.ofConv u = r_e.ofConv u := by
      rw [← hc_eq, AddLpOneAlgebra.ofConv_add_apply, hbe_u, zero_add]
    have hparseval := tsum_norm_sq_ofConv_le (a := r_e) (M := 2 * ε) (by positivity) hr_bound
    have hsq_sum : Summable fun y : EuclideanSpace ℝ (Fin d) ↦ ‖r_e.ofConv y‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun y ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (r_e.norm_ofConv_apply_le y) (norm_nonneg _))
        (r_e.summable_norm_ofConv.mul_right ‖r_e‖)
    have hsq_le : ‖c.ofConv u‖ ^ 2 ≤ (2 * ε) ^ 2 :=
      hcu_eq_re ▸ (hsq_sum.le_tsum u (fun _ _ ↦ sq_nonneg _)).trans hparseval
    have hle_2eps : ‖c.ofConv u‖ ≤ 2 * ε := by nlinarith [norm_nonneg (c.ofConv u)]
    linarith [min_le_right (1 / 8) (‖c.ofConv u‖ / 4)]
  refine ⟨γ, fun u ↦ c.ofConv u.1, hγ_mem,
    c.summable_norm_ofConv.comp_injective Subtype.coe_injective, fun t ↦ ?_⟩
  rw [← ha_eval t, ← hexp₀ t]; congr 1
  change Complex.I * (⟪t, γ⟫_ℝ : ℂ) + apFourierEval c t = _; congr 1
  have hsum0 : (∑' u : EuclideanSpace ℝ (Fin d), c.ofConv u) = 0 := by
    simpa [apFourierEval_def] using hc0
  rw [← sub_zero (apFourierEval c t), ← hsum0, apFourierEval_def,
    ← (summable_apFourierEval_term c t).tsum_sub c.summable_norm_ofConv.of_norm,
    tsum_congr fun u ↦ (mul_sub_one (c.ofConv u) _).symm]
  refine (tsum_subtype_eq_of_support_subset
    (f := fun u : EuclideanSpace ℝ (Fin d) ↦
      c.ofConv u * (Complex.exp (Complex.I * (⟪t, u⟫_ℝ : ℂ)) - 1))
    (s := {u : EuclideanSpace ℝ (Fin d) | u ∈ coordZSpan Y ∧ u ≠ 0}) ?_).symm
  intro u hu; rw [Function.mem_support] at hu
  refine ⟨?_, by rintro rfl; simp at hu⟩
  by_contra hu_not; exact hu (by rw [hc_vanish u hu_not, zero_mul])

/-- Uniform-lower-bound form (`∃ μ > 0, ∀ t, μ ≤ ‖h t‖`) of `exists_coordZSpan_levy_of_pos_iInf`. -/
theorem exists_coordZSpan_levy_of_exists_pos_le_norm {d : ℕ}
    (Y : Set (EuclideanSpace ℝ (Fin d))) (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    (q : Y → ℂ) (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ)))
    (hh0 : h 0 = 1) (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ t : EuclideanSpace ℝ (Fin d), μ ≤ ‖h t‖) :
    ∃ (γ : EuclideanSpace ℝ (Fin d))
      (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
      γ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
      ∀ t, h t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
        ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
          lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) :=
  exists_coordZSpan_levy_of_pos_iInf Y hY_ne hY_cnt q hq_sum hq_pos hh hh0
    ((pos_iInf_norm_iff h).mpr hμ)

/-- **`AddLpOneAlgebra` discrete Lévy representation**: for any
`a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))` supported inside `Y` with `apFourierEval a 0 = 1`
and `0 < ⨅ t, ‖apFourierEval a t‖`, `apFourierEval a` admits a `coordZSpan Y`-supported discrete
Lévy representation. -/
theorem exists_coordZSpan_levy_of_apFourierEval {d : ℕ}
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hsupp : Function.support a.ofConv ⊆ Y) (ha0 : apFourierEval a 0 = 1)
    (hainf : 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval a t‖) :
    ∃ (γ : EuclideanSpace ℝ (Fin d))
      (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
      γ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
      ∀ t, apFourierEval a t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
        ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
          lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin d)) := Function.support a.ofConv
  have hS_ne : S.Nonempty := by
    by_contra hS_empty; rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have ha_zero : a = 0 := by
      ext x; rw [AddLpOneAlgebra.ofConv_zero_apply]
      by_contra hx; have hmem : x ∈ S := hx; rw [hS_empty] at hmem; exact hmem
    rw [ha_zero, apFourierEval_zero] at ha0; exact zero_ne_one ha0
  have hqS_pos : 0 < ∑' y : S, ‖a.ofConv y.1‖ := by
    have hqS_eq : (∑' y : S, ‖a.ofConv y.1‖) = ‖a‖ := (AddLpOneAlgebra.tsum_norm_ofConv a) ▸
      tsum_subtype_eq_of_support_subset (f := fun x ↦ ‖a.ofConv x‖) (s := S)
        fun _ hx ↦ norm_ne_zero_iff.mp hx
    rw [hqS_eq]; have hle := norm_apFourierEval_le a 0; rw [ha0, norm_one] at hle; linarith
  have ha_series : ∀ t : EuclideanSpace ℝ (Fin d),
      apFourierEval a t = ∑' y : S, a.ofConv y.1 * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ)) :=
    fun t ↦ apFourierEval_def a t ▸ (tsum_subtype_eq_of_support_subset
      (f := fun y ↦ a.ofConv y * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))) (s := S)
      fun _ hy h0 ↦ hy (by simp only [h0, zero_mul])).symm
  obtain ⟨γ, lamS, hγS, hlamS, hrepS⟩ := exists_coordZSpan_levy_of_pos_iInf S hS_ne
    (countable_support_ofConv a) (fun y ↦ a.ofConv y.1)
    (a.summable_norm_ofConv.comp_injective Subtype.coe_injective) hqS_pos ha_series ha0 hainf
  let incl : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan S ∧ u ≠ 0} →
      {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} :=
    fun u ↦ ⟨u.1, coordZSpan_mono hsupp u.2.1, u.2.2⟩
  have hincl_inj : Function.Injective incl := fun _ _ h ↦ Subtype.ext (congrArg (fun w ↦ w.1) h)
  let lam := Function.extend incl lamS 0
  have hlam_norm : (fun v ↦ ‖lam v‖) = Function.extend incl (fun u ↦ ‖lamS u‖) 0 := by
    ext v; dsimp only [lam]; by_cases hv : ∃ u, incl u = v
    · obtain ⟨u, rfl⟩ := hv; rw [hincl_inj.extend_apply, hincl_inj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]; simp
  have hlam_sum : Summable fun v ↦ ‖lam v‖ :=
    hlam_norm ▸ (summable_extend_zero hincl_inj).mpr hlamS
  refine ⟨γ, lam, coordZSpan_mono hsupp hγS, hlam_sum, fun t ↦ ?_⟩
  rw [hrepS t]; congr 2
  have hterm_sum : Summable fun v : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} ↦
      lam v * (Complex.exp (Complex.I * (⟪t, v.1⟫_ℝ : ℂ)) - 1) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num))
        (norm_nonneg _)) (hlam_sum.mul_right 2)
  refine (tsum_congr fun u ↦ ?_).trans (((hincl_inj.hasSum_iff ?_).mpr hterm_sum.hasSum).tsum_eq)
  · simp only [Function.comp_apply, lam, hincl_inj.extend_apply, incl]
  · intro v hv; rw [show lam v = 0 from Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ hv ⟨u, hu⟩,
      zero_mul]

end DiscreteLevyRepresentation

/-! ### 2. Quasi-Lévy positive infimum and directional bridges -/

section DirectionalBridges

/-- **Positive infimum from a signed quasi-Lévy representation**: if `apFourierEval a 0 = 1` and
`apFourierEval a t = exp (quasiLevyExponent τ t)` for a signed quasi-Lévy triplet `τ`, then
`0 < ⨅ t, ‖apFourierEval a t‖`. -/
theorem pos_iInf_norm_of_quasiLevyExponent_of_apFourierEval {d : ℕ}
    {a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d))} {τ : ProbabilityTheory.QuasiLevyTriplet d}
    (ha0 : apFourierEval a 0 = 1)
    (hτ : ∀ t : EuclideanSpace ℝ (Fin d),
      apFourierEval a t = Complex.exp (ProbabilityTheory.quasiLevyExponent τ t)) :
    0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖apFourierEval a t‖ := by
  obtain ⟨hne, hbdd⟩ := ProbabilityTheory.norm_secondDiff_ratio_le_of_quasiLevyExponent τ hτ
  exact (pos_iInf_norm_iff (apFourierEval a)).mpr
    (Function.exists_pos_le_norm_of_isBohrAlmostPeriodic_of_secondDiff_bdd
      (isBohrAlmostPeriodic_apFourierEval a) ha0 hne hbdd)

/-- If a continuous function `h : EuclideanSpace ℝ (Fin d) → ℂ` with `h 0 = 1` satisfies
`1 / h t = ∑' z : Z, r z * exp (i ⟪t, z⟫)` for an absolutely summable family `r : Z → ℂ`,
connectedness of `EuclideanSpace ℝ (Fin d)` forces both `∀ t, h t ≠ 0` and
`0 < ⨅ t, ‖h t‖`. -/
theorem forall_ne_zero_and_pos_iInf_of_inv_series {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℂ} (hh_cont : Continuous h) (hh0 : h 0 = 1)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {r : Z → ℂ} (hr : Summable fun z : Z ↦ ‖r z‖)
    (hinv : ∀ t : EuclideanSpace ℝ (Fin d),
      1 / h t = ∑' z : Z, r z * Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ))) :
    (∀ t : EuclideanSpace ℝ (Fin d), h t ≠ 0) ∧ 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖ := by
  let B : ℝ := ∑' z : Z, ‖r z‖
  have hinv_le : ∀ t : EuclideanSpace ℝ (Fin d), ‖1 / h t‖ ≤ B := fun t ↦ by
    rw [hinv t]
    have htn : ∀ z : Z, ‖r z * Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ))‖ = ‖r z‖ :=
      fun z ↦ by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    have hs : Summable fun z : Z ↦ ‖r z * Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ))‖ := by
      simp_rw [htn]; exact hr
    exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr htn)
  have hB_pos : 0 < B := zero_lt_one.trans_le (by simpa [hh0] using hinv_le 0)
  have hne_lb : ∀ t : EuclideanSpace ℝ (Fin d), h t ≠ 0 → B⁻¹ ≤ ‖h t‖ := fun t ht ↦ by
    have h1 := hinv_le t
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr ht)] at h1
    rw [inv_eq_one_div, div_le_iff₀ hB_pos]; linarith
  let Sne : Set (EuclideanSpace ℝ (Fin d)) := {t | h t ≠ 0}
  have hSne_eq : Sne = {t | B⁻¹ ≤ ‖h t‖} := by
    ext t; simp only [Sne, Set.mem_ofPred_eq]
    exact ⟨hne_lb t, fun hle ↦ norm_pos_iff.mp ((inv_pos.mpr hB_pos).trans_le hle)⟩
  have hSne_univ : Sne = Set.univ :=
    IsClopen.eq_univ ⟨hSne_eq ▸ isClosed_le continuous_const hh_cont.norm,
      isOpen_ne.preimage hh_cont⟩ ⟨0, by simp [Sne, hh0]⟩
  have hall_ne : ∀ t : EuclideanSpace ℝ (Fin d), h t ≠ 0 :=
    fun t ↦ by change t ∈ Sne; rw [hSne_univ]; trivial
  exact ⟨hall_ne, (pos_iInf_norm_iff h).mpr ⟨B⁻¹, inv_pos.mpr hB_pos, fun t ↦ hne_lb t (hall_ne t)⟩⟩

private lemma integral_scalarMeasureOfReal_toSignedMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Integrable g μ) :
    ∫ᵛ u, g u ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.scalarMeasureOfReal μ.toSignedMeasure] = ∫ u, g u ∂μ := by
  let c : ComplexMeasure (EuclideanSpace ℝ (Fin d)) :=
    VectorMeasure.scalarMeasureOfReal μ.toSignedMeasure
  have hc_var : c.variation = μ := by
    rw [VectorMeasure.variation_scalarMeasureOfReal, Measure.variation_toSignedMeasure]
  have hre_int : c.Integrable (fun u ↦ ((g u).re : ℂ)) := by
    rw [VectorMeasure.Integrable, hc_var]; exact hg.re.ofReal
  have him_int : c.Integrable (fun u ↦ Complex.I * ((g u).im : ℂ)) :=
    (show c.Integrable (fun u ↦ ((g u).im : ℂ)) from by
      rw [VectorMeasure.Integrable, hc_var]; exact hg.im.ofReal).const_mul Complex.I
  have hg_pt : ∀ u, g u = ((g u).re : ℂ) + Complex.I * ((g u).im : ℂ) := fun u ↦ by
    simp [mul_comm Complex.I]
  calc ∫ᵛ u, g u ∂[ContinuousLinearMap.mul ℝ ℂ; c]
      = ∫ᵛ u, (((g u).re : ℂ) + Complex.I * ((g u).im : ℂ))
          ∂[ContinuousLinearMap.mul ℝ ℂ; c] := by congr 1; exact funext hg_pt
    _ = ∫ u, g u ∂μ := by
        rw [VectorMeasure.integral_fun_add hre_int him_int, VectorMeasure.integral_const_mul]
        have hpart : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
            ∫ᵛ x, (f x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; c] = ((∫ x, f x ∂μ : ℝ) : ℂ) := fun f ↦
          (VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ) (σ := μ.toSignedMeasure)
            (f := f)).trans (congrArg Complex.ofReal (VectorMeasure.integral_mul_toSignedMeasure f))
        rw [hpart (fun x ↦ (g x).re), hpart (fun x ↦ (g x).im)]
        exact Complex.ext (by simpa using Complex.reCLM.integral_comp_comm hg)
          (by simpa using Complex.imCLM.integral_comp_comm hg)

private lemma exists_posJump_complexMeasure {d : ℕ} {I : Type*} [Countable I]
    (x : I → EuclideanSpace ℝ (Fin d)) (hx0 : ∀ i : I, x i ≠ 0)
    (w : I → ℝ) (hw_nn : ∀ i : I, 0 ≤ w i) (hw_sum : Summable w) :
    ∃ c : ComplexMeasure (EuclideanSpace ℝ (Fin d)), c {0} = 0 ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℂ} {B : ℝ}, Continuous g → (∀ u, ‖g u‖ ≤ B) →
        c.Integrable g ∧
          ∫ᵛ u, g u ∂[ContinuousLinearMap.mul ℝ ℂ; c] = ∑' i : I, (w i : ℂ) * g (x i) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    Measure.sum (fun i : I ↦ ENNReal.ofReal (w i) • Measure.dirac (x i))
  have hfin : IsFiniteMeasure μ := ⟨by
    change (Measure.sum _) Set.univ < ⊤; rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum]; exact ENNReal.ofReal_lt_top⟩
  have hμ0 : μ {0} = 0 := by
    change (Measure.sum _) {0} = 0; rw [Measure.sum_apply _ isClosed_singleton.measurableSet]
    refine tsum_eq_zero_iff.mpr fun i ↦ ?_
    have hnot : x i ∉ ({0} : Set (EuclideanSpace ℝ (Fin d))) :=
      fun h ↦ hx0 i (Set.mem_singleton_iff.mp h)
    rw [smul_apply, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Set.indicator_of_notMem hnot, smul_eq_mul, mul_zero]
  let c : ComplexMeasure (EuclideanSpace ℝ (Fin d)) :=
    VectorMeasure.scalarMeasureOfReal μ.toSignedMeasure
  refine ⟨c, by simp [c, Measure.toSignedMeasure_apply_measurable isClosed_singleton.measurableSet,
    measureReal_def, hμ0], fun {g B} hg_cont hg_bdd ↦ ?_⟩
  have hint : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable B (ae_of_all _ hg_bdd)
  refine ⟨by rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
    Measure.variation_toSignedMeasure]; exact hint, ?_⟩
  rw [integral_scalarMeasureOfReal_toSignedMeasure μ hint,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun i ↦ by rw [ENNReal.toReal_ofReal (hw_nn i), Complex.real_smul]

private lemma exists_signedJump_complexMeasure {d : ℕ} {I : Type*} [Countable I]
    (x : I → EuclideanSpace ℝ (Fin d)) (hx0 : ∀ i : I, x i ≠ 0)
    (w : I → ℝ) (hw_sum : Summable fun i : I ↦ |w i|) :
    ∃ c : ComplexMeasure (EuclideanSpace ℝ (Fin d)), c {0} = 0 ∧
      ∀ {g : EuclideanSpace ℝ (Fin d) → ℂ} {B : ℝ}, Continuous g → (∀ u, ‖g u‖ ≤ B) → (0 ≤ B) →
        c.Integrable g ∧
          ∫ᵛ u, g u ∂[ContinuousLinearMap.mul ℝ ℂ; c] = ∑' i : I, (w i : ℂ) * g (x i) := by
  let w_pos : I → ℝ := fun i ↦ max (w i) 0
  let w_neg : I → ℝ := fun i ↦ max (-w i) 0
  have hw_pos : Summable w_pos := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun i ↦ max_le (le_abs_self _) (abs_nonneg _)) hw_sum
  have hw_neg : Summable w_neg := Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    (fun i ↦ max_le (neg_le_abs _) (abs_nonneg _)) hw_sum
  obtain ⟨c₁, hc₁0, hc₁⟩ :=
    exists_posJump_complexMeasure x hx0 w_pos (fun _ ↦ le_max_right _ _) hw_pos
  obtain ⟨c₂, hc₂0, hc₂⟩ :=
    exists_posJump_complexMeasure x hx0 w_neg (fun _ ↦ le_max_right _ _) hw_neg
  refine ⟨c₁ - c₂, by rw [sub_apply, hc₁0, hc₂0, sub_zero], fun {g B} hg_cont hg_bdd _ ↦ ?_⟩
  obtain ⟨hi₁, hv₁⟩ := hc₁ hg_cont hg_bdd
  obtain ⟨hi₂, hv₂⟩ := hc₂ hg_cont hg_bdd
  have hs_of : ∀ {v : I → ℝ}, Summable v → (∀ i, 0 ≤ v i) →
      Summable fun i : I ↦ (v i : ℂ) * g (x i) := fun {v} hv hnn ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn i)]
        exact mul_le_mul_of_nonneg_left (hg_bdd (x i)) (hnn i)) (hv.mul_right B)
  have hs₁ := hs_of hw_pos (fun _ ↦ le_max_right _ _)
  have hs₂ := hs_of hw_neg (fun _ ↦ le_max_right _ _)
  refine ⟨hi₁.sub_vectorMeasure hi₂, ?_⟩
  rw [VectorMeasure.integral_sub_vectorMeasure hi₁ hi₂, hv₁, hv₂, ← hs₁.tsum_sub hs₂]
  refine tsum_congr fun i ↦ ?_
  have hdiff : w_pos i - w_neg i = w i := by
    dsimp only [w_pos, w_neg]
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  calc (w_pos i : ℂ) * g (x i) - (w_neg i : ℂ) * g (x i)
      = ((w_pos i - w_neg i : ℝ) : ℂ) * g (x i) := by push_cast; ring
    _ = (w i : ℂ) * g (x i) := by rw [hdiff]

/-- **Conversion of a discrete $\langle Y \rangle$ Lévy representation into complex-measure
Lévy–Khintchine form**: any representation
$h(t) = \exp\{i \langle t, \gamma_0 \rangle + \sum_{u \in \langle Y \rangle \setminus \{0\}}
\lambda_u (e^{i \langle t, u \rangle} - 1)\}$ with $\sum_u |\lambda_u| < \infty$ rewrites in
compensated complex-measure form with $Q = 0$ and a complex measure $\nu$ satisfying
$\nu(\{0\}) = 0$. -/
theorem exists_complexMeasure_levy_of_coordZSpan_levy {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hrep : ∃ (γ₀ : EuclideanSpace ℝ (Fin d))
      (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
      γ₀ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        h t = Complex.exp (Complex.I * (⟪t, γ₀⟫_ℝ : ℂ) +
          ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
            lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))) :
    ∃ (γ : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
      (ν : ComplexMeasure (EuclideanSpace ℝ (Fin d))),
      ν {0} = 0 ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1) ν.variation ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        h t = Complex.exp (Complex.I * ∑ j : Fin d, (t j : ℂ) * γ j -
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (t j : ℂ) * Q j k * (t k : ℂ) +
          ∫ᵛ u, (Complex.exp (Complex.I * (⟪t, u⟫_ℝ : ℂ)) - 1 -
            Complex.I * (⟪t, u⟫_ℝ : ℂ) / (1 + ‖u‖ ^ 2)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) := by
  obtain ⟨γ₀, lam, -, hlam_sum, hh_eq⟩ := hrep
  let U := {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0}
  let S_lam : Set U := Function.support lam
  have hS_cnt : S_lam.Countable := by
    have heq : S_lam = Function.support (fun u : U ↦ ‖lam u‖) := by
      ext u; simp [S_lam, Function.mem_support]
    exact heq ▸ hlam_sum.countable_support
  have : Countable S_lam := hS_cnt.to_subtype
  let x : S_lam → EuclideanSpace ℝ (Fin d) := fun i ↦ i.1.1
  have hnorm_S : Summable fun i : S_lam ↦ ‖lam i.1‖ :=
    hlam_sum.comp_injective Subtype.coe_injective
  obtain ⟨c_re, hcre0, hcre⟩ := exists_signedJump_complexMeasure x (fun i ↦ i.1.2.2)
    (fun i ↦ (lam i.1).re) (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ Complex.abs_re_le_norm _) hnorm_S)
  obtain ⟨c_im, hcim0, hcim⟩ := exists_signedJump_complexMeasure x (fun i ↦ i.1.2.2)
    (fun i ↦ (lam i.1).im) (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun i ↦ Complex.abs_im_le_norm _) hnorm_S)
  let ν : ComplexMeasure (EuclideanSpace ℝ (Fin d)) := c_re + Complex.I • c_im
  have hν0 : ν {0} = 0 := by rw [add_apply, smul_apply, hcre0, hcim0, smul_zero, add_zero]
  have hν_levy_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ min (‖z‖ ^ 2) 1) ν.variation :=
    Integrable.of_bound ((continuous_norm.pow 2).min continuous_const).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _)
  have hγ_term_sum : ∀ j : Fin d,
      Summable fun u : U ↦ lam u * ((u.1 j / (1 + ‖u.1‖ ^ 2) : ℝ) : ℂ) := fun j ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ by
      have hden : 0 < 1 + ‖u.1‖ ^ 2 := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hden]
      refine mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hden).mpr ?_)
      calc |u.1 j| = ‖u.1 j‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u.1‖ := PiLp.norm_apply_le u.1 j
        _ ≤ 1 + ‖u.1‖ ^ 2 := by nlinarith [sq_nonneg (‖u.1‖ - 1)]) hlam_sum
  let γ : Fin d → ℂ := fun j ↦
    (γ₀ j : ℂ) + ∑' u : U, lam u * ((u.1 j / (1 + ‖u.1‖ ^ 2) : ℝ) : ℂ)
  refine ⟨γ, 0, ν, hν0, hν_levy_int, fun t ↦ ?_⟩
  let kt : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦
    Complex.exp (Complex.I * (⟪t, u⟫_ℝ : ℂ)) - 1 - Complex.I * (⟪t, u⟫_ℝ : ℂ) / (1 + ‖u‖ ^ 2)
  have hkt_cont : Continuous kt := by
    refine ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).sub
      continuous_const).sub ((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).div
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_norm).pow 2)) fun u ↦ ?_)
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ 2).ne'
  have hcomp_bdd : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖Complex.I * (⟪t, u⟫_ℝ : ℂ) / (1 + ‖u‖ ^ 2)‖ ≤ ‖t‖ := fun u ↦ by
    have hden : 0 < 1 + ‖u‖ ^ 2 := by positivity
    have hdenC : ‖(1 : ℂ) + (‖u‖ : ℂ) ^ 2‖ = 1 + ‖u‖ ^ 2 := by
      rw [show (1 : ℂ) + (‖u‖ : ℂ) ^ 2 = ((1 + ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hden.le]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      hdenC, div_le_iff₀ hden]
    calc |⟪t, u⟫_ℝ| ≤ ‖t‖ * ‖u‖ := abs_real_inner_le_norm t u
      _ ≤ ‖t‖ * (1 + ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖ - 1)]) (norm_nonneg t)
  have hkt_bdd : ∀ u : EuclideanSpace ℝ (Fin d), ‖kt u‖ ≤ 2 + ‖t‖ := fun u ↦
    (norm_sub_le _ _).trans <| (add_le_add (norm_sub_le _ _) (hcomp_bdd u)).trans_eq <| by
      rw [Complex.norm_exp_I_mul_ofReal, norm_one]; ring
  obtain ⟨hi_re, hv_re⟩ := hcre hkt_cont hkt_bdd (by positivity)
  obtain ⟨hi_im, hv_im⟩ := hcim hkt_cont hkt_bdd (by positivity)
  have hi_I_im : (Complex.I • c_im).Integrable kt := by
    rw [VectorMeasure.Integrable, VectorMeasure.variation_smul]
    exact hi_im.smul_measure ENNReal.coe_ne_top
  have hint_ν : ∫ᵛ u, kt u ∂[ContinuousLinearMap.mul ℝ ℂ; ν] = ∑' u : U, lam u * kt u.1 := by
    rw [VectorMeasure.integral_add_vectorMeasure hi_re hi_I_im,
      VectorMeasure.integral_smul_vectorMeasure_mul, hv_re, hv_im]
    have hs_part : ∀ {f : S_lam → ℝ}, (∀ i, |f i| ≤ ‖lam i.1‖) →
        Summable fun i : S_lam ↦ (f i : ℂ) * kt (x i) := fun {f} hf ↦
      Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hf i) (hkt_bdd (x i)) (norm_nonneg _) (norm_nonneg _))
        (hnorm_S.mul_right (2 + ‖t‖))
    have hs_re := hs_part (fun _ ↦ Complex.abs_re_le_norm _)
    have hs_im := hs_part (fun _ ↦ Complex.abs_im_le_norm _)
    rw [← hs_im.tsum_mul_left Complex.I, ← hs_re.tsum_add (hs_im.mul_left Complex.I)]
    refine (tsum_congr fun i ↦ ?_).trans
      (tsum_subtype_eq_of_support_subset (f := fun u : U ↦ lam u * kt u.1) (s := S_lam)
        fun u hu h0 ↦ hu (by simp only [h0, zero_mul]))
    calc ((lam i.1).re : ℂ) * kt (x i) + Complex.I * (((lam i.1).im : ℂ) * kt (x i))
        = (((lam i.1).re : ℂ) + ((lam i.1).im : ℂ) * Complex.I) * kt i.1.1 := by ring
      _ = lam i.1 * kt i.1.1 := by rw [Complex.re_add_im]
  have hinner_sum : ∀ v : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin d, (t j : ℂ) * (v j : ℂ) = (⟪t, v⟫_ℝ : ℂ) := fun v ↦ by
    rw [PiLp.inner_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, mul_comm]
  have hdrift_sum : ∑ j : Fin d, (t j : ℂ) * γ j =
      (⟪t, γ₀⟫_ℝ : ℂ) + ∑' u : U, lam u * ((⟪t, u.1⟫_ℝ : ℂ) / (1 + ‖u.1‖ ^ 2)) := by
    simp only [γ, mul_add, Finset.sum_add_distrib, hinner_sum γ₀]; congr 1
    simp_rw [fun j : Fin d ↦ ((hγ_term_sum j).tsum_mul_left (t j : ℂ)).symm]
    rw [← Summable.tsum_finsetSum (fun j _ ↦ (hγ_term_sum j).mul_left (t j : ℂ))]
    refine tsum_congr fun u ↦ ?_
    rw [← hinner_sum u.1]; push_cast; rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hs_exp : Summable fun u : U ↦ lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num))
        (norm_nonneg _)) (hlam_sum.mul_right 2)
  have hs_comp_inner : Summable fun u : U ↦ lam u * ((⟪t, u.1⟫_ℝ : ℂ) / (1 + ‖u.1‖ ^ 2)) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ by
      have hc := hcomp_bdd u.1; rw [norm_div, norm_mul, Complex.norm_I, one_mul] at hc
      rw [norm_mul, norm_div]
      exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (hlam_sum.mul_right ‖t‖)
  have hI_eq : (fun u : U ↦ lam u * (Complex.I * (⟪t, u.1⟫_ℝ : ℂ) / (1 + ‖u.1‖ ^ 2))) =
      fun u : U ↦ Complex.I * (lam u * ((⟪t, u.1⟫_ℝ : ℂ) / (1 + ‖u.1‖ ^ 2))) := by funext u; ring
  have hkt_tsum : (∑' u : U, lam u * kt u.1) =
      (∑' u : U, lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) -
        Complex.I * ∑' u : U, lam u * ((⟪t, u.1⟫_ℝ : ℂ) / (1 + ‖u.1‖ ^ 2)) := by
    have hsub_eq : (fun u : U ↦ lam u * kt u.1) =
        fun u : U ↦ lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1) -
          lam u * (Complex.I * (⟪t, u.1⟫_ℝ : ℂ) / (1 + ‖u.1‖ ^ 2)) := by
      funext u; dsimp only [kt]; ring
    rw [hsub_eq, hs_exp.tsum_sub (hI_eq ▸ hs_comp_inner.mul_left Complex.I), hI_eq,
      hs_comp_inner.tsum_mul_left]
  rw [hh_eq t]; congr 1
  simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [hdrift_sum, hint_ν, hkt_tsum]; ring

end DirectionalBridges

/-! ### 3. Four-way characterization -/

section FourWayCharacterization

/-- **Four-way characterization of separated-from-zero almost periodic Fourier series**: for any
nonempty countable $Y \subseteq \mathbb{R}^d$, coefficients $q : Y \to \mathbb{C}$ with
$0 < \sum_{y \in Y} |q_y| < \infty$, and $h(t) = \sum_{y \in Y} q_y e^{i \langle t, y \rangle}$
with $h(0) = 1$, positive infimum of $|h(t)|$, absolutely summable Fourier series of $1 / h(t)$
with nonvanishing $h$, the $\langle Y \rangle$-supported discrete Lévy representation, and the
general complex-measure Lévy–Khintchine-type representation are all equivalent. -/
theorem tfae_almostPeriodic_levy_characterization {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    {q : Y → ℂ} (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t : EuclideanSpace ℝ (Fin d),
      h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ))) (hh0 : h 0 = 1) :
    List.TFAE
      [0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖,
       ∃ (Z : Set (EuclideanSpace ℝ (Fin d))) (r : Z → ℂ),
         Z.Countable ∧ Summable (fun z : Z ↦ ‖r z‖) ∧ (∀ t : EuclideanSpace ℝ (Fin d), h t ≠ 0) ∧
         ∀ t : EuclideanSpace ℝ (Fin d),
           1 / h t = ∑' z : Z, r z * Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ)),
       ∃ (γ : EuclideanSpace ℝ (Fin d))
         (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
         γ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
         ∀ t : EuclideanSpace ℝ (Fin d),
           h t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
             ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
               lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)),
       ∃ (γ : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
         (ν : ComplexMeasure (EuclideanSpace ℝ (Fin d))),
         ν {0} = 0 ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1) ν.variation ∧
         ∀ t : EuclideanSpace ℝ (Fin d),
           h t = Complex.exp (Complex.I * ∑ j : Fin d, (t j : ℂ) * γ j -
             (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (t j : ℂ) * Q j k * (t k : ℂ) +
             ∫ᵛ u, (Complex.exp (Complex.I * (⟪t, u⟫_ℝ : ℂ)) - 1 -
               Complex.I * (⟪t, u⟫_ℝ : ℂ) / (1 + ‖u‖ ^ 2)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν])] := by
  let a : AddLpOneAlgebra (EuclideanSpace ℝ (Fin d)) := ofCountableSummable hY_cnt q hq_sum
  have ha_eq : h = apFourierEval a :=
    funext fun t ↦ (hh t).trans (apFourierEval_ofCountableSummable hY_cnt q hq_sum t).symm
  have hh_cont : Continuous h := ha_eq ▸ continuous_apFourierEval a
  have hh_ap : Function.IsBohrAlmostPeriodic h := ha_eq ▸ isBohrAlmostPeriodic_apFourierEval a
  tfae_have 2 → 1 := fun ⟨_, _, _, hr_sum, _, hinv⟩ ↦
    (forall_ne_zero_and_pos_iInf_of_inv_series hh_cont hh0 hr_sum hinv).2
  tfae_have 1 → 3 := exists_coordZSpan_levy_of_pos_iInf Y hY_ne hY_cnt q hq_sum hq_pos hh hh0
  tfae_have 3 → 4 := exists_complexMeasure_levy_of_coordZSpan_levy
  tfae_have 4 → 1 := by
    rintro ⟨γ, Q, ν, hν0, -, hrep⟩
    obtain ⟨hne, hbdd⟩ :=
      ProbabilityTheory.norm_secondDiff_ratio_le_of_complexMeasure γ Q ν hν0 hrep
    exact (pos_iInf_norm_iff h).mpr
      (Function.exists_pos_le_norm_of_isBohrAlmostPeriodic_of_secondDiff_bdd hh_ap hh0 hne hbdd)
  tfae_have 1 → 2 := by
    intro hinf; obtain ⟨μ, hμ_pos, hμ_le⟩ := (pos_iInf_norm_iff h).mp hinf
    obtain ⟨b, ha_ne, hinv_b⟩ := exists_inv_apFourierEval_of_pos_iInf (a := a)
      ⟨μ, hμ_pos, fun t ↦ by rw [← ha_eq]; exact hμ_le t⟩
    let Z : Set (EuclideanSpace ℝ (Fin d)) := Function.support b.ofConv
    refine ⟨Z, fun z ↦ b.ofConv z.1, countable_support_ofConv b,
      b.summable_norm_ofConv.comp_injective Subtype.coe_injective,
      fun t ↦ by rw [ha_eq]; exact ha_ne t, fun t ↦ ?_⟩
    rw [one_div, ha_eq, hinv_b t, apFourierEval_def]
    exact (tsum_subtype_eq_of_support_subset
      (f := fun z ↦ b.ofConv z * Complex.exp (Complex.I * (⟪t, z⟫_ℝ : ℂ))) (s := Z)
      fun z hz h0 ↦ hz (by simp only [h0, zero_mul])).symm
  tfae_finish

/-- Positive infimum of `‖h t‖` is equivalent to an absolutely summable Fourier series of `1 / h t`
with nonvanishing `h`. -/
theorem pos_iInf_norm_iff_exists_inv_series {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    {q : Y → ℂ} (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ))) (hh0 : h 0 = 1) :
    (0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖) ↔
      ∃ (Z : Set (EuclideanSpace ℝ (Fin d))) (r : Z → ℂ),
        Z.Countable ∧ Summable (fun z : Z ↦ ‖r z‖) ∧ (∀ t : EuclideanSpace ℝ (Fin d), h t ≠ 0) ∧
        ∀ t, 1 / h t = ∑' z : Z, r z * Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ)) :=
  (tfae_almostPeriodic_levy_characterization hY_ne hY_cnt hq_sum hq_pos hh hh0).out 1 2

/-- Companion equivalence omitting `∀ t, h t ≠ 0` inside the reciprocal-series condition, since
`h 0 = 1`, continuity of `h`, and boundedness of the reciprocal Fourier series force `h` to vanish
nowhere on connected `EuclideanSpace ℝ (Fin d)`. -/
theorem pos_iInf_norm_iff_exists_inv_series_uncond {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    {q : Y → ℂ} (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ))) (hh0 : h 0 = 1) :
    (0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖) ↔
      ∃ (Z : Set (EuclideanSpace ℝ (Fin d))) (r : Z → ℂ),
        Z.Countable ∧ Summable (fun z : Z ↦ ‖r z‖) ∧
        ∀ t, 1 / h t = ∑' z : Z, r z * Complex.exp (Complex.I * (⟪t, z.1⟫_ℝ : ℂ)) := by
  rw [pos_iInf_norm_iff_exists_inv_series hY_ne hY_cnt hq_sum hq_pos hh hh0]
  have hh_cont : Continuous h :=
    (funext fun t ↦ (hh t).trans (apFourierEval_ofCountableSummable hY_cnt q hq_sum t).symm) ▸
      continuous_apFourierEval _
  exact ⟨fun ⟨Z, r, hZ, hr, _, hinv⟩ ↦ ⟨Z, r, hZ, hr, hinv⟩, fun ⟨Z, r, hZ, hr, hinv⟩ ↦
    ⟨Z, r, hZ, hr, (forall_ne_zero_and_pos_iInf_of_inv_series hh_cont hh0 hr hinv).1, hinv⟩⟩

/-- Positive infimum of `‖h t‖` is equivalent to the `coordZSpan Y`-supported discrete Lévy
representation. -/
theorem pos_iInf_norm_iff_exists_coordZSpan_levy {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    {q : Y → ℂ} (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ))) (hh0 : h 0 = 1) :
    (0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖) ↔
      ∃ (γ : EuclideanSpace ℝ (Fin d))
        (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
        γ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
        ∀ t, h t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
          ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
            lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) :=
  (tfae_almostPeriodic_levy_characterization hY_ne hY_cnt hq_sum hq_pos hh hh0).out 1 3

/-- Positive infimum of `‖h t‖` is equivalent to the complex-measure Lévy–Khintchine-type
representation. -/
theorem pos_iInf_norm_iff_exists_complexMeasure_levy {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    {q : Y → ℂ} (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ))) (hh0 : h 0 = 1) :
    (0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖h t‖) ↔
      ∃ (γ : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
        (ν : ComplexMeasure (EuclideanSpace ℝ (Fin d))),
        ν {0} = 0 ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1) ν.variation ∧
        ∀ t, h t = Complex.exp (Complex.I * ∑ j : Fin d, (t j : ℂ) * γ j -
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (t j : ℂ) * Q j k * (t k : ℂ) +
          ∫ᵛ u, (Complex.exp (Complex.I * (⟪t, u⟫_ℝ : ℂ)) - 1 -
            Complex.I * (⟪t, u⟫_ℝ : ℂ) / (1 + ‖u‖ ^ 2)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :=
  (tfae_almostPeriodic_levy_characterization hY_ne hY_cnt hq_sum hq_pos hh hh0).out 1 4

/-- The `coordZSpan Y`-supported discrete Lévy representation is equivalent to the general
complex-measure Lévy–Khintchine-type representation. -/
theorem exists_coordZSpan_levy_iff_exists_complexMeasure_levy {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY_ne : Y.Nonempty) (hY_cnt : Y.Countable)
    {q : Y → ℂ} (hq_sum : Summable fun y : Y ↦ ‖q y‖) (hq_pos : 0 < ∑' y : Y, ‖q y‖)
    {h : EuclideanSpace ℝ (Fin d) → ℂ}
    (hh : ∀ t, h t = ∑' y : Y, q y * Complex.exp (Complex.I * (⟪t, y.1⟫_ℝ : ℂ))) (hh0 : h 0 = 1) :
    (∃ (γ : EuclideanSpace ℝ (Fin d))
        (lam : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0} → ℂ),
        γ ∈ coordZSpan Y ∧ Summable (fun u ↦ ‖lam u‖) ∧
        ∀ t, h t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
          ∑' u : {u : EuclideanSpace ℝ (Fin d) // u ∈ coordZSpan Y ∧ u ≠ 0},
            lam u * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1))) ↔
      ∃ (γ : Fin d → ℂ) (Q : Matrix (Fin d) (Fin d) ℂ)
        (ν : ComplexMeasure (EuclideanSpace ℝ (Fin d))),
        ν {0} = 0 ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ min (‖x‖ ^ 2) 1) ν.variation ∧
        ∀ t, h t = Complex.exp (Complex.I * ∑ j : Fin d, (t j : ℂ) * γ j -
          (1 / 2 : ℂ) * ∑ j : Fin d, ∑ k : Fin d, (t j : ℂ) * Q j k * (t k : ℂ) +
          ∫ᵛ u, (Complex.exp (Complex.I * (⟪t, u⟫_ℝ : ℂ)) - 1 -
            Complex.I * (⟪t, u⟫_ℝ : ℂ) / (1 + ‖u‖ ^ 2)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) :=
  (tfae_almostPeriodic_levy_characterization hY_ne hY_cnt hq_sum hq_pos hh hh0).out 3 4

end FourWayCharacterization

end Papers.arxiv_2210_12313
