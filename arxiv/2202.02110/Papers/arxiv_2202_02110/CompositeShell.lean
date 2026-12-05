module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v1), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.SatoCooperative
public import Papers.arxiv_2202_02110.ShellOutputBound

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Composite Power-Shell Input Distribution and Radon–Nikodym Bound (Lemma 2)

This module constructs the uniform composite power-shell input measure `compositeShellMeasure` on
$\mathcal{S}^{(n_2, n_1)}(\mathsf{P})$ (`\eqref{eq:unif_power_shell}`), proves the prefix
marginal and zero-cost-violation properties (`compositeShellSet_compl_eq_zero`), factors the
induced AWGN output density into the product of the two sub-block single-shell densities, and
proves the single-shell, two-block (**Lemma 2**, ), and
`m`-block (`\eqref{eq:shell_output_approx_concatenated}`–`\eqref{eq:output_ratio}`) Gaussian
Radon–Nikodym bounds, together with the explicit minimization of the divergence exponent
$f(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}, p)$ (`\eqref{eq:exponent_function_rn}`) and a
counterexample showing that the large-blocklength prefactor evaluation `\eqref{eq:output_ratio}`
at $t_{\mathrm{I}} = t_{\mathrm{II}} = 1 + \mathsf{P}$ cannot itself be a uniform upper bound.

## Main declarations

- **Block concatenation**: `joinVec`, `prefixVec_joinVec`, `suffixVec_joinVec`,
  `joinVec_prefix_suffix`, `norm_sq_joinVec`.
- **Composite shell measure**: `compositeShellMeasure`,
  `isProbabilityMeasure_compositeShellMeasure`, `compositeShellMeasure_map_prefixVec`,
  `compositeShellMeasure_compl_compositeShellSet`, `compositeShellMeasure_real_compl_spcSet`.
- **Output density factorization & uniform RN bounds**: `compositeShellOutputDensity`,
  `compositeShellOutputDensity_eq_mul`, `pOutShellWithConst_le_rn_mul_blockAwgnRefDensity`,
  `shellOutputDensity_le_rn_mul_blockAwgnRefDensity`, `composite_shell_rn_bound` (**Lemma 2**),
  `multiShell_rn_bound`.
- **Asymptotic prefactor analysis**: `rnExponentF`, `rnExponentF_at_one_add`, `rnExponentF_nonneg`,
  `compositeRnApprox`, `compositeRnApprox_gt_rnConstComposite`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v1`):
- Section 4.1 (`\mathcal{S}^{(n_2, n_1)}(\mathsf{P})`, lines 232–236) & Appendix C.1
  (`\eqref{eq:shell_distribution_firstpart}`–`\eqref{eq:unif_power_shell}`, lines 503–522):
  `compositeShellMeasure`, `compositeShellMeasure_compl_compositeShellSet`.
- Section 4.2 (Remark, lines 270–274) & Appendix C.2 (,
  lines 527–532, 667–755): `composite_shell_rn_bound`, `multiShell_rn_bound`, `rnExponentF`,
  `rnExponentF_at_one_add`, `rnExponentF_nonneg`, `compositeRnApprox_gt_rnConstComposite`.

## Formalization Notes

1. In Lemma 2 (, `main.tex:527–532`) and Appendix C.2
   (`main.tex:720, 748–755`), evaluating the outer prefactor
   $\mathsf{K}_1(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}})$ at the exponent minimum
   $t_{\mathrm{I}} = t_{\mathrm{II}} = 1 + \mathsf{P}$ yields the stated value
   $c^2 (1 + \mathsf{P})^2 / (1 + 2\mathsf{P})$, whereas for any fixed blocklength $n_1 \ge 1$
   the product $\mathsf{K}_1(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}) \exp(-(n_1/2)
   f(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}, p))$ strictly exceeds
   $c^2 (1 + \mathsf{P})^2 / (1 + 2\mathsf{P})$ at small perturbations
   $t_{\mathrm{I}} > 1 + \mathsf{P}$ (`compositeRnApprox_gt_rnConstComposite`), where
   $\partial f/\partial t_{\mathrm{I}} = 0$ while
   $\partial \mathsf{K}_1/\partial t_{\mathrm{I}} > 0$. Using the exact uniform single-shell bound
   `pOutShellWithConst_le_rn_mul_blockAwgnRefDensity` with $12 \exp(1/4)$ per shell and
   $12 \exp(1/4) < 27\sqrt{\pi/8}$ gives Lemma 2 unconditionally for all $1 \le n_2 \le n_1$
   with the paper's exact constant $729 \pi / 8 \cdot (1 + \mathsf{P})^2 / (1 + 2\mathsf{P})$.
   See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

/-! ### Concatenation of prefix and suffix Euclidean vectors -/

/-- Concatenate an `n₂`-prefix and `(n₁ - n₂)`-suffix into `EuclideanSpace ℝ (Fin n₁)`
(`n₂ ≤ n₁`). -/
@[expose] def joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₁ : EuclideanSpace ℝ (Fin n₂))
    (x₂ : EuclideanSpace ℝ (Fin (n₁ - n₂))) : EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 (fun i : Fin n₁ ↦
    if h : i.1 < n₂ then x₁ ⟨i.1, h⟩ else x₂ ⟨i.1 - n₂, by omega⟩)

/-- Coordinate formula for `joinVec`. -/
theorem joinVec_apply {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₁ : EuclideanSpace ℝ (Fin n₂))
    (x₂ : EuclideanSpace ℝ (Fin (n₁ - n₂))) (i : Fin n₁) :
    joinVec hn x₁ x₂ i =
      if h : i.1 < n₂ then x₁ ⟨i.1, h⟩ else x₂ ⟨i.1 - n₂, by omega⟩ := rfl

/-- Measurability of `joinVec hn`. -/
theorem measurable_joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)) ↦
      joinVec hn p.1 p.2) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  by_cases hi : i.1 < n₂
  · simp only [hi, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i.1, hi⟩ : Fin n₂)).comp
      ((WithLp.measurable_ofLp 2 _).comp measurable_fst)
  · simp only [hi, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i.1 - n₂, by omega⟩ : Fin (n₁ - n₂))).comp
      ((WithLp.measurable_ofLp 2 _).comp measurable_snd)

/-- Prefix of `joinVec hn x₁ x₂` recovers `x₁`. -/
@[simp]
theorem prefixVec_joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₁ : EuclideanSpace ℝ (Fin n₂))
    (x₂ : EuclideanSpace ℝ (Fin (n₁ - n₂))) :
    prefixVec hn (joinVec hn x₁ x₂) = x₁ := by
  ext j
  simp [prefixVec_apply, joinVec_apply, j.isLt]

/-- Suffix of `joinVec hn x₁ x₂` recovers `x₂`. -/
@[simp]
theorem suffixVec_joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₁ : EuclideanSpace ℝ (Fin n₂))
    (x₂ : EuclideanSpace ℝ (Fin (n₁ - n₂))) :
    suffixVec hn (joinVec hn x₁ x₂) = x₂ := by
  ext k
  have hk : ¬ n₂ + k.1 < n₂ := by omega
  simp [suffixVec_apply, joinVec_apply, hk]

/-- Reassembling `prefixVec hn y` and `suffixVec hn y` recovers `y`. -/
@[simp]
theorem joinVec_prefix_suffix {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (y : EuclideanSpace ℝ (Fin n₁)) :
    joinVec hn (prefixVec hn y) (suffixVec hn y) = y := by
  ext i
  rw [joinVec_apply]
  split_ifs with hi
  · rfl
  · simp [suffixVec_apply, Nat.add_sub_cancel' (Nat.le_of_not_lt hi)]

/-- Squared Euclidean norm of `joinVec hn x₁ x₂` decomposes orthogonally as
`‖x₁‖ ^ 2 + ‖x₂‖ ^ 2`. -/
theorem norm_sq_joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (x₁ : EuclideanSpace ℝ (Fin n₂))
    (x₂ : EuclideanSpace ℝ (Fin (n₁ - n₂))) :
    ‖joinVec hn x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [norm_sq_eq_prefixVec_add_suffixVec hn, prefixVec_joinVec, suffixVec_joinVec]

/-- `blockVolume n₁` is the pushforward of `blockVolume n₂ × blockVolume (n₁ - n₂)` under
`joinVec hn`. -/
theorem blockVolume_eq_map_joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) :
    blockVolume n₁ = ((blockVolume n₂).prod (blockVolume (n₁ - n₂))).map
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)) ↦
        joinVec hn p.1 p.2) := by
  let eEquiv : (Fin n₂ → ℝ) × (Fin (n₁ - n₂) → ℝ) ≃ (Fin n₁ → ℝ) :=
    (Equiv.sumArrowEquivProdArrow (Fin n₂) (Fin (n₁ - n₂)) ℝ).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ ℝ)
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))))
  have heEquiv_apply : ∀ (p : (Fin n₂ → ℝ) × (Fin (n₁ - n₂) → ℝ)) (i : Fin n₁),
      eEquiv p i = if h : i.1 < n₂ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - n₂, by omega⟩ := by
    intro p i
    let eFin : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    have hi_eq : eFin (eFin.symm i) = i := eFin.apply_symm_apply i
    change Equiv.piCongrLeft' (fun _ ↦ ℝ) eFin
      ((Equiv.sumArrowEquivProdArrow (Fin n₂) (Fin (n₁ - n₂)) ℝ).symm p) i = _
    rcases hsum : eFin.symm i with j | k
    · have hij : i.1 = j.1 := by
        have := congrArg Fin.val hi_eq
        rw [hsum] at this
        simpa [eFin] using this.symm
      have hi_lt : i.1 < n₂ := by omega
      simp only [hi_lt, ↓reduceDIte]
      change (Equiv.sumArrowEquivProdArrow (Fin n₂) (Fin (n₁ - n₂)) ℝ).symm p (eFin.symm i) = _
      rw [hsum]
      simp [Equiv.sumArrowEquivProdArrow, hij]
    · have hik : i.1 = n₂ + k.1 := by
        have := congrArg Fin.val hi_eq
        rw [hsum] at this
        simpa [eFin] using this.symm
      have hi_nlt : ¬ i.1 < n₂ := by omega
      simp only [hi_nlt, ↓reduceDIte]
      change (Equiv.sumArrowEquivProdArrow (Fin n₂) (Fin (n₁ - n₂)) ℝ).symm p (eFin.symm i) = _
      rw [hsum]
      simp [Equiv.sumArrowEquivProdArrow, hik]
  have heEquiv_pres : MeasurePreserving eEquiv
      ((Measure.pi fun _ : Fin n₂ ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : Fin (n₁ - n₂) ↦ (volume : Measure ℝ)))
      (Measure.pi fun _ : Fin n₁ ↦ (volume : Measure ℝ)) := by
    have heMeas : Measurable eEquiv := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      have : (fun p : (Fin n₂ → ℝ) × (Fin (n₁ - n₂) → ℝ) ↦ eEquiv p i) =
          fun p ↦ if h : i.1 < n₂ then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - n₂, by omega⟩ :=
        funext fun p ↦ heEquiv_apply p i
      rw [this]
      split_ifs with hi
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_pi_apply _).comp measurable_snd
    refine ⟨heMeas, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply heMeas (MeasurableSet.univ_pi hs)]
    let s₁ : Fin n₂ → Set ℝ := fun j ↦ s (Fin.castLE hn j)
    let s₂ : Fin (n₁ - n₂) → Set ℝ := fun k ↦ s ⟨n₂ + k.1, by omega⟩
    have hpre : eEquiv ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ s₁ ×ˢ Set.pi Set.univ s₂ := by
      ext p
      simp only [mem_preimage, Set.mem_pi, mem_prod, s₁, s₂]
      constructor
      · intro hp
        refine ⟨fun j _ ↦ ?_, fun k _ ↦ ?_⟩
        · have hj' := hp (Fin.castLE hn j) (Set.mem_univ _)
          have hlt : (Fin.castLE hn j : Fin n₁).1 < n₂ := j.isLt
          simpa [heEquiv_apply, hlt] using hj'
        · have hk' := hp ⟨n₂ + k.1, by omega⟩ (Set.mem_univ _)
          have hnlt : ¬ (⟨n₂ + k.1, by omega⟩ : Fin n₁).1 < n₂ := by simp
          simpa [heEquiv_apply, hnlt] using hk'
      · rintro ⟨h1, h2⟩ i _
        rw [heEquiv_apply]
        split_ifs with hi
        · exact h1 ⟨i.1, hi⟩ (Set.mem_univ _)
        · convert h2 ⟨i.1 - n₂, by omega⟩ (Set.mem_univ _) using 2
          ext; dsimp; omega
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    rw [← Fintype.prod_equiv fEquiv (fun u ↦ (volume : Measure ℝ) (s (fEquiv u)))
      (fun i ↦ (volume : Measure ℝ) (s i)) (fun _ ↦ rfl), Fintype.prod_sum_type]
    congr 1
  let Φ : (Fin n₂ → ℝ) × (Fin (n₁ - n₂) → ℝ) → EuclideanSpace ℝ (Fin n₁) :=
    fun p ↦ joinVec hn (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)
  have hΦ_eq1 : Φ = WithLp.toLp 2 ∘ eEquiv := by
    ext p i
    simp [Φ, joinVec_apply, heEquiv_apply]
  have hΦ_eq2 : Φ = (fun q : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)) ↦
      joinVec hn q.1 q.2) ∘
      (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) := rfl
  have hmap_prod : ((Measure.pi fun _ : Fin n₂ ↦ (volume : Measure ℝ)).prod
      (Measure.pi fun _ : Fin (n₁ - n₂) ↦ (volume : Measure ℝ))).map
      (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) =
      (blockVolume n₂).prod (blockVolume (n₁ - n₂)) := by
    rw [blockVolume_def, blockVolume_def,
      ← Measure.map_prod_map _ _ (WithLp.measurable_toLp 2 _) (WithLp.measurable_toLp 2 _)]
  rw [blockVolume_def, ← heEquiv_pres.map_eq, Measure.map_map (WithLp.measurable_toLp 2 _)
    heEquiv_pres.measurable, ← hΦ_eq1, hΦ_eq2, ← hmap_prod,
    Measure.map_map (measurable_joinVec hn)
      ((WithLp.measurable_toLp 2 _).prodMap (WithLp.measurable_toLp 2 _))]

/-! ### Composite power-shell input measure -/

/-- Second-block shell probability measure: `shellSphereMeasure (n₁ - n₂) P` when `n₂ < n₁`, and
`Measure.dirac 0` on `EuclideanSpace ℝ (Fin 0)` when `n₂ = n₁`. -/
@[expose] def suffixShellMeasure (n₁ n₂ : ℕ) (P : ℝ) : Measure (EuclideanSpace ℝ (Fin (n₁ - n₂))) :=
  if n₂ < n₁ then shellSphereMeasure (n₁ - n₂) P else Measure.dirac 0

/-- `suffixShellMeasure n₁ n₂ P` is always a probability measure. -/
instance instIsProbabilityMeasureSuffixShellMeasure (n₁ n₂ : ℕ) (P : ℝ) :
    IsProbabilityMeasure (suffixShellMeasure n₁ n₂ P) := by
  dsimp only [suffixShellMeasure]
  split_ifs with hlt
  · exact isProbabilityMeasure_shellSphereMeasure (Nat.sub_pos_of_lt hlt) P
  · infer_instance

/-- Uniform probability distribution on the composite power shell
$\mathcal{S}^{(n_2, n_1)}(\mathsf{P}) = \{x^{n_1} : \|x^{n_2}\|^2 = n_2\mathsf{P},\;
\|x^{n_1 - n_2}\|^2 = (n_1 - n_2)\mathsf{P}\}$ (`\eqref{eq:unif_power_shell}`),
constructed by sampling independent sub-blocks and concatenating via `joinVec`. -/
@[expose] def compositeShellMeasure (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁) (P : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n₁)) :=
  ((shellSphereMeasure n₂ P).prod (suffixShellMeasure n₁ n₂ P)).map
    (fun p ↦ joinVec hn p.1 p.2)

/-- Defining formula for `compositeShellMeasure`. -/
theorem compositeShellMeasure_def (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁) (P : ℝ) :
    compositeShellMeasure n₂ n₁ hn P =
      ((shellSphereMeasure n₂ P).prod (suffixShellMeasure n₁ n₂ P)).map
        (fun p ↦ joinVec hn p.1 p.2) := rfl

/-- `compositeShellMeasure n₂ n₁ hn P` is a probability measure whenever `0 < n₂`. -/
instance instIsProbabilityMeasureCompositeShellMeasure (n₂ n₁ : ℕ) [NeZero n₂]
    (hn : n₂ ≤ n₁) (P : ℝ) :
    IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P) := by
  rw [compositeShellMeasure_def]
  have hmeas : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)) ↦ joinVec hn p.1 p.2)
      ((shellSphereMeasure n₂ P).prod (suffixShellMeasure n₁ n₂ P)) :=
    (measurable_joinVec hn).aemeasurable
  infer_instance

/-- Named theorem form of `IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P)` for `0 < n₂`.
-/
theorem isProbabilityMeasure_compositeShellMeasure {n₂ n₁ : ℕ} (hn₂ : 0 < n₂)
    (hn : n₂ ≤ n₁) (P : ℝ) :
    IsProbabilityMeasure (compositeShellMeasure n₂ n₁ hn P) :=
  @instIsProbabilityMeasureCompositeShellMeasure n₂ n₁ ⟨hn₂.ne'⟩ hn P

/-- Prefix marginal of `compositeShellMeasure n₂ n₁ hn P` equals `shellSphereMeasure n₂ P`. -/
@[simp]
theorem compositeShellMeasure_map_prefixVec {n₂ n₁ : ℕ} (hn₂ : 0 < n₂) (hn : n₂ ≤ n₁) (P : ℝ) :
    (compositeShellMeasure n₂ n₁ hn P).map (prefixVec hn) = shellSphereMeasure n₂ P := by
  have hp : Measurable (prefixVec hn) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _))
  have : IsProbabilityMeasure (shellSphereMeasure n₂ P) :=
    isProbabilityMeasure_shellSphereMeasure hn₂ P
  rw [compositeShellMeasure_def, Measure.map_map hp (measurable_joinVec hn)]
  have hcomp : prefixVec hn ∘
      (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)) ↦
        joinVec hn p.1 p.2) = Prod.fst := by
    ext ⟨x₁, x₂⟩ i; simp
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

/-- For `0 ≤ P` and `n₂ ≤ n₁`, `compositeShellMeasure n₂ n₁ hn P` assigns zero measure to
`(compositeShellSet n₂ n₁ hn P)ᶜ` (zero cost-violation probability). -/
theorem compositeShellMeasure_compl_compositeShellSet (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁)
    {P : ℝ} (hP : 0 ≤ P) :
    compositeShellMeasure n₂ n₁ hn P (compositeShellSet n₂ n₁ hn P)ᶜ = 0 := by
  have hmeas_set : MeasurableSet (compositeShellSet n₂ n₁ hn P) := by
    have hset : compositeShellSet n₂ n₁ hn P =
        {x | (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2) = (n₂ : ℝ) * P} ∩
          {x | (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k.1, by omega⟩ ^ 2) = ((n₁ - n₂ : ℕ) : ℝ) * P} := rfl
    have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin n₁) |
        (∑ j : Fin n₂, x (Fin.castLE hn j) ^ 2) = (n₂ : ℝ) * P} :=
      (measurableSet_singleton _).preimage
        (Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply (Fin.castLE hn j)).comp (WithLp.measurable_ofLp 2 _)).pow_const 2)
    have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin n₁) |
        (∑ k : Fin (n₁ - n₂), x ⟨n₂ + k.1, by omega⟩ ^ 2) = ((n₁ - n₂ : ℕ) : ℝ) * P} :=
      (measurableSet_singleton _).preimage
        (Finset.measurable_sum Finset.univ fun k _ ↦
          ((measurable_pi_apply (⟨n₂ + k.1, by omega⟩ : Fin n₁)).comp
            (WithLp.measurable_ofLp 2 _)).pow_const 2)
    rw [hset]
    exact hm1.inter hm2
  rw [compositeShellMeasure_def, Measure.map_apply (measurable_joinVec hn) hmeas_set.compl]
  have hsub : (fun p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)) ↦
        joinVec hn p.1 p.2) ⁻¹' (compositeShellSet n₂ n₁ hn P)ᶜ ⊆
      ((shellSet n₂ P)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (shellSet (n₁ - n₂) P)ᶜ) := by
    intro p hp
    simp only [mem_preimage, mem_compl_iff, mem_compositeShellSet_iff, not_and] at hp
    by_cases h1 : p.1 ∈ shellSet n₂ P
    · right
      refine ⟨Set.mem_univ _, ?_⟩
      have h1sum : (∑ j : Fin n₂, (joinVec hn p.1 p.2) (Fin.castLE hn j) ^ 2) =
          (n₂ : ℝ) * P := by
        have hp1 : ‖p.1‖ ^ 2 = (n₂ : ℝ) * P := mem_shellSet_iff.mp h1
        rw [EuclideanSpace.real_norm_sq_eq] at hp1
        simpa [joinVec_apply, Fin.isLt] using hp1
      have hp2 := hp h1sum
      intro hmem
      apply hp2
      have hp3 : ‖p.2‖ ^ 2 = ((n₁ - n₂ : ℕ) : ℝ) * P := mem_shellSet_iff.mp hmem
      rw [EuclideanSpace.real_norm_sq_eq] at hp3
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hp3
      have hk : ¬ (n₂ + k.1 < n₂) := by omega
      simp [joinVec_apply, hk]
    · left
      exact ⟨h1, Set.mem_univ _⟩
  have hzero : ((shellSphereMeasure n₂ P).prod (suffixShellMeasure n₁ n₂ P))
      (((shellSet n₂ P)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (shellSet (n₁ - n₂) P)ᶜ)) = 0 := by
    refine le_antisymm ((measure_union_le _ _).trans ?_) bot_le
    have hprod1 : ((shellSphereMeasure n₂ P).prod (suffixShellMeasure n₁ n₂ P))
        ((shellSet n₂ P)ᶜ ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, shellSphereMeasure_compl_shellSet n₂ hP, zero_mul]
    have hzero_suf : suffixShellMeasure n₁ n₂ P (shellSet (n₁ - n₂) P)ᶜ = 0 := by
      dsimp only [suffixShellMeasure]
      split_ifs with hlt
      · exact shellSphereMeasure_compl_shellSet (n₁ - n₂) hP
      · have hne : n₁ - n₂ = 0 := by omega
        have hzero_eq : ∀ x : EuclideanSpace ℝ (Fin (n₁ - n₂)), x ∈ shellSet (n₁ - n₂) P := by
          intro x
          rw [mem_shellSet_iff, EuclideanSpace.real_norm_sq_eq]
          have hfin : (Finset.univ : Finset (Fin (n₁ - n₂))) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro k; exact absurd k.isLt (by omega)
          rw [hfin, Finset.sum_empty, hne, Nat.cast_zero, zero_mul]
        have heq : (shellSet (n₁ - n₂) P)ᶜ = ∅ := by
          ext x; simp [hzero_eq x]
        rw [heq, measure_empty]
    have hprod2 : ((shellSphereMeasure n₂ P).prod (suffixShellMeasure n₁ n₂ P))
        (Set.univ ×ˢ (shellSet (n₁ - n₂) P)ᶜ) = 0 := by
      rw [Measure.prod_prod, hzero_suf, mul_zero]
    rw [hprod1, hprod2, zero_add]
  exact le_antisymm ((measure_mono hsub).trans hzero.le) bot_le

/-- When `0 ≤ P` and `n₂ ≤ n₁`, `compositeShellMeasure n₂ n₁ hn P` assigns zero real measure to
`(spcSet n₁ P)ᶜ` and `(shellSet n₁ P)ᶜ`. -/
theorem compositeShellMeasure_real_compl_spcSet (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁)
    {P : ℝ} (hP : 0 ≤ P) :
    (compositeShellMeasure n₂ n₁ hn P).real (spcSet n₁ P)ᶜ = 0 := by
  have hsub : (spcSet n₁ P)ᶜ ⊆ (compositeShellSet n₂ n₁ hn P)ᶜ :=
    Set.compl_subset_compl.mpr (compositeShellSet_subset_spcSet hn P)
  have h0 : compositeShellMeasure n₂ n₁ hn P (spcSet n₁ P)ᶜ = 0 :=
    le_antisymm
      ((measure_mono hsub).trans (compositeShellMeasure_compl_compositeShellSet n₂ n₁ hn hP).le)
      bot_le
  rw [measureReal_def, h0, ENNReal.toReal_zero]

/-! ### Composite shell AWGN output density and product factorization -/

/-- AWGN output density of gain `g` induced by `compositeShellMeasure n₂ n₁ hn P`
with respect to `blockVolume n₁`. -/
@[expose] def compositeShellOutputDensity (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁)
    (g P : ℝ) (y : EuclideanSpace ℝ (Fin n₁)) : ℝ :=
  ∫ x, blockAwgnDensity n₁ g x y ∂compositeShellMeasure n₂ n₁ hn P

/-- Defining formula for `compositeShellOutputDensity`. -/
theorem compositeShellOutputDensity_def (n₂ n₁ : ℕ) (hn : n₂ ≤ n₁)
    (g P : ℝ) (y : EuclideanSpace ℝ (Fin n₁)) :
    compositeShellOutputDensity n₂ n₁ hn g P y =
      ∫ x, blockAwgnDensity n₁ g x y ∂compositeShellMeasure n₂ n₁ hn P := rfl

private lemma blockAwgnDensity_joinVec {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) {g : ℝ}
    (x₁ : EuclideanSpace ℝ (Fin n₂)) (x₂ : EuclideanSpace ℝ (Fin (n₁ - n₂)))
    (y : EuclideanSpace ℝ (Fin n₁)) :
    blockAwgnDensity n₁ g (joinVec hn x₁ x₂) y =
      blockAwgnDensity n₂ g x₁ (prefixVec hn y) *
        blockAwgnDensity (n₁ - n₂) g x₂ (suffixVec hn y) := by
  let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
  rw [blockAwgnDensity_def, blockAwgnDensity_def, blockAwgnDensity_def,
    ← Fintype.prod_equiv fEquiv
      (fun u ↦ awgnDensity g (joinVec hn x₁ x₂ (fEquiv u)) (y (fEquiv u)))
      (fun i ↦ awgnDensity g (joinVec hn x₁ x₂ i) (y i)) (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_val : (fEquiv (Sum.inl j)).1 = j.1 := by simp [fEquiv]
    have hj_cast : fEquiv (Sum.inl j) = Fin.castLE hn j := Fin.ext hj_val
    have hj_lt : (Fin.castLE hn j : Fin n₁).1 < n₂ := j.isLt
    rw [hj_cast, joinVec_apply, dite_eq_left hj_lt, prefixVec_apply]
    rfl
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_val : (fEquiv (Sum.inr k)).1 = n₂ + k.1 := by simp [fEquiv]
    have hk_cast : fEquiv (Sum.inr k) = ⟨n₂ + k.1, by omega⟩ := Fin.ext hk_val
    have hk_nlt : ¬ (⟨n₂ + k.1, by omega⟩ : Fin n₁).1 < n₂ := by simp
    rw [hk_cast, joinVec_apply, dite_eq_right hk_nlt, suffixVec_apply]
    have hidx : (⟨n₂ + k.1 - n₂, by omega⟩ : Fin (n₁ - n₂)) = k := Fin.ext (by dsimp; omega)
    rw [hidx]

private lemma measure_prod_dirac_zero {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] :
    μ.prod (Measure.dirac (0 : EuclideanSpace ℝ (Fin m))) =
      μ.map (fun x ↦ (x, (0 : EuclideanSpace ℝ (Fin m)))) := by
  have hm_pair : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (x, (0 : EuclideanSpace ℝ (Fin m)))) := measurable_id.prodMk measurable_const
  refine Measure.prod_eq (μ := μ) (ν := Measure.dirac (0 : EuclideanSpace ℝ (Fin m)))
    fun s t hs ht ↦ ?_
  rw [Measure.map_apply hm_pair (hs.prod ht)]
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ t
  · have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (x, (0 : EuclideanSpace ℝ (Fin m)))) ⁻¹' (s ×ˢ t) = s := by ext x; simp [h0]
    rw [hpre, Measure.dirac_apply' _ ht, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (x, (0 : EuclideanSpace ℝ (Fin m)))) ⁻¹' (s ×ˢ t) = ∅ := by ext x; simp [h0]
    rw [hpre, measure_empty, Measure.dirac_apply' _ ht, Set.indicator_of_notMem h0, mul_zero]

/-- Block-product factorization of `compositeShellOutputDensity` into the prefix and suffix
single-shell output densities (for `1 ≤ n₂ < n₁`). -/
theorem compositeShellOutputDensity_eq_mul {n₂ n₁ : ℕ} (hn₂ : 0 < n₂) (hn : n₂ < n₁)
    {g P : ℝ} (hg : 0 ≤ g) (y : EuclideanSpace ℝ (Fin n₁)) :
    compositeShellOutputDensity n₂ n₁ hn.le g P y =
      shellOutputDensity n₂ g P (prefixVec hn.le y) *
        shellOutputDensity (n₁ - n₂) g P (suffixVec hn.le y) := by
  have hsuf_pos : 0 < n₁ - n₂ := Nat.sub_pos_of_lt hn
  have : IsProbabilityMeasure (shellSphereMeasure n₂ P) :=
    isProbabilityMeasure_shellSphereMeasure hn₂ P
  have : IsProbabilityMeasure (shellSphereMeasure (n₁ - n₂) P) :=
    isProbabilityMeasure_shellSphereMeasure hsuf_pos P
  have hsuf_eq : suffixShellMeasure n₁ n₂ P = shellSphereMeasure (n₁ - n₂) P := by
    simp [suffixShellMeasure, hn]
  have hcont_block :
      Continuous (fun x : EuclideanSpace ℝ (Fin n₁) ↦ blockAwgnDensity n₁ g x y) := by
    simp_rw [blockAwgnDensity_eq_rpow_exp n₁ hg _ y]
    fun_prop
  have hmap : compositeShellOutputDensity n₂ n₁ hn.le g P y =
      ∫ p : EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin (n₁ - n₂)),
        blockAwgnDensity n₁ g (joinVec hn.le p.1 p.2) y
        ∂((shellSphereMeasure n₂ P).prod (shellSphereMeasure (n₁ - n₂) P)) := by
    rw [compositeShellOutputDensity_def, compositeShellMeasure_def, hsuf_eq,
      integral_map (measurable_joinVec hn.le).aemeasurable hcont_block.aestronglyMeasurable]
  rw [hmap]
  simp_rw [blockAwgnDensity_joinVec hn.le]
  rw [integral_prod_mul (f := fun x₁ ↦ blockAwgnDensity n₂ g x₁ (prefixVec hn.le y))
    (g := fun x₂ ↦ blockAwgnDensity (n₁ - n₂) g x₂ (suffixVec hn.le y))]
  rfl

/-- Exact marginal identity when `n₂ = n₁`: `compositeShellOutputDensity` reduces to
`shellOutputDensity`. -/
theorem compositeShellOutputDensity_eq_self {n : ℕ} (hn : 0 < n) {g P : ℝ} (hg : 0 ≤ g)
    (y : EuclideanSpace ℝ (Fin n)) :
    compositeShellOutputDensity n n (le_refl n) g P y = shellOutputDensity n g P y := by
  have : IsProbabilityMeasure (shellSphereMeasure n P) :=
    isProbabilityMeasure_shellSphereMeasure hn P
  have hsuf : suffixShellMeasure n n P = Measure.dirac (0 : EuclideanSpace ℝ (Fin (n - n))) := by
    simp [suffixShellMeasure]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ blockAwgnDensity n g x y) := by
    simp_rw [blockAwgnDensity_eq_rpow_exp n hg _ y]
    fun_prop
  rw [compositeShellOutputDensity_def, compositeShellMeasure_def, hsuf,
    integral_map (measurable_joinVec (le_refl n)).aemeasurable hcont.aestronglyMeasurable]
  have hm_pair : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (x, (0 : EuclideanSpace ℝ (Fin (n - n))))) := measurable_id.prodMk measurable_const
  have hmeas_join : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n - n)) ↦
      blockAwgnDensity n g (joinVec (le_refl n) p.1 p.2) y) :=
    hcont.measurable.comp (measurable_joinVec (le_refl n))
  rw [measure_prod_dirac_zero (shellSphereMeasure n P),
    integral_map hm_pair.aemeasurable hmeas_join.aestronglyMeasurable, shellOutputDensity_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hjoin : joinVec (le_refl n) x 0 = x := by
    ext i
    simp [joinVec_apply, i.isLt]
  change blockAwgnDensity n g (joinVec (le_refl n) x 0) y = blockAwgnDensity n g x y
  rw [hjoin]

/-! ### Non-asymptotic single-shell and composite-shell Radon–Nikodym bounds -/

private lemma exp_one_fourth_bound :
    (12 : ℝ) * Real.exp (1 / 4 : ℝ) < shellOutConstant := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hc_gt : (16.9 : ℝ) < shellOutConstant := by
    rw [shellOutConstant_def]
    have hsq : (16.9 / 27 : ℝ) ^ 2 < Real.pi / 8 := by linarith
    have hs : (16.9 / 27 : ℝ) < Real.sqrt (Real.pi / 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16.9 / 27)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  have hexp : Real.exp (1 / 4 : ℝ) < 1.35 := by
    have he1 : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt4 : Real.exp (1 / 4 : ℝ) ^ 4 < (1.35 : ℝ) ^ 4 := by linarith
    by_contra hnot
    push Not at hnot
    have hpow : (1.35 : ℝ) ^ 4 ≤ Real.exp (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hnot 4
    linarith
  linarith

private lemma singleExponentGap_nonneg {Q u : ℝ} (hQ_pos : 0 < Q) (hu : 1 ≤ u) :
    0 ≤ (u ^ 2 - (1 + 2 * Q) ^ 2) / (8 * (1 + Q)) +
      (Real.log (1 + u) - Real.log (1 + (1 + 2 * Q))) / 2 -
      (u - (1 + 2 * Q)) / 2 := by
  set s₀ : ℝ := 1 + 2 * Q
  have hs₀_gt : 1 < s₀ := by dsimp only [s₀]; linarith
  have h1Q_pos : 0 < 1 + Q := by linarith
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
    (Real.log (1 + x) - Real.log (1 + s₀)) / 2 - (x - s₀) / 2
  let g' : ℝ → ℝ := fun x ↦ (x * (x - s₀)) / (4 * (1 + Q) * (1 + x))
  have hg_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have hd1 : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - s₀ ^ 2) / (8 * (1 + Q)))
        (x / (4 * (1 + Q))) x := by
      have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2 - s₀ ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).sub_const (s₀ ^ 2)
      refine (hsq.div_const (8 * (1 + Q))).congr_deriv ?_
      change (2 * x) * (8 * (1 + Q))⁻¹ = x / (4 * (1 + Q))
      field_simp [h1Q_pos.ne']
      ring
    have hd2 : HasDerivAt (fun z : ℝ ↦ (Real.log (1 + z) - Real.log (1 + s₀)) / 2)
        (1 / (2 * (1 + x))) x := by
      have hlin : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 x := (hasDerivAt_id x).const_add 1
      refine ((((Real.hasDerivAt_log h1x.ne').comp x hlin).sub_const _).div_const
        2).congr_deriv ?_
      field_simp [h1x.ne']
    have hd3 : HasDerivAt (fun z : ℝ ↦ (z - s₀) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).sub_const s₀).div_const 2
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    dsimp only [g']
    have hnum : x * (1 + x) + 2 * (1 + Q) - 2 * (1 + Q) * (1 + x) =
        x * (x - s₀) := by dsimp only [s₀]; ring
    field_simp [h1Q_pos.ne', h1x.ne']
    linarith [hnum]
  have hgs₀ : g s₀ = 0 := by dsimp only [g]; simp
  rw [← hgs₀]
  rcases le_or_gt u s₀ with hu_le | hu_gt
  · have hanti : AntitoneOn g (Icc 1 s₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 s₀)
        (fun x hx ↦ (hg_deriv x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (interior_subset hx).1).hasDerivWithinAt)
        (fun x hx ↦ ?_)
      have hm := interior_subset hx
      have h1x : 0 < 1 + x := by linarith [hm.1]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith [hm.1]) (by linarith [hm.2]))
        (by positivity)
    exact hanti ⟨hu, hu_le⟩ ⟨hs₀_gt.le, le_rfl⟩ hu_le
  · have hmono : MonotoneOn g (Ici s₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici s₀)
        (fun x hx ↦ (hg_deriv x (hs₀_gt.le.trans hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg_deriv x (hs₀_gt.le.trans (interior_subset hx))).hasDerivWithinAt)
        (fun x hx ↦ ?_)
      have hm := interior_subset hx
      have hx_s : s₀ ≤ x := by simpa using hm
      have hx1 : 1 ≤ x := hs₀_gt.le.trans hx_s
      have h1x : 0 < 1 + x := by linarith
      exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hx_s)) (by positivity)
    exact hmono le_rfl hu_gt.le hu_gt.le

private lemma log_one_add_div_sqrt_mvt {a b : ℝ} (ha_gt : 1 < a) (hab : a < b) :
    Real.log ((1 + b) / Real.sqrt b) - Real.log ((1 + a) / Real.sqrt a) ≤ (b - a) / 4 := by
  let ψ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (1 / 2) * Real.log u
  let ψ' : ℝ → ℝ := fun u ↦ (u - 1) / (2 * u * (1 + u))
  have hψ_deriv : ∀ u ∈ Icc a b, HasDerivAt ψ (ψ' u) u := by
    intro u hu
    have hu_pos : 0 < u := by linarith [ha_gt, hu.1]
    have h1u : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      refine ((Real.hasDerivAt_log h1u.ne').comp u ((hasDerivAt_id u).const_add 1)).congr_deriv ?_
      field_simp [h1u.ne']
    have hd2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x) (1 / (2 * u)) u := by
      refine ((Real.hasDerivAt_log hu_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [ψ']
    field_simp [hu_pos.ne', h1u.ne']
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hab
    (fun u hu ↦ (hψ_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hψ_deriv u ⟨hu.1.le, hu.2.le⟩)
  have hc_gt1 : 1 < c := ha_gt.trans hc.1
  have hψ'_le : ψ' c ≤ 1 / 4 := by
    dsimp only [ψ']
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (c - 1)]
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := ha_pos.trans hab
  have hlog_lhs : Real.log ((1 + b) / Real.sqrt b) = ψ b := by
    dsimp only [ψ]
    rw [Real.log_div (by linarith) (Real.sqrt_pos.mpr hb_pos).ne',
      Real.sqrt_eq_rpow, Real.log_rpow hb_pos]
  have hlog_rhs : Real.log ((1 + a) / Real.sqrt a) = ψ a := by
    dsimp only [ψ]
    rw [Real.log_div (by linarith) (Real.sqrt_pos.mpr ha_pos).ne',
      Real.sqrt_eq_rpow, Real.log_rpow ha_pos]
  have hdiff : ψ b - ψ a = ψ' c * (b - a) := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [hslope, div_mul_cancel₀ _ hne]
  rw [hlog_lhs, hlog_rhs, hdiff]
  calc ψ' c * (b - a) ≤ (1 / 4 : ℝ) * (b - a) :=
        mul_le_mul_of_nonneg_right hψ'_le (sub_nonneg.mpr hab.le)
    _ = (b - a) / 4 := by ring

private lemma singleShell_large_r_tail_le {Q r : ℝ} (hQ_pos : 0 < Q) (hr_gt : 1 + 2 * Q < r) :
    ((1 + r) / Real.sqrt r) * Real.exp (-((r ^ 2 - (1 + 2 * Q) ^ 2) / (8 * (1 + Q)) +
      (Real.log (1 + r) - Real.log (1 + (1 + 2 * Q))) / 2 - (r - (1 + 2 * Q)) / 2)) ≤
      Real.exp (1 / 4 : ℝ) * ((1 + (1 + 2 * Q)) / Real.sqrt (1 + 2 * Q)) := by
  set s₀ : ℝ := 1 + 2 * Q
  have hs₀_gt : 1 < s₀ := by dsimp only [s₀]; linarith
  have hr_pos : 0 < r := by linarith [hs₀_gt, hr_gt]
  have hs₀_pos : 0 < s₀ := by linarith
  have h1Q_pos : 0 < 1 + Q := by linarith
  let g : ℝ → ℝ := fun u ↦ (u ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
    (Real.log (1 + u) - Real.log (1 + s₀)) / 2 - (u - s₀) / 2
  have hg_nonneg : ∀ u : ℝ, 1 ≤ u → 0 ≤ g u := fun u hu ↦ singleExponentGap_nonneg hQ_pos hu
  by_cases hr_le1 : r ≤ s₀ + 1
  · have hlog_mvt : Real.log ((1 + r) / Real.sqrt r) - Real.log ((1 + s₀) / Real.sqrt s₀) ≤
        1 / 4 := by
      have h1 := log_one_add_div_sqrt_mvt hs₀_gt hr_gt
      linarith
    have hratio_le : (1 + r) / Real.sqrt r ≤
        Real.exp (1 / 4 : ℝ) * ((1 + s₀) / Real.sqrt s₀) := by
      have hnum_r : 0 < (1 + r) / Real.sqrt r := by positivity
      have hnum_s : 0 < (1 + s₀) / Real.sqrt s₀ := by positivity
      have h1 : Real.log (((1 + r) / Real.sqrt r) / ((1 + s₀) / Real.sqrt s₀)) ≤ 1 / 4 := by
        rw [Real.log_div hnum_r.ne' hnum_s.ne']
        exact hlog_mvt
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (div_pos hnum_r hnum_s), div_le_iff₀ hnum_s] at h2
      linarith
    have hexp_le1 : Real.exp (-g r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hg_nonneg r (by linarith [hs₀_gt, hr_gt])))
    calc ((1 + r) / Real.sqrt r) * Real.exp (-g r)
        ≤ ((1 + r) / Real.sqrt r) * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ = (1 + r) / Real.sqrt r := mul_one _
      _ ≤ Real.exp (1 / 4 : ℝ) * ((1 + s₀) / Real.sqrt s₀) := hratio_le
  · push Not at hr_le1
    let Φ : ℝ → ℝ := fun u ↦ Real.log ((1 + u) / Real.sqrt u) - g u
    have hΦ_deriv : ∀ u ∈ Ici (s₀ + 1), HasDerivAt Φ
        ((u - 1) / (2 * u * (1 + u)) -
          (u * (u - s₀)) / (4 * (1 + Q) * (1 + u))) u := by
      intro u hu
      have hu_ge1 : 1 ≤ u := by linarith [hs₀_gt, mem_Ici.mp hu]
      have hu_pos : 0 < u := by linarith
      have h1u : 0 < 1 + u := by linarith
      have hnum : HasDerivAt (fun x : ℝ ↦ (1 + x) / Real.sqrt x)
          ((u - 1) / (2 * u * Real.sqrt u)) u := by
        have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u :=
          Real.hasDerivAt_sqrt hu_pos.ne'
        have h1x : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
        refine (h1x.div hsq (Real.sqrt_pos.mpr hu_pos).ne').congr_deriv ?_
        have hus : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
        field_simp [(Real.sqrt_pos.mpr hu_pos).ne']
        rw [hus]; ring
      have hlog_d : HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / Real.sqrt x))
          ((u - 1) / (2 * u * (1 + u))) u := by
        refine ((Real.hasDerivAt_log (by positivity)).comp u hnum).congr_deriv ?_
        have hus : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu_pos.le
        field_simp [(Real.sqrt_pos.mpr hu_pos).ne', h1u.ne']
      have hg_d : HasDerivAt g ((u * (u - s₀)) / (4 * (1 + Q) * (1 + u))) u := by
        have hd1 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - s₀ ^ 2) / (8 * (1 + Q)))
            (u / (4 * (1 + Q))) u := by
          have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 - s₀ ^ 2) (2 * u) u := by
            simpa using (hasDerivAt_pow 2 u).sub_const (s₀ ^ 2)
          refine (hsq.div_const (8 * (1 + Q))).congr_deriv ?_
          change (2 * u) * (8 * (1 + Q))⁻¹ = u / (4 * (1 + Q))
          field_simp [h1Q_pos.ne']
          ring
        have hd2 : HasDerivAt (fun x : ℝ ↦ (Real.log (1 + x) - Real.log (1 + s₀)) / 2)
            (1 / (2 * (1 + u))) u := by
          have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := (hasDerivAt_id u).const_add 1
          refine ((((Real.hasDerivAt_log h1u.ne').comp u hlin).sub_const _).div_const
            2).congr_deriv ?_
          field_simp [h1u.ne']
        have hd3 : HasDerivAt (fun x : ℝ ↦ (x - s₀) / 2) (1 / 2) u := by
          simpa using ((hasDerivAt_id u).sub_const s₀).div_const 2
        refine ((hd1.add hd2).sub hd3).congr_deriv ?_
        have hnum_g : u * (1 + u) + 2 * (1 + Q) - 2 * (1 + Q) * (1 + u) =
            u * (u - s₀) := by dsimp only [s₀]; ring
        field_simp [h1Q_pos.ne', h1u.ne']
        linarith [hnum_g]
      exact hlog_d.sub hg_d
    have hΦ_anti : AntitoneOn Φ (Ici (s₀ + 1)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (s₀ + 1))
        (fun u hu ↦ (hΦ_deriv u hu).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hΦ_deriv u (interior_subset hu)).hasDerivWithinAt)
        (fun u hu ↦ ?_)
      have hm := interior_subset hu
      have hm_ge : s₀ + 1 ≤ u := by simpa using hm
      have hx : 1 ≤ u - s₀ := by linarith
      have hu_pos : 0 < u := by linarith [hs₀_gt]
      have h1u : 0 < 1 + u := by linarith
      have h1u_s : (u - 1) / (2 * u * (1 + u)) -
          (u * (u - s₀)) / (4 * (1 + Q) * (1 + u)) =
          (2 * (1 + Q) * (u - 1) - u ^ 2 * (u - s₀)) / (4 * (1 + Q) * u * (1 + u)) := by
        field_simp [hu_pos.ne', h1u.ne', h1Q_pos.ne']; ring
      rw [h1u_s]
      have hpoly : 2 * (1 + Q) * (u - 1) - u ^ 2 * (u - s₀) =
          (1 + s₀) * (u - 1) - u ^ 2 * (u - s₀) := by
        dsimp only [s₀]; ring
      have hneg : 2 * (1 + Q) * (u - 1) - u ^ 2 * (u - s₀) ≤ 0 := by
        rw [hpoly]
        nlinarith [hs₀_gt, hm_ge, hx]
      exact div_nonpos_of_nonpos_of_nonneg hneg (by positivity)
    have hΦ_at_s1 : Φ (s₀ + 1) ≤ Real.log ((1 + s₀) / Real.sqrt s₀) + 1 / 4 := by
      have hg_nn1 : 0 ≤ g (s₀ + 1) := hg_nonneg (s₀ + 1) (by linarith [hs₀_gt])
      have hlog_mvt : Real.log ((1 + (s₀ + 1)) / Real.sqrt (s₀ + 1)) -
          Real.log ((1 + s₀) / Real.sqrt s₀) ≤ 1 / 4 := by
        have h1 := log_one_add_div_sqrt_mvt hs₀_gt (by linarith : s₀ < s₀ + 1)
        linarith
      dsimp only [Φ]
      linarith
    have hΦ_le : Φ r ≤ Φ (s₀ + 1) := hΦ_anti le_rfl hr_le1.le hr_le1.le
    have hratio_pos : 0 < (1 + r) / Real.sqrt r := by positivity
    have heq : ((1 + r) / Real.sqrt r) * Real.exp (-g r) = Real.exp (Φ r) := by
      dsimp only [Φ]
      rw [Real.exp_sub, Real.exp_log hratio_pos, Real.exp_neg, ← div_eq_mul_inv]
    have hratio_s_pos : 0 < (1 + s₀) / Real.sqrt s₀ := by positivity
    have hrhs : Real.exp (1 / 4 : ℝ) * ((1 + s₀) / Real.sqrt s₀) =
        Real.exp (Real.log ((1 + s₀) / Real.sqrt s₀) + 1 / 4) := by
      rw [Real.exp_add, Real.exp_log hratio_s_pos, mul_comm]
    rw [heq, hrhs]
    exact Real.exp_le_exp.mpr (hΦ_le.trans hΦ_at_s1)

private lemma singleShell_prefactor_factor_le {n : ℕ} (hn : 1 ≤ n) {Q t : ℝ}
    (hQ : 0 ≤ Q) (ht : 0 ≤ t) :
    let r := Real.sqrt (1 + 4 * Q * t)
    ((1 + r) / Real.sqrt r) *
        Real.exp (-(n : ℝ) *
          ((1 + Q + t - r) / 2 - t / (2 * (1 + Q)) - Real.log (2 * (1 + Q)) / 2)) *
        (1 + r) ^ (-(n : ℝ) / 2) ≤
      2 * Real.exp (1 / 4 : ℝ) * ((1 + Q) / Real.sqrt (1 + 2 * Q)) := by
  dsimp only
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have hr_ge : 1 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hQ ht])
  have hr_pos : 0 < r := by linarith
  have h1Q_pos : 0 < 1 + Q := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow_exp : (1 + r) ^ (-(n : ℝ) / 2) = Real.exp (-(n : ℝ) / 2 * Real.log (1 + r)) := by
    rw [Real.rpow_def_of_pos h1r_pos]; ring_nf
  rcases eq_or_lt_of_le hQ with rfl | hQ_pos
  · have hr1 : r = 1 := by dsimp only [r]; simp
    have h11 : (1 + 1 : ℝ) = 2 := by norm_num
    have hexp_val :
        Real.exp (-(n : ℝ) *
            ((1 + 0 + t - 1) / 2 - t / (2 * (1 + 0)) - Real.log (2 * (1 + 0)) / 2)) *
          (1 + 1) ^ (-(n : ℝ) / 2) = 1 := by
      have hz : (1 + 0 + t - 1) / 2 - t / (2 * (1 + 0)) - Real.log (2 * (1 + 0)) / 2 =
          -(Real.log 2 / 2) := by
        rw [add_zero, mul_one, add_sub_cancel_left]
        ring
      rw [hz, h11, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_add]
      convert Real.exp_zero using 2; ring
    rw [hr1, show (1 + 1 : ℝ) / Real.sqrt 1 = 2 by norm_num,
      show (1 + 0 : ℝ) / Real.sqrt (1 + 2 * 0) = 1 by norm_num, mul_one]
    have hmul : 2 * Real.exp (-(n : ℝ) *
        ((1 + 0 + t - 1) / 2 - t / (2 * (1 + 0)) - Real.log (2 * (1 + 0)) / 2)) *
        (1 + 1) ^ (-(n : ℝ) / 2) = 2 := by
      calc 2 * Real.exp (-(n : ℝ) *
              ((1 + 0 + t - 1) / 2 - t / (2 * (1 + 0)) - Real.log (2 * (1 + 0)) / 2)) *
            (1 + 1) ^ (-(n : ℝ) / 2)
          = 2 * (Real.exp (-(n : ℝ) *
              ((1 + 0 + t - 1) / 2 - t / (2 * (1 + 0)) - Real.log (2 * (1 + 0)) / 2)) *
            (1 + 1) ^ (-(n : ℝ) / 2)) := by ring
        _ = 2 * 1 := by rw [hexp_val]
        _ = 2 := by ring
    rw [hmul]
    have he4 : 1 ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
    linarith
  · set s₀ : ℝ := 1 + 2 * Q
    have hs₀_gt : 1 < s₀ := by dsimp only [s₀]; linarith
    have ht_eq : 4 * Q * t = r ^ 2 - 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * Q * t)
      dsimp only [r] at *; linarith
    have hf_rewrite :
        (1 + Q + t - r) / 2 - t / (2 * (1 + Q)) - Real.log (2 * (1 + Q)) / 2 +
          Real.log (1 + r) / 2 =
        ((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) + (Real.log (1 + r) - Real.log (1 + s₀)) / 2 -
          (r - s₀) / 2) := by
      have ht_val : t = (r ^ 2 - 1) / (4 * Q) := by
        rw [← ht_eq]; field_simp [hQ_pos.ne']
      rw [ht_val]
      have hlog : 2 * (1 + Q) = 1 + s₀ := by dsimp only [s₀]; ring
      rw [hlog]
      have halg : (1 + Q + (r ^ 2 - 1) / (4 * Q) - r) / 2 -
          ((r ^ 2 - 1) / (4 * Q)) / (2 * (1 + Q)) =
          (r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) - (r - s₀) / 2 := by
        dsimp only [s₀]
        field_simp [hQ_pos.ne', h1Q_pos.ne']
        ring
      linear_combination halg
    have hexp_rewrite :
        Real.exp (-(n : ℝ) * ((1 + Q + t - r) / 2 - t / (2 * (1 + Q)) -
            Real.log (2 * (1 + Q)) / 2)) * (1 + r) ^ (-(n : ℝ) / 2) =
          Real.exp (-(n : ℝ) * (((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
            (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2))) := by
      rw [hpow_exp, ← Real.exp_add]
      congr 1
      linear_combination -(n : ℝ) * hf_rewrite
    have hg_r_nn : 0 ≤ (r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
        (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2 :=
      singleExponentGap_nonneg hQ_pos hr_ge
    have hexp_1 : Real.exp (-(n : ℝ) * ((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
        (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2)) ≤
        Real.exp (-((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
          (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [hn_ge, hg_r_nn])
    have hs₀_factor : (1 + s₀) / Real.sqrt s₀ = 2 * ((1 + Q) / Real.sqrt (1 + 2 * Q)) := by
      dsimp only [s₀]; ring
    calc ((1 + r) / Real.sqrt r) *
          Real.exp (-(n : ℝ) *
            ((1 + Q + t - r) / 2 - t / (2 * (1 + Q)) - Real.log (2 * (1 + Q)) / 2)) *
          (1 + r) ^ (-(n : ℝ) / 2)
        = ((1 + r) / Real.sqrt r) *
            (Real.exp (-(n : ℝ) * ((1 + Q + t - r) / 2 - t / (2 * (1 + Q)) -
              Real.log (2 * (1 + Q)) / 2)) * (1 + r) ^ (-(n : ℝ) / 2)) := by ring
      _ = ((1 + r) / Real.sqrt r) *
            Real.exp (-(n : ℝ) * (((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
              (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2))) := by
          rw [hexp_rewrite]
      _ ≤ Real.exp (1 / 4 : ℝ) * ((1 + s₀) / Real.sqrt s₀) := by
          by_cases hr_le : r ≤ s₀
          · have hratio_mono : (1 + r) / Real.sqrt r ≤ (1 + s₀) / Real.sqrt s₀ := by
              have h1 : ((1 + r) / Real.sqrt r) ^ 2 ≤ ((1 + s₀) / Real.sqrt s₀) ^ 2 := by
                rw [div_pow, div_pow, Real.sq_sqrt hr_pos.le,
                  Real.sq_sqrt (by linarith : 0 ≤ s₀), div_le_div_iff₀ hr_pos (by linarith)]
                have hr_s : 0 ≤ (s₀ - r) * (r * s₀ - 1) :=
                  mul_nonneg (sub_nonneg.mpr hr_le) (by nlinarith [hr_ge, hs₀_gt])
                nlinarith
              have hnn1 : 0 ≤ (1 + r) / Real.sqrt r := by positivity
              have hnn2 : 0 ≤ (1 + s₀) / Real.sqrt s₀ := by positivity
              nlinarith
            have hexp_le1 : Real.exp (-(n : ℝ) * ((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
                (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hg_r_nn)
            have he4 : 1 ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
            calc ((1 + r) / Real.sqrt r) * Real.exp (-(n : ℝ) * ((r ^ 2 - s₀ ^ 2) / (8 * (1 + Q)) +
                    (Real.log (1 + r) - Real.log (1 + s₀)) / 2 - (r - s₀) / 2))
                ≤ ((1 + r) / Real.sqrt r) * 1 :=
                  mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
              _ = (1 + r) / Real.sqrt r := mul_one _
              _ ≤ (1 + s₀) / Real.sqrt s₀ := hratio_mono
              _ ≤ Real.exp (1 / 4 : ℝ) * ((1 + s₀) / Real.sqrt s₀) := by
                  nlinarith [show (0 : ℝ) ≤ (1 + s₀) / Real.sqrt s₀ by positivity]
          · push Not at hr_le
            have hstep1 :=
              mul_le_mul_of_nonneg_left hexp_1 (by positivity : 0 ≤ (1 + r) / Real.sqrt r)
            exact hstep1.trans (singleShell_large_r_tail_le hQ_pos hr_le)
      _ = 2 * Real.exp (1 / 4 : ℝ) * ((1 + Q) / Real.sqrt (1 + 2 * Q)) := by
          rw [hs₀_factor]; ring

/-- Uniform Radon–Nikodym upper bound for `pOutShellWithConst C n Q (‖y‖ ^ 2 / n)` relative to
`blockAwgnRefDensity n 1 Q y` (`\eqref{eq:output_ratio}`, valid for **all** `n ≥ 1`, `Q ≥ 0`). -/
theorem pOutShellWithConst_le_rn_mul_blockAwgnRefDensity {C : ℝ} (hC : 0 ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {Q : ℝ} (hQ : 0 ≤ Q) (y : EuclideanSpace ℝ (Fin n)) :
    pOutShellWithConst C n Q (‖y‖ ^ 2 / (n : ℝ)) ≤
      (C * Real.exp (1 / 4 : ℝ) * ((1 + Q) / Real.sqrt (1 + 2 * Q))) *
        blockAwgnRefDensity n 1 Q y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht : 0 ≤ ‖y‖ ^ 2 / (n : ℝ) := by positivity
  have h1Q : 0 < 1 + Q := by linarith
  set t : ℝ := ‖y‖ ^ 2 / (n : ℝ)
  set r : ℝ := Real.sqrt (1 + 4 * Q * t)
  have href : blockAwgnRefDensity n 1 Q y =
      Real.pi ^ (-(n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (Real.log (2 * (1 + Q)) / 2 + t / (2 * (1 + Q)))) := by
    rw [blockAwgnRefDensity_def]
    simp_rw [awgnRefDensity_def, one_mul, gaussianPDFReal_def]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hcoeff : ((Real.sqrt (2 * Real.pi * ↑(Real.toNNReal (1 + Q))))⁻¹) ^ n =
        Real.pi ^ (-(n : ℝ) / 2) * Real.exp (-(n : ℝ) * (Real.log (2 * (1 + Q)) / 2)) := by
      rw [Real.coe_toNNReal _ h1Q.le]
      have hmul : 2 * Real.pi * (1 + Q) = Real.pi * (2 * (1 + Q)) := by ring
      rw [hmul, Real.sqrt_mul Real.pi_pos.le, mul_inv, mul_pow,
        Real.sqrt_eq_rpow Real.pi, ← Real.rpow_neg Real.pi_pos.le,
        ← Real.rpow_natCast (Real.pi ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul Real.pi_pos.le,
        show (-(1 / 2 : ℝ)) * n = -(n : ℝ) / 2 by ring,
        Real.sqrt_eq_rpow (2 * (1 + Q)), ← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast ((2 * (1 + Q)) ^ (-(1 / 2 : ℝ))) n, ← Real.rpow_mul (by positivity),
        Real.rpow_def_of_pos (by positivity : 0 < 2 * (1 + Q))]
      congr 2; ring
    have hsum : (∑ i : Fin n, -(y i - 0) ^ 2 / (2 * ↑(Real.toNNReal (1 + Q)))) =
        -(n : ℝ) * (t / (2 * (1 + Q))) := by
      rw [Real.coe_toNNReal _ h1Q.le]
      simp_rw [sub_zero, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [← EuclideanSpace.real_norm_sq_eq]
      dsimp only [t]
      field_simp [hn_pos.ne', h1Q.ne']
    rw [hcoeff, hsum, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hmain := singleShell_prefactor_factor_le hn hQ ht
  dsimp only at hmain
  rw [pOutShellWithConst_def, href]
  have hrhs_eq :
      (C * Real.exp (1 / 4 : ℝ) * ((1 + Q) / Real.sqrt (1 + 2 * Q))) *
          (Real.pi ^ (-(n : ℝ) / 2) *
            Real.exp (-(n : ℝ) * (Real.log (2 * (1 + Q)) / 2 + t / (2 * (1 + Q))))) =
        (C / 2) * (2 * Real.exp (1 / 4 : ℝ) * ((1 + Q) / Real.sqrt (1 + 2 * Q))) *
          Real.pi ^ (-(n : ℝ) / 2) *
          Real.exp (-(n : ℝ) * (t / (2 * (1 + Q)) + Real.log (2 * (1 + Q)) / 2)) := by
    rw [add_comm (t / (2 * (1 + Q))) (Real.log (2 * (1 + Q)) / 2)]
    ring
  rw [hrhs_eq]
  have hfactor : Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) =
      Real.exp (-(n : ℝ) * ((1 + Q + t - r) / 2 - t / (2 * (1 + Q)) - Real.log (2 * (1 + Q)) / 2)) *
        Real.exp (-(n : ℝ) * (t / (2 * (1 + Q)) + Real.log (2 * (1 + Q)) / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show (C / 2) * ((1 + r) / Real.sqrt r) * Real.pi ^ (-(n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (1 + Q + t - r) / 2) * (1 + r) ^ (-(n : ℝ) / 2) =
      (C / 2) * (((1 + r) / Real.sqrt r) *
        Real.exp (-(n : ℝ) * ((1 + Q + t - r) / 2 - t / (2 * (1 + Q)) -
          Real.log (2 * (1 + Q)) / 2)) * (1 + r) ^ (-(n : ℝ) / 2)) *
        Real.pi ^ (-(n : ℝ) / 2) *
        Real.exp (-(n : ℝ) * (t / (2 * (1 + Q)) + Real.log (2 * (1 + Q)) / 2)) by
      rw [hfactor]; ring]
  gcongr

/-- Uniform non-asymptotic single-shell Radon–Nikodym upper bound for all `1 ≤ n`, `0 < g`,
`0 ≤ P` with the Molavian-Jazi–Laneman constant `shellOutConstant = 27 * √(π / 8)`
(`12 * exp(1/4) < shellOutConstant`). -/
theorem shellOutputDensity_le_rn_mul_blockAwgnRefDensity {n : ℕ} (hn : 1 ≤ n) {g P : ℝ}
    (hg : 0 < g) (hP : 0 ≤ P) (y : EuclideanSpace ℝ (Fin n)) :
    shellOutputDensity n g P y ≤
      (shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P)))) *
        blockAwgnRefDensity n g P y := by
  have h1 : shellOutputDensity n g P y ≤
      pOutShellWithConst 12 n (g * P) (‖y‖ ^ 2 / (n : ℝ)) :=
    shellOutputDensity_le_pOutShellWithConst hn hg hP y
  have h2 := pOutShellWithConst_le_rn_mul_blockAwgnRefDensity (C := 12) (by norm_num)
    hn (mul_nonneg hg.le hP) y
  have href : blockAwgnRefDensity n 1 (g * P) y = blockAwgnRefDensity n g P y := by
    simp [blockAwgnRefDensity_def, awgnRefDensity_def]
  rw [href] at h2
  have hconst : (12 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ shellOutConstant := exp_one_fourth_bound.le
  have hratio_nn : 0 ≤ (1 + g * P) / Real.sqrt (1 + 2 * (g * P)) := by positivity
  have href_nn : 0 ≤ blockAwgnRefDensity n g P y := by
    rw [blockAwgnRefDensity_def]
    exact Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
  calc shellOutputDensity n g P y
      ≤ pOutShellWithConst 12 n (g * P) (‖y‖ ^ 2 / (n : ℝ)) := h1
    _ ≤ ((12 : ℝ) * Real.exp (1 / 4 : ℝ) *
          ((1 + g * P) / Real.sqrt (1 + 2 * (g * P)))) * blockAwgnRefDensity n g P y := h2
    _ ≤ (shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P)))) *
          blockAwgnRefDensity n g P y := by gcongr

/-- **Lemma 2** (, `main.tex:527–532`): for all
`1 ≤ n₂ ≤ n₁`, `0 < g`, and `0 ≤ P`, the composite-shell AWGN output density is uniformly bounded
everywhere by $(729 \pi / 8) \frac{(1 + g\mathsf{P})^2}{1 + 2 g \mathsf{P}}$ times the i.i.d.
Gaussian reference density `blockAwgnRefDensity n₁ g P y`. -/
theorem composite_shell_rn_bound {n₂ n₁ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁) {g P : ℝ}
    (hg : 0 < g) (hP : 0 ≤ P) (y : EuclideanSpace ℝ (Fin n₁)) :
    compositeShellOutputDensity n₂ n₁ hn g P y ≤
      ((729 * Real.pi / 8) * ((1 + g * P) ^ 2 / (1 + 2 * (g * P)))) *
        blockAwgnRefDensity n₁ g P y := by
  have hc_sq : shellOutConstant ^ 2 = 729 * Real.pi / 8 := by
    rw [shellOutConstant_def, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hQ_pos : 0 < 1 + 2 * (g * P) := by positivity
  have hsq_ratio : ((1 + g * P) / Real.sqrt (1 + 2 * (g * P))) ^ 2 =
      (1 + g * P) ^ 2 / (1 + 2 * (g * P)) := by
    rw [div_pow, Real.sq_sqrt hQ_pos.le]
  have href_eq : blockAwgnRefDensity n₁ g P y =
      blockAwgnRefDensity n₂ g P (prefixVec hn y) *
        blockAwgnRefDensity (n₁ - n₂) g P (suffixVec hn y) := by
    let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    rw [blockAwgnRefDensity_def, blockAwgnRefDensity_def, blockAwgnRefDensity_def,
      ← Fintype.prod_equiv fEquiv (fun u ↦ awgnRefDensity g P (y (fEquiv u)))
        (fun i ↦ awgnRefDensity g P (y i)) (fun _ ↦ rfl),
      Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      (Finset.prod_congr rfl fun k _ ↦ ?_)
    · have hj : fEquiv (Sum.inl j) = Fin.castLE hn j := Fin.ext (by simp [fEquiv])
      rw [hj, prefixVec_apply]
    · have hk : fEquiv (Sum.inr k) = ⟨n₂ + k.1, by omega⟩ := Fin.ext (by simp [fEquiv])
      have hsuf : suffixVec hn y k = y ⟨n₂ + k.1, by omega⟩ := rfl
      rw [hk, hsuf]
  have hsc_nn : 0 ≤ shellOutConstant := by
    have := twelve_le_shellOutConstant; linarith
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [compositeShellOutputDensity_eq_self hn₂ hg.le y]
    have h1 := shellOutputDensity_le_rn_mul_blockAwgnRefDensity hn₂ hg hP y
    have hK_ge1 : 1 ≤ shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P))) := by
      have hsc : 1 ≤ shellOutConstant := by
        have := twelve_le_shellOutConstant; linarith
      have hratio : 1 ≤ (1 + g * P) / Real.sqrt (1 + 2 * (g * P)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hQ_pos), one_mul,
          ← Real.sqrt_sq (by positivity : 0 ≤ 1 + g * P)]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hg.le hP])
      exact one_le_mul_of_one_le_of_one_le hsc hratio
    have hsq_le : shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P))) ≤
        (729 * Real.pi / 8) * ((1 + g * P) ^ 2 / (1 + 2 * (g * P))) := by
      rw [← hc_sq, ← hsq_ratio, ← mul_pow]
      exact le_self_pow₀ hK_ge1 (by norm_num)
    have href_nn : 0 ≤ blockAwgnRefDensity n₂ g P y := by
      rw [blockAwgnRefDensity_def]
      exact Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
    exact h1.trans (mul_le_mul_of_nonneg_right hsq_le href_nn)
  · have hsuf_pos : 1 ≤ n₁ - n₂ := Nat.sub_pos_of_lt hlt
    rw [compositeShellOutputDensity_eq_mul hn₂ hlt hg.le y, href_eq]
    have h1 := shellOutputDensity_le_rn_mul_blockAwgnRefDensity hn₂ hg hP (prefixVec hn y)
    have h2 := shellOutputDensity_le_rn_mul_blockAwgnRefDensity hsuf_pos hg hP (suffixVec hn y)
    have h2_nn : 0 ≤ shellOutputDensity (n₁ - n₂) g P (suffixVec hn y) :=
      shellOutputDensity_nonneg _ _ _ _
    have hK_nn : 0 ≤ shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P))) *
        blockAwgnRefDensity n₂ g P (prefixVec hn y) := by
      have href1 : 0 ≤ blockAwgnRefDensity n₂ g P (prefixVec hn y) := by
        rw [blockAwgnRefDensity_def]
        exact Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
      exact mul_nonneg (mul_nonneg hsc_nn (by positivity)) href1
    have hm := mul_le_mul h1 h2 h2_nn hK_nn
    have hrhs :
        (shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P))) *
            blockAwgnRefDensity n₂ g P (prefixVec hn y)) *
          (shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P))) *
            blockAwgnRefDensity (n₁ - n₂) g P (suffixVec hn y)) =
          ((729 * Real.pi / 8) * ((1 + g * P) ^ 2 / (1 + 2 * (g * P)))) *
            (blockAwgnRefDensity n₂ g P (prefixVec hn y) *
              blockAwgnRefDensity (n₁ - n₂) g P (suffixVec hn y)) := by
      rw [← hc_sq, ← hsq_ratio]
      ring
    exact hm.trans_eq hrhs

/-- **Concatenated `m`-shell Radon–Nikodym bound** (`main.tex:270–274`):
if a block vector `y : Fin m → ...` decomposes across `m` independent shell blocks of positive
lengths `len k ≥ 1`, the product output density is uniformly bounded by
$\mathsf{K}^m \prod_{k=0}^{m-1} Q_{Y^{\mathrm{len}(k)}}$ where
$\mathsf{K} = 27\sqrt{\pi/8}\frac{1 + g\mathsf{P}}{\sqrt{1 + 2g\mathsf{P}}}$. -/
theorem multiShell_rn_bound {m : ℕ} (len : Fin m → ℕ) (hlen : ∀ k, 1 ≤ len k)
    {g P : ℝ} (hg : 0 < g) (hP : 0 ≤ P) (y : ∀ k, EuclideanSpace ℝ (Fin (len k))) :
    (∏ k : Fin m, shellOutputDensity (len k) g P (y k)) ≤
      (shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P)))) ^ m *
        ∏ k : Fin m, blockAwgnRefDensity (len k) g P (y k) := by
  have hprod : (∏ k : Fin m, shellOutputDensity (len k) g P (y k)) ≤
      ∏ k : Fin m, (shellOutConstant * ((1 + g * P) / Real.sqrt (1 + 2 * (g * P)))) *
        blockAwgnRefDensity (len k) g P (y k) := by
    refine Finset.prod_le_prod₀
      (fun k _ ↦ shellOutputDensity_nonneg (len k) g P (y k))
      fun k _ ↦ shellOutputDensity_le_rn_mul_blockAwgnRefDensity (hlen k) hg hP (y k)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  exact hprod

/-! ### Explicit minimization of `f(P, t₁, t₂, p)` and asymptotic prefactor analysis -/

/-- The composite-shell output density prefactor
$\mathsf{K}_1(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}) = \frac{c^2}{4}
\frac{1 + \sqrt{1 + 4\mathsf{P}t_{\mathrm{I}}}}{\sqrt[4]{1 + 4\mathsf{P}t_{\mathrm{I}}}}
\frac{1 + \sqrt{1 + 4\mathsf{P}t_{\mathrm{II}}}}{\sqrt[4]{1 + 4\mathsf{P}t_{\mathrm{II}}}}$
(`main.tex:699–702`). -/
@[expose] def compositeShellPrefactor (P t₁ t₂ : ℝ) : ℝ :=
  (shellOutConstant ^ 2 / 4) *
    ((1 + Real.sqrt (1 + 4 * P * t₁)) / Real.sqrt (Real.sqrt (1 + 4 * P * t₁))) *
    ((1 + Real.sqrt (1 + 4 * P * t₂)) / Real.sqrt (Real.sqrt (1 + 4 * P * t₂)))

/-- Defining formula for `compositeShellPrefactor`. -/
theorem compositeShellPrefactor_def (P t₁ t₂ : ℝ) :
    compositeShellPrefactor P t₁ t₂ =
      (shellOutConstant ^ 2 / 4) *
        ((1 + Real.sqrt (1 + 4 * P * t₁)) / Real.sqrt (Real.sqrt (1 + 4 * P * t₁))) *
        ((1 + Real.sqrt (1 + 4 * P * t₂)) / Real.sqrt (Real.sqrt (1 + 4 * P * t₂))) := rfl

/-- Evaluation of `compositeShellPrefactor` at `t₁ = t₂ = 1 + P` yields
$c^2 \frac{(1 + \mathsf{P})^2}{1 + 2\mathsf{P}}$ (`main.tex:753–755`). -/
theorem compositeShellPrefactor_at_one_add {P : ℝ} (hP : 0 ≤ P) :
    compositeShellPrefactor P (1 + P) (1 + P) =
      (729 * Real.pi / 8) * ((1 + P) ^ 2 / (1 + 2 * P)) := by
  have h14 : 1 + 4 * P * (1 + P) = (1 + 2 * P) ^ 2 := by ring
  have hsq : Real.sqrt (1 + 4 * P * (1 + P)) = 1 + 2 * P := by
    rw [h14, Real.sqrt_sq (by linarith)]
  have hc_sq : shellOutConstant ^ 2 = 729 * Real.pi / 8 := by
    rw [shellOutConstant_def, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hQ_pos : 0 < 1 + 2 * P := by linarith
  rw [compositeShellPrefactor_def, hsq, hc_sq]
  field_simp [(Real.sqrt_pos.mpr hQ_pos).ne']
  rw [show Real.sqrt (1 + 2 * P) ^ 2 = 1 + 2 * P from Real.sq_sqrt hQ_pos.le]
  ring

/-- The composite-shell divergence exponent $f(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}, p)$
from `\eqref{eq:exponent_function_rn}` (`main.tex:727–734`). -/
@[expose] def rnExponentF (P t₁ t₂ p : ℝ) : ℝ :=
  (1 + P) - Real.log (2 * (1 + P)) + ((p * t₁ + (1 - p) * t₂) * P) / (1 + P) -
    p * Real.sqrt (1 + 4 * P * t₁) - (1 - p) * Real.sqrt (1 + 4 * P * t₂) +
    p * Real.log (1 + Real.sqrt (1 + 4 * P * t₁)) +
    (1 - p) * Real.log (1 + Real.sqrt (1 + 4 * P * t₂))

/-- Defining formula for `rnExponentF`. -/
theorem rnExponentF_def (P t₁ t₂ p : ℝ) :
    rnExponentF P t₁ t₂ p =
      (1 + P) - Real.log (2 * (1 + P)) + ((p * t₁ + (1 - p) * t₂) * P) / (1 + P) -
        p * Real.sqrt (1 + 4 * P * t₁) - (1 - p) * Real.sqrt (1 + 4 * P * t₂) +
        p * Real.log (1 + Real.sqrt (1 + 4 * P * t₁)) +
        (1 - p) * Real.log (1 + Real.sqrt (1 + 4 * P * t₂)) := rfl

/-- At `t₁ = t₂ = 1 + P`, `rnExponentF P (1 + P) (1 + P) p = 0` (`main.tex:748`). -/
theorem rnExponentF_at_one_add {P : ℝ} (hP : 0 ≤ P) (p : ℝ) :
    rnExponentF P (1 + P) (1 + P) p = 0 := by
  have hsq : Real.sqrt (1 + 4 * P * (1 + P)) = 1 + 2 * P := by
    rw [show 1 + 4 * P * (1 + P) = (1 + 2 * P) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h1Q : 1 + P ≠ 0 := by linarith
  rw [rnExponentF_def, hsq]
  have hlog : 1 + (1 + 2 * P) = 2 * (1 + P) := by ring
  rw [hlog]
  field_simp [h1Q]
  ring

private lemma rnSingleExponentF_nonneg {P t : ℝ} (hP : 0 ≤ P) (ht : 0 ≤ t) :
    0 ≤ (1 + P) - Real.log (2 * (1 + P)) + t * P / (1 + P) -
      Real.sqrt (1 + 4 * P * t) + Real.log (1 + Real.sqrt (1 + 4 * P * t)) := by
  have h1Q : 0 < 1 + P := by linarith
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · simp only [add_zero, mul_one, mul_zero, zero_div]
    norm_num
  · set r : ℝ := Real.sqrt (1 + 4 * P * t)
    set s₀ : ℝ := 1 + 2 * P
    have hr_ge : 1 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
    have ht_eq : 4 * P * t = r ^ 2 - 1 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * P * t)
      dsimp only [r] at *; linarith
    have ht_val : t = (r ^ 2 - 1) / (4 * P) := by
      rw [← ht_eq]; field_simp [hP_pos.ne']
    have heq : (1 + P) - Real.log (2 * (1 + P)) + t * P / (1 + P) -
        r + Real.log (1 + r) =
        2 * ((r ^ 2 - s₀ ^ 2) / (8 * (1 + P)) + (Real.log (1 + r) - Real.log (1 + s₀)) / 2 -
          (r - s₀) / 2) := by
      rw [ht_val]
      have hlog : 2 * (1 + P) = 1 + s₀ := by dsimp only [s₀]; ring
      rw [hlog]
      have halg : (1 + P) + ((r ^ 2 - 1) / (4 * P)) * P / (1 + P) - r =
          2 * ((r ^ 2 - s₀ ^ 2) / (8 * (1 + P)) - (r - s₀) / 2) := by
        dsimp only [s₀]
        field_simp [hP_pos.ne', h1Q.ne']
        ring
      linear_combination halg
    rw [heq]
    exact mul_nonneg zero_le_two (singleExponentGap_nonneg hP_pos hr_ge)

/-- Global nonnegativity of `rnExponentF P t₁ t₂ p` for all `P ≥ 0`, `t₁, t₂ ≥ 0`, and
`p ∈ [0, 1]`, confirming that `t₁ = t₂ = 1 + P` is a global minimizer (`main.tex:735–748`). -/
theorem rnExponentF_nonneg {P t₁ t₂ p : ℝ} (hP : 0 ≤ P) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 ≤ rnExponentF P t₁ t₂ p := by
  set φ : ℝ → ℝ := fun t ↦
    (1 + P) - Real.log (2 * (1 + P)) + t * P / (1 + P) -
      Real.sqrt (1 + 4 * P * t) + Real.log (1 + Real.sqrt (1 + 4 * P * t))
  have hlin : rnExponentF P t₁ t₂ p = p * φ t₁ + (1 - p) * φ t₂ := by
    rw [rnExponentF_def]
    dsimp only [φ]
    ring
  rw [hlin]
  exact add_nonneg (mul_nonneg hp₀ (rnSingleExponentF_nonneg hP ht₁))
    (mul_nonneg (sub_nonneg.mpr hp₁) (rnSingleExponentF_nonneg hP ht₂))

/-- The composite-shell density ratio upper envelope from `\eqref{eq:output_ratio}`
(`main.tex:720`):
$\mathsf{K}_1(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}})
\exp\!\bigl(-\frac{n_1}{2} f(\mathsf{P}, t_{\mathrm{I}}, t_{\mathrm{II}}, p)\bigr)$. -/
@[expose] def compositeRnApprox (n₁ : ℕ) (P t₁ t₂ p : ℝ) : ℝ :=
  compositeShellPrefactor P t₁ t₂ * Real.exp (-(n₁ : ℝ) / 2 * rnExponentF P t₁ t₂ p)

/-- Counterexample for `main.tex:750–755`: for **every** blocklength `n₁ : ℕ`, `P > 0`, and
`p : ℝ` (including `n₁ ≥ 1` and `p ∈ (0, 1]`), there exists a perturbation `t₁ > 0` (in fact
`t₁ > 1 + P`) where the right-hand side of `\eqref{eq:output_ratio}`
(`compositeRnApprox n₁ P t₁ (1 + P) p`) strictly exceeds the claimed bound
`(729 * π / 8) * (1 + P) ^ 2 / (1 + 2 * P)` evaluated at `t₁ = t₂ = 1 + P`. -/
theorem compositeRnApprox_gt_rnConstComposite (n₁ : ℕ) {P p : ℝ} (hP : 0 < P) :
    ∃ t₁ : ℝ, 0 < t₁ ∧
      (729 * Real.pi / 8) * ((1 + P) ^ 2 / (1 + 2 * P)) <
        compositeRnApprox n₁ P t₁ (1 + P) p := by
  let ψ : ℝ → ℝ := fun t ↦ compositeRnApprox n₁ P t (1 + P) p
  let A : ℝ := (shellOutConstant ^ 2 / 4) *
    ((1 + Real.sqrt (1 + 4 * P * (1 + P))) / Real.sqrt (Real.sqrt (1 + 4 * P * (1 + P))))
  have h14_eq : 1 + 4 * P * (1 + P) = (1 + 2 * P) ^ 2 := by ring
  have h14_pos : 0 < 1 + 4 * P * (1 + P) := by positivity
  have hsc_pos : 0 < shellOutConstant := by
    have := twelve_le_shellOutConstant; linarith
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hψ_at : ψ (1 + P) = (729 * Real.pi / 8) * ((1 + P) ^ 2 / (1 + 2 * P)) := by
    dsimp only [ψ, compositeRnApprox]
    rw [rnExponentF_at_one_add hP.le p, mul_zero, Real.exp_zero, mul_one,
      compositeShellPrefactor_at_one_add hP.le]
  let K_part : ℝ → ℝ := fun t ↦
    (1 + Real.sqrt (1 + 4 * P * t)) / Real.sqrt (Real.sqrt (1 + 4 * P * t))
  let F_part : ℝ → ℝ := fun t ↦ Real.exp (-(n₁ : ℝ) / 2 * rnExponentF P t (1 + P) p)
  have hψ_eq : ψ = fun t ↦ A * K_part t * F_part t := by
    ext t
    dsimp only [ψ, compositeRnApprox, compositeShellPrefactor, A, K_part, F_part]
    ring
  set r₀ : ℝ := 1 + 2 * P
  have hr₀_gt : 1 < r₀ := by dsimp only [r₀]; linarith
  have hr_at : Real.sqrt (1 + 4 * P * (1 + P)) = r₀ := by
    rw [h14_eq, Real.sqrt_sq (by linarith)]
  have hsqrt_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 4 * P * t))
      ((2 * P) / r₀) (1 + P) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 4 * P * t) (4 * P) (1 + P) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * P * t) (4 * P) (1 + P) := by
        simpa using (hasDerivAt_id (1 + P)).const_mul (4 * P)
      simpa using h1.const_add 1
    have hsq := (Real.hasDerivAt_sqrt h14_pos.ne').comp (1 + P) hlin
    refine hsq.congr_deriv ?_
    rw [hr_at]
    field_simp [hr₀_gt.ne']
    ring
  have hK_deriv : HasDerivAt K_part
      (((r₀ - 1) / (2 * r₀ * Real.sqrt r₀)) * ((2 * P) / r₀)) (1 + P) := by
    have hq : HasDerivAt (fun r : ℝ ↦ (1 + r) / Real.sqrt r)
        ((r₀ - 1) / (2 * r₀ * Real.sqrt r₀)) r₀ := by
      have h1r : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 r₀ := (hasDerivAt_id r₀).const_add 1
      have hsr : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r₀)) r₀ :=
        Real.hasDerivAt_sqrt (by linarith)
      refine (h1r.div hsr (Real.sqrt_pos.mpr (by linarith)).ne').congr_deriv ?_
      have hss : Real.sqrt r₀ ^ 2 = r₀ := Real.sq_sqrt (by linarith)
      field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < r₀)).ne']
      rw [hss]; ring
    have hq' : HasDerivAt (fun r : ℝ ↦ (1 + r) / Real.sqrt r)
        ((r₀ - 1) / (2 * r₀ * Real.sqrt r₀)) (Real.sqrt (1 + 4 * P * (1 + P))) :=
      hr_at.symm ▸ hq
    exact hq'.comp (1 + P) hsqrt_deriv
  have hF_deriv : HasDerivAt F_part 0 (1 + P) := by
    have h1Q : 0 < 1 + P := by linarith
    have hf_d : HasDerivAt (fun t : ℝ ↦ rnExponentF P t (1 + P) p) 0 (1 + P) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ ((p * t + (1 - p) * (1 + P)) * P) / (1 + P))
          (p * P / (1 + P)) (1 + P) := by
        have h1 : HasDerivAt (fun t : ℝ ↦ p * t + (1 - p) * (1 + P)) p (1 + P) := by
          simpa using ((hasDerivAt_id (1 + P)).const_mul p).add_const ((1 - p) * (1 + P))
        refine ((h1.mul_const P).div_const (1 + P)).congr_deriv ?_
        ring
      have hlog : HasDerivAt (fun t : ℝ ↦ p * Real.log (1 + Real.sqrt (1 + 4 * P * t)))
          (p * (((2 * P) / r₀) / (1 + r₀))) (1 + P) := by
        have h1u : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (1 + 4 * P * t))
            ((2 * P) / r₀) (1 + P) := by
          simpa using hsqrt_deriv.const_add 1
        have hl := ((Real.hasDerivAt_log (by rw [hr_at]; positivity)).comp (1 + P) h1u).const_mul p
        refine hl.congr_deriv ?_
        rw [hr_at]; ring
      let c₀ : ℝ := (1 + P) - Real.log (2 * (1 + P)) - (1 - p) * Real.sqrt (1 + 4 * P * (1 + P)) +
        (1 - p) * Real.log (1 + Real.sqrt (1 + 4 * P * (1 + P)))
      have heq_f : (fun t : ℝ ↦ rnExponentF P t (1 + P) p) = fun t ↦
          c₀ + ((p * t + (1 - p) * (1 + P)) * P) / (1 + P) -
            p * Real.sqrt (1 + 4 * P * t) +
            p * Real.log (1 + Real.sqrt (1 + 4 * P * t)) := by
        ext t; rw [rnExponentF_def]; dsimp only [c₀]; ring
      rw [heq_f]
      have hd_all := (((hlin.const_add c₀).sub (hsqrt_deriv.const_mul p)).add hlog)
      refine hd_all.congr_deriv ?_
      dsimp only [r₀]
      field_simp [h1Q.ne']
      ring
    have hmul_d : HasDerivAt (fun t : ℝ ↦ -(n₁ : ℝ) / 2 * rnExponentF P t (1 + P) p) 0 (1 + P) := by
      simpa using hf_d.const_mul (-(n₁ : ℝ) / 2)
    have hexp_d : HasDerivAt F_part (Real.exp (-(n₁ : ℝ) / 2 * rnExponentF P (1 + P) (1 + P) p) * 0)
        (1 + P) :=
      (Real.hasDerivAt_exp _).comp (1 + P) hmul_d
    simpa only [mul_zero] using hexp_d
  have hψ_deriv : HasDerivAt ψ
      (A * ((r₀ - 1) / (2 * r₀ * Real.sqrt r₀)) * ((2 * P) / r₀) * F_part (1 + P)) (1 + P) := by
    rw [hψ_eq]
    have h1 := ((hK_deriv.const_mul A).mul hF_deriv)
    have h1' : HasDerivAt (fun t : ℝ ↦ A * K_part t * F_part t)
        (A * ((r₀ - 1) / (2 * r₀ * Real.sqrt r₀)) * ((2 * P) / r₀) * F_part (1 + P)) (1 + P) := by
      convert h1 using 1
      ring
    exact h1'
  have hF_at : F_part (1 + P) = 1 := by
    dsimp only [F_part]
    rw [rnExponentF_at_one_add hP.le p, mul_zero, Real.exp_zero]
  have hderiv_pos :
      0 < A * ((r₀ - 1) / (2 * r₀ * Real.sqrt r₀)) * ((2 * P) / r₀) * F_part (1 + P) := by
    rw [hF_at, mul_one]
    have hr_sub : 0 < r₀ - 1 := by dsimp only [r₀]; linarith
    positivity
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_deriv)
  have hev_pos := hlim.eventually (Ioi_mem_nhds hderiv_pos)
  rw [eventually_nhdsWithin_iff] at hev_pos
  rcases Metric.mem_nhds_iff.mp hev_pos with ⟨δ, hδ_pos, hδ_sub⟩
  refine ⟨(1 + P) + δ / 2, by linarith, ?_⟩
  have hne : (δ / 2 : ℝ) ≠ 0 := (half_pos hδ_pos).ne'
  have hmem : (δ / 2 : ℝ) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hδ_pos).le]
    linarith
  have hpos := hδ_sub hmem (Set.mem_compl_singleton_iff.mpr hne)
  have hslope_pos : 0 < (ψ (1 + P + δ / 2) - ψ (1 + P)) / (δ / 2) := by
    simpa [slope_def_field, add_sub_cancel_left, div_eq_inv_mul] using hpos
  have hlt : ψ (1 + P) < ψ (1 + P + δ / 2) := by
    have := mul_pos hslope_pos (half_pos hδ_pos)
    rw [div_mul_cancel₀ _ hne] at this
    linarith
  rw [← hψ_at]
  exact hlt

end Papers.arxiv_2202_02110
