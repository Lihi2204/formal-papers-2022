module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.CauchyProblem
public import Papers.arxiv_2212_11072.RiccatiBlowUp
public import Papers.arxiv_2212_11072.InviscidRiccati

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Theorem 1.1, Remark 1.3, Optimality, and Joint Witnesses (`arXiv:2212.11072v2`)

Global finite-lifespan bounds, `limsup = ⊤` blow-up of `eulerTotalNormAt`, uniform exterior
Riccati/bootstrap and pressure-derivative bounds on `[0, T*)`, exterior derivative `limsup = ⊤`
theorems under bounded interior norms, Remark 1.3 global lifespan bounds, inviscid $\gamma = 3$
optimality lower bound, and concrete joint witnesses for `arXiv:2212.11072v2`. (The complete `v2`
Theorem 1.1 two-sided lifespan and global spatial-derivative `limsup = ⊤` under $a \ge 0$ live in
`GlobalExistence.lean`.)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`), lines 141–212
and 1417–1492 (`\eqref{t*}`, Theorem \ref{main5}, Remark 1.3, and §1.4).

## Formalization notes

- Remark 1.3 (`main.tex` `v2` lines 187–203) reverses the compressive inequality and denominator
  signs; we formalize the repaired `< -K*` and `C / (-slope - K*)` formulation. (In `v2`, the
  author removed the `v1` exterior-domain `limsup = ∞` localization from Theorem 1.1 and proved
  global spatial-derivative blow-up under $a \ge 0$; see `GlobalExistence.lean`.)
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-! ### 1. Auxiliary Perturbation, Continuation, and Exterior Norm Lemmas -/

section Helpers

private lemma isBoundedC1Real_zero : IsBoundedC1Real (0 : ℝ → ℝ) :=
  isBoundedC1Real_iff.mpr ⟨contDiff_const, 0, le_rfl, fun _ ↦ by simp⟩

private lemma isBoundedC1Real_perturbedInitU (ε : ℝ) {φ : ℝ → ℝ} (hφ : IsBoundedC1Real φ) :
    IsBoundedC1Real (perturbedInitU ε φ) := by
  obtain ⟨hcd, M, _, hM⟩ := isBoundedC1Real_iff.mp hφ
  have heq : perturbedInitU ε φ = fun x ↦ 1 + ε * φ x := funext (perturbedInitU_def ε φ)
  refine isBoundedC1Real_iff.mpr ⟨heq ▸ contDiff_const.add (contDiff_const.mul hcd),
    1 + |ε| * M, by positivity, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [perturbedInitU_def]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM x).1 (abs_nonneg _))
  · have hd : HasDerivAt (perturbedInitU ε φ) (ε * deriv φ x) x :=
      heq ▸ ((hφ.differentiable x).hasDerivAt.const_mul ε).const_add 1
    rw [hd.deriv, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hM x).2 (abs_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)

private lemma isBoundedC1Real_perturbedInitV (ε : ℝ) {ψ : ℝ → ℝ} (hψ : IsBoundedC1Real ψ) :
    IsBoundedC1Real (perturbedInitV ε ψ) := by
  obtain ⟨hcd, M, _, hM⟩ := isBoundedC1Real_iff.mp hψ
  have heq : perturbedInitV ε ψ = fun x ↦ ε * ψ x := funext (perturbedInitV_def ε ψ)
  refine isBoundedC1Real_iff.mpr ⟨heq ▸ contDiff_const.mul hcd, |ε| * M, by positivity,
    fun x ↦ ⟨?_, ?_⟩⟩
  · rw [perturbedInitV_def, abs_mul]; exact mul_le_mul_of_nonneg_left (hM x).1 (abs_nonneg _)
  · have hd : HasDerivAt (perturbedInitV ε ψ) (ε * deriv ψ x) x :=
      heq ▸ (hψ.differentiable x).hasDerivAt.const_mul ε
    rw [hd.deriv, abs_mul]; exact mul_le_mul_of_nonneg_left (hM x).2 (abs_nonneg _)

private lemma bootstrapEps0_le_initPerturbEps0 {γ Ca m₁ m₂ : ℝ} (hγ : 1 < γ) (hCa : 0 ≤ Ca)
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    bootstrapEps0 γ Ca m₁ m₂ ≤ initPerturbEps0 γ m₁ m₂ := by
  rw [bootstrapEps0_def, initPerturbEps0_def]
  have hC_ge1 := one_le_riemannBoundConst γ hCa
  have hI_pos := initRiemannConst_pos γ h₁ h₂
  exact min_le_min_left _
    (div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le hI_pos (by nlinarith))

private lemma perturbedInitU_pos_of_le_bootstrapEps0 {γ Ca ε : ℝ} {φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (hCa : 0 ≤ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ)) (x : ℝ) :
    0 < perturbedInitU ε φ x :=
  lt_of_lt_of_le (by norm_num) (perturbedInitU_bounds_of_le_initPerturbEps0 hγ hφ hψ hε0
    (hε.trans (bootstrapEps0_le_initPerturbEps0 hγ hCa
      (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ))) x).1

private lemma eulerMaxLifespan_pos_perturbedInit {γ Ca ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ)) :
    0 < eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) :=
  eulerMaxLifespan_pos hγ ha.boundedC1HalfSpace (isBoundedC1Real_perturbedInitU ε hφ)
    (isBoundedC1Real_perturbedInitV ε hψ) ⟨1 / 2, by norm_num, fun x ↦
      (perturbedInitU_bounds_of_le_initPerturbEps0 hγ hφ hψ hε0
        (hε.trans (bootstrapEps0_le_initPerturbEps0 hγ ha.ca_nonneg
          (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ))) x).1⟩

private lemma isSeparatedSol_perturbedInit_at {γ Ca ε t : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hfin : eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤)
    (ht : t ∈ Ico 0 (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal) :
    IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t
      (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ))
      (eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)) :=
  (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha.boundedC1HalfSpace
    (perturbedInitU_pos_of_le_bootstrapEps0 hγ ha.ca_nonneg hφ hψ hε0 hε) ht.1
    ((lt_toReal_eulerMaxLifespan_iff
      (eulerMaxLifespan_pos_perturbedInit hγ ha hφ hψ hε0 hε) hfin t).mp ht.2)).1

private lemma eulerTotalNormAt_le_exterior_add_compl (γ : ℝ) (S : Set ℝ) (u v : ℝ → ℝ → ℝ)
    (t : ℝ) :
    eulerTotalNormAt γ u v t ≤
      (eulerDerivNormAt S u v t + linfENNNormOn S (fun x ↦ deriv (lagrangianPressure γ) (u t x))) +
      (eulerDerivNormAt Sᶜ u v t +
        linfENNNormOn Sᶜ (fun x ↦ deriv (lagrangianPressure γ) (u t x))) := by
  have hp (f g : ℝ → ℝ) :
      pairLinfENNNormOn univ f g ≤ pairLinfENNNormOn S f g + pairLinfENNNormOn Sᶜ f g :=
    pairLinfENNNormOn_le_iff.mpr fun x _ ↦ by
      by_cases hx : x ∈ S
      · exact (le_pairLinfENNNormOn f g hx).trans le_self_add
      · exact (le_pairLinfENNNormOn f g hx).trans le_add_self
  have hl (f : ℝ → ℝ) : linfENNNormOn univ f ≤ linfENNNormOn S f + linfENNNormOn Sᶜ f :=
    linfENNNormOn_le_iff.mpr fun x _ ↦ by
      by_cases hx : x ∈ S
      · exact (le_linfENNNormOn f hx).trans le_self_add
      · exact (le_linfENNNormOn f hx).trans le_add_self
  rw [eulerTotalNormAt_def, eulerDerivNormAt_def, eulerDerivNormAt_def, eulerDerivNormAt_def]
  calc _ ≤ _ := add_le_add (add_le_add (hp _ _) (hp _ _)) (hl _)
    _ = _ := by ac_rfl

private lemma exists_eventually_le_of_limsup_lt_top {f : ℝ → ℝ≥0∞} {T : ℝ}
    (hlt : Filter.limsup f (𝓝[<] T) < ⊤) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ t in 𝓝[<] T, f t ≤ B := by
  by_contra hno
  have hsub : {b : ℝ≥0∞ | ∀ᶠ t in 𝓝[<] T, f t ≤ b} ⊆ {⊤} :=
    fun b hb ↦ by_contra fun hb_ne ↦ hno ⟨b, lt_top_iff_ne_top.mpr hb_ne, hb⟩
  exact (hlt.trans_le (by rw [Filter.limsup_eq]; exact le_sInf fun b hb ↦ by rw [hsub hb])).false

private lemma exterior_limsup_eq_top_of_bounds {γ : ℝ} {u v : ℝ → ℝ → ℝ} {Tstar : ℝ}
    {D : ℝ → Set ℝ} (hT_pos : 0 < Tstar)
    (htot : Filter.limsup (eulerTotalNormAt γ u v) (𝓝[<] Tstar) = ⊤)
    (hpres : ∀ t ∈ Ico 0 Tstar, ∀ x ∈ D t,
      |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1))
    (hint : ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ t in 𝓝[<] Tstar,
      eulerDerivNormAt (D t)ᶜ u v t +
        linfENNNormOn (D t)ᶜ (fun x ↦ deriv (lagrangianPressure γ) (u t x)) ≤ B) :
    Filter.limsup (fun t ↦ eulerDerivNormAt (D t) u v t) (𝓝[<] Tstar) = ⊤ := by
  by_contra hne
  obtain ⟨A, hA_top, hA_ev⟩ := exists_eventually_le_of_limsup_lt_top (lt_top_iff_ne_top.mpr hne)
  obtain ⟨B, hB_top, hB_ev⟩ := hint
  have htot_ev : ∀ᶠ t in 𝓝[<] Tstar,
      eulerTotalNormAt γ u v t ≤ A + ENNReal.ofReal ((2 : ℝ) ^ (γ + 1)) + B := by
    filter_upwards [hA_ev, hB_ev,
      mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0, hT_pos, Ioo_subset_Ico_self⟩] with t htA htB htIco
    exact (eulerTotalNormAt_le_exterior_add_compl γ (D t) u v t).trans (add_le_add (add_le_add htA
      (linfENNNormOn_le_iff.mpr fun x hx ↦ ENNReal.ofReal_le_ofReal (hpres t htIco x hx))) htB)
  have hle_tot : Filter.limsup (eulerTotalNormAt γ u v) (𝓝[<] Tstar) ≤
      A + ENNReal.ofReal ((2 : ℝ) ^ (γ + 1)) + B := by rw [Filter.limsup_eq]; exact sInf_le htot_ev
  have hfin : A + ENNReal.ofReal ((2 : ℝ) ^ (γ + 1)) + B < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hA_top, ENNReal.ofReal_lt_top⟩, hB_top⟩
  rw [htot] at hle_tot; exact (hfin.trans_le hle_tot).false

private lemma limsup_eq_top_of_forall_lt {f : ℝ → ℝ≥0∞} {T : ℝ}
    (h : ∀ B : ℝ≥0∞, B < ⊤ → ∀ t₀ < T, ∃ t ∈ Ioo t₀ T, B < f t) :
    Filter.limsup f (𝓝[<] T) = ⊤ := by
  by_contra hne
  obtain ⟨B, hB_top, hB_ev⟩ := exists_eventually_le_of_limsup_lt_top (lt_top_iff_ne_top.mpr hne)
  obtain ⟨t₀, ht₀_lt, ht₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hB_ev
  obtain ⟨t, ht_mem, hgt⟩ := h B hB_top t₀ ht₀_lt
  exact (hgt.trans_le (ht₀_sub ht_mem)).false

end Helpers

/-! ### 2. Theorem 1.1: Global Lifespan Bounds, Total-Norm Blow-Up, and Exterior Bounds -/

section MainTheorem

/-- **Theorem 1.1 (sharp $K$-dependent lifespan bound)** (`main.tex` lines 156–175, 1473):
for $\gamma > 1$, separated damping $a$, $\varphi, \psi \in C^1_b(\mathbb{R})$, compressive slope
$\psi_x(x_0) \le -K$ with $K \ge \mathrm{blowUpThreshold}$, and
$0 < \varepsilon \le \mathrm{blowUpEps0}$, $T^* < \infty$ with the sharp $K$-dependent bound. -/
theorem main_blowup_lifespan_le_sharp {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ)
    (hψ : IsBoundedC1Real ψ) (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤ ∧
      (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal ≤
        2 / (riccatiQuadConst γ Ca * ε *
          (K - blowUpBaseSlope γ Ca (c1RealNorm φ) (linfRealNorm ψ))) := by
  have hgap : 0 < K - blowUpBaseSlope γ Ca (c1RealNorm φ) (linfRealNorm ψ) := by
    have hbase := blowUpBaseSlope_pos γ Ca (c1RealNorm φ) (linfRealNorm ψ)
    rw [blowUpThreshold_def] at hK; linarith
  have hquad := riccatiQuadConst_pos hγ Ca
  refine eulerMaxLifespan_lt_top_and_toReal_le_of_not_isSeparated hγ ha.boundedC1HalfSpace
    (perturbedInitU_pos_of_le_bootstrapEps0 hγ ha.ca_nonneg hφ hψ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ))) (by positivity) ?_
  rintro ⟨_, _, hsol⟩
  exact (slab_horizon_lt_sharp_of_perturbedInit hγ ha hφ hψ hK hψx hε0 hε hsol).false

/-- **Theorem 1.1 (uniform $C \varepsilon^{-1}$ lifespan bound)** (`main.tex` lines 156–175):
under the hypotheses of `main_blowup_lifespan_le_sharp`, $T^* < \infty$ and
$T^* \le \mathrm{blowUpLifespanConst}\,\gamma\,C_a\,\|\varphi\|_{C^1}\,\|\psi\|_{L^\infty} \cdot
\varepsilon^{-1}$. -/
theorem main_blowup_lifespan_le {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ)
    (hψ : IsBoundedC1Real ψ) (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤ ∧
      (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal ≤
        blowUpLifespanConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ := by
  refine eulerMaxLifespan_lt_top_and_toReal_le_of_not_isSeparated hγ ha.boundedC1HalfSpace
    (perturbedInitU_pos_of_le_bootstrapEps0 hγ ha.ca_nonneg hφ hψ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)))
    (mul_nonneg (blowUpLifespanConst_pos hγ Ca (c1RealNorm φ) (linfRealNorm ψ)).le
      (inv_nonneg.mpr hε0.le)) ?_
  rintro ⟨_, _, hsol⟩
  exact (slab_horizon_lt_of_perturbedInit hγ ha hφ hψ hK hψx hε0 hε hsol).false

/-- **Theorem 1.1 (global total-norm blow-up)**: under the hypotheses of Theorem 1.1,
$\limsup_{t \uparrow T^*} \mathrm{eulerTotalNormAt}\,\gamma\,u^*\,v^*\,t = \infty$. -/
theorem main_blowup_totalNorm_limsup {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ)
    (hψ : IsBoundedC1Real ψ) (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    Filter.limsup
        (eulerTotalNormAt γ (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ))
          (eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)))
        (𝓝[<] (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal) = ⊤ :=
  limsup_totalNorm_eq_top_of_lt_top hγ ha.boundedC1HalfSpace
    (isBoundedC1Real_perturbedInitU ε hφ) (isBoundedC1Real_perturbedInitV ε hψ)
    ⟨1 / 2, by norm_num, fun x ↦ (perturbedInitU_bounds_of_le_initPerturbEps0 hγ hφ hψ hε0
      ((hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)).trans
        (bootstrapEps0_le_initPerturbEps0 hγ ha.ca_nonneg (linfRealNorm_nonneg φ)
          (linfRealNorm_nonneg ψ))) x).1⟩
    (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1

/-- **Right exterior pressure-derivative bound on `[0, T*)`**: $|p'(u^*(t, x))| \le
2^{\gamma + 1}$ uniformly on $\Omega_{+, x_0}(t)$ for all $t \in [0, T^*)$ ($x_0 \ge 0$). -/
theorem abs_deriv_lagrangianPressure_le_on_exteriorDomainPlus_lt_top {γ Ca ε x₀ : ℝ}
    {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hx₀ : 0 ≤ x₀) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hfin : eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤) :
    ∀ t ∈ Ico 0 (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal,
      ∀ x ∈ exteriorDomainPlus γ (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ))
          x₀ t,
        |deriv (lagrangianPressure γ)
          (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t x)| ≤
          (2 : ℝ) ^ (γ + 1) := fun _ ht _ hx ↦
  abs_deriv_lagrangianPressure_le_on_exteriorDomainPlus hγ ha hφ hψ hε0 hε
    (isSeparatedSol_perturbedInit_at hγ ha hφ hψ hε0 hε hfin ht) hx₀ ⟨ht.1, le_rfl⟩ hx

/-- **Left exterior pressure-derivative bound on `[0, T*)`**: $|p'(u^*(t, x))| \le
2^{\gamma + 1}$ uniformly on $\Omega_{-, x_0}(t)$ for all $t \in [0, T^*)$ ($x_0 \le 0$). -/
theorem abs_deriv_lagrangianPressure_le_on_exteriorDomainMinus_lt_top {γ Ca ε x₀ : ℝ}
    {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hx₀ : x₀ ≤ 0) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hfin : eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤) :
    ∀ t ∈ Ico 0 (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal,
      ∀ x ∈ exteriorDomainMinus γ (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ))
          x₀ t,
        |deriv (lagrangianPressure γ)
          (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t x)| ≤
          (2 : ℝ) ^ (γ + 1) := fun _ ht _ hx ↦
  abs_deriv_lagrangianPressure_le_on_exteriorDomainMinus hγ ha hφ hψ hε0 hε
    (isSeparatedSol_perturbedInit_at hγ ha hφ hψ hε0 hε hfin ht) hx₀ ⟨ht.1, le_rfl⟩ hx

/-- **Two-sided exterior pressure-derivative bound on `[0, T*)`**:
$|p'(u^*(t, x))| \le 2^{\gamma + 1}$ uniformly on $\Omega(t)$ for all $t \in [0, T^*)$. -/
theorem abs_deriv_lagrangianPressure_le_on_exteriorDomain_lt_top {γ Ca ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ bootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hfin : eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤) :
    ∀ t ∈ Ico 0 (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal,
      ∀ x ∈ exteriorDomain γ (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)) t,
        |deriv (lagrangianPressure γ)
          (eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) t x)| ≤
          (2 : ℝ) ^ (γ + 1) := fun _ ht _ hx ↦
  abs_deriv_lagrangianPressure_le_on_exteriorDomain hγ ha hφ hψ hε0 hε
    (isSeparatedSol_perturbedInit_at hγ ha hφ hψ hε0 hε hfin ht) ⟨ht.1, le_rfl⟩ hx

/-- **Theorem 1.1 (Riccati comparison and uniform exterior bounds on `[0, T*)`)**:
for every $t \in [0, T^*)$, `(u*, v*)` satisfies rational Riccati blow-up lower bounds (`riccatiQ`
for $x_0 \ge 0$, `riccatiY` for $x_0 \le 0$), uniform exterior bootstrap bounds, and
$|p'(u^*(t, x))| \le 2^{\gamma + 1}$ across $\Omega_{+, x_0}(t)$, $\Omega_{-, x_0}(t)$, and
$\Omega(t)$. -/
theorem main_blowup_riccati_and_exterior_bounds {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    ∀ t ∈ Ico 0 (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal,
      (0 ≤ x₀ →
        (∀ τ ∈ Icc 0 t,
          0 < 1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
                riccatiQuadConst γ Ca * τ ∧
            riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K /
              (1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
                riccatiQuadConst γ Ca * τ) ≤ -riccatiQ γ a u v x₀ τ) ∧
        ∀ x ∈ exteriorDomainPlus γ u x₀ t,
          lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
          lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2) 2 ∧
          |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
          |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
          |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
            bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
          |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1)) ∧
      (x₀ ≤ 0 →
        (∀ τ ∈ Icc 0 t,
          0 < 1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
                riccatiQuadConst γ Ca * τ ∧
            riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K /
              (1 - riccatiInitGap γ Ca (c1RealNorm φ) (linfRealNorm ψ) ε K *
                riccatiQuadConst γ Ca * τ) ≤ -riccatiY γ a u v x₀ τ) ∧
        ∀ x ∈ exteriorDomainMinus γ u x₀ t,
          lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
          lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2) 2 ∧
          |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
          |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
          |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
            bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
          |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1)) ∧
      (∀ x ∈ exteriorDomain γ u t,
        lagrangianSoundSpeed γ 1 / 2 ≤ lagrangianSoundSpeed γ (u t x) ∧
        lagrangianSoundSpeed γ (u t x) ≤ 2 * lagrangianSoundSpeed γ 1 ∧ u t x ∈ Icc (1 / 2) 2 ∧
        |u t x - 1| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
        |v t x| ≤ bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
        |riemannR γ (u t x) (v t x)| + |riemannS γ (u t x) (v t x)| ≤
          bootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε ∧
        |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1)) := by
  intro u v t ht
  have hε_boot := hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)
  have hsol := isSeparatedSol_perturbedInit_at hγ ha hφ hψ hε0 hε_boot
    (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1 ht
  refine ⟨fun hx₀ ↦ ⟨(riccatiQ_blowup_slab_bound hγ ha hφ hψ hx₀ hK hψx hε0 hε hsol).2.2,
      fun x hx ↦ ?_⟩,
    fun hx₀ ↦ ⟨(riccatiY_blowup_slab_bound hγ ha hφ hψ hx₀ hK hψx hε0 hε hsol).2.2,
      fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have hb := bootstrap_estimates_slab_plus hγ ha hφ hψ hε0 hε_boot hsol hx₀ t ⟨ht.1, le_rfl⟩ x hx
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
      abs_deriv_lagrangianPressure_le_of_mem_Icc hγ hb.2.2.1⟩
  · have hb := bootstrap_estimates_slab_minus hγ ha hφ hψ hε0 hε_boot hsol hx₀ t ⟨ht.1, le_rfl⟩ x hx
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
      abs_deriv_lagrangianPressure_le_of_mem_Icc hγ hb.2.2.1⟩
  · have hb := bootstrap_estimates_slab_zero hγ ha hφ hψ hε0 hε_boot hsol t ⟨ht.1, le_rfl⟩ x hx
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
      abs_deriv_lagrangianPressure_le_of_mem_Icc hγ hb.2.2.1⟩

private lemma main_blowup_exterior_limsup_aux {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} {D : ℝ → Set ℝ} (hγ : 1 < γ)
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K) (hψx : deriv ψ x₀ ≤ -K)
    (hε0 : 0 < ε) (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    (∀ t ∈ Ico 0 Tstar, ∀ x ∈ D t, |deriv (lagrangianPressure γ) (u t x)| ≤ (2 : ℝ) ^ (γ + 1)) →
    (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ t in 𝓝[<] Tstar,
      eulerDerivNormAt (D t)ᶜ u v t +
        linfENNNormOn (D t)ᶜ (fun x ↦ deriv (lagrangianPressure γ) (u t x)) ≤ B) →
    Filter.limsup (fun t ↦ eulerDerivNormAt (D t) u v t) (𝓝[<] Tstar) = ⊤ := fun hpres hint ↦
  exterior_limsup_eq_top_of_bounds (ENNReal.toReal_pos
    (eulerMaxLifespan_pos_perturbedInit hγ ha hφ hψ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ))).ne'
    (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1.ne)
    (main_blowup_totalNorm_limsup hγ ha hφ hψ hK hψx hε0 hε) hpres hint

/-- **Right exterior derivative blow-up ($x_0 \ge 0$) under bounded interior norms**:
assuming $(\Omega_{+, x_0}(t))^c$ has bounded derivative and $p'(u)$ norms near $T^*$, the
exterior derivative norm on $\Omega_{+, x_0}(t)$ satisfies $\limsup_{t \uparrow T^*} = \infty$. -/
theorem main_blowup_exteriorPlus_limsup {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hx₀ : 0 ≤ x₀)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ t in 𝓝[<] Tstar,
      eulerDerivNormAt (exteriorDomainPlus γ u x₀ t)ᶜ u v t +
        linfENNNormOn (exteriorDomainPlus γ u x₀ t)ᶜ
          (fun x ↦ deriv (lagrangianPressure γ) (u t x)) ≤ B) →
    Filter.limsup (fun t ↦ eulerDerivNormAt (exteriorDomainPlus γ u x₀ t) u v t)
      (𝓝[<] Tstar) = ⊤ := fun hint ↦
  main_blowup_exterior_limsup_aux hγ ha hφ hψ hK hψx hε0 hε
    (abs_deriv_lagrangianPressure_le_on_exteriorDomainPlus_lt_top hγ ha hφ hψ hx₀ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ))
      (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1) hint

/-- **Left exterior derivative blow-up ($x_0 \le 0$) under bounded interior norms**:
assuming $(\Omega_{-, x_0}(t))^c$ has bounded derivative and $p'(u)$ norms near $T^*$, the
exterior derivative norm on $\Omega_{-, x_0}(t)$ satisfies $\limsup_{t \uparrow T^*} = \infty$. -/
theorem main_blowup_exteriorMinus_limsup {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hx₀ : x₀ ≤ 0)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ t in 𝓝[<] Tstar,
      eulerDerivNormAt (exteriorDomainMinus γ u x₀ t)ᶜ u v t +
        linfENNNormOn (exteriorDomainMinus γ u x₀ t)ᶜ
          (fun x ↦ deriv (lagrangianPressure γ) (u t x)) ≤ B) →
    Filter.limsup (fun t ↦ eulerDerivNormAt (exteriorDomainMinus γ u x₀ t) u v t)
      (𝓝[<] Tstar) = ⊤ := fun hint ↦
  main_blowup_exterior_limsup_aux hγ ha hφ hψ hK hψx hε0 hε
    (abs_deriv_lagrangianPressure_le_on_exteriorDomainMinus_lt_top hγ ha hφ hψ hx₀ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ))
      (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1) hint

/-- **Two-sided exterior derivative blow-up on $\Omega(t)$ under bounded interior norms**:
covering $x_0 = 0$, assuming $(\Omega(t))^c$ has bounded derivative and $p'(u)$ norms near
$T^*$, $\limsup_{t \uparrow T^*} = \infty$ on $\Omega(t)$. -/
theorem main_blowup_exterior_limsup {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ)
    (hψ : IsBoundedC1Real ψ) (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ t in 𝓝[<] Tstar,
      eulerDerivNormAt (exteriorDomain γ u t)ᶜ u v t +
        linfENNNormOn (exteriorDomain γ u t)ᶜ
          (fun x ↦ deriv (lagrangianPressure γ) (u t x)) ≤ B) →
    Filter.limsup (fun t ↦ eulerDerivNormAt (exteriorDomain γ u t) u v t) (𝓝[<] Tstar) = ⊤ :=
  fun hint ↦ main_blowup_exterior_limsup_aux hγ ha hφ hψ hK hψx hε0 hε
    (abs_deriv_lagrangianPressure_le_on_exteriorDomain_lt_top hγ ha hφ hψ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ))
      (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1) hint

/-- **Pointwise interior-bound corollary for `main_blowup_exterior_limsup`**: if $u_t, v_t, u_x,
v_x$ and $p'(u)$ are uniformly bounded by $M \ge 0$ on $[0, T^*) \times \Omega(t)^c$, then the
exterior derivative norm on $\Omega(t)$ satisfies $\limsup_{t \uparrow T^*} = \infty$. -/
theorem main_blowup_exterior_limsup_of_pointwise_interior_bound {γ Ca ε K x₀ : ℝ}
    {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (ha : IsSeparatedDampingBound a a₁ a₂ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K)
    (hψx : deriv ψ x₀ ≤ -K) (hε0 : 0 < ε)
    (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    (∃ M ≥ 0, ∀ t ∈ Ico 0 Tstar, ∀ x ∉ exteriorDomain γ u t,
      |derivWithin (fun τ ↦ u τ x) (Ici 0) t| ≤ M ∧
      |derivWithin (fun τ ↦ v τ x) (Ici 0) t| ≤ M ∧
      |deriv (fun y ↦ u t y) x| ≤ M ∧ |deriv (fun y ↦ v t y) x| ≤ M ∧
      |deriv (lagrangianPressure γ) (u t x)| ≤ M) →
    Filter.limsup (fun t ↦ eulerDerivNormAt (exteriorDomain γ u t) u v t) (𝓝[<] Tstar) = ⊤ := by
  rintro u v Tstar ⟨M, _, hM⟩
  have hT_pos := ENNReal.toReal_pos
    (eulerMaxLifespan_pos_perturbedInit hγ ha hφ hψ hε0
      (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ))).ne'
    (main_blowup_lifespan_le_sharp hγ ha hφ hψ hK hψx hε0 hε).1.ne
  refine main_blowup_exterior_limsup hγ ha hφ hψ hK hψx hε0 hε
    ⟨ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal M, ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
        ENNReal.ofReal_lt_top⟩, ?_⟩
  filter_upwards [mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0, hT_pos, Ioo_subset_Ico_self⟩] with t ht
  exact add_le_add (eulerDerivNormAt_le_of_bounds fun x hx ↦
      ⟨(hM t ht x hx).1, (hM t ht x hx).2.1, (hM t ht x hx).2.2.1, (hM t ht x hx).2.2.2.1⟩)
    (linfENNNormOn_le_iff.mpr fun x hx ↦ ENNReal.ofReal_le_ofReal (hM t ht x hx).2.2.2.2)

end MainTheorem

/-! ### 3. Remark 1.3 Global Lifespan Theorem and Inviscid Lower-Bound Optimality -/

section Remarks

/-- **Remark 1.3 (global lifespan bound without smallness of initial derivatives)**
(`main.tex` lines 187–203): whenever $u_0 \ge \delta_0 > 0$, $\Phi(0) \le \delta_*$, and
$r_x(0, 0) < -K^*$ or $s_x(0, 0) < -K^*$, $0 < T^* < \infty$, total norm blows up, and
$T^* \le C / (-r_x(0, 0) - K^*)$ or $T^* \le C / (-s_x(0, 0) - K^*)$. -/
theorem remark_small_riemann_lifespan_lt_top {γ Ca : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsSeparatedDampingBound a a₁ a₂ Ca)
    (hu₀ : IsBoundedC1Real u₀) (hv₀ : IsBoundedC1Real v₀)
    (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x)
    (hinit : riemannPhi γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) 0 ≤
      smallInitRiemannDelta γ Ca)
    (hslope : deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 < -smallRiemannBlowUpThreshold γ Ca ∨
      deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 < -smallRiemannBlowUpThreshold γ Ca) :
    0 < eulerMaxLifespan γ a u₀ v₀ ∧
      eulerMaxLifespan γ a u₀ v₀ < ⊤ ∧
      Filter.limsup (eulerTotalNormAt γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀))
        (𝓝[<] (eulerMaxLifespan γ a u₀ v₀).toReal) = ⊤ ∧
      ((0 < -deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca ∧
          (eulerMaxLifespan γ a u₀ v₀).toReal ≤ smallRiemannLifespanConst γ Ca /
            (-deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca)) ∨
        (0 < -deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca ∧
          (eulerMaxLifespan γ a u₀ v₀).toReal ≤ smallRiemannLifespanConst γ Ca /
            (-deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 -
              smallRiemannBlowUpThreshold γ Ca))) := by
  obtain ⟨δ₀, hδ₀, hlo⟩ := hsep
  have hu₀_pos : ∀ x : ℝ, 0 < u₀ x := fun x ↦ hδ₀.trans_le (hlo x)
  have hphi_eq : ∀ {T : ℝ} {u v : ℝ → ℝ → ℝ}, IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v →
      riemannPhi γ u v 0 =
        riemannPhi γ (eulerMaxSolU γ a u₀ v₀) (eulerMaxSolV γ a u₀ v₀) 0 := fun hsol ↦ by
    rw [riemannPhi_zero, riemannPhi_zero]; congr 2 <;> ext x <;>
      rw [hsol.isClassicalEulerDampedSolOn.init_u x, hsol.isClassicalEulerDampedSolOn.init_v x,
        eulerMaxSolU_init hγ a (hu₀_pos x), eulerMaxSolV_init hγ a (hu₀_pos x)]
  have hfin_disj : eulerMaxLifespan γ a u₀ v₀ < ⊤ ∧
      ((0 < -deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca ∧
          (eulerMaxLifespan γ a u₀ v₀).toReal ≤ smallRiemannLifespanConst γ Ca /
            (-deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca)) ∨
        (0 < -deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 - smallRiemannBlowUpThreshold γ Ca ∧
          (eulerMaxLifespan γ a u₀ v₀).toReal ≤ smallRiemannLifespanConst γ Ca /
            (-deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 -
              smallRiemannBlowUpThreshold γ Ca))) := by
    rcases hslope with hrx | hsx
    · have hden : 0 < -deriv (fun x ↦ riemannR γ (u₀ x) (v₀ x)) 0 -
          smallRiemannBlowUpThreshold γ Ca := by linarith
      have hres := eulerMaxLifespan_lt_top_and_toReal_le_of_not_isSeparated hγ
        ha.boundedC1HalfSpace hu₀_pos (div_pos (smallRiemannLifespanConst_pos hγ Ca) hden).le
        fun ⟨_, _, hsol⟩ ↦ (slab_horizon_lt_of_small_riemann_init_r hγ ha hsol
          ((hphi_eq hsol).trans_le hinit) hrx).false
      exact ⟨hres.1, Or.inl ⟨hden, hres.2⟩⟩
    · have hden : 0 < -deriv (fun x ↦ riemannS γ (u₀ x) (v₀ x)) 0 -
          smallRiemannBlowUpThreshold γ Ca := by linarith
      have hres := eulerMaxLifespan_lt_top_and_toReal_le_of_not_isSeparated hγ
        ha.boundedC1HalfSpace hu₀_pos (div_pos (smallRiemannLifespanConst_pos hγ Ca) hden).le
        fun ⟨_, _, hsol⟩ ↦ (slab_horizon_lt_of_small_riemann_init_s hγ ha hsol
          ((hphi_eq hsol).trans_le hinit) hsx).false
      exact ⟨hres.1, Or.inr ⟨hden, hres.2⟩⟩
  exact ⟨eulerMaxLifespan_pos hγ ha.boundedC1HalfSpace hu₀ hv₀ ⟨δ₀, hδ₀, hlo⟩, hfin_disj.1,
    limsup_totalNorm_eq_top_of_lt_top hγ ha.boundedC1HalfSpace hu₀ hv₀ ⟨δ₀, hδ₀, hlo⟩ hfin_disj.1,
    hfin_disj.2⟩

private lemma ofReal_lt_eulerMaxLifespan_three_zero {T Br Bs B₀ η : ℝ} {u₀ v₀ : ℝ → ℝ}
    (hu₀ : IsBoundedC1Real u₀) (hv₀ : IsBoundedC1Real v₀) (hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x)
    (hr₀ : ∀ x : ℝ, |riemannR 3 (u₀ x) (v₀ x)| ≤ Br)
    (hs₀ : ∀ x : ℝ, |riemannS 3 (u₀ x) (v₀ x)| ≤ Bs)
    (hsum : Br + Bs ≤ smallRiemannDelta 3) (hT0 : 0 ≤ T)
    (hB : ∀ z : ℝ, |initRiccatiY 3 u₀ v₀ z| ≤ B₀ ∧ |initRiccatiQ 3 u₀ v₀ z| ≤ B₀)
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hden : ∀ z : ℝ, η ≤ 1 + T * initRiccatiY 3 u₀ v₀ z ∧ η ≤ 1 + T * initRiccatiQ 3 u₀ v₀ z) :
    ENNReal.ofReal T < eulerMaxLifespan 3 0 u₀ v₀ := by
  have hγ : (1 : ℝ) < 3 := by norm_num
  have ha0 := isSeparatedDampingBound_zero.boundedC1HalfSpace
  obtain ⟨δ₀, hδ₀, hlo⟩ := hsep
  have hpos := eulerMaxLifespan_pos hγ ha0 hu₀ hv₀ ⟨δ₀, hδ₀, hlo⟩
  by_contra hle; push Not at hle
  have hfin : eulerMaxLifespan 3 0 u₀ v₀ < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  set Tstar : ℝ := (eulerMaxLifespan 3 0 u₀ v₀).toReal
  have hTstar_le : Tstar ≤ T := ENNReal.toReal_le_of_le_ofReal hT0 hle
  let Btot : ℝ≥0∞ := ENNReal.ofReal (8 * (B₀ / η)) + ENNReal.ofReal (8 * (B₀ / η)) +
    ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) + 1))
  obtain ⟨t, ht, hgt⟩ :=
    (eulerMaxLifespan_lt_top_blowup_alternative hγ ha0 hu₀ hv₀ ⟨δ₀, hδ₀, hlo⟩ hfin).2 Btot
      (ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩,
          ENNReal.ofReal_lt_top⟩)
  set S : ℝ := (t + Tstar) / 2
  have htS : t < S := by dsimp [S]; linarith [ht.2]
  have hS_lt : S < Tstar := by dsimp [S]; linarith [ht.2]
  have hsolS := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha0 (fun x ↦ hδ₀.trans_le (hlo x))
    (by linarith [ht.1, htS]) ((lt_toReal_eulerMaxLifespan_iff hpos hfin S).mp hS_lt)).1
  have hbox : ∀ τ ∈ Icc 0 S, ∀ y : ℝ, eulerMaxSolU 3 0 u₀ v₀ τ y ∈ Icc (1 / 2 : ℝ) 2 :=
    fun τ hτ y ↦ (inviscid_three_state_bounds_of_small_riemann hsolS hr₀ hs₀ hsum τ hτ y).1
  have hden_S : ∀ z : ℝ,
      η ≤ 1 + S * initRiccatiY 3 u₀ v₀ z ∧ η ≤ 1 + S * initRiccatiQ 3 u₀ v₀ z := fun z ↦
    ⟨by rcases le_or_gt 0 (initRiccatiY 3 u₀ v₀ z) with _ | _
        · exact hη1.trans (by nlinarith [ht.1, htS])
        · exact (hden z).1.trans (by nlinarith [hS_lt.le.trans hTstar_le]),
     by rcases le_or_gt 0 (initRiccatiQ 3 u₀ v₀ z) with _ | _
        · exact hη1.trans (by nlinarith [ht.1, htS])
        · exact (hden z).2.trans (by nlinarith [hS_lt.le.trans hTstar_le])⟩
  have hder := inviscid_three_slab_deriv_bounds hsolS hbox hη0 hη1 hB hden_S t ⟨ht.1, htS.le⟩
  have htot_le : eulerTotalNormAt 3 (eulerMaxSolU 3 0 u₀ v₀) (eulerMaxSolV 3 0 u₀ v₀) t ≤ Btot := by
    rw [eulerTotalNormAt_def]
    refine add_le_add (eulerDerivNormAt_le_of_bounds fun x _ ↦ ?_)
      (linfENNNormOn_le_iff.mpr fun x _ ↦ ENNReal.ofReal_le_ofReal
        (abs_deriv_lagrangianPressure_le_of_mem_Icc hγ (hbox t ⟨ht.1, htS.le⟩ x)))
    obtain ⟨hux, hvx, hut, hvt⟩ := hder x
    obtain ⟨hu_eq, hv_eq⟩ := eulerMaxSol_derivWithin_Ici_eq_Icc_of_lt 3 0 u₀ v₀ htS x
    rw [hu_eq, hv_eq]; exact ⟨hut, hvt, hux, hvx⟩
  exact (hgt.trans_le htot_le).false

/-- **Inviscid $\gamma = 3$ optimality lower bound** (§1.4 `Known results`,
`main.tex` lines 210–212):
when $\gamma = 3$ and $a \equiv 0$, for arbitrary $\varphi, \psi \in C^1_b(\mathbb{R})$ there exist
$\varepsilon_1 > 0$ and $C' > 0$ such that every $0 < \varepsilon \le \varepsilon_1$ satisfies
$C' \varepsilon^{-1} < T^*(\varepsilon)$. -/
theorem inviscid_three_lifespan_lower_bound :
    ∀ φ ψ : ℝ → ℝ, IsBoundedC1Real φ → IsBoundedC1Real ψ →
      ∃ ε₁ > 0, ∃ C' > 0, ∀ ε ∈ Ioc 0 ε₁,
        ENNReal.ofReal (C' * ε⁻¹) <
          eulerMaxLifespan 3 0 (perturbedInitU ε φ) (perturbedInitV ε ψ) := by
  intro φ ψ hφ hψ
  let K₀ : ℝ := 2 * linfRealNorm φ + linfRealNorm ψ + 1
  have hK₀_pos : 0 < K₀ := by linarith [linfRealNorm_nonneg φ, linfRealNorm_nonneg ψ]
  let D₀ : ℝ := 2 * c1RealNorm ψ + 8 * c1RealNorm φ + 1
  have hD₀_pos : 0 < D₀ := by linarith [c1RealNorm_nonneg φ, c1RealNorm_nonneg ψ]
  let ε₁ : ℝ := min (1 / (2 * (linfRealNorm φ + 1))) (smallRiemannDelta 3 / (2 * K₀))
  refine ⟨ε₁, lt_min (div_pos one_pos (by linarith [linfRealNorm_nonneg φ]))
      (div_pos (smallRiemannDelta_pos (by norm_num : (1 : ℝ) < 3)) (by positivity)),
    1 / (2 * D₀), by positivity, fun ε ⟨hε0, hε⟩ ↦ ?_⟩
  have hεφ : ε * (linfRealNorm φ + 1) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (hε.trans (min_le_left _ _))
      (by linarith [linfRealNorm_nonneg φ])).trans_eq
      (by field_simp [(by linarith [linfRealNorm_nonneg φ] : linfRealNorm φ + 1 ≠ 0)])
  have hu_mem : ∀ x : ℝ, (1 / 2 : ℝ) ≤ perturbedInitU ε φ x ∧ perturbedInitU ε φ x ≤ 3 / 2 :=
    fun x ↦ by
      have habs : |ε * φ x| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hε0.le]; nlinarith [hφ.abs_le_linfRealNorm x]
      rw [perturbedInitU_def]; obtain ⟨hlo, hhi⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩
  have hrs_pt : ∀ x : ℝ,
      |riemannR 3 (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤ K₀ * ε ∧
      |riemannS 3 (perturbedInitU ε φ x) (perturbedInitV ε ψ x)| ≤ K₀ * ε := fun x ↦ by
    have hu_pos : 0 < perturbedInitU ε φ x := by linarith [(hu_mem x).1]
    have hη3 : lagrangianEnthalpyAux 3 (perturbedInitU ε φ x) = (perturbedInitU ε φ x)⁻¹ := by
      rw [lagrangianEnthalpyAux_def, show (2 : ℝ) / (3 - 1) = 1 by norm_num,
        show -(3 - 1 : ℝ) / 2 = -1 by norm_num, one_mul, Real.rpow_neg_one]
    have hinv_abs : |(perturbedInitU ε φ x)⁻¹ - 1| ≤ 2 * linfRealNorm φ * ε := by
      have h1 : (perturbedInitU ε φ x)⁻¹ - 1 = -(ε * φ x) / perturbedInitU ε φ x := by
        have h2 : (perturbedInitU ε φ x)⁻¹ - 1 =
            -(perturbedInitU ε φ x - 1) / perturbedInitU ε φ x := by field_simp [hu_pos.ne']; ring
        rw [h2, perturbedInitU_def]; ring
      rw [h1, abs_div, abs_neg, abs_of_pos hu_pos, abs_mul, abs_of_nonneg hε0.le]
      exact (div_le_div₀ (mul_nonneg hε0.le (linfRealNorm_nonneg φ))
        (mul_le_mul_of_nonneg_left (hφ.abs_le_linfRealNorm x) hε0.le) (by norm_num)
        (hu_mem x).1).trans_eq (by ring)
    have hv_abs : |perturbedInitV ε ψ x| ≤ linfRealNorm ψ * ε := by
      rw [perturbedInitV_def, abs_mul, abs_of_nonneg hε0.le]; nlinarith [hψ.abs_le_linfRealNorm x]
    rw [riemannR_def, riemannS_def, show (2 : ℝ) / (3 - 1) = 1 by norm_num, hη3]
    have htri (s : ℝ) (hs : s ≤ |perturbedInitV ε ψ x| + |(perturbedInitU ε φ x)⁻¹ - 1|) :
        s ≤ K₀ * ε := by dsimp [K₀]; linarith
    exact ⟨htri _ (by rw [show perturbedInitV ε ψ x - (perturbedInitU ε φ x)⁻¹ + 1 =
        perturbedInitV ε ψ x - ((perturbedInitU ε φ x)⁻¹ - 1) by ring]; exact abs_sub _ _),
      htri _ (by rw [show perturbedInitV ε ψ x + (perturbedInitU ε φ x)⁻¹ - 1 =
        perturbedInitV ε ψ x + ((perturbedInitU ε φ x)⁻¹ - 1) by ring]; exact abs_add_le _ _)⟩
  have hsum : K₀ * ε + K₀ * ε ≤ smallRiemannDelta 3 := by
    have h := mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) (by positivity : 0 ≤ 2 * K₀)
    have heq : 2 * K₀ * (smallRiemannDelta 3 / (2 * K₀)) = smallRiemannDelta 3 := by
      field_simp [hK₀_pos.ne']
    linarith [heq]
  have hB : ∀ z : ℝ,
      |initRiccatiY 3 (perturbedInitU ε φ) (perturbedInitV ε ψ) z| ≤ D₀ * ε ∧
      |initRiccatiQ 3 (perturbedInitU ε φ) (perturbedInitV ε ψ) z| ≤ D₀ * ε := fun z ↦ by
    have hdu : HasDerivAt (perturbedInitU ε φ) (ε * deriv φ z) z :=
      (funext (perturbedInitU_def ε φ)) ▸ ((hφ.differentiable z).hasDerivAt.const_mul ε).const_add 1
    have hdv : HasDerivAt (perturbedInitV ε ψ) (ε * deriv ψ z) z :=
      (funext (perturbedInitV_def ε ψ)) ▸ (hψ.differentiable z).hasDerivAt.const_mul ε
    obtain ⟨hy_eq, hq_eq⟩ := initRiccati_eq_of_differentiableAt (by norm_num : (1 : ℝ) < 3)
      (by linarith [(hu_mem z).1]) hdu.differentiableAt hdv.differentiableAt
    have hc_mem := lagrangianSoundSpeed_three_mem_Icc ⟨(hu_mem z).1, by linarith [(hu_mem z).2]⟩
    have hsqrt_le : Real.sqrt (lagrangianSoundSpeed 3 (perturbedInitU ε φ z)) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith [hc_mem.2])
    have hv_b : |deriv (perturbedInitV ε ψ) z| ≤ c1RealNorm ψ * ε := by
      rw [hdv.deriv, abs_mul, abs_of_nonneg hε0.le]; nlinarith [hψ.abs_deriv_le_c1RealNorm z]
    have hu_b : |lagrangianSoundSpeed 3 (perturbedInitU ε φ z) * deriv (perturbedInitU ε φ) z| ≤
        4 * c1RealNorm φ * ε := by
      rw [hdu.deriv, abs_mul, abs_mul, abs_of_nonneg hε0.le,
        abs_of_nonneg (by linarith [hc_mem.1])]
      exact (mul_le_mul hc_mem.2 (mul_le_mul_of_nonneg_left (hφ.abs_deriv_le_c1RealNorm z) hε0.le)
        (by positivity) zero_le_four).trans_eq (by ring)
    rw [hy_eq, hq_eq, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hstep (s : ℝ) (hs : |s| ≤ |deriv (perturbedInitV ε ψ) z| +
        |lagrangianSoundSpeed 3 (perturbedInitU ε φ z) * deriv (perturbedInitU ε φ) z|) :
        Real.sqrt (lagrangianSoundSpeed 3 (perturbedInitU ε φ z)) * |s| ≤ D₀ * ε :=
      (mul_le_mul hsqrt_le hs (abs_nonneg s) zero_le_two).trans
        (by dsimp [D₀]; linarith [hε0, hv_b, hu_b])
    exact ⟨hstep _ (abs_add_le _ _), hstep _ (abs_sub _ _)⟩
  let T : ℝ := 1 / (2 * D₀) * ε⁻¹
  have hTB : T * (D₀ * ε) = 1 / 2 := by dsimp [T]; field_simp [hD₀_pos.ne', hε0.ne']
  exact ofReal_lt_eulerMaxLifespan_three_zero (η := 1 / 2) (isBoundedC1Real_perturbedInitU ε hφ)
    (isBoundedC1Real_perturbedInitV ε hψ) ⟨1 / 2, by norm_num, fun x ↦ (hu_mem x).1⟩
    (fun x ↦ (hrs_pt x).1) (fun x ↦ (hrs_pt x).2) hsum (by positivity) hB (by norm_num)
    (by norm_num) fun z ↦
      ⟨calc (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
          _ = 1 + T * (-(D₀ * ε)) := by rw [← hTB]; ring
          _ ≤ 1 + T * initRiccatiY 3 (perturbedInitU ε φ) (perturbedInitV ε ψ) z := by
              gcongr; exact (abs_le.mp (hB z).1).1,
        calc (1 / 2 : ℝ) = 1 - 1 / 2 := by norm_num
          _ = 1 + T * (-(D₀ * ε)) := by rw [← hTB]; ring
          _ ≤ 1 + T * initRiccatiQ 3 (perturbedInitU ε φ) (perturbedInitV ε ψ) z := by
              gcongr; exact (abs_le.mp (hB z).2).1⟩

end Remarks

/-! ### 4. Joint Satisfiability Witnesses for Theorem 1.1 (Inviscid and Damped) -/

section JointWitnesses

private lemma c1RealNorm_zero_eq : c1RealNorm (0 : ℝ → ℝ) = 0 := by
  have hlinf : linfRealNorm (0 : ℝ → ℝ) = 0 := by rw [linfRealNorm_def]; simp
  have hd : deriv (0 : ℝ → ℝ) = 0 := by ext x; simp
  rw [c1RealNorm_eq_linfRealNorm_add, hd, hlinf, add_zero]

private lemma blowUpThreshold_mono {γ Ca m₁ m₂ m₁' m₂' : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₁ : m₁ ≤ m₁') (h₂ : m₂ ≤ m₂') :
    blowUpThreshold γ Ca m₁ m₂ ≤ blowUpThreshold γ Ca m₁' m₂' := by
  rw [blowUpThreshold_def, blowUpThreshold_def, blowUpBaseSlope_def, blowUpBaseSlope_def,
    riccatiPerturbErrorConst_def, riccatiPerturbErrorConst_def, initRiemannConst_def,
    initRiemannConst_def, max_eq_left hm₁, max_eq_left hm₂, max_eq_left (hm₁.trans h₁),
    max_eq_left (hm₂.trans h₂)]
  have hpow : 0 ≤ (2 : ℝ) ^ ((γ + 1) / 2) := (Real.rpow_pos_of_pos two_pos _).le
  have hse : 0 ≤ riccatiSmallErrorConst γ Ca := (riccatiSmallErrorConst_pos γ Ca).le
  have h1 : 2 * (2 : ℝ) ^ ((γ + 1) / 2) * m₁ ≤ 2 * (2 : ℝ) ^ ((γ + 1) / 2) * m₁' :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h2 : riccatiSmallErrorConst γ Ca * (2 * (2 : ℝ) ^ ((γ + 1) / 2) * m₁ + 2 * m₂ + 1) ≤
      riccatiSmallErrorConst γ Ca * (2 * (2 : ℝ) ^ ((γ + 1) / 2) * m₁' + 2 * m₂' + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hse
  linarith

private lemma witness_profile_props {γ Ca : ℝ} (hγ : 1 < γ) :
    let L : ℝ := max 4 (4 * blowUpThreshold γ Ca 0 (2 / 15))
    let ψ : ℝ → ℝ := scaledQuinticStep (-1 / 4) L 0
    4 ≤ L ∧ IsBoundedC1Real ψ ∧ linfRealNorm ψ ≤ 2 / 15 ∧
      blowUpThreshold γ Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) ≤ L / 4 ∧
      deriv ψ 0 ≤ -(L / 4) ∧
      0 < blowUpEps0 γ Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) := by
  intro L ψ
  have hψ := isBoundedC1Real_scaledQuinticStep (-1 / 4) L 0
  have hψ_norm : linfRealNorm ψ ≤ 2 / 15 :=
    (linfRealNorm_scaledQuinticStep_le (-1 / 4) L 0).trans_eq (by norm_num)
  have hK : blowUpThreshold γ Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) ≤ L / 4 := by
    rw [c1RealNorm_zero_eq]
    have hmono := blowUpThreshold_mono (γ := γ) (Ca := Ca) le_rfl (linfRealNorm_nonneg ψ) le_rfl
      hψ_norm
    linarith [le_max_right (4 : ℝ) (4 * blowUpThreshold γ Ca 0 (2 / 15))]
  exact ⟨le_max_left _ _, hψ, hψ_norm, hK,
    by dsimp [ψ]; rw [deriv_scaledQuinticStep_self]; linarith,
    blowUpEps0_pos hγ Ca (c1RealNorm_nonneg _) (linfRealNorm_nonneg ψ)⟩

/-- **Joint satisfiability witness (undamped $\gamma = 3, a = 0$)**: concrete initial data
$(0, \mathrm{scaledQuinticStep}\,(-1/4)\,L\,0)$ satisfies all Theorem 1.1 hypotheses jointly at
$x_0 = 0$, has exact lifespan $T^*(\varepsilon) = 4 / (\varepsilon L)$, and blows up unconditionally
on the exterior domain $\Omega(t)$. -/
theorem theorem_main5_inviscid_witness :
    let L : ℝ := max 4 (4 * blowUpThreshold 3 0 0 (2 / 15))
    let ψ : ℝ → ℝ := scaledQuinticStep (-1 / 4) L 0
    IsSeparatedDampingBound 0 0 0 0 ∧ IsBoundedC1Real (0 : ℝ → ℝ) ∧ IsBoundedC1Real ψ ∧
      (∃ K : ℝ, blowUpThreshold 3 0 (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) ≤ K ∧
        deriv ψ 0 ≤ -K) ∧
      0 < blowUpEps0 3 0 (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) ∧
      ∀ ε ∈ Ioc 0 (blowUpEps0 3 0 (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ)),
        let u := eulerMaxSolU 3 0 (perturbedInitU ε 0) (perturbedInitV ε ψ)
        let v := eulerMaxSolV 3 0 (perturbedInitU ε 0) (perturbedInitV ε ψ)
        eulerMaxLifespan 3 0 (perturbedInitU ε 0) (perturbedInitV ε ψ) =
            ENNReal.ofReal (4 / (ε * L)) ∧
          Filter.limsup (fun t ↦ eulerDerivNormAt (exteriorDomain 3 u t) u v t)
            (𝓝[<] (4 / (ε * L))) = ⊤ := by
  intro L ψ
  have hγ : (1 : ℝ) < 3 := by norm_num
  obtain ⟨hL4, hψ, _, hK, hderiv0, hε_pos⟩ := witness_profile_props (Ca := 0) hγ
  have hL_pos : 0 < L := by linarith
  refine ⟨isSeparatedDampingBound_zero, isBoundedC1Real_zero, hψ,
    ⟨L / 4, hK, hderiv0⟩, hε_pos, fun ε ⟨hε0, hε⟩ ↦ ?_⟩
  let u₀ := perturbedInitU ε (0 : ℝ → ℝ); let v₀ := perturbedInitV ε ψ
  let u := eulerMaxSolU 3 0 u₀ v₀; let v := eulerMaxSolV 3 0 u₀ v₀
  let T₀ : ℝ := 4 / (ε * L)
  have hT₀_pos : 0 < T₀ := by positivity
  have hu₀_eq : u₀ = fun _ ↦ 1 := by ext x; simp [u₀]
  have hv₀_eq : v₀ = fun x ↦ ε * ψ x := funext (perturbedInitV_def ε ψ)
  have hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x := ⟨1, one_pos, fun x ↦ by rw [hu₀_eq]⟩
  have hric_eq : ∀ z : ℝ,
      initRiccatiY 3 u₀ v₀ z = ε * deriv ψ z ∧ initRiccatiQ 3 u₀ v₀ z = ε * deriv ψ z := fun z ↦ by
    have hdu : HasDerivAt u₀ 0 z := hu₀_eq ▸ hasDerivAt_const z 1
    have hdv : HasDerivAt v₀ (ε * deriv ψ z) z :=
      hv₀_eq ▸ (hψ.differentiable z).hasDerivAt.const_mul ε
    obtain ⟨hy, hq⟩ := initRiccati_eq_of_differentiableAt hγ (by rw [hu₀_eq]; norm_num)
      hdu.differentiableAt hdv.differentiableAt
    rw [congrFun hu₀_eq z, lagrangianSoundSpeed_one, Real.sqrt_one, one_mul, hdv.deriv,
      hdu.deriv] at hy hq
    simp only [mul_zero, add_zero, sub_zero] at hy hq; exact ⟨hy, hq⟩
  have hQ0 : initRiccatiQ 3 u₀ v₀ 0 = -(ε * L / 4) := by
    rw [(hric_eq 0).2]; dsimp [ψ]; rw [deriv_scaledQuinticStep_self]; ring
  have hB : ∀ z : ℝ,
      |initRiccatiY 3 u₀ v₀ z| ≤ ε * L / 4 ∧ |initRiccatiQ 3 u₀ v₀ z| ≤ ε * L / 4 := fun z ↦ by
    have habs := abs_deriv_scaledQuinticStep_le (-1 / 4) L 0 z
    rw [show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num, abs_of_pos hL_pos] at habs
    change |deriv ψ z| ≤ 1 / 4 * L at habs
    rw [(hric_eq z).1, (hric_eq z).2, abs_mul, abs_of_nonneg hε0.le]
    exact ⟨by nlinarith, by nlinarith⟩
  have hε_boot := hε.trans (blowUpEps0_le_bootstrapEps0 hγ 0 0 ψ)
  have hε_init := hε_boot.trans (bootstrapEps0_le_initPerturbEps0 hγ le_rfl
    (linfRealNorm_nonneg (0 : ℝ → ℝ)) (linfRealNorm_nonneg ψ))
  have hrs_pt : ∀ x : ℝ,
      |riemannR 3 (u₀ x) (v₀ x)| ≤ smallRiemannDelta 3 / 2 ∧
      |riemannS 3 (u₀ x) (v₀ x)| ≤ smallRiemannDelta 3 / 2 := fun x ↦ by
    have hI_pos := initRiemannConst_pos 3 (linfRealNorm_nonneg (0 : ℝ → ℝ)) (linfRealNorm_nonneg ψ)
    have hC_ge1 := one_le_riemannBoundConst 3 le_rfl
    rw [bootstrapEps0_def] at hε_boot
    have hε_sm : ε ≤ smallRiemannDelta 3 /
        initRiemannConst 3 (linfRealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) :=
      (hε_boot.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_left
        (smallRiemannDelta_pos hγ).le hI_pos (by nlinarith))
    have hrs_del : |riemannR 3 (u₀ x) (v₀ x)| + |riemannS 3 (u₀ x) (v₀ x)| ≤
        smallRiemannDelta 3 :=
      (abs_riemannR_add_abs_riemannS_perturbedInit_le hγ isBoundedC1Real_zero hψ hε0
        hε_init x).trans ((mul_le_mul_of_nonneg_left hε_sm hI_pos.le).trans_eq
          (by field_simp [hI_pos.ne']))
    have heq : riemannR 3 (u₀ x) (v₀ x) = riemannS 3 (u₀ x) (v₀ x) := by
      rw [congrFun hu₀_eq x, riemannR_one, riemannS_one]
    rw [heq] at hrs_del ⊢; exact ⟨by linarith only [hrs_del], by linarith only [hrs_del]⟩
  have hle_T₀ : eulerMaxLifespan 3 0 u₀ v₀ ≤ ENNReal.ofReal T₀ := by
    refine eulerMaxLifespan_le_of_not_isSeparated hγ isSeparatedDampingBound_zero.boundedC1HalfSpace
      (fun x ↦ by rw [hu₀_eq]; norm_num) hT₀_pos.le fun ⟨_, _, hsol⟩ ↦ ?_
    have hlt := slab_horizon_lt_of_initRiccatiQ_three_neg hsol
      (by rw [hQ0]; linarith only [show 0 < ε * L / 4 by positivity])
    have hinv_eq : (ε * L / 4)⁻¹ = T₀ := by dsimp [T₀]; field_simp [hε0.ne', hL_pos.ne']
    rw [hQ0, neg_neg, hinv_eq] at hlt; exact hlt.false
  have hlt_all : ∀ T : ℝ, 0 ≤ T → T < T₀ → ENNReal.ofReal T < eulerMaxLifespan 3 0 u₀ v₀ :=
    fun T hT0 hTT₀ ↦ by
      let η : ℝ := 1 - T * (ε * L / 4)
      have hTB : T * (ε * L / 4) < 1 :=
        (mul_lt_mul_of_pos_right hTT₀ (by positivity)).trans_eq
          (by dsimp [T₀]; field_simp [hε0.ne', hL_pos.ne'])
      exact ofReal_lt_eulerMaxLifespan_three_zero (η := η)
        (isBoundedC1Real_perturbedInitU ε isBoundedC1Real_zero)
        (isBoundedC1Real_perturbedInitV ε hψ) hsep (fun x ↦ (hrs_pt x).1) (fun x ↦ (hrs_pt x).2)
        (by linarith only [smallRiemannDelta_pos hγ]) hT0 hB (by dsimp [η]; linarith only [hTB])
        (by dsimp [η]; nlinarith [show 0 ≤ ε * L / 4 by positivity])
        fun z ↦ ⟨by dsimp [η]; nlinarith [(abs_le.mp (hB z).1).1],
          by dsimp [η]; nlinarith [(abs_le.mp (hB z).2).1]⟩
  have hlife_eq : eulerMaxLifespan 3 0 u₀ v₀ = ENNReal.ofReal T₀ := by
    refine le_antisymm hle_T₀ ?_
    by_contra hlt_no; push Not at hlt_no
    have hfin := lt_trans hlt_no ENNReal.ofReal_lt_top
    have hpos := eulerMaxLifespan_pos hγ isSeparatedDampingBound_zero.boundedC1HalfSpace
      (isBoundedC1Real_perturbedInitU ε isBoundedC1Real_zero)
      (isBoundedC1Real_perturbedInitV ε hψ) hsep
    set Tstar := (eulerMaxLifespan 3 0 u₀ v₀).toReal
    have hTstar_pos : 0 < Tstar := ENNReal.toReal_pos hpos.ne' hfin.ne
    have hTstar_lt : Tstar < T₀ := by
      rw [← ENNReal.ofReal_toReal hfin.ne] at hlt_no
      exact (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mp hlt_no
    have hlt_T := hlt_all ((Tstar + T₀) / 2)
      (by linarith only [hTstar_pos, hT₀_pos]) (by linarith only [hTstar_lt])
    rw [← ENNReal.ofReal_toReal hfin.ne] at hlt_T
    change ENNReal.ofReal ((Tstar + T₀) / 2) < ENNReal.ofReal Tstar at hlt_T
    linarith only [(ENNReal.ofReal_lt_ofReal_iff hTstar_pos).mp hlt_T, hTstar_lt]
  refine ⟨hlife_eq, limsup_eq_top_of_forall_lt fun B hB_top t₀ ht₀_lt ↦ ?_⟩
  set b : ℝ := B.toReal
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  let t1 : ℝ := max 0 t₀
  let δ : ℝ := min ((T₀ - t1) / 2) (1 / (16 * (b + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr (max_lt hT₀_pos ht₀_lt))) (by positivity)
  let t : ℝ := T₀ - δ
  have ht_gt : t1 < t := by
    have h := min_le_left ((T₀ - t1) / 2) (1 / (16 * (b + 1)))
    have h1 := max_lt hT₀_pos ht₀_lt; dsimp [t]; linarith only [h, h1]
  have ht0 : 0 < t := (le_max_left 0 t₀).trans_lt ht_gt
  have ht_lt : t < T₀ := by dsimp [t]; linarith only [hδ_pos]
  have hδ_inv : T₀ - t ≤ 1 / (16 * (b + 1)) := by
    have h := min_le_right ((T₀ - t1) / 2) (1 / (16 * (b + 1))); dsimp [t]; linarith only [h]
  let S : ℝ := (t + T₀) / 2
  have htS : t < S := by dsimp [S]; linarith only [ht_lt]
  have hS_pos : 0 < S := ht0.trans htS
  have hsolS := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ
    isSeparatedDampingBound_zero.boundedC1HalfSpace (fun x ↦ by rw [hu₀_eq]; norm_num) hS_pos.le
    (hlt_all S hS_pos.le (by dsimp [S]; linarith only [ht_lt]))).1
  let xₜ : ℝ := charCurvePlus 3 u 0 0 t
  have hxₜ : xₜ ∈ exteriorDomain 3 u t := mem_exteriorDomain_iff.mpr (Or.inl le_rfl)
  have htS_mem : t ∈ Icc 0 S := ⟨ht0.le, htS.le⟩
  have hfoot : charCurvePlus 3 u t xₜ 0 = 0 := by
    dsimp [xₜ]; rw [charCurvePlus_comp hsolS ⟨le_rfl, hS_pos.le⟩ htS_mem ⟨le_rfl, hS_pos.le⟩ 0,
      charCurvePlus_self 3 u le_rfl 0]
  have hds_cf := deriv_riemannS_three_zero_closedForm hsolS htS_mem xₜ
  rw [hfoot, hQ0] at hds_cf
  have hu_box := inviscid_three_state_bounds_of_small_riemann hsolS (fun x ↦ (hrs_pt x).1)
    (fun x ↦ (hrs_pt x).2) (by linarith only [smallRiemannDelta_pos hγ]) t htS_mem xₜ
  have hden_eq : 1 + -(ε * L / 4) * t = ε * L / 4 * (T₀ - t) := by
    dsimp [T₀]; field_simp [hε0.ne', hL_pos.ne']; ring
  have hden_pos : 0 < 1 + -(ε * L / 4) * t := by
    rw [hden_eq]; exact mul_pos (by positivity) (sub_pos.mpr ht_lt)
  have hds_lo : 1 / (2 * (T₀ - t)) ≤ |deriv (fun y ↦ riemannS 3 (u t y) (v t y)) xₜ| := by
    rw [hds_cf, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) hu_box.1.1), abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < ε * L / 4), abs_of_pos hden_pos, hden_eq,
      show (ε * L / 4) / (ε * L / 4 * (T₀ - t)) = (T₀ - t)⁻¹ by
        field_simp [(by positivity : 0 < ε * L / 4).ne', (sub_ne_zero.mpr ht_lt.ne')]]
    exact (by ring : 1 / (2 * (T₀ - t)) = (1 / 2) * (T₀ - t)⁻¹).trans_le
      (mul_le_mul_of_nonneg_right hu_box.1.1 (inv_nonneg.mpr (sub_nonneg.mpr ht_lt.le)))
  obtain ⟨hu_eq, _⟩ := eulerMaxSol_derivWithin_Ici_eq_Icc_of_lt 3 0 u₀ v₀ htS xₜ
  have hc_nn : 0 ≤ lagrangianSoundSpeed 3 (u t xₜ) := by linarith only [hu_box.2.2.1.1]
  have hds_hi : |deriv (fun y ↦ riemannS 3 (u t y) (v t y)) xₜ| ≤
      4 * (|derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t| + |deriv (fun y ↦ u t y) xₜ|) := by
    rw [deriv_riemannS_space hγ hsolS.isClassicalEulerDampedSolOn hS_pos htS_mem xₜ, ← hu_eq]
    calc |derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t -
            lagrangianSoundSpeed 3 (u t xₜ) * deriv (fun y ↦ u t y) xₜ|
      _ ≤ |derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t| +
            lagrangianSoundSpeed 3 (u t xₜ) * |deriv (fun y ↦ u t y) xₜ| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_of_nonneg hc_nn]
      _ ≤ 4 * (|derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t| + |deriv (fun y ↦ u t y) xₜ|) := by
          nlinarith [hu_box.2.2.1.2, abs_nonneg (derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t),
            abs_nonneg (deriv (fun y ↦ u t y) xₜ)]
  have hdiv_eq : 1 / (8 * (T₀ - t)) = (1 / (2 * (T₀ - t))) / 4 := by ring
  have hnorm_ge : ENNReal.ofReal (1 / (8 * (T₀ - t))) ≤
      eulerDerivNormAt (exteriorDomain 3 u t) u v t := by
    rw [eulerDerivNormAt_def]
    calc ENNReal.ofReal (1 / (8 * (T₀ - t)))
      _ ≤ ENNReal.ofReal (|derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t| + |deriv (fun y ↦ u t y) xₜ|) :=
          ENNReal.ofReal_le_ofReal (by linarith only [hds_lo, hds_hi, hdiv_eq])
      _ = ENNReal.ofReal |derivWithin (fun τ ↦ u τ xₜ) (Ici 0) t| +
            ENNReal.ofReal |deriv (fun y ↦ u t y) xₜ| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ pairLinfENNNormOn (exteriorDomain 3 u t)
            (fun x ↦ derivWithin (fun τ ↦ u τ x) (Ici 0) t)
            (fun x ↦ derivWithin (fun τ ↦ v τ x) (Ici 0) t) +
          pairLinfENNNormOn (exteriorDomain 3 u t)
            (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x) :=
        add_le_add
          ((ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans
            (le_pairLinfENNNormOn (fun x ↦ derivWithin (fun τ ↦ u τ x) (Ici 0) t)
              (fun x ↦ derivWithin (fun τ ↦ v τ x) (Ici 0) t) hxₜ))
          ((ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans
            (le_pairLinfENNNormOn (fun x ↦ deriv (fun y ↦ u t y) x)
              (fun x ↦ deriv (fun y ↦ v t y) x) hxₜ))
  have hbig : b < 1 / (8 * (T₀ - t)) := by
    have hmul : (b + 1) * (T₀ - t) ≤ 1 / 16 :=
      (mul_le_mul_of_nonneg_left hδ_inv (by positivity)).trans_eq
        (by field_simp [(by positivity : 0 < b + 1).ne'])
    exact (lt_div_iff₀ (by linarith only [ht_lt])).mpr (by nlinarith [ht_lt])
  refine ⟨t, ⟨(le_max_right 0 t₀).trans_lt ht_gt, ht_lt⟩, ?_⟩
  rw [← ENNReal.ofReal_toReal hB_top.ne]
  exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos one_pos (by linarith only [ht_lt]))).mpr
    hbig).trans_le hnorm_ge

/-- **Joint satisfiability witness (non-zero damped $\gamma = 2$ with `canonicalDamping`)**:
initial data $(0, \mathrm{scaledQuinticStep}\,(-1/4)\,L\,0)$ and $a = \mathrm{canonicalDamping}$
($C_a = 3 + 2\pi$) satisfy all Theorem 1.1 hypotheses jointly at $x_0 = 0$, proving $T^* < \infty$,
$T^* \le C \varepsilon^{-1}$, and global `limsup = ⊤` of `eulerTotalNormAt`. -/
theorem theorem_main5_damped_witness :
    let Ca : ℝ := 3 + 2 * Real.pi
    let L : ℝ := max 4 (4 * blowUpThreshold 2 Ca 0 (2 / 15))
    let ψ : ℝ → ℝ := scaledQuinticStep (-1 / 4) L 0
    IsSeparatedDampingBound canonicalDamping canonicalDampingTime canonicalDampingSpace Ca ∧
      canonicalDamping ≠ 0 ∧ IsBoundedC1Real (0 : ℝ → ℝ) ∧ IsBoundedC1Real ψ ∧
      (∃ K : ℝ, blowUpThreshold 2 Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) ≤ K ∧
        deriv ψ 0 ≤ -K) ∧
      0 < blowUpEps0 2 Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) ∧
      ∀ ε ∈ Ioc 0 (blowUpEps0 2 Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ)),
        eulerMaxLifespan 2 canonicalDamping (perturbedInitU ε 0) (perturbedInitV ε ψ) < ⊤ ∧
          (eulerMaxLifespan 2 canonicalDamping (perturbedInitU ε 0) (perturbedInitV ε ψ)).toReal ≤
            blowUpLifespanConst 2 Ca (c1RealNorm (0 : ℝ → ℝ)) (linfRealNorm ψ) * ε⁻¹ ∧
          Filter.limsup
              (eulerTotalNormAt 2
                (eulerMaxSolU 2 canonicalDamping (perturbedInitU ε 0) (perturbedInitV ε ψ))
                (eulerMaxSolV 2 canonicalDamping (perturbedInitU ε 0) (perturbedInitV ε ψ)))
              (𝓝[<] (eulerMaxLifespan 2 canonicalDamping (perturbedInitU ε 0)
                (perturbedInitV ε ψ)).toReal) = ⊤ := by
  intro Ca L ψ
  have hγ : (1 : ℝ) < 2 := by norm_num
  have hne : canonicalDamping ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrFun h0 0) 0; rw [canonicalDamping_def] at hval; norm_num at hval
  obtain ⟨_, hψ, _, hK, hderiv0, hε_pos⟩ := witness_profile_props (Ca := Ca) hγ
  refine ⟨isSeparatedDampingBound_canonicalDamping, hne, isBoundedC1Real_zero, hψ,
    ⟨L / 4, hK, hderiv0⟩, hε_pos, fun ε ⟨hε0, hε⟩ ↦ ?_⟩
  have hlife := main_blowup_lifespan_le hγ isSeparatedDampingBound_canonicalDamping
    isBoundedC1Real_zero hψ hK hderiv0 hε0 hε
  exact ⟨hlife.1, hlife.2, main_blowup_totalNorm_limsup hγ isSeparatedDampingBound_canonicalDamping
    isBoundedC1Real_zero hψ hK hderiv0 hε0 hε⟩

end JointWitnesses

end Papers.arxiv_2212_11072
