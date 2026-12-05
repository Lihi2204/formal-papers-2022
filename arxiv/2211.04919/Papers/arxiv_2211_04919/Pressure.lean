module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04919.Entropy
public import Papers.arxiv_2211_04919.SpectralRadius
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Topological Pressure and Equilibrium States for Iterated Function Systems with Measures

Formalization of topological pressure $P(\psi)$, the variational principle, the eigenmeasure
lower bound, equilibrium states, existence of equilibrium states via weak$^*$ upper
semicontinuity on $\mathcal{H}(\mathcal{R})$, the Ruelle–Perron–Frobenius pressure identity
$P(\psi) = \ln \rho(B_{q^\psi})$ with constructive equilibrium states, and the specialization to
inverse branches of the one-sided shift, from Section 5 (`\label{entropy-and-pressure}`,
lines 943–1164) of Jader E. Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic
formalism for general iterated function systems with measures* (`arXiv:2211.04919v1`,
https://arxiv.org/abs/2211.04919).

## Main declarations

- `potentialFiberMeasure`, `isMeasuredIFS_potentialFiberMeasure`,
  `ifsTransferOp_potentialFiberMeasure_apply`: potential-weighted `IFSm` $\mathcal{R}_\psi$
  with $dq_x^\psi(\theta) = \psi(\tau_\theta(x))\,d\mu(\theta)$ and identity
  $B_{q^\psi}(g) = B_\mu(g \cdot \psi)$.
- `ifsPressure`, `ifsPressure_eq_iSup_variationalEntropy_add_integral`, `ifsPressure_ne_top`,
  `ifsPressure_ne_bot`, `ifsRealPressure`, `coe_ifsRealPressure`: topological pressure $P(\psi)$
  (Definition 5.7), variational principle (Lemma 5.8), and finiteness.
- `normalizedPotentialFiberMeasure`, `isNormalizedMeasuredIFS_normalizedPotential`,
  `integral_log_ifsConstTransferOp_le_ifsPressure`: normalized potential `IFSm` and Remark 5.9
  eigenmeasure lower bound.
- `IsIFSEquilibriumState`, `continuous_probabilityMeasure_map_of_continuous`,
  `exists_equilibriumState`: equilibrium states (Definition 5.10), pushforward weak$^*$ continuity
  (Lemma 5.11), and existence of equilibrium states (Theorem 5.12).
- `ifsPressure_and_equilibriumState_of_eigenfunction`, `ifsPressure_eq_log_of_eigenfunction`,
  `ifsPressure_eq_log_gelfandRadius`, `isIFSEquilibriumState_normalizedLifting_of_eigenfunction`:
  RPF pressure identity $P(\psi) = \ln \rho(B_{q^\psi})$ and constructive equilibrium state from a
  positive continuous eigenfunction.
- `shiftInvBranch`, `isContinuousIFS_shiftInvBranch`, `ruelleTransferOp`,
  `ifsTransferOp_potential_exp_eq_ruelleTransferOp`,
  `ifsPressure_shift_exp_eq_log_of_eigenfunction`: shift-space inverse branches and Ruelle
  operator specialization (Remark 5.13).

## Source correspondence

- `arXiv:2211.04919v1`, Section 5 (`\label{entropy-and-pressure}`, lines 943–1164):
  - Definition 5.7:
    `potentialFiberMeasure`, `isMeasuredIFS_potentialFiberMeasure`, `ifsPressure`,
    `ifsRealPressure`.
  - Lemma 5.8:
    `ifsPressure_eq_iSup_variationalEntropy_add_integral`.
  - Remark 5.9 (lines 976–987): `normalizedPotentialFiberMeasure`,
    `isNormalizedMeasuredIFS_normalizedPotential`, `integral_log_ifsConstTransferOp_le_ifsPressure`.
  - Definition 5.10 (lines 989–994): `IsIFSEquilibriumState`.
  - Lemma 5.11 (lines 996–1006): `continuous_probabilityMeasure_map_of_continuous`.
  - Theorem 5.12 (lines 1056–1059): `exists_equilibriumState`.
  - RPF pressure identity (lines 1105–1128):
    `ifsPressure_and_equilibriumState_of_eigenfunction`, `ifsPressure_eq_log_of_eigenfunction`,
    `ifsPressure_eq_log_gelfandRadius`,
    `isIFSEquilibriumState_normalizedLifting_of_eigenfunction`.
  - Remark 5.13 (lines 1130–1164): `shiftInvBranch`, `isContinuousIFS_shiftInvBranch`,
    `ruelleTransferOp`, `ifsTransferOp_potential_exp_eq_ruelleTransferOp`,
    `ifsPressure_shift_exp_eq_log_of_eigenfunction`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 1. Potential-Weighted IFSm and Topological Pressure -/

section Pressure

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- Potential-weighted fiber measure $dq_x^\psi(\theta) = \psi(\tau_\theta(x))\,d\mu(\theta)$ on
$\Theta$ associated to a continuous IFS $\tau$, an *a priori* probability $\mu \in
\mathscr{M}_1(\Theta)$, and a continuous potential $\psi \in C(X, \mathbb{R})$ (Definition 5.7). -/
noncomputable def potentialFiberMeasure (τ : Θ → X → X) (μ : ProbabilityMeasure Θ)
    (ψ : C(X, ℝ)) (x : X) : Measure Θ :=
  (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (ψ (τ θ x)))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Θ] [CompactSpace Θ]
  [BorelSpace Θ] in
theorem potentialFiberMeasure_def (τ : Θ → X → X) (μ : ProbabilityMeasure Θ)
    (ψ : C(X, ℝ)) (x : X) :
    potentialFiberMeasure τ μ ψ x =
      (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (ψ (τ θ x))) := by rfl

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace Θ] in
/-- Bochner integral against `potentialFiberMeasure τ μ ψ x` for nonnegative continuous $\psi$. -/
theorem integral_potentialFiberMeasure {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ_nn : ∀ x : X, 0 ≤ ψ x) (x : X) (g : Θ → ℝ) :
    ∫ θ, g θ ∂potentialFiberMeasure τ μ ψ x = ∫ θ, ψ (τ θ x) * g θ ∂(μ : Measure Θ) := by
  have hm : Measurable (fun θ : Θ ↦ ENNReal.ofReal (ψ (τ θ x))) :=
    (ψ.continuous.comp (hτ.continuous_eval x)).measurable.ennreal_ofReal
  rw [potentialFiberMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hψ_nn (τ θ x)), smul_eq_mul]

/-- When $X$ is nonempty and $\psi > 0$, `(τ, potentialFiberMeasure τ μ ψ)` is an `IFSm`. -/
theorem isMeasuredIFS_potentialFiberMeasure [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    IsMeasuredIFS τ (potentialFiberMeasure τ μ ψ) := by
  rw [isMeasuredIFS_iff_continuousMap]
  have hreal_eq : ∀ x : X,
      (potentialFiberMeasure τ μ ψ x).real Set.univ = ifsConstTransferOp hτ μ ψ x := fun x ↦ by
    rw [Measure.real, potentialFiberMeasure_def, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have hint : Integrable (fun θ : Θ ↦ ψ (τ θ x)) (μ : Measure Θ) :=
      (ψ.continuous.comp (hτ.continuous_eval x)).integrable_of_compactSpace
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun θ ↦ (hψ (τ θ x)).le),
      ENNReal.toReal_ofReal (integral_nonneg fun θ ↦ (hψ (τ θ x)).le), ifsConstTransferOp_apply]
  have hfin : ∀ x : X, IsFiniteMeasure (potentialFiberMeasure τ μ ψ x) := fun x ↦ ⟨by
    rw [potentialFiberMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun θ : Θ ↦ ψ (τ θ x)) (μ : Measure Θ) :=
      (ψ.continuous.comp (hτ.continuous_eval x)).integrable_of_compactSpace
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun θ ↦ (hψ (τ θ x)).le)]
    exact ENNReal.ofReal_lt_top⟩
  have hbdd : BddAbove
      ((fun x : X ↦ (potentialFiberMeasure τ μ ψ x).real Set.univ) '' Set.univ) := by
    refine ⟨‖ifsConstTransferOp hτ μ ψ‖, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [hreal_eq]
    exact (Real.le_norm_self _).trans ((ifsConstTransferOp hτ μ ψ).norm_coe_le_norm x)
  have hinf : 0 < infMass (potentialFiberMeasure τ μ ψ) := by
    obtain ⟨x_min, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (ifsConstTransferOp hτ μ ψ).continuous.continuousOn
    have hpos : 0 < ifsConstTransferOp hτ μ ψ x_min := ifsConstTransferOp_pos hτ μ hψ x_min
    rw [infMass_def]
    refine hpos.trans_le (le_csInf (Set.univ_nonempty.image _) ?_)
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [hreal_eq]
    exact hmin (Set.mem_univ x)
  have hmeas : ∀ A : Set Θ, MeasurableSet A →
      Measurable (fun x : X ↦ potentialFiberMeasure τ μ ψ x A) := fun A hA ↦ by
    have hm0 : Measurable (fun p : X × Θ ↦ ENNReal.ofReal (ψ (τ p.2 p.1))) :=
      (ψ.continuous.comp (hτ.continuous_uncurry.comp continuous_swap)).measurable.ennreal_ofReal
    have hjoint : Measurable (fun p : X × Θ ↦
        (Set.univ ×ˢ A).indicator (fun q : X × Θ ↦ ENNReal.ofReal (ψ (τ q.2 q.1))) p) :=
      hm0.indicator (MeasurableSet.univ.prod hA)
    have heq : (fun x : X ↦ potentialFiberMeasure τ μ ψ x A) =
        fun x : X ↦ ∫⁻ θ, (Set.univ ×ˢ A).indicator
          (fun q : X × Θ ↦ ENNReal.ofReal (ψ (τ q.2 q.1))) (x, θ) ∂(μ : Measure Θ) := by
      ext x
      rw [potentialFiberMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA]
      refine lintegral_congr fun θ ↦ ?_
      by_cases hθ : θ ∈ A <;> simp [hθ]
    rw [heq]
    exact hjoint.lintegral_prod_right'
  have hcont : ∀ g : C(Θ, ℝ),
      Continuous (fun x : X ↦ ∫ θ, g θ ∂potentialFiberMeasure τ μ ψ x) := fun g ↦ by
    have heq : (fun x : X ↦ ∫ θ, g θ ∂potentialFiberMeasure τ μ ψ x) =
        fun x : X ↦ ∫ θ, ψ (τ θ x) * g θ ∂(μ : Measure Θ) :=
      funext fun x ↦ integral_potentialFiberMeasure hτ μ (fun y ↦ (hψ y).le) x g
    rw [heq, Metric.continuous_iff]
    intro x₀ ε hε
    let Φ : C(Θ × X, ℝ) := ⟨fun p : Θ × X ↦ ψ (τ p.1 p.2) * g p.1,
      (ψ.continuous.comp hτ.continuous_uncurry).mul (g.continuous.comp continuous_fst)⟩
    have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous Φ.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hi1 : Integrable (fun θ : Θ ↦ ψ (τ θ x) * g θ) (μ : Measure Θ) :=
      ((ψ.continuous.comp (hτ.continuous_eval x)).mul g.continuous).integrable_of_compactSpace
    have hi2 : Integrable (fun θ : Θ ↦ ψ (τ θ x₀) * g θ) (μ : Measure Θ) :=
      ((ψ.continuous.comp (hτ.continuous_eval x₀)).mul g.continuous).integrable_of_compactSpace
    rw [Real.dist_eq, ← integral_sub hi1 hi2]
    calc
      |∫ θ, (ψ (τ θ x) * g θ - ψ (τ θ x₀) * g θ) ∂(μ : Measure Θ)|
        ≤ ∫ θ, |ψ (τ θ x) * g θ - ψ (τ θ x₀) * g θ| ∂(μ : Measure Θ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _, ε / 2 ∂(μ : Measure Θ) := by
          refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun θ ↦ ?_
          have hd : dist (θ, x) (θ, x₀) < δ := by simpa [Prod.dist_eq] using hx
          have hlt := hδ hd
          rw [Real.dist_eq] at hlt
          exact le_of_lt hlt
      _ < ε := by simp [probReal_univ]; linarith
  exact ⟨hτ, ⟨hfin, hbdd⟩, ⟨Set.univ_nonempty, hinf⟩, hmeas, hcont⟩

/-- Transfer operator identity $B_{q^\psi}(g)(x) = B_\mu(g \cdot \psi)(x)$ (Lemma 5.8). -/
@[grind =]
theorem ifsTransferOp_potentialFiberMeasure_apply [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    (g : C(X, ℝ)) (x : X) :
    ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) g x =
      ifsConstTransferOp hτ μ (g * ψ) x := by
  rw [ifsTransferOp_apply,
    integral_potentialFiberMeasure hτ μ (fun y ↦ (hψ y).le) x (fun θ ↦ g (τ θ x)),
    ifsConstTransferOp_apply]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [ContinuousMap.mul_apply]
  ring

/-- Functional identity $B_{q^\psi}(g) = B_\mu(g \cdot \psi)$ in $C(X, \mathbb{R})$. -/
theorem ifsTransferOp_potentialFiberMeasure_eq [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    (g : C(X, ℝ)) :
    ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) g =
      ifsConstTransferOp hτ μ (g * ψ) :=
  ContinuousMap.ext fun x ↦ ifsTransferOp_potentialFiberMeasure_apply hτ μ hψ g x

/-- Topological pressure $P(\psi) = \sup_{\hat{\nu} \in \mathcal{H}(\mathcal{R})}
\inf_{g \in C(X, \mathbb{R}),\, g > 0} \int_X \ln \frac{B_{q^\psi}(g)}{g}\, d\nu$ in `EReal`,
where $\nu = \pi_{X*} \hat{\nu}$ (Definition 5.7, eq. `\eqref{pressure sup inf}`). -/
noncomputable def ifsPressure [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) : EReal :=
  ⨆ νHat : {νHat : ProbabilityMeasure (X × Θ) // νHat ∈ holonomicProbSet τ},
    ⨅ g : {g : C(X, ℝ) // ∀ x : X, 0 < g x},
      ((∫ x, Real.log (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) g.1 x / g.1 x)
        ∂(fstMarginal νHat.1 : Measure X) : ℝ) : EReal)

theorem ifsPressure_def [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    ifsPressure hτ μ hψ =
      ⨆ νHat : {νHat : ProbabilityMeasure (X × Θ) // νHat ∈ holonomicProbSet τ},
        ⨅ g : {g : C(X, ℝ) // ∀ x : X, 0 < g x},
          ((∫ x, Real.log
              (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) g.1 x / g.1 x)
            ∂(fstMarginal νHat.1 : Measure X) : ℝ) : EReal) := by rfl

private lemma iInf_add_coe_real {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨅ i : ι, (f i + (r : EReal))) = (⨅ i : ι, f i) + (r : EReal) := by
  refine le_antisymm ?_ ?_
  · have hstep :
        ∀ a : EReal, a ≤ ⨅ i : ι, (f i + (r : EReal)) → a - (r : EReal) ≤ ⨅ i : ι, f i := by
      intro a ha
      refine le_iInf fun i ↦ ?_
      have hi : a ≤ f i + (r : EReal) := ha.trans (iInf_le _ i)
      induction a using EReal.rec with
      | bot => simp
      | top =>
        have htop_all : ∀ j : ι, f j = ⊤ := fun j ↦ by
          have hj : ⊤ ≤ f j + (r : EReal) := ha.trans (iInf_le _ j)
          have htop : f j + (r : EReal) = ⊤ := top_le_iff.mp hj
          induction hfj : f j using EReal.rec with
          | bot => simp [hfj] at htop
          | top => rfl
          | coe y =>
            rw [hfj, ← EReal.coe_add] at htop
            exact absurd htop (EReal.coe_ne_top (y + r))
        rw [htop_all i]
        exact le_top
      | coe x =>
        induction hfi : f i using EReal.rec with
        | bot =>
          rw [hfi] at hi
          exact absurd hi (not_le_of_gt (by simp))
        | top => simp
        | coe y =>
          rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
    have h1 := hstep (⨅ i : ι, (f i + (r : EReal))) le_rfl
    have h2 : ((⨅ i : ι, (f i + (r : EReal))) - (r : EReal)) + (r : EReal) ≤
        (⨅ i : ι, f i) + (r : EReal) := add_le_add_left h1 (r : EReal)
    have hcancel : ∀ z : EReal, (z - (r : EReal)) + (r : EReal) = z := fun z ↦ by
      induction z using EReal.rec with
      | bot => simp
      | top => simp
      | coe x => rw [← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring
    rwa [hcancel] at h2
  · refine le_iInf fun i ↦ add_le_add_left (iInf_le f i) (r : EReal)

/-- **Lemma 5.8**: variational principle representation of
topological pressure,
$P(\psi) = \sup_{\hat{\nu} \in \mathcal{H}(\mathcal{R})} \left\{ h_v^\mu(\hat{\nu}) +
\int_X \ln \psi \, d\nu \right\}$. -/
theorem ifsPressure_eq_iSup_variationalEntropy_add_integral [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    ifsPressure hτ μ hψ =
      ⨆ νHat : {νHat : ProbabilityMeasure (X × Θ) // νHat ∈ holonomicProbSet τ},
        (variationalEntropy hτ μ νHat.1 +
          ((∫ x, Real.log (ψ x) ∂(fstMarginal νHat.1 : Measure X) : ℝ) : EReal)) := by
  rw [ifsPressure_def]
  refine iSup_congr fun νHat ↦ ?_
  let r : ℝ := ∫ x, Real.log (ψ x) ∂(fstMarginal νHat.1 : Measure X)
  let logψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩
  have hterm : ∀ g : {g : C(X, ℝ) // ∀ x : X, 0 < g x},
      ((∫ x, Real.log
          (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) g.1 x / g.1 x)
        ∂(fstMarginal νHat.1 : Measure X) : ℝ) : EReal) =
      ((∫ x, Real.log (ifsConstTransferOp hτ μ (g.1 * ψ) x / (g.1 * ψ) x)
        ∂(fstMarginal νHat.1 : Measure X) : ℝ) : EReal) + (r : EReal) := by
    intro g
    have hgψ : ∀ x : X, 0 < (g.1 * ψ) x := fun x ↦ mul_pos (g.2 x) (hψ x)
    have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ (g.1 * ψ) x :=
      ifsConstTransferOp_pos hτ μ hgψ
    let logRatio : C(X, ℝ) :=
      ⟨fun x ↦ Real.log (ifsConstTransferOp hτ μ (g.1 * ψ) x / (g.1 * ψ) x),
        ((ifsConstTransferOp hτ μ (g.1 * ψ)).continuous.div (g.1 * ψ).continuous
          fun x ↦ (hgψ x).ne').log fun x ↦ (div_pos (hBpos x) (hgψ x)).ne'⟩
    have heq_fn : (fun x : X ↦ Real.log
        (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) g.1 x / g.1 x)) =
        fun x ↦ logRatio x + logψ x := by
      ext x
      rw [ifsTransferOp_potentialFiberMeasure_apply (hτ := hτ) (hψ := hψ)]
      have hdiv : ifsConstTransferOp hτ μ (g.1 * ψ) x / g.1 x =
          (ifsConstTransferOp hτ μ (g.1 * ψ) x / (g.1 * ψ) x) * ψ x := by
        dsimp only [ContinuousMap.mul_apply]
        field_simp [(g.2 x).ne', (hψ x).ne']
      rw [hdiv, Real.log_mul (div_pos (hBpos x) (hgψ x)).ne' (hψ x).ne']
      rfl
    rw [heq_fn, integral_add logRatio.continuous.integrable_of_compactSpace
      logψ.continuous.integrable_of_compactSpace, EReal.coe_add]
    rfl
  simp_rw [hterm]
  rw [iInf_add_coe_real, variationalEntropy_def]
  congr 1
  let e : {g : C(X, ℝ) // ∀ x : X, 0 < g x} ≃ {u : C(X, ℝ) // ∀ x : X, 0 < u x} :=
    { toFun := fun g ↦ ⟨g.1 * ψ, fun x ↦ mul_pos (g.2 x) (hψ x)⟩
      invFun := fun u ↦
        ⟨⟨fun x ↦ u.1 x / ψ x, u.1.continuous.div ψ.continuous fun x ↦ (hψ x).ne'⟩,
          fun x ↦ div_pos (u.2 x) (hψ x)⟩
      left_inv := fun g ↦
        Subtype.ext (ContinuousMap.ext fun x ↦ mul_div_cancel_right₀ _ (hψ x).ne')
      right_inv := fun u ↦
        Subtype.ext (ContinuousMap.ext fun x ↦ div_mul_cancel₀ _ (hψ x).ne') }
  exact e.iInf_congr fun _ ↦ rfl

/-- Upper bound $P(\psi) \le \ln M$ whenever $\psi(x) \le M$ for all $x \in X$ ($M > 0$). -/
theorem ifsPressure_le_log_of_le [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {M : ℝ} (_hM_pos : 0 < M) (hM : ∀ x : X, ψ x ≤ M) :
    ifsPressure hτ μ hψ ≤ (Real.log M : EReal) := by
  rw [ifsPressure_def]
  refine iSup_le fun νHat ↦ ?_
  refine (iInf_le _ ⟨1, fun _ ↦ zero_lt_one⟩).trans (EReal.coe_le_coe_iff.mpr ?_)
  have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ ψ x := ifsConstTransferOp_pos hτ μ hψ
  let logBψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ifsConstTransferOp hτ μ ψ x),
    (ifsConstTransferOp hτ μ ψ).continuous.log fun x ↦ (hBpos x).ne'⟩
  have heq : (fun x : X ↦ Real.log
      (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) 1 x / (1 : C(X, ℝ)) x)) =
      fun x ↦ logBψ x := by
    ext x
    rw [ifsTransferOp_potentialFiberMeasure_apply (hτ := hτ) (hψ := hψ),
      one_mul, ContinuousMap.one_apply, div_one]
    rfl
  rw [heq]
  calc
    ∫ x, logBψ x ∂(fstMarginal νHat.1 : Measure X)
      ≤ ∫ _, Real.log M ∂(fstMarginal νHat.1 : Measure X) := by
        refine integral_mono logBψ.continuous.integrable_of_compactSpace (integrable_const _)
          fun x ↦ Real.log_le_log (hBpos x) ?_
        rw [ifsConstTransferOp_apply]
        calc
          ∫ θ, ψ (τ θ x) ∂(μ : Measure Θ)
            ≤ ∫ _, M ∂(μ : Measure Θ) :=
              integral_mono (ψ.continuous.comp (hτ.continuous_eval x)).integrable_of_compactSpace
                (integrable_const _) fun θ ↦ hM (τ θ x)
          _ = M := by simp [probReal_univ]
    _ = Real.log M := by simp [probReal_univ]

/-- Topological pressure $P(\psi)$ never attains $+\infty$. -/
theorem ifsPressure_ne_top [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    ifsPressure hτ μ hψ ≠ ⊤ := by
  obtain ⟨x_max, -, hmax⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty ψ.continuous.continuousOn
  exact ((ifsPressure_le_log_of_le hτ μ hψ (hψ x_max) fun x ↦ hmax (Set.mem_univ x)).trans_lt
    (EReal.coe_lt_top _)).ne

/-- Lower bound $\ln m \le P(\psi)$ whenever $0 < m \le \psi(x)$ for all $x \in X$. -/
theorem log_le_ifsPressure_of_le [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {m : ℝ} (hm_pos : 0 < m) (hm : ∀ x : X, m ≤ ψ x) :
    (Real.log m : EReal) ≤ ifsPressure hτ μ hψ := by
  have hRμ := isNormalizedMeasuredIFS_const hτ μ
  obtain ⟨-, ν₀, hν₀⟩ := exists_invariant_prob_of_normalized hRμ
  obtain ⟨hhol, hmarg, -⟩ := holonomicLiftingOfNormalized hRμ hν₀
  let νHat₀ := normalizedLifting hRμ ν₀
  have hv0 : variationalEntropy hτ μ νHat₀ = 0 :=
    variationalEntropy_eq_zero_of_invariant hτ μ (by rwa [hmarg])
  rw [ifsPressure_eq_iSup_variationalEntropy_add_integral]
  refine le_trans ?_ (le_iSup _ ⟨νHat₀, hhol⟩)
  dsimp only
  rw [hv0, zero_add, hmarg, EReal.coe_le_coe_iff]
  let logψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩
  calc
    Real.log m = ∫ _, Real.log m ∂(ν₀ : Measure X) := by simp [probReal_univ]
    _ ≤ ∫ x, logψ x ∂(ν₀ : Measure X) :=
        integral_mono (integrable_const _) logψ.continuous.integrable_of_compactSpace
          fun x ↦ Real.log_le_log hm_pos (hm x)

/-- Topological pressure $P(\psi)$ never attains $-\infty$. -/
theorem ifsPressure_ne_bot [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    ifsPressure hτ μ hψ ≠ ⊥ := by
  obtain ⟨x_min, -, hmin⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty ψ.continuous.continuousOn
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _)
    (log_le_ifsPressure_of_le hτ μ hψ (hψ x_min) fun x ↦ hmin (Set.mem_univ x))).ne'

/-- Real-valued topological pressure $P(\psi) \in \mathbb{R}$. -/
noncomputable def ifsRealPressure [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) : ℝ :=
  (ifsPressure hτ μ hψ).toReal

theorem ifsRealPressure_def [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    ifsRealPressure hτ μ hψ = (ifsPressure hτ μ hψ).toReal := by rfl

/-- Exact coercion identity `(ifsRealPressure hτ μ hψ : EReal) = ifsPressure hτ μ hψ`. -/
@[simp, grind =]
theorem coe_ifsRealPressure [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    (ifsRealPressure hτ μ hψ : EReal) = ifsPressure hτ μ hψ :=
  EReal.coe_toReal (ifsPressure_ne_top hτ μ hψ) (ifsPressure_ne_bot hτ μ hψ)

/-! ### 2. Normalized Potential IFSm and Eigenmeasure Lower Bound (Remark 5.9) -/

/-- Normalized potential fiber measure
$d\tilde{q}_x^\psi(\theta) = \frac{\psi(\tau_\theta(x))}{B_\mu(\psi)(x)}\,d\mu(\theta)$
(Remark 5.9). -/
noncomputable def normalizedPotentialFiberMeasure [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (ψ : C(X, ℝ)) (x : X) : Measure Θ :=
  (μ : Measure Θ).withDensity
    (fun θ ↦ ENNReal.ofReal (ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x))

omit [BorelSpace X] in
theorem normalizedPotentialFiberMeasure_def [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (ψ : C(X, ℝ)) (x : X) :
    normalizedPotentialFiberMeasure hτ μ ψ x =
      (μ : Measure Θ).withDensity
        (fun θ ↦ ENNReal.ofReal (ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x)) := by rfl

omit [BorelSpace X] in
/-- Bochner integral against `normalizedPotentialFiberMeasure hτ μ ψ x` for strictly positive
continuous $\psi$. -/
theorem integral_normalizedPotentialFiberMeasure [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    (x : X) (g : Θ → ℝ) :
    ∫ θ, g θ ∂normalizedPotentialFiberMeasure hτ μ ψ x =
      ∫ θ, (ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x) * g θ ∂(μ : Measure Θ) := by
  have hBpos : 0 < ifsConstTransferOp hτ μ ψ x := ifsConstTransferOp_pos hτ μ hψ x
  have hm : Measurable
      (fun θ : Θ ↦ ENNReal.ofReal (ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x)) :=
    ((ψ.continuous.comp (hτ.continuous_eval x)).div_const _).measurable.ennreal_ofReal
  rw [normalizedPotentialFiberMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (hψ (τ θ x)).le hBpos.le), smul_eq_mul]

/-- The normalized potential fiber family $(\tau, \tilde{q}^\psi)$ is a normalized `IFSm`. -/
theorem isNormalizedMeasuredIFS_normalizedPotential [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    IsNormalizedMeasuredIFS τ (normalizedPotentialFiberMeasure hτ μ ψ) := by
  have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ ψ x := ifsConstTransferOp_pos hτ μ hψ
  refine isNormalizedMeasuredIFS_of_continuous_integral hτ (fun x ↦ ⟨?_⟩) ?_
  · rw [normalizedPotentialFiberMeasure_def, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have hint : Integrable (fun θ : Θ ↦ ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x) (μ : Measure Θ) :=
      ((ψ.continuous.comp (hτ.continuous_eval x)).div_const _).integrable_of_compactSpace
    have hnn : ∀ θ : Θ, 0 ≤ ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x :=
      fun θ ↦ div_nonneg (hψ (τ θ x)).le (hBpos x).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      integral_div, ← ifsConstTransferOp_apply hτ μ ψ x, div_self (hBpos x).ne', ENNReal.ofReal_one]
  · intro g
    have heq : (fun x : X ↦ ∫ θ, g θ ∂normalizedPotentialFiberMeasure hτ μ ψ x) =
        fun x : X ↦ ∫ θ, (ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x) * g θ ∂(μ : Measure Θ) :=
      funext fun x ↦ integral_normalizedPotentialFiberMeasure hτ μ hψ x g
    rw [heq, Metric.continuous_iff]
    intro x₀ ε hε
    let Φ : C(Θ × X, ℝ) :=
      ⟨fun p : Θ × X ↦ (ψ (τ p.1 p.2) / ifsConstTransferOp hτ μ ψ p.2) * g p.1,
        (((ψ.continuous.comp hτ.continuous_uncurry).div
          ((ifsConstTransferOp hτ μ ψ).continuous.comp continuous_snd)
          fun p ↦ (hBpos p.2).ne').mul (g.continuous.comp continuous_fst))⟩
    have huc : UniformContinuous Φ := CompactSpace.uniformContinuous_of_continuous Φ.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    have hi1 : Integrable (fun θ : Θ ↦ Φ (θ, x)) (μ : Measure Θ) :=
      (Φ.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_compactSpace
    have hi2 : Integrable (fun θ : Θ ↦ Φ (θ, x₀)) (μ : Measure Θ) :=
      (Φ.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_compactSpace
    change |∫ θ, Φ (θ, x) ∂(μ : Measure Θ) - ∫ θ, Φ (θ, x₀) ∂(μ : Measure Θ)| < ε
    rw [← integral_sub hi1 hi2]
    calc
      |∫ θ, (Φ (θ, x) - Φ (θ, x₀)) ∂(μ : Measure Θ)|
        ≤ ∫ θ, |Φ (θ, x) - Φ (θ, x₀)| ∂(μ : Measure Θ) := abs_integral_le_integral_abs
      _ ≤ ∫ _, ε / 2 ∂(μ : Measure Θ) := by
          refine integral_mono (hi1.sub hi2).abs (integrable_const _) fun θ ↦ ?_
          have hd : dist (θ, x) (θ, x₀) < δ := by simpa [Prod.dist_eq] using hx
          have hlt := hδ hd
          rw [Real.dist_eq] at hlt
          exact le_of_lt hlt
      _ < ε := by simp [probReal_univ]; linarith

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private lemma ae_eq_kernelRadonNikodym_of_withDensity {κ : Kernel X Θ} [IsFiniteKernel κ]
    (μ : ProbabilityMeasure Θ) {x : X} {f : Θ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ θ : Θ, 0 ≤ f θ)
    (hwd : (μ : Measure Θ).withDensity (fun θ ↦ ENNReal.ofReal (f θ)) = κ x) :
    kernelRadonNikodym κ μ x =ᵐ[(μ : Measure Θ)] f := by
  have hac : κ x ≪ (μ : Measure Θ) := hwd ▸ withDensity_absolutelyContinuous _ _
  have h1 := withDensity_kernelRadonNikodym_eq (κ := κ) (μ := (μ : Measure Θ)) hac
  rw [← hwd] at h1
  have hm_rn : Measurable (fun θ : Θ ↦ ENNReal.ofReal (kernelRadonNikodym κ μ x θ)) :=
    ((measurable_kernelRadonNikodym κ μ).comp
      ((measurable_const (a := x)).prodMk measurable_id)).ennreal_ofReal
  have hr1 := Measure.rnDeriv_withDensity (μ : Measure Θ) hm_rn
  have hr2 := Measure.rnDeriv_withDensity (μ : Measure Θ) hf_meas.ennreal_ofReal
  rw [h1] at hr1
  filter_upwards [hr1, hr2] with θ hθ1 hθ2
  have h_enn : ENNReal.ofReal (kernelRadonNikodym κ μ x θ) = ENNReal.ofReal (f θ) :=
    hθ1.symm.trans hθ2
  have h_real := congrArg ENNReal.toReal h_enn
  rwa [ENNReal.toReal_ofReal (kernelRadonNikodym_nonneg κ μ x θ),
    ENNReal.toReal_ofReal (hf_nn θ)] at h_real

/-- **Remark 5.9**: if $\nu \in \mathscr{M}_1(X)$ is invariant under the Markov operator
$\mathcal{L}_{\tilde{q}^\psi}$ of the normalized potential `IFSm`, then
$\int_X \ln B_\mu(\psi)\, d\nu \le P(\psi)$. -/
theorem integral_log_ifsConstTransferOp_le_ifsPressure [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {ν : ProbabilityMeasure X}
    (hinv : ifsMarkovProb (isNormalizedMeasuredIFS_normalizedPotential hτ μ hψ) ν = ν) :
    ((∫ x, Real.log (ifsConstTransferOp hτ μ ψ x) ∂(ν : Measure X) : ℝ) : EReal) ≤
      ifsPressure hτ μ hψ := by
  let hR := isNormalizedMeasuredIFS_normalizedPotential hτ μ hψ
  obtain ⟨hhol, hmarg, hae⟩ := holonomicLiftingOfNormalized hR hinv
  set νHat := normalizedLifting hR ν
  have hBpos : ∀ x : X, 0 < ifsConstTransferOp hτ μ ψ x := ifsConstTransferOp_pos hτ μ hψ
  have hopt : IsOptimalFunction hτ μ νHat ψ := by
    rw [isOptimalFunction_iff]
    refine ⟨hψ, ?_⟩
    rw [hmarg]
    filter_upwards [hae] with x hx
    have hx_eq : fstCondKernel νHat x =
        (μ : Measure Θ).withDensity
          (fun θ ↦ ENNReal.ofReal (ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x)) := hx
    have hcont_dens : Continuous
        (fun θ : Θ ↦ ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x) :=
      (ψ.continuous.comp (hτ.continuous_eval x)).div_const _
    have hnn_dens : ∀ θ : Θ, 0 ≤ ψ (τ θ x) / ifsConstTransferOp hτ μ ψ x :=
      fun θ ↦ div_nonneg (hψ (τ θ x)).le (hBpos x).le
    exact ae_eq_kernelRadonNikodym_of_withDensity μ hcont_dens.measurable hnn_dens hx_eq.symm
  have hv_eq : variationalEntropy hτ μ νHat =
      ((∫ x, Real.log (ifsConstTransferOp hτ μ ψ x / ψ x) ∂(ν : Measure X) : ℝ) : EReal) := by
    have h1 := (averageEntropy_eq_variationalEntropy_of_isOptimalFunction hτ μ
      (mem_holonomicProbSet_iff.mp hhol) hopt).2
    rwa [hmarg] at h1
  rw [ifsPressure_eq_iSup_variationalEntropy_add_integral]
  refine le_trans ?_ (le_iSup _ ⟨νHat, hhol⟩)
  dsimp only
  rw [hmarg, hv_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  let logBψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ifsConstTransferOp hτ μ ψ x),
    (ifsConstTransferOp hτ μ ψ).continuous.log fun x ↦ (hBpos x).ne'⟩
  let logψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩
  have heq_sub : ∫ x, Real.log (ifsConstTransferOp hτ μ ψ x / ψ x) ∂(ν : Measure X) =
      ∫ x, Real.log (ifsConstTransferOp hτ μ ψ x) ∂(ν : Measure X) -
        ∫ x, Real.log (ψ x) ∂(ν : Measure X) := by
    have heq : (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ ψ x / ψ x)) =
        fun x ↦ logBψ x - logψ x := funext fun x ↦ Real.log_div (hBpos x).ne' (hψ x).ne'
    rw [heq, integral_sub logBψ.continuous.integrable_of_compactSpace
      logψ.continuous.integrable_of_compactSpace]
    rfl
  rw [heq_sub]
  linarith

/-! ### 3. Equilibrium States and Existence Theorem (Definition 5.10 – Theorem 5.12) -/

/-- An equilibrium state for $(\psi, \mu)$ is a holonomic probability measure
$\hat{\nu} \in \mathcal{H}(\mathcal{R})$ achieving the supremum in the variational principle:
$h_v^\mu(\hat{\nu}) + \int_X \ln \psi \, d\nu = P(\psi)$, where $\nu = \pi_{X*} \hat{\nu}$
(Definition 5.10). -/
def IsIFSEquilibriumState [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    (νHat : ProbabilityMeasure (X × Θ)) : Prop :=
  νHat ∈ holonomicProbSet τ ∧
    variationalEntropy hτ μ νHat +
      ((∫ x, Real.log (ψ x) ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) =
    ifsPressure hτ μ hψ

theorem isIFSEquilibriumState_def [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    (νHat : ProbabilityMeasure (X × Θ)) :
    IsIFSEquilibriumState hτ μ hψ νHat =
      (νHat ∈ holonomicProbSet τ ∧
        variationalEntropy hτ μ νHat +
          ((∫ x, Real.log (ψ x) ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) =
        ifsPressure hτ μ hψ) := by rfl

@[simp, grind =]
theorem isIFSEquilibriumState_iff [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {νHat : ProbabilityMeasure (X × Θ)} :
    IsIFSEquilibriumState hτ μ hψ νHat ↔
      νHat ∈ holonomicProbSet τ ∧
        variationalEntropy hτ μ νHat +
          ((∫ x, Real.log (ψ x) ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) =
        ifsPressure hτ μ hψ := by rfl

end Pressure

/-- **Lemma 5.11**: for any continuous map $T : Y \to X$ between topological spaces with Borel
$\sigma$-algebras, the push-forward map $\Phi_T : \mathscr{M}_1(Y) \to \mathscr{M}_1(X)$ is
weak$^*$ to weak$^*$ continuous. -/
theorem continuous_probabilityMeasure_map_of_continuous {Y X : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Y → X} (hT : Continuous T) :
    Continuous (fun νHat : ProbabilityMeasure Y ↦ ProbabilityMeasure.map νHat T) :=
  ProbabilityMeasure.continuous_map hT

section EquilibriumStates

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

private lemma isClosed_coe_le_upperSemicontinuous {Y : Type*} [TopologicalSpace Y]
    {H : Y → EReal} (hH : UpperSemicontinuous H) {c : Y → ℝ} (hc : Continuous c) :
    IsClosed {y : Y | (c y : EReal) ≤ H y} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y₀ hy₀
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy₀
  induction hHy : H y₀ using EReal.rec with
  | bot =>
    let m : ℝ := c y₀ - 1
    have h1 : ∀ᶠ y in 𝓝 y₀, H y < (m : EReal) :=
      upperSemicontinuous_iff.mp hH y₀ m (by simp [hHy])
    have h2 : ∀ᶠ y in 𝓝 y₀, (m : EReal) < (c y : EReal) :=
      (isOpen_lt continuous_const (EReal.continuous_coe_iff.mpr hc)).mem_nhds
        (by simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]; dsimp [m]; linarith)
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
    intro y ⟨hy1, hy2⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact hy1.trans hy2
  | top =>
    rw [hHy] at hy₀
    exact absurd hy₀ (not_lt_of_gt (EReal.coe_lt_top _))
  | coe v =>
    rw [hHy, EReal.coe_lt_coe_iff] at hy₀
    let m : ℝ := (v + c y₀) / 2
    have h1 : ∀ᶠ y in 𝓝 y₀, H y < (m : EReal) :=
      upperSemicontinuous_iff.mp hH y₀ m
        (by dsimp only [m]; rw [hHy, EReal.coe_lt_coe_iff]; linarith)
    have h2 : ∀ᶠ y in 𝓝 y₀, (m : EReal) < (c y : EReal) :=
      (isOpen_lt continuous_const (EReal.continuous_coe_iff.mpr hc)).mem_nhds
        (by simp only [Set.mem_ofPred_eq, EReal.coe_lt_coe_iff]; dsimp [m]; linarith)
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
    intro y ⟨hy1, hy2⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    exact hy1.trans hy2

/-- **Theorem 5.12 (Existence of Equilibrium States)**: for any continuous IFS $\tau$, Borel
probability $\mu$ on $\Theta$, and strictly positive continuous potential
$\psi \in C(X, \mathbb{R})$, the set of equilibrium states for $(\psi, \mu)$ is nonempty. -/
theorem exists_equilibriumState [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x) :
    ∃ νHat : ProbabilityMeasure (X × Θ), IsIFSEquilibriumState hτ μ hψ νHat := by
  have hΘ_ne : Nonempty Θ := μ.nonempty
  have hcomp : IsCompact (holonomicProbSet τ) := isCompact_holonomicProbSet hτ
  have hne : (holonomicProbSet τ).Nonempty := nonempty_holonomicProbSet hτ
  let logψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩
  let F : ProbabilityMeasure (X × Θ) → EReal := fun νHat ↦
    variationalEntropy hτ μ νHat +
      ((∫ x, logψ x ∂(fstMarginal νHat : Measure X) : ℝ) : EReal)
  have hint_cont : Continuous (fun νHat : ProbabilityMeasure (X × Θ) ↦
      ∫ x, logψ x ∂(fstMarginal νHat : Measure X)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap logψ).comp continuous_fstMarginal
  have husc : UpperSemicontinuous F := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    induction c using EReal.rec with
    | bot =>
      have heq : F ⁻¹' Set.Ici ⊥ = Set.univ := by ext; simp
      rw [heq]; exact isClosed_univ
    | top =>
      have heq : F ⁻¹' Set.Ici ⊤ = ∅ := by
        ext νHat
        simp only [Set.mem_preimage, Set.mem_Ici, top_le_iff, Set.mem_empty_iff_false, iff_false, F]
        induction hv : variationalEntropy hτ μ νHat using EReal.rec with
        | bot => simp
        | top => exact absurd hv (variationalEntropy_ne_top hτ μ νHat)
        | coe y => rw [← EReal.coe_add]; exact EReal.coe_ne_top _
      rw [heq]; exact isClosed_empty
    | coe r =>
      have heq : F ⁻¹' Set.Ici (r : EReal) =
          {νHat : ProbabilityMeasure (X × Θ) |
            ((r - ∫ x, logψ x ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) ≤
              variationalEntropy hτ μ νHat} := by
        ext νHat
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, F]
        induction hv : variationalEntropy hτ μ νHat using EReal.rec with
        | bot =>
          simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
        | top => exact absurd hv (variationalEntropy_ne_top hτ μ νHat)
        | coe y =>
          rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [heq]
      exact isClosed_coe_le_upperSemicontinuous (upperSemicontinuous_variationalEntropy hτ μ)
        (continuous_const.sub hint_cont)
  obtain ⟨νHat₀, hνHat₀_mem, hνHat₀_max⟩ :=
    UpperSemicontinuousOn.exists_isMaxOn (f := F) hne hcomp
      (husc.upperSemicontinuousOn (holonomicProbSet τ))
  refine ⟨νHat₀, hνHat₀_mem, le_antisymm ?_ ?_⟩
  · rw [ifsPressure_eq_iSup_variationalEntropy_add_integral]
    exact le_iSup (fun u : {u : ProbabilityMeasure (X × Θ) // u ∈ holonomicProbSet τ} ↦ F u.1)
      ⟨νHat₀, hνHat₀_mem⟩
  · rw [ifsPressure_eq_iSup_variationalEntropy_add_integral]
    exact iSup_le fun u ↦ hνHat₀_max u.2

/-! ### 4. Ruelle–Perron–Frobenius Pressure Identity and Constructive Equilibrium State -/

/-- **RPF Pressure Identity and Constructive Equilibrium State** (lines 1105–1128):
if $h \in C(X, \mathbb{R})$ is a strictly positive eigenfunction of $B_{q^\psi}$ with positive
eigenvalue $\rho > 0$ ($B_{q^\psi}(h) = \rho h$), then:
1. $P(\psi) = \ln \rho = \ln \rho(B_{q^\psi})$, and
2. for any invariant probability measure $\nu$ of the normalized operator
   $\mathcal{L}_{\tilde{q}^{h\psi}}$, its holonomic lifting $\hat{\nu}$ is an equilibrium state
   for $(\psi, \mu)$. -/
theorem ifsPressure_and_equilibriumState_of_eigenfunction [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)} (hh_pos : ∀ x : X, 0 < h x)
    (hh_eig : ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) h = ρ • h) :
    ifsPressure hτ μ hψ = (Real.log ρ : EReal) ∧
      ifsRealPressure hτ μ hψ = Real.log ρ ∧
      ifsPressure hτ μ hψ =
        (Real.log (gelfandRadius
          (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ))) : EReal) ∧
      ∀ ν : ProbabilityMeasure X,
        ifsMarkovProb (isNormalizedMeasuredIFS_normalizedPotential hτ μ (ψ := h * ψ)
          (fun x ↦ mul_pos (hh_pos x) (hψ x))) ν = ν →
        IsIFSEquilibriumState hτ μ hψ
          (normalizedLifting (isNormalizedMeasuredIFS_normalizedPotential hτ μ (ψ := h * ψ)
            (fun x ↦ mul_pos (hh_pos x) (hψ x))) ν) := by
  have hRψ := isMeasuredIFS_potentialFiberMeasure hτ μ hψ
  have hhψ_pos : ∀ x : X, 0 < (h * ψ) x := fun x ↦ mul_pos (hh_pos x) (hψ x)
  have hBhψ : ∀ x : X, ifsConstTransferOp hτ μ (h * ψ) x = ρ * h x := fun x ↦ by
    rw [← ifsTransferOp_potentialFiberMeasure_apply hτ μ hψ h x, hh_eig, ContinuousMap.smul_apply,
      smul_eq_mul]
  have hupper : ifsPressure hτ μ hψ ≤ (Real.log ρ : EReal) := by
    rw [ifsPressure_def]
    refine iSup_le fun νHat ↦ (iInf_le _ ⟨h, hh_pos⟩).trans (EReal.coe_le_coe_iff.mpr ?_)
    have heq : (fun x : X ↦ Real.log (ifsTransferOp hRψ h x / h x)) = fun _ ↦ Real.log ρ := by
      ext x
      rw [hh_eig, ContinuousMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ (hh_pos x).ne']
    rw [heq]; simp [probReal_univ]
  let hRp := isNormalizedMeasuredIFS_normalizedPotential hτ μ (ψ := h * ψ) hhψ_pos
  have heq_for_inv : ∀ ν : ProbabilityMeasure X, ifsMarkovProb hRp ν = ν →
      IsIFSEquilibriumState hτ μ hψ (normalizedLifting hRp ν) ∧
        variationalEntropy hτ μ (normalizedLifting hRp ν) +
          ((∫ x, Real.log (ψ x) ∂(fstMarginal (normalizedLifting hRp ν) : Measure X) : ℝ) : EReal) =
        (Real.log ρ : EReal) := by
    intro ν hν_inv
    obtain ⟨hhol, hmarg, hae⟩ := holonomicLiftingOfNormalized hRp hν_inv
    set νHat := normalizedLifting hRp ν
    have hopt : IsOptimalFunction hτ μ νHat (h * ψ) := by
      rw [isOptimalFunction_iff]
      refine ⟨hhψ_pos, ?_⟩
      rw [hmarg]
      filter_upwards [hae] with x hx
      have hx_eq : fstCondKernel νHat x =
          (μ : Measure Θ).withDensity
            (fun θ ↦ ENNReal.ofReal ((h * ψ) (τ θ x) / ifsConstTransferOp hτ μ (h * ψ) x)) := hx
      have hcont_dens : Continuous
          (fun θ : Θ ↦ (h * ψ) (τ θ x) / ifsConstTransferOp hτ μ (h * ψ) x) :=
        ((h * ψ).continuous.comp (hτ.continuous_eval x)).div_const _
      have hnn_dens : ∀ θ : Θ, 0 ≤ (h * ψ) (τ θ x) / ifsConstTransferOp hτ μ (h * ψ) x :=
        fun θ ↦ div_nonneg (hhψ_pos (τ θ x)).le (ifsConstTransferOp_pos hτ μ hhψ_pos x).le
      exact ae_eq_kernelRadonNikodym_of_withDensity μ hcont_dens.measurable hnn_dens hx_eq.symm
    have hv_eq : variationalEntropy hτ μ νHat =
        ((∫ x, Real.log (ifsConstTransferOp hτ μ (h * ψ) x / (h * ψ) x)
          ∂(ν : Measure X) : ℝ) : EReal) := by
      have h1 := (averageEntropy_eq_variationalEntropy_of_isOptimalFunction hτ μ
        (mem_holonomicProbSet_iff.mp hhol) hopt).2
      rwa [hmarg] at h1
    let logψ : C(X, ℝ) := ⟨fun x ↦ Real.log (ψ x), ψ.continuous.log fun x ↦ (hψ x).ne'⟩
    have hsum : variationalEntropy hτ μ νHat +
        ((∫ x, Real.log (ψ x) ∂(fstMarginal νHat : Measure X) : ℝ) : EReal) =
        (Real.log ρ : EReal) := by
      rw [hmarg, hv_eq, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have heq_fn : (fun x : X ↦ Real.log (ifsConstTransferOp hτ μ (h * ψ) x / (h * ψ) x)) =
          fun x ↦ Real.log ρ - logψ x := by
        ext x
        rw [hBhψ x]
        dsimp only [ContinuousMap.mul_apply, logψ, ContinuousMap.coe_mk]
        have hdiv : ρ * h x / (h x * ψ x) = ρ / ψ x := by
          field_simp [(hh_pos x).ne', (hψ x).ne']
        rw [hdiv, Real.log_div hρ.ne' (hψ x).ne']
      rw [heq_fn, integral_sub (integrable_const _) logψ.continuous.integrable_of_compactSpace]
      simp only [integral_const, probReal_univ, one_smul]
      exact sub_add_cancel _ _
    have hp_eq : ifsPressure hτ μ hψ = (Real.log ρ : EReal) := by
      refine le_antisymm hupper ?_
      rw [ifsPressure_eq_iSup_variationalEntropy_add_integral]
      exact hsum.symm.trans_le (le_iSup
        (fun u : {u : ProbabilityMeasure (X × Θ) // u ∈ holonomicProbSet τ} ↦
          variationalEntropy hτ μ u.1 +
            ((∫ x, Real.log (ψ x) ∂(fstMarginal u.1 : Measure X) : ℝ) : EReal))
        ⟨νHat, hhol⟩)
    exact ⟨⟨hhol, hsum.trans hp_eq.symm⟩, hsum⟩
  obtain ⟨-, ν₀, hν₀⟩ := exists_invariant_prob_of_normalized hRp
  have hp_eq : ifsPressure hτ μ hψ = (Real.log ρ : EReal) := by
    refine le_antisymm hupper ?_
    rw [ifsPressure_eq_iSup_variationalEntropy_add_integral]
    exact (heq_for_inv ν₀ hν₀).2.symm.trans_le (le_iSup
      (fun u : {u : ProbabilityMeasure (X × Θ) // u ∈ holonomicProbSet τ} ↦
        variationalEntropy hτ μ u.1 +
          ((∫ x, Real.log (ψ x) ∂(fstMarginal u.1 : Measure X) : ℝ) : EReal))
      ⟨normalizedLifting hRp ν₀, (heq_for_inv ν₀ hν₀).1.1⟩)
  have hreal_eq : ifsRealPressure hτ μ hψ = Real.log ρ := by
    rw [ifsRealPressure_def, hp_eq, EReal.toReal_coe]
  have hgelfand : gelfandRadius (ifsTransferOp hRψ) = ρ :=
    gelfandRadius_ifsTransferOp_eq_of_eigenfunction hRψ hρ hh_pos hh_eig
  exact ⟨hp_eq, hreal_eq, by rw [hgelfand, hp_eq], fun ν hν ↦ (heq_for_inv ν hν).1⟩

/-- Direct corollary giving $P(\psi) = \ln \rho$ from a positive continuous eigenfunction $h$ of
$B_{q^\psi}$. -/
theorem ifsPressure_eq_log_of_eigenfunction [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)} (hh_pos : ∀ x : X, 0 < h x)
    (hh_eig : ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) h = ρ • h) :
    ifsPressure hτ μ hψ = (Real.log ρ : EReal) :=
  (ifsPressure_and_equilibriumState_of_eigenfunction hτ μ hψ hρ hh_pos hh_eig).1

/-- Spectral radius identity $P(\psi) = \ln \rho(B_{q^\psi})$ when $B_{q^\psi}$ admits a
strictly positive continuous eigenfunction. -/
theorem ifsPressure_eq_log_gelfandRadius [Nonempty X] {τ : Θ → X → X} (hτ : IsContinuousIFS τ)
    (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)} (hh_pos : ∀ x : X, 0 < h x)
    (hh_eig : ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) h = ρ • h) :
    ifsPressure hτ μ hψ =
      (Real.log (gelfandRadius
        (ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ))) : EReal) :=
  (ifsPressure_and_equilibriumState_of_eigenfunction hτ μ hψ hρ hh_pos hh_eig).2.2.1

/-- Constructive equilibrium state $\hat{\nu} = \mathcal{L}_{\tilde{q}^{h\psi}}^*(\nu)$ for
$(\psi, \mu)$ obtained from a positive eigenfunction $h$ of $B_{q^\psi}$. -/
theorem isIFSEquilibriumState_normalizedLifting_of_eigenfunction [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {ψ : C(X, ℝ)} (hψ : ∀ x : X, 0 < ψ x)
    {ρ : ℝ} (hρ : 0 < ρ) {h : C(X, ℝ)} (hh_pos : ∀ x : X, 0 < h x)
    (hh_eig : ifsTransferOp (isMeasuredIFS_potentialFiberMeasure hτ μ hψ) h = ρ • h)
    {ν : ProbabilityMeasure X}
    (hν : ifsMarkovProb (isNormalizedMeasuredIFS_normalizedPotential hτ μ (ψ := h * ψ)
      (fun x ↦ mul_pos (hh_pos x) (hψ x))) ν = ν) :
    IsIFSEquilibriumState hτ μ hψ
      (normalizedLifting (isNormalizedMeasuredIFS_normalizedPotential hτ μ (ψ := h * ψ)
        (fun x ↦ mul_pos (hh_pos x) (hψ x))) ν) :=
  (ifsPressure_and_equilibriumState_of_eigenfunction hτ μ hψ hρ hh_pos hh_eig).2.2.2 ν hν

end EquilibriumStates

/-! ### 5. Specialization to One-Sided Shift Inverse Branches (Remark 5.13) -/

section ShiftSpecialization

/-- Inverse branch $\sigma_\theta(x_0, x_1, \dots) = (\theta, x_0, x_1, \dots)$ of the one-sided
shift on $X = \Theta^{\mathbb{N}}$ (Remark 5.13). -/
def shiftInvBranch {Θ : Type*} (θ : Θ) (x : ℕ → Θ) : ℕ → Θ
  | 0 => θ
  | n + 1 => x n

@[simp, grind =]
theorem shiftInvBranch_zero {Θ : Type*} (θ : Θ) (x : ℕ → Θ) :
    shiftInvBranch θ x 0 = θ := by rfl

@[simp, grind =]
theorem shiftInvBranch_succ {Θ : Type*} (θ : Θ) (x : ℕ → Θ) (n : ℕ) :
    shiftInvBranch θ x (n + 1) = x n := by rfl

/-- Joint continuity of $(\theta, x) \mapsto \sigma_\theta(x)$ on
$\Theta \times \Theta^{\mathbb{N}}$ in the product topology. -/
theorem isContinuousIFS_shiftInvBranch {Θ : Type*} [TopologicalSpace Θ] :
    IsContinuousIFS (shiftInvBranch (Θ := Θ)) := by
  rw [isContinuousIFS_iff]
  refine continuous_pi fun n ↦ ?_
  cases n with
  | zero => exact continuous_fst
  | succ n =>
    change Continuous (fun p : Θ × (ℕ → Θ) ↦ p.2 n)
    exact (continuous_apply n).comp continuous_snd

/-- Ruelle transfer operator $\mathscr{L}_A(\phi)(x) = \int_\Theta e^{A(\sigma_\theta(x))}
\phi(\sigma_\theta(x))\, d\mu(\theta)$ for the one-sided shift on $\Theta^{\mathbb{N}}$ and
potential $A \in C(\Theta^{\mathbb{N}}, \mathbb{R})$ (Remark 5.13). -/
noncomputable def ruelleTransferOp {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (μ : ProbabilityMeasure Θ) (A : C(ℕ → Θ, ℝ)) :
    C(ℕ → Θ, ℝ) →L[ℝ] C(ℕ → Θ, ℝ) :=
  let _ : MetricSpace (ℕ → Θ) := TopologicalSpace.metrizableSpaceMetric (ℕ → Θ)
  have _ : Nonempty (ℕ → Θ) := ⟨fun _ ↦ Classical.choice μ.nonempty⟩
  let expA : C(ℕ → Θ, ℝ) := ⟨fun x ↦ Real.exp (A x), Real.continuous_exp.comp A.continuous⟩
  let B := ifsConstTransferOp (X := ℕ → Θ) (hτ := isContinuousIFS_shiftInvBranch) μ
  LinearMap.mkContinuous
    { toFun := fun φ ↦ B (expA * φ)
      map_add' := fun φ₁ φ₂ ↦ by rw [mul_add, map_add]
      map_smul' := fun c φ ↦ by
        have hsmul : expA * (c • φ) = c • (expA * φ) :=
          ContinuousMap.ext fun x ↦ by dsimp; ring
        rw [hsmul, map_smul]; rfl }
    (‖B‖ * ‖expA‖)
    (fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        ‖B (expA * φ)‖ ≤ ‖B‖ * ‖expA * φ‖ := ContinuousLinearMap.le_opNorm B _
        _ ≤ ‖B‖ * (‖expA‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le expA φ) (norm_nonneg B)
        _ = (‖B‖ * ‖expA‖) * ‖φ‖ := by ring)

theorem ruelleTransferOp_apply {Θ : Type*} [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (μ : ProbabilityMeasure Θ) (A φ : C(ℕ → Θ, ℝ))
    (x : ℕ → Θ) :
    ruelleTransferOp μ A φ x =
      ∫ θ, Real.exp (A (shiftInvBranch θ x)) * φ (shiftInvBranch θ x) ∂(μ : Measure Θ) := by
  let _ : MetricSpace (ℕ → Θ) := TopologicalSpace.metrizableSpaceMetric (ℕ → Θ)
  have _ : Nonempty (ℕ → Θ) := ⟨fun _ ↦ Classical.choice μ.nonempty⟩
  dsimp only [ruelleTransferOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ifsConstTransferOp_apply]
  rfl

/-- Identification $B_{q^{e^A}}(\phi) = \mathscr{L}_A(\phi)$ for the one-sided shift inverse
branches with potential $\psi = e^A$ (Remark 5.13). -/
theorem ifsTransferOp_potential_exp_eq_ruelleTransferOp {Θ : Type*} [MetricSpace Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (A : C(ℕ → Θ, ℝ)) :
    let _ : MetricSpace (ℕ → Θ) := TopologicalSpace.metrizableSpaceMetric (ℕ → Θ)
    have _ : Nonempty (ℕ → Θ) := ⟨fun _ ↦ Classical.choice μ.nonempty⟩
    ifsTransferOp (isMeasuredIFS_potentialFiberMeasure (X := ℕ → Θ) (τ := shiftInvBranch)
      (hτ := isContinuousIFS_shiftInvBranch) (μ := μ)
      (ψ := ⟨fun x ↦ Real.exp (A x), Real.continuous_exp.comp A.continuous⟩)
      (fun x ↦ Real.exp_pos (A x))) = ruelleTransferOp μ A := by
  let _ : MetricSpace (ℕ → Θ) := TopologicalSpace.metrizableSpaceMetric (ℕ → Θ)
  have _ : Nonempty (ℕ → Θ) := ⟨fun _ ↦ Classical.choice μ.nonempty⟩
  ext φ x
  rw [ifsTransferOp_potentialFiberMeasure_apply (hτ := isContinuousIFS_shiftInvBranch)
      (hψ := fun x ↦ Real.exp_pos (A x)), ifsConstTransferOp_apply, ruelleTransferOp_apply]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  ring

/-- Eigenvalue pressure identity $P(e^A) = \ln \lambda_A$ on $X = \Theta^{\mathbb{N}}$ when
$\mathscr{L}_A(\phi_A) = \lambda_A \phi_A$ with $\lambda_A > 0$ and $\phi_A > 0$ (Remark 5.13). -/
theorem ifsPressure_shift_exp_eq_log_of_eigenfunction {Θ : Type*} [MetricSpace Θ]
    [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (μ : ProbabilityMeasure Θ) (A : C(ℕ → Θ, ℝ))
    {lamA : ℝ} (hlamA : 0 < lamA) {φA : C(ℕ → Θ, ℝ)} (hφA : ∀ x : ℕ → Θ, 0 < φA x)
    (heig : ruelleTransferOp μ A φA = lamA • φA) :
    let _ : MetricSpace (ℕ → Θ) := TopologicalSpace.metrizableSpaceMetric (ℕ → Θ)
    have _ : Nonempty (ℕ → Θ) := ⟨fun _ ↦ Classical.choice μ.nonempty⟩
    ifsPressure (X := ℕ → Θ) (τ := shiftInvBranch)
      (hτ := isContinuousIFS_shiftInvBranch) (μ := μ)
      (ψ := ⟨fun x ↦ Real.exp (A x), Real.continuous_exp.comp A.continuous⟩)
      (fun x ↦ Real.exp_pos (A x)) = (Real.log lamA : EReal) := by
  let _ : MetricSpace (ℕ → Θ) := TopologicalSpace.metrizableSpaceMetric (ℕ → Θ)
  have _ : Nonempty (ℕ → Θ) := ⟨fun _ ↦ Classical.choice μ.nonempty⟩
  have hB_eig : ifsTransferOp
      (isMeasuredIFS_potentialFiberMeasure (X := ℕ → Θ) (τ := shiftInvBranch)
        (hτ := isContinuousIFS_shiftInvBranch) (μ := μ)
        (ψ := ⟨fun x ↦ Real.exp (A x), Real.continuous_exp.comp A.continuous⟩)
        (fun x ↦ Real.exp_pos (A x))) φA = lamA • φA := by
    rw [ifsTransferOp_potential_exp_eq_ruelleTransferOp μ A]
    exact heig
  exact ifsPressure_eq_log_of_eigenfunction (X := ℕ → Θ) (τ := shiftInvBranch)
    (hτ := isContinuousIFS_shiftInvBranch)
    (μ := μ) (ψ := ⟨fun x ↦ Real.exp (A x), Real.continuous_exp.comp A.continuous⟩)
    (fun x ↦ Real.exp_pos (A x)) hlamA hφA hB_eig

end ShiftSpecialization

end Papers.arxiv_2211_04919
