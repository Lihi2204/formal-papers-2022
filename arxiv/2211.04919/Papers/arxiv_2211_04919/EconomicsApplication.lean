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

public import Papers.arxiv_2211_04919.Uniqueness
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Economic Chaos-Game IFS and Continuous-Parameter Place-Dependent Instantiation

Formalization of the financial time-series chaos-game iterated function system on $X = [0, 1]^2$
from Section 7 (`\label{application_economics}`, lines 1262–1298) of Jader E. Brasil, Elismar R.
Oliveira, and Rafael Rigão Souza, *Thermodynamic formalism for general iterated function systems
with measures* (`arXiv:2211.04919v1`, https://arxiv.org/abs/2211.04919), together with its
continuous-parameter place-dependent `IFSm` generalization on $X = [0, 1]^2$ and $\Theta = [0, 1]$
jointly instantiating the invariant-measure, holonomic-lifting, and equilibrium-state theorems
of Sections 2–6.

## Main declarations

- `GuptaState`, `GuptaSymbol`, `guptaBranch`, `isContinuousIFS_guptaBranch`,
  `contractingWith_guptaBranch`, `guptaAttractor_eq_univ`: the four-map contractive IFS
  (`eq. \eqref{eq:IFS_gupta}`) on $X = [0, 1]^2$ with symbol alphabet $\Theta = \{A, B, C, D\}$
  and self-similar attractor $X$.
- `guptaCylinder`, `iUnion_guptaCylinder_eq_univ`, `guptaVisitationFreq`,
  `guptaVisitationFreq_nonneg`, `guptaVisitationFreq_le_one`, `guptaEmpiricalProb`,
  `fstMarginal_ifsEmpiricalHolonomicProb_gupta`: dyadic partition $\Lambda$ of level $M \ge 2$,
  chaos-game visitation frequency $W(\Lambda) \in [0, 1]$, and empirical distribution $\nu_N$.
- `econUnitMeasure`, `continuousEconBranch`, `continuousEconDensity`, `continuousEconKernel`,
  `isNormalizedMeasuredIFS_continuousEcon`, `exists_invariant_and_equilibrium_continuousEcon`:
  continuous-parameter ($\Theta = [0, 1]$) place-dependent normalized `IFSm` on $X = [0, 1]^2$
  generalizing the discrete four-symbol model (`line 1297`), witnessing joint non-vacuity of
  invariant measures, holonomic liftings, and equilibrium states for a non-constant potential.

## Source correspondence

- `arXiv:2211.04919v1`, Section 7 (`\label{application_economics}`, lines 1262–1298):
  - Equation `\eqref{eq:IFS_gupta}` (lines 1266–1276): `GuptaState`, `GuptaSymbol`,
    `guptaBranch`, `isContinuousIFS_guptaBranch`, `contractingWith_guptaBranch`,
    `guptaAttractor_eq_univ`.
  - Dyadic partition, visitation frequency $W(\Lambda)$, and empirical measure $\nu_N$
    (lines 1283–1295): `guptaCylinder`, `iUnion_guptaCylinder_eq_univ`, `guptaVisitationFreq`,
    `guptaEmpiricalProb`.
  - Continuous-parameter place-dependent generalization on $\Theta = [0\%, 100\%]$ (line 1297):
    `continuousEconBranch`, `continuousEconKernel`, `isNormalizedMeasuredIFS_continuousEcon`,
    `exists_invariant_and_equilibrium_continuousEcon`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2211_04919

/-! ### 1. Four-Symbol Contractive Chaos-Game IFS on $X = [0, 1]^2$ (`eq. \eqref{eq:IFS_gupta}`) -/

section GuptaIFS

/-- State space $X = [0, 1]^2$ modeled canonically as `unitInterval × unitInterval`. -/
abbrev GuptaState := unitInterval × unitInterval

/-- Four-symbol market-movement alphabet $\Theta = \{A, B, C, D\}$ (`lines 1276–1280`). -/
inductive GuptaSymbol : Type
  | A
  | B
  | C
  | D
  deriving DecidableEq, Repr

instance : Fintype GuptaSymbol where
  elems := {.A, .B, .C, .D}
  complete x := by cases x <;> simp

instance : TopologicalSpace GuptaSymbol := ⊥
instance : DiscreteTopology GuptaSymbol := ⟨rfl⟩
instance : MeasurableSpace GuptaSymbol := ⊤
instance : DiscreteMeasurableSpace GuptaSymbol := ⟨fun _ ↦ trivial⟩
instance : BorelSpace GuptaSymbol := ⟨borel_eq_top_of_discrete.symm⟩

noncomputable instance : MetricSpace GuptaSymbol := TopologicalSpace.metrizableSpaceMetric _

/-- Contractive coordinate rescaling $u \mapsto u / 2$ on $[0, 1]$. -/
noncomputable def halfUnit (u : unitInterval) : unitInterval :=
  ⟨(u : ℝ) / 2, by have := u.2.1; linarith, by have := u.2.2; linarith⟩

/-- Contractive coordinate rescaling $u \mapsto u / 2 + 1 / 2$ on $[0, 1]$. -/
noncomputable def halfPlusHalfUnit (u : unitInterval) : unitInterval :=
  ⟨(u : ℝ) / 2 + 1 / 2, by have := u.2.1; linarith, by have := u.2.2; linarith⟩

/-- Contractive IFS maps $\tau_\theta : [0, 1]^2 \to [0, 1]^2$ for $\theta \in \{A, B, C, D\}$
(`eq. \eqref{eq:IFS_gupta}`, lines 1269–1273). -/
noncomputable def guptaBranch (θ : GuptaSymbol) (z : GuptaState) : GuptaState :=
  match θ with
  | .A => (halfUnit z.1, halfUnit z.2)
  | .B => (halfPlusHalfUnit z.1, halfUnit z.2)
  | .C => (halfUnit z.1, halfPlusHalfUnit z.2)
  | .D => (halfPlusHalfUnit z.1, halfPlusHalfUnit z.2)

theorem guptaBranch_A (z : GuptaState) :
    guptaBranch .A z = (halfUnit z.1, halfUnit z.2) := by rfl

theorem guptaBranch_B (z : GuptaState) :
    guptaBranch .B z = (halfPlusHalfUnit z.1, halfUnit z.2) := by rfl

theorem guptaBranch_C (z : GuptaState) :
    guptaBranch .C z = (halfUnit z.1, halfPlusHalfUnit z.2) := by rfl

theorem guptaBranch_D (z : GuptaState) :
    guptaBranch .D z = (halfPlusHalfUnit z.1, halfPlusHalfUnit z.2) := by rfl

private lemma continuous_halfUnit : Continuous halfUnit :=
  Continuous.subtype_mk (continuous_subtype_val.div_const 2) _

private lemma continuous_halfPlusHalfUnit : Continuous halfPlusHalfUnit :=
  Continuous.subtype_mk ((continuous_subtype_val.div_const 2).add continuous_const) _

/-- Joint continuity of $(\theta, z) \mapsto \tau_\theta(z)$ for the Gupta IFS. -/
theorem isContinuousIFS_guptaBranch : IsContinuousIFS guptaBranch := by
  rw [isContinuousIFS_iff]
  refine continuous_prod_of_discrete_left.mpr fun θ ↦ ?_
  cases θ
  · exact (continuous_halfUnit.comp continuous_fst).prodMk
      (continuous_halfUnit.comp continuous_snd)
  · exact (continuous_halfPlusHalfUnit.comp continuous_fst).prodMk
      (continuous_halfUnit.comp continuous_snd)
  · exact (continuous_halfUnit.comp continuous_fst).prodMk
      (continuous_halfPlusHalfUnit.comp continuous_snd)
  · exact (continuous_halfPlusHalfUnit.comp continuous_fst).prodMk
      (continuous_halfPlusHalfUnit.comp continuous_snd)

private lemma dist_halfUnit_le (u v : unitInterval) :
    dist (halfUnit u) (halfUnit v) ≤ (1 / 2 : ℝ) * dist u v := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only [halfUnit]
  have heq : (u : ℝ) / 2 - (v : ℝ) / 2 = (1 / 2 : ℝ) * ((u : ℝ) - (v : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma dist_halfPlusHalfUnit_le (u v : unitInterval) :
    dist (halfPlusHalfUnit u) (halfPlusHalfUnit v) ≤ (1 / 2 : ℝ) * dist u v := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only [halfPlusHalfUnit]
  have heq : ((u : ℝ) / 2 + 1 / 2) - ((v : ℝ) / 2 + 1 / 2) =
      (1 / 2 : ℝ) * ((u : ℝ) - (v : ℝ)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Each branch $\tau_\theta$ of the Gupta IFS is a strict contraction with factor $1/2$. -/
theorem contractingWith_guptaBranch (θ : GuptaSymbol) :
    ContractingWith (1 / 2 : ℝ≥0) (guptaBranch θ) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Prod.dist_eq, Prod.dist_eq,
    mul_max_of_nonneg]
  · cases θ <;> simp only [guptaBranch] <;>
      exact max_le_max (by first | exact dist_halfUnit_le _ _ | exact dist_halfPlusHalfUnit_le _ _)
        (by first | exact dist_halfUnit_le _ _ | exact dist_halfPlusHalfUnit_le _ _)
  · norm_num

/-- **Attractor invariance** (`line 1276`): the four branches $\tau_A, \tau_B, \tau_C, \tau_D$
cover $X = [0, 1]^2$, so $\bigcup_{\theta \in \{A, B, C, D\}} \tau_\theta(X) = X$. -/
theorem guptaAttractor_eq_univ :
    (⋃ θ : GuptaSymbol, guptaBranch θ '' (Set.univ : Set GuptaState)) = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and, iff_true]
  by_cases hx : (x : ℝ) ≤ 1 / 2 <;> by_cases hy : (y : ℝ) ≤ 1 / 2
  · let u : unitInterval := ⟨2 * (x : ℝ), by have := x.2.1; linarith, by linarith⟩
    let v : unitInterval := ⟨2 * (y : ℝ), by have := y.2.1; linarith, by linarith⟩
    refine ⟨.A, (u, v), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · dsimp [guptaBranch, halfUnit, u]; ring
    · dsimp [guptaBranch, halfUnit, v]; ring
  · push Not at hy
    let u : unitInterval := ⟨2 * (x : ℝ), by have := x.2.1; linarith, by linarith⟩
    let v : unitInterval := ⟨2 * (y : ℝ) - 1, by linarith, by have := y.2.2; linarith⟩
    refine ⟨.C, (u, v), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · dsimp [guptaBranch, halfUnit, u]; ring
    · dsimp [guptaBranch, halfPlusHalfUnit, v]; ring
  · push Not at hx
    let u : unitInterval := ⟨2 * (x : ℝ) - 1, by linarith, by have := x.2.2; linarith⟩
    let v : unitInterval := ⟨2 * (y : ℝ), by have := y.2.1; linarith, by linarith⟩
    refine ⟨.B, (u, v), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · dsimp [guptaBranch, halfPlusHalfUnit, u]; ring
    · dsimp [guptaBranch, halfUnit, v]; ring
  · push Not at hx hy
    let u : unitInterval := ⟨2 * (x : ℝ) - 1, by linarith, by have := x.2.2; linarith⟩
    let v : unitInterval := ⟨2 * (y : ℝ) - 1, by linarith, by have := y.2.2; linarith⟩
    refine ⟨.D, (u, v), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · dsimp [guptaBranch, halfPlusHalfUnit, u]; ring
    · dsimp [guptaBranch, halfPlusHalfUnit, v]; ring

/-! ### 2. Dyadic Partition $\Lambda$, Chaos-Game Visitation Frequency, and Empirical Measure -/

/-- Dyadic cylinder $\Lambda_w = \tau_{w_{M-1}}(\cdots(\tau_{w_0}(X))\cdots) \subseteq [0, 1]^2$
indexed by words $w \in \{A, B, C, D\}^M$ (`line 1283`). -/
noncomputable def guptaCylinder : (M : ℕ) → (Fin M → GuptaSymbol) → Set GuptaState
  | 0, _ => Set.univ
  | M + 1, w => guptaBranch (w ⟨M, Nat.lt_succ_self M⟩) '' guptaCylinder M (Fin.init w)

/-- Covering property $\bigcup_{w \in \Theta^M} \Lambda_w = [0, 1]^2$ of the level-$M$ dyadic
partition (`line 1283`). -/
theorem iUnion_guptaCylinder_eq_univ (M : ℕ) :
    (⋃ w : Fin M → GuptaSymbol, guptaCylinder M w) = Set.univ := by
  induction M with
  | zero =>
    simp [guptaCylinder, Set.iUnion_const]
  | succ M ih =>
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hz : z ∈ ⋃ θ : GuptaSymbol, guptaBranch θ '' (Set.univ : Set GuptaState) := by
      rw [guptaAttractor_eq_univ]; trivial
    rw [← ih] at hz
    simp only [Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨θ, u, ⟨w₀, hu⟩, rfl⟩ := hz
    refine ⟨Fin.snoc w₀ θ, ?_⟩
    simp only [guptaCylinder, Fin.init_snoc]
    exact ⟨u, hu, by simp [Fin.snoc]⟩

/-- PC-plot grey-scale visitation frequency
$W(\Lambda) = \frac{1}{N} \#\{j \in \{0, \dots, N - 1\} \mid Z_j \in \Lambda\}$ of a chaos-game
orbit $Z_j$ (`line 1285`). -/
noncomputable def guptaVisitationFreq (z₀ : GuptaState) (γ : ℕ → GuptaSymbol) (N : ℕ)
    (Λ : Set GuptaState) : ℝ :=
  by
    classical
    exact ((Finset.range N).filter fun j ↦ ifsStepOrbit guptaBranch z₀ γ j ∈ Λ).card / (N : ℝ)

theorem guptaVisitationFreq_nonneg (z₀ : GuptaState) (γ : ℕ → GuptaSymbol) (N : ℕ)
    (Λ : Set GuptaState) :
    0 ≤ guptaVisitationFreq z₀ γ N Λ := by
  classical
  dsimp only [guptaVisitationFreq]
  positivity

theorem guptaVisitationFreq_le_one (z₀ : GuptaState) (γ : ℕ → GuptaSymbol) (N : ℕ)
    (Λ : Set GuptaState) :
    guptaVisitationFreq z₀ γ N Λ ≤ 1 := by
  classical
  dsimp only [guptaVisitationFreq]
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hpos]
    have hcard : ((Finset.range N).filter fun j ↦ ifsStepOrbit guptaBranch z₀ γ j ∈ Λ).card ≤
        (Finset.range N).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at hcard
    exact Nat.cast_le.mpr hcard

/-- Empirical chaos-game probability distribution
$\nu_N = \frac{1}{N} \sum_{j=0}^{N-1} \delta_{Z_j}$ on $X = [0, 1]^2$, coinciding with the first
marginal of `ifsEmpiricalHolonomicProb`. -/
noncomputable def guptaEmpiricalProb (z₀ : GuptaState) (γ : ℕ → GuptaSymbol)
    (N : ℕ) (hN : 1 ≤ N) : ProbabilityMeasure GuptaState :=
  fstMarginal (ifsEmpiricalHolonomicProb guptaBranch z₀ γ N hN)

theorem guptaEmpiricalProb_def (z₀ : GuptaState) (γ : ℕ → GuptaSymbol)
    (N : ℕ) (hN : 1 ≤ N) :
    guptaEmpiricalProb z₀ γ N hN =
      fstMarginal (ifsEmpiricalHolonomicProb guptaBranch z₀ γ N hN) := by rfl

/-! ### 3. Continuous-Parameter Place-Dependent Generalization on $X = [0, 1]^2, \Theta = [0, 1]$ -/

/-- Canonical Lebesgue probability measure on $\Theta = [0, 1]$ (`unitInterval`). -/
noncomputable def econUnitMeasure : ProbabilityMeasure unitInterval :=
  ⟨Measure.comap Subtype.val volume, ⟨by
    have hmeas : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [MeasurableEmbedding.comap_apply hmeas, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num⟩⟩

/-- Continuous-parameter contractive branch $\tau_\theta(z_1, z_2) =
\bigl(\frac{z_1 + \theta}{2}, \frac{z_2 + \theta}{2}\bigr)$ on $X = [0, 1]^2$ for
$\theta \in \Theta = [0, 1]$, extending the discrete four-symbol model to a continuous indicator
range (`line 1297`). -/
noncomputable def continuousEconBranch (θ : unitInterval) (z : GuptaState) : GuptaState :=
  (⟨((z.1 : ℝ) + (θ : ℝ)) / 2, by have := z.1.2.1; have := θ.2.1; linarith,
    by have := z.1.2.2; have := θ.2.2; linarith⟩,
   ⟨((z.2 : ℝ) + (θ : ℝ)) / 2, by have := z.2.2.1; have := θ.2.1; linarith,
    by have := z.2.2.2; have := θ.2.2; linarith⟩)

/-- Joint continuity of $(\theta, z) \mapsto \tau_\theta(z)$ on $[0, 1] \times [0, 1]^2$. -/
theorem isContinuousIFS_continuousEconBranch : IsContinuousIFS continuousEconBranch := by
  rw [isContinuousIFS_iff]
  have h1 : Continuous (fun p : unitInterval × GuptaState ↦
      ((p.2.1 : ℝ) + (p.1 : ℝ)) / 2) :=
    (((continuous_subtype_val.comp continuous_fst).comp continuous_snd).add
      (continuous_subtype_val.comp continuous_fst)).div_const 2
  have h2 : Continuous (fun p : unitInterval × GuptaState ↦
      ((p.2.2 : ℝ) + (p.1 : ℝ)) / 2) :=
    (((continuous_subtype_val.comp continuous_snd).comp continuous_snd).add
      (continuous_subtype_val.comp continuous_fst)).div_const 2
  exact (Continuous.subtype_mk h1 _).prodMk (Continuous.subtype_mk h2 _)

/-- Place-dependent continuous transition density
$\rho(z, \theta) = \bigl(1 - \frac{1}{2} z_1\bigr) + z_1 \theta$ on $X \times \Theta =
[0, 1]^2 \times [0, 1]$, strictly positive and integrating to $1$ over $\theta \in [0, 1]$ for
every state $z = (z_1, z_2) \in [0, 1]^2$ (`line 1297`). -/
noncomputable def continuousEconDensity (z : GuptaState) (θ : unitInterval) : ℝ :=
  (1 - (1 / 2 : ℝ) * (z.1 : ℝ)) + (z.1 : ℝ) * (θ : ℝ)

theorem continuousEconDensity_pos (z : GuptaState) (θ : unitInterval) :
    0 < continuousEconDensity z θ := by
  dsimp only [continuousEconDensity]
  have hz1 : 0 ≤ (z.1 : ℝ) := z.1.2.1
  have hz2 : (z.1 : ℝ) ≤ 1 := z.1.2.2
  have hθ : 0 ≤ (θ : ℝ) := θ.2.1
  nlinarith

theorem continuous_continuousEconDensity :
    Continuous (fun p : GuptaState × unitInterval ↦ continuousEconDensity p.1 p.2) := by
  dsimp only [continuousEconDensity]
  have hz : Continuous (fun p : GuptaState × unitInterval ↦ (p.1.1 : ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).comp continuous_fst
  have hθ : Continuous (fun p : GuptaState × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (continuous_const.sub (continuous_const.mul hz)).add (hz.mul hθ)

private lemma integral_subtypeVal_econUnitMeasure :
    ∫ θ : unitInterval, (θ : ℝ) ∂(econUnitMeasure : Measure unitInterval) = 1 / 2 := by
  have hmeas : MeasurableEmbedding (Subtype.val : unitInterval → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  change ∫ θ : unitInterval, (θ : ℝ) ∂Measure.comap Subtype.val volume = 1 / 2
  have hmap : ∫ x : ℝ, x ∂((Measure.comap (Subtype.val : unitInterval → ℝ) volume).map
      Subtype.val) = ∫ θ : unitInterval, (θ : ℝ) ∂Measure.comap Subtype.val volume :=
    integral_map hmeas.measurable.aemeasurable measurable_id.aestronglyMeasurable
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := fun x _ ↦ by
    convert ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 using 1
    · ext t; dsimp
    · dsimp; ring
  rw [← hmap, hmeas.map_comap, Subtype.range_coe, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma integral_continuousEconDensity (z : GuptaState) :
    ∫ θ : unitInterval, continuousEconDensity z θ
      ∂(econUnitMeasure : Measure unitInterval) = 1 := by
  dsimp only [continuousEconDensity]
  have hθ_int : Integrable (fun θ : unitInterval ↦ (θ : ℝ))
      (econUnitMeasure : Measure unitInterval) :=
    continuous_subtype_val.integrable_of_compactSpace
  rw [integral_add (integrable_const _) (hθ_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_subtypeVal_econUnitMeasure]
  ring

/-- Place-dependent fiber probability measure $dq_z(\theta) = \rho(z, \theta)\, d\theta$ on
$\Theta = [0, 1]$ (`line 1297`). -/
noncomputable def continuousEconKernel (z : GuptaState) : Measure unitInterval :=
  (econUnitMeasure : Measure unitInterval).withDensity
    (fun θ ↦ ENNReal.ofReal (continuousEconDensity z θ))

/-- The continuous-parameter place-dependent economic system `(continuousEconBranch,
continuousEconKernel)` is a normalized `IFSm`. -/
theorem isNormalizedMeasuredIFS_continuousEcon :
    IsNormalizedMeasuredIFS continuousEconBranch continuousEconKernel := by
  refine isNormalizedMeasuredIFS_of_continuous_integral isContinuousIFS_continuousEconBranch
    (fun z ↦ ⟨?_⟩) ?_
  · rw [continuousEconKernel, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun θ : unitInterval ↦ continuousEconDensity z θ)
        (econUnitMeasure : Measure unitInterval) :=
      (continuous_continuousEconDensity.comp
        (continuous_const.prodMk continuous_id)).integrable_of_compactSpace
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun θ ↦ (continuousEconDensity_pos z θ).le),
      integral_continuousEconDensity, ENNReal.ofReal_one]
  · intro g
    have heq : (fun z : GuptaState ↦ ∫ θ, g θ ∂continuousEconKernel z) =
        fun z : GuptaState ↦
          ∫ θ, continuousEconDensity z θ * g θ ∂(econUnitMeasure : Measure unitInterval) := by
      ext z
      have hm : Measurable (fun θ : unitInterval ↦ ENNReal.ofReal (continuousEconDensity z θ)) :=
        (continuous_continuousEconDensity.comp
          (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [continuousEconKernel, integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (continuousEconDensity_pos z θ).le, smul_eq_mul]
    rw [heq]
    refine continuous_of_dominated (bound := fun _ ↦ (3 / 2 : ℝ) * ‖g‖) ?_ ?_
      (integrable_const _) ?_
    · intro z
      exact ((continuous_continuousEconDensity.comp
        (continuous_const.prodMk continuous_id)).mul g.continuous).aestronglyMeasurable
    · intro z
      refine Eventually.of_forall fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (continuousEconDensity_pos z θ)]
      have hρ_le : continuousEconDensity z θ ≤ 3 / 2 := by
        dsimp only [continuousEconDensity]
        have hz1 : 0 ≤ (z.1 : ℝ) := z.1.2.1
        have hz2 : (z.1 : ℝ) ≤ 1 := z.1.2.2
        have hθ1 : 0 ≤ (θ : ℝ) := θ.2.1
        have hθ2 : (θ : ℝ) ≤ 1 := θ.2.2
        nlinarith
      exact mul_le_mul hρ_le (g.norm_coe_le_norm θ) (abs_nonneg _) (by norm_num)
    · refine Eventually.of_forall fun θ ↦ ?_
      exact (continuous_continuousEconDensity.comp
        (continuous_id.prodMk continuous_const)).mul continuous_const

/-- **Joint non-vacuity theorem**: on the genuine continuous-parameter place-dependent `IFSm`
over $X = [0, 1]^2$ and $\Theta = [0, 1]$ with non-constant potential
$\psi(z_1, z_2) = 1 + z_1$, there simultaneously exist:
1. a stationary probability distribution $\nu$ invariant under $\mathcal{L}_q$,
2. a holonomic lifting $\hat{\nu} \in \mathcal{H}(\mathcal{R})$ with marginal $\nu$, and
3. an equilibrium state $\hat{\mu} \in \mathcal{H}(\mathcal{R})$ for
   $(\psi, \mathrm{Leb}_{[0,1]})$. -/
theorem exists_invariant_and_equilibrium_continuousEcon :
    let ψ : C(GuptaState, ℝ) :=
      ⟨fun z ↦ 1 + (z.1 : ℝ),
        continuous_const.add (continuous_subtype_val.comp continuous_fst)⟩
    have hψ : ∀ z : GuptaState, 0 < ψ z := fun z ↦ by
      have := z.1.2.1; dsimp [ψ]; linarith
    (∃ ν : ProbabilityMeasure GuptaState,
      ifsMarkovProb isNormalizedMeasuredIFS_continuousEcon ν = ν ∧
      normalizedLifting isNormalizedMeasuredIFS_continuousEcon ν ∈
        holonomicProbSet continuousEconBranch) ∧
    (∃ μHat : ProbabilityMeasure (GuptaState × unitInterval),
      IsIFSEquilibriumState isContinuousIFS_continuousEconBranch econUnitMeasure hψ μHat) := by
  let ψ : C(GuptaState, ℝ) :=
    ⟨fun z ↦ 1 + (z.1 : ℝ),
      continuous_const.add (continuous_subtype_val.comp continuous_fst)⟩
  have hψ : ∀ z : GuptaState, 0 < ψ z := fun z ↦ by
    have := z.1.2.1; dsimp [ψ]; linarith
  obtain ⟨-, ν, hν⟩ :=
    exists_invariant_prob_of_normalized isNormalizedMeasuredIFS_continuousEcon
  obtain ⟨hhol, -, -⟩ :=
    holonomicLiftingOfNormalized isNormalizedMeasuredIFS_continuousEcon hν
  exact ⟨⟨ν, hν, hhol⟩, exists_equilibriumState isContinuousIFS_continuousEconBranch
    econUnitMeasure hψ⟩

end GuptaIFS

end Papers.arxiv_2211_04919
