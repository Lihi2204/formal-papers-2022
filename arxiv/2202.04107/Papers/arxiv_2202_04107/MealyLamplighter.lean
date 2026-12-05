module

public import Papers.arxiv_2202_04107.LamplighterModels
public import Papers.arxiv_2202_04107.OmegaSequential
public import Papers.arxiv_2202_04107.PowerSeriesBijection

/-!
# The 2-State Mealy Machine $\mathcal{M}_2$ and Main Isomorphism $\Gamma(\mathcal{M}_2) \cong L_2^a$

This module formalizes the remaining power-series automaton bridges and main theorems of
Jānis Buls, *The Lamplighter Group* (`arXiv:2202.04107v1`, `CC0 1.0` public-domain source):
- **Section 7 ($\omega$-sequential and finite-state power-series operators)**:
  Transport of $\omega$-sequentiality, finite-word induction, remainders, and state sets along
  `PowerSeries.powerSeriesEquivSeq`; $\omega$-sequentiality of $\alpha[f]$ and $\mu[f]$; induced
  rooted tree endomorphisms and automorphisms $f_\alpha, f_\mu$ over arbitrary commutative rings;
  and the state-set formula $Q_f = \{\mu[f] \circ \alpha[\mathrm{C}\,s] \mid s \in R\}$ and
  finite-state property for $f = (1 - X)^{-1}$.
- **Section 8 (Mealy machines $\mathcal{M}_f$ and $\mathcal{M}_2$)**:
  Construction of the invertible Mealy machine $\mathcal{M}_f = \langle Q_f, R, \circ, * \rangle$
  on $Q_f = \{\alpha[\mathrm{C}\,s]\mu[f] \mid s \in R\}$, infinite-word evaluation agreement with
  power-series multiplication/translation, canonical group isomorphism
  $\Gamma(\mathcal{M}_f) \simeq^* L$, specialization $\mathcal{M}_2$ over $\mathrm{GF}(2)$ with
  $|Q_f| = 2$, and $L = \Gamma(\mathcal{M}_2)$.
- **Section 9 (Semidirect product structure of $\Gamma(\mathcal{M}_2)$)**:
  Internal semidirect product decomposition $L = N \rtimes \langle \mu[f] \rangle$ over
  $\mathrm{GF}(2)$, explicit shift action of $\mathbb{Z}$ on
  $\bigoplus_{\mathbb{Z}} \mathrm{GF}(2)$, and
  $\Gamma(\mathcal{M}_2) \simeq^* \bigoplus_{\mathbb{Z}} \mathrm{GF}^+(2) \rtimes \mathbb{Z}$.
- **Section 10 (Main Theorem: $\Gamma(\mathcal{M}_2) \cong L_2^a$)**:
  Explicit group isomorphism from the external semidirect product onto $L_{\bar 2}^a$, main
  isomorphisms $L \simeq^* L_2^a$ and $\Gamma(\mathcal{M}_2) \simeq^* L_2^a$, bridges to
  `TreeAut.MealyAutomaton.automatonGroup` and `StandardRestrictedWreathProduct`, and concrete
  intended-domain infiniteness and non-commutativity witnesses on $\mathcal{M}_2$.

## Main declarations

- **$\omega$-sequential and finite-state power-series operators (`TreeAut`, `PowerSeries`)**:
  - `TreeAut.IsOmegaSequential.bijective_inducedSeq_of_leftInverse_rightInverse`,
    `TreeAut.IsOmegaSequential.isTreeAut_inducedSeq_of_leftInverse_rightInverse`.
  - `PowerSeries.toOmegaMap`, `PowerSeries.IsOmegaSequentialSeries`,
    `PowerSeries.isOmegaSequentialSeries_iff`,
    `PowerSeries.isOmegaSequentialSeries_iff_forall_coeff`,
    `PowerSeries.inducedSeqSeries`, `PowerSeries.seriesRemainder`,
    `PowerSeries.seriesStateSet`, `PowerSeries.IsFiniteStateSeries`,
    `PowerSeries.isFiniteStateSeries_iff_isFiniteStateOmega`.
  - `PowerSeries.isOmegaSequentialSeries_alphaSeries`,
    `PowerSeries.isOmegaSequentialSeries_muSeries`,
    `PowerSeries.isTreeAut_inducedSeqSeries_alphaSeries`,
    `PowerSeries.isTreeEnd_inducedSeqSeries_muSeries`,
    `PowerSeries.isTreeAut_inducedSeqSeries_muSeries_of_isUnit`.
  - `PowerSeries.seriesRemainder_singleton`,
    `PowerSeries.seriesRemainder_muSeries_geomSeries_comp_alphaSeries_singleton`,
    `PowerSeries.seriesRemainder_muSeries_geomSeries_singleton`,
    `PowerSeries.seriesStateSet_muSeries_geomSeries`,
    `PowerSeries.isFiniteStateSeries_muSeries_geomSeries`.
- **Mealy machines $\mathcal{M}_f$ and $\mathcal{M}_2$ (`PowerSeries`)**:
  - `PowerSeries.geomMealyStateSet`, `PowerSeries.geomStateEquiv`,
    `PowerSeries.geomMealyMachine`, `PowerSeries.geomMealyMachine_step_alphaMuPerm`,
    `PowerSeries.geomMealyMachine_out_alphaMuPerm`,
    `PowerSeries.isInvertible_geomMealyMachine`, `PowerSeries.evalInf_geomMealyMachine_eq`,
    `PowerSeries.powerSeriesPermCongr`, `PowerSeries.geomAutomatonGroupMulEquivL`.
  - `PowerSeries.lamplighterMealyMachine`, `PowerSeries.natCard_geomMealyStateSet_zmod2`,
    `PowerSeries.geomStateEquiv_zmod2_zero_ne_one`,
    `PowerSeries.closure_geomMealyStateSet_zmod2_eq_geomGroupL`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivL`.
- **Semidirect decomposition and Main Theorem $\Gamma(\mathcal{M}_2) \cong L_2^a$ (`PowerSeries`)**:
  - `PowerSeries.isInternalSemidirectProduct_geomGroupL`,
    `PowerSeries.lamplighterFinsuppShiftAction`,
    `PowerSeries.geomGroupLMulEquivSemidirect`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivSemidirect`.
  - `PowerSeries.semidirectMulEquivLamplighterL2BarA`,
    `PowerSeries.geomGroupLMulEquivLamplighterL2A`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A_statePerm_zero`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A_statePerm_one`,
    `PowerSeries.lamplighterTreeAutGroupMulEquivLamplighterL2A`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivStandardWreath`,
    `PowerSeries.instInfiniteLamplighterAutomatonGroup`,
    `PowerSeries.lamplighterMealyMachine_stateGen_mul_ne_comm`,
    `PowerSeries.exists_mul_ne_mul_lamplighterAutomatonGroup`.

## Source correspondence

Correspondence with `Lakturi_21.tex` (`arXiv:2202.04107v1`):
- **Section 7 (`Lakturi_21.tex`, lines 693–702, 718, 738, 810–848)**:
  - Proposition 7.1 (lines 693–702): `PowerSeries.isOmegaSequentialSeries_alphaSeries`,
    `PowerSeries.isOmegaSequentialSeries_muSeries`.
  - Induced tree automorphism $f_\alpha \in \mathrm{Aut}(\mathcal{T}_R)$ (line 718):
    `PowerSeries.isTreeAut_inducedSeqSeries_alphaSeries`.
  - Induced tree endomorphism/automorphism $f_\mu$ (line 738):
    `PowerSeries.isTreeEnd_inducedSeqSeries_muSeries`,
    `PowerSeries.isTreeAut_inducedSeqSeries_muSeries_of_isUnit`.
  - Theorem 7.14 (`\label{teor7.14}`, lines 810–848):
    `PowerSeries.seriesRemainder_muSeries_geomSeries_comp_alphaSeries_singleton`,
    `PowerSeries.seriesRemainder_muSeries_geomSeries_singleton`,
    `PowerSeries.seriesStateSet_muSeries_geomSeries`,
    `PowerSeries.isFiniteStateSeries_muSeries_geomSeries`.
- **Section 8 (`Lakturi_21.tex`, lines 858–896 and 927–929)**:
  - Mealy machine $\mathcal{M}_f = \langle Q_f, R, \circ, * \rangle$ (lines 858–868):
    `PowerSeries.geomMealyStateSet`, `PowerSeries.geomStateEquiv`,
    `PowerSeries.geomMealyMachine`, `PowerSeries.geomMealyMachine_step_alphaMuPerm`,
    `PowerSeries.geomMealyMachine_out_alphaMuPerm`,
    `PowerSeries.isInvertible_geomMealyMachine`.
  - Infinite-word evaluation identity $g \alpha[s]\mu[f] = \alpha[s]\mu[f] * g$ (lines 883–896):
    `PowerSeries.evalInf_geomMealyMachine_eq`, `PowerSeries.geomAutomatonGroupMulEquivL`.
  - Binary specialization $\mathcal{M}_2$ and Corollary 8.2 (`\label{cor8.2}`, lines 869–874,
    927–929): `PowerSeries.lamplighterMealyMachine`,
    `PowerSeries.natCard_geomMealyStateSet_zmod2`,
    `PowerSeries.closure_geomMealyStateSet_zmod2_eq_geomGroupL`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivL`.
- **Section 9 (`Lakturi_21.tex`, lines 1235–1261)**:
  - Theorem 9.7 (`\label{t9.7}`, lines 1235–1261):
    `PowerSeries.isInternalSemidirectProduct_geomGroupL`,
    `PowerSeries.lamplighterFinsuppShiftAction`,
    `PowerSeries.geomGroupLMulEquivSemidirect`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivSemidirect`.
- **Section 10 (`Lakturi_21.tex`, lines 1703–1756)**:
  - Theorem 10.22 (lines 1703–1756, Main Theorem):
    `PowerSeries.semidirectMulEquivLamplighterL2BarA`,
    `PowerSeries.geomGroupLMulEquivLamplighterL2A`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A`,
    `PowerSeries.lamplighterTreeAutGroupMulEquivLamplighterL2A`,
    `PowerSeries.lamplighterAutomatonGroupMulEquivStandardWreath`.
-/

@[expose] public section

namespace Papers.arxiv_2202_04107

/-! ### 1. Induced Tree Automorphisms from Two-Sided $\omega$-Sequential Inverses -/

namespace TreeAut

/-- If two $\omega$-sequential functions $\zeta, \xi : A^\omega \to A^\omega$ over any alphabet $A$
are two-sided inverses, then the induced finite-word map $\breve\zeta : A^* \to A^*$ is
bijective. -/
theorem IsOmegaSequential.bijective_inducedSeq_of_leftInverse_rightInverse {A : Type*}
    {ζ ξ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hξ : IsOmegaSequential ξ)
    (hleft : Function.LeftInverse ξ ζ) (hright : Function.RightInverse ξ ζ) :
    Function.Bijective (inducedSeq ζ) := by
  have hcomp₁ : inducedSeq ξ ∘ inducedSeq ζ = fun u : List A ↦ u := by
    rw [← hζ.inducedSeq_comp hξ]
    have heq : ξ ∘ ζ = fun x : ℕ → A ↦ x := funext hleft
    rw [heq, inducedSeq_id]
  have hcomp₂ : inducedSeq ζ ∘ inducedSeq ξ = fun u : List A ↦ u := by
    rw [← hξ.inducedSeq_comp hζ]
    have heq : ζ ∘ ξ = fun x : ℕ → A ↦ x := funext hright
    rw [heq, inducedSeq_id]
  exact ⟨Function.LeftInverse.injective (congrFun hcomp₁),
    Function.RightInverse.surjective (congrFun hcomp₂)⟩

/-- If two $\omega$-sequential functions $\zeta, \xi : A^\omega \to A^\omega$ over any alphabet $A$
are two-sided inverses, then $\breve\zeta$ is an automorphism of the rooted tree $\mathcal{T}_A$. -/
theorem IsOmegaSequential.isTreeAut_inducedSeq_of_leftInverse_rightInverse {A : Type*}
    {ζ ξ : (ℕ → A) → (ℕ → A)} (hζ : IsOmegaSequential ζ) (hξ : IsOmegaSequential ξ)
    (hleft : Function.LeftInverse ξ ζ) (hright : Function.RightInverse ξ ζ) :
    IsTreeAut (inducedSeq ζ) :=
  ⟨(isSequential_iff_isTreeEnd _).mp hζ.isSequential_inducedSeq,
    hζ.bijective_inducedSeq_of_leftInverse_rightInverse hξ hleft hright⟩

end TreeAut

/-! ### 2. $\omega$-Sequential and Finite-State Power-Series Operators -/

namespace PowerSeries

open _root_.PowerSeries

noncomputable section

section OmegaSequentialSeries

/-- Infinite-word representation `(ℕ → R) → (ℕ → R)` of an operator
`Φ : PowerSeries R → PowerSeries R`, conjugated via `powerSeriesEquivSeq R`. -/
def toOmegaMap {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    (ℕ → R) → (ℕ → R) :=
  powerSeriesEquivSeq R ∘ Φ ∘ (powerSeriesEquivSeq R).symm

/-- Definitional formula for `PowerSeries.toOmegaMap`. -/
theorem toOmegaMap_def {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    toOmegaMap Φ = powerSeriesEquivSeq R ∘ Φ ∘ (powerSeriesEquivSeq R).symm := rfl

/-- Evaluating `toOmegaMap Φ` on an infinite sequence `x : ℕ → R`. -/
@[simp, grind =]
theorem toOmegaMap_apply {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R)
    (x : ℕ → R) :
    toOmegaMap Φ x = powerSeriesEquivSeq R (Φ ((powerSeriesEquivSeq R).symm x)) := rfl

/-- Evaluating `toOmegaMap Φ` on `powerSeriesEquivSeq R g` yields `powerSeriesEquivSeq R (Φ g)`. -/
@[grind =]
theorem toOmegaMap_powerSeriesEquivSeq {R : Type*} [Semiring R]
    (Φ : PowerSeries R → PowerSeries R) (g : PowerSeries R) :
    toOmegaMap Φ (powerSeriesEquivSeq R g) = powerSeriesEquivSeq R (Φ g) := by
  rw [toOmegaMap_apply, Equiv.symm_apply_apply]

/-- `toOmegaMap` sends the identity map on `PowerSeries R` to the identity map on `ℕ → R`. -/
@[simp, grind =]
theorem toOmegaMap_id {R : Type*} [Semiring R] :
    toOmegaMap (fun g : PowerSeries R ↦ g) = fun x : ℕ → R ↦ x := by
  funext x
  rw [toOmegaMap_apply, Equiv.apply_symm_apply]

/-- `toOmegaMap` preserves function composition. -/
theorem toOmegaMap_comp {R : Type*} [Semiring R]
    (Ψ Φ : PowerSeries R → PowerSeries R) :
    toOmegaMap (Ψ ∘ Φ) = toOmegaMap Ψ ∘ toOmegaMap Φ := by
  funext x
  rw [toOmegaMap_apply, Function.comp_apply, Function.comp_apply, toOmegaMap_apply,
    toOmegaMap_apply, Equiv.symm_apply_apply]

/-- `toOmegaMap` is injective on operators `PowerSeries R → PowerSeries R`. -/
theorem toOmegaMap_injective {R : Type*} [Semiring R] :
    Function.Injective (toOmegaMap (R := R)) := by
  intro Φ Ψ h
  funext g
  apply (powerSeriesEquivSeq R).injective
  have hg := congrFun h (powerSeriesEquivSeq R g)
  simpa using hg

/-- A power-series operator `Φ : PowerSeries R → PowerSeries R` is $\omega$-sequential if its
sequence representation `toOmegaMap Φ` is $\omega$-sequential on `ℕ → R`. -/
def IsOmegaSequentialSeries {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) : Prop :=
  TreeAut.IsOmegaSequential (toOmegaMap Φ)

/-- Definitional unfolding of `PowerSeries.IsOmegaSequentialSeries`. -/
theorem isOmegaSequentialSeries_def {R : Type*} [Semiring R]
    (Φ : PowerSeries R → PowerSeries R) :
    IsOmegaSequentialSeries Φ = TreeAut.IsOmegaSequential (toOmegaMap Φ) := rfl

/-- Characterization of `PowerSeries.IsOmegaSequentialSeries` via `TreeAut.IsOmegaSequential`. -/
@[grind =]
theorem isOmegaSequentialSeries_iff {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} :
    IsOmegaSequentialSeries Φ ↔ TreeAut.IsOmegaSequential (toOmegaMap Φ) := Iff.rfl

/-- Coefficient characterization of `IsOmegaSequentialSeries`: `Φ` is $\omega$-sequential if and
only if agreement of `g` and `h` on coefficients below `n` implies agreement of `Φ g` and `Φ h`
on coefficients below `n` for every `n : ℕ`. -/
theorem isOmegaSequentialSeries_iff_forall_coeff {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} :
    IsOmegaSequentialSeries Φ ↔
      ∀ (n : ℕ) (g h : PowerSeries R),
        (∀ k < n, coeff k g = coeff k h) → ∀ k < n, coeff k (Φ g) = coeff k (Φ h) := by
  rw [isOmegaSequentialSeries_iff, TreeAut.isOmegaSequential_iff_forall_nat]
  constructor
  · intro hΦ n g h hgh k hk
    have hxy : ∀ j < n, powerSeriesEquivSeq R g j = powerSeriesEquivSeq R h j := hgh
    have hres := hΦ n (powerSeriesEquivSeq R g) (powerSeriesEquivSeq R h) hxy k hk
    simpa using hres
  · intro hΦ n x y hxy k hk
    have hgh : ∀ j < n,
        coeff j ((powerSeriesEquivSeq R).symm x) = coeff j ((powerSeriesEquivSeq R).symm y) := by
      intro j hj
      simpa using hxy j hj
    simpa using hΦ n ((powerSeriesEquivSeq R).symm x) ((powerSeriesEquivSeq R).symm y) hgh k hk

/-- The identity operator on `PowerSeries R` is $\omega$-sequential. -/
theorem IsOmegaSequentialSeries.id {R : Type*} [Semiring R] :
    IsOmegaSequentialSeries (fun g : PowerSeries R ↦ g) := by
  rw [isOmegaSequentialSeries_iff, toOmegaMap_id]
  exact TreeAut.IsOmegaSequential.id

/-- Composition of two $\omega$-sequential power-series operators is $\omega$-sequential. -/
theorem IsOmegaSequentialSeries.comp {R : Type*} [Semiring R]
    {Φ Ψ : PowerSeries R → PowerSeries R}
    (hΦ : IsOmegaSequentialSeries Φ) (hΨ : IsOmegaSequentialSeries Ψ) :
    IsOmegaSequentialSeries (Ψ ∘ Φ) := by
  rw [isOmegaSequentialSeries_iff, toOmegaMap_comp]
  exact TreeAut.IsOmegaSequential.comp hΦ hΨ

/-- Finite-word sequential map `List R → List R` induced by a power-series operator `Φ`. -/
def inducedSeqSeries {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    List R → List R :=
  TreeAut.inducedSeq (toOmegaMap Φ)

/-- Definitional formula for `PowerSeries.inducedSeqSeries`. -/
theorem inducedSeqSeries_def {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    inducedSeqSeries Φ = TreeAut.inducedSeq (toOmegaMap Φ) := rfl

/-- `inducedSeqSeries Φ` maps the empty word to the empty word. -/
@[simp, grind =]
theorem inducedSeqSeries_nil {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    inducedSeqSeries Φ [] = [] :=
  TreeAut.inducedSeq_nil (toOmegaMap Φ)

/-- `inducedSeqSeries Φ` preserves word length. -/
@[simp, grind =]
theorem length_inducedSeqSeries {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R)
    (u : List R) :
    (inducedSeqSeries Φ u).length = u.length :=
  TreeAut.length_inducedSeq (toOmegaMap Φ) u

/-- `inducedSeqSeries` of the identity operator on `PowerSeries R` is the identity on `List R`. -/
@[simp, grind =]
theorem inducedSeqSeries_id {R : Type*} [Semiring R] :
    inducedSeqSeries (fun g : PowerSeries R ↦ g) = fun u : List R ↦ u := by
  rw [inducedSeqSeries_def, toOmegaMap_id, TreeAut.inducedSeq_id]

/-- Every $\omega$-sequential power-series operator induces a sequential map on `List R`. -/
theorem IsOmegaSequentialSeries.isSequential_inducedSeqSeries {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} (hΦ : IsOmegaSequentialSeries Φ) :
    TreeAut.IsSequential (inducedSeqSeries Φ) := by
  rw [inducedSeqSeries_def]
  exact TreeAut.IsOmegaSequential.isSequential_inducedSeq hΦ

/-- `inducedSeqSeries` commutes with composition of $\omega$-sequential power-series operators. -/
theorem IsOmegaSequentialSeries.inducedSeqSeries_comp {R : Type*} [Semiring R]
    {Φ Ψ : PowerSeries R → PowerSeries R}
    (hΦ : IsOmegaSequentialSeries Φ) (hΨ : IsOmegaSequentialSeries Ψ) :
    inducedSeqSeries (Ψ ∘ Φ) = inducedSeqSeries Ψ ∘ inducedSeqSeries Φ := by
  rw [inducedSeqSeries_def, inducedSeqSeries_def, inducedSeqSeries_def, toOmegaMap_comp]
  exact TreeAut.IsOmegaSequential.inducedSeq_comp hΦ hΨ

/-- Remainder operator `Φ_u : PowerSeries R → PowerSeries R` of `Φ` along a finite word
`u : List R`, transported from `TreeAut.omegaRemainder (toOmegaMap Φ) u`. -/
def seriesRemainder {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) (u : List R) :
    PowerSeries R → PowerSeries R :=
  (powerSeriesEquivSeq R).symm ∘ TreeAut.omegaRemainder (toOmegaMap Φ) u ∘ powerSeriesEquivSeq R

/-- Definitional formula for `PowerSeries.seriesRemainder`. -/
theorem seriesRemainder_def {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R)
    (u : List R) :
    seriesRemainder Φ u =
      (powerSeriesEquivSeq R).symm ∘
        TreeAut.omegaRemainder (toOmegaMap Φ) u ∘ powerSeriesEquivSeq R := rfl

/-- Evaluating `seriesRemainder Φ u` on a formal power series `g`. -/
theorem seriesRemainder_apply {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R)
    (u : List R) (g : PowerSeries R) :
    seriesRemainder Φ u g =
      (powerSeriesEquivSeq R).symm
        (TreeAut.omegaRemainder (toOmegaMap Φ) u (powerSeriesEquivSeq R g)) := rfl

/-- `toOmegaMap` intertwines `seriesRemainder` with `TreeAut.omegaRemainder`. -/
@[simp, grind =]
theorem toOmegaMap_seriesRemainder {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R)
    (u : List R) :
    toOmegaMap (seriesRemainder Φ u) = TreeAut.omegaRemainder (toOmegaMap Φ) u := by
  funext x
  rw [toOmegaMap_apply, seriesRemainder_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The remainder of any power-series operator at `[]` is the operator itself. -/
@[simp, grind =]
theorem seriesRemainder_nil {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    seriesRemainder Φ [] = Φ := by
  apply toOmegaMap_injective
  rw [toOmegaMap_seriesRemainder, TreeAut.omegaRemainder_nil]

/-- Cocycle identity `Φ_{u ++ v} = (Φ_u)_v` for remainders of power-series operators. -/
@[simp, grind =]
theorem seriesRemainder_append {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R)
    (u v : List R) :
    seriesRemainder Φ (u ++ v) = seriesRemainder (seriesRemainder Φ u) v := by
  apply toOmegaMap_injective
  rw [toOmegaMap_seriesRemainder, TreeAut.omegaRemainder_append, toOmegaMap_seriesRemainder,
    toOmegaMap_seriesRemainder]

/-- Every remainder of an $\omega$-sequential power-series operator is $\omega$-sequential. -/
theorem IsOmegaSequentialSeries.seriesRemainder {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} (hΦ : IsOmegaSequentialSeries Φ) (u : List R) :
    IsOmegaSequentialSeries (PowerSeries.seriesRemainder Φ u) := by
  rw [isOmegaSequentialSeries_iff, toOmegaMap_seriesRemainder]
  exact TreeAut.IsOmegaSequential.omegaRemainder hΦ u

/-- State set `{Φ_u | u : List R}` of all finite-word remainders of a power-series operator `Φ`. -/
def seriesStateSet {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    Set (PowerSeries R → PowerSeries R) :=
  Set.range (seriesRemainder Φ)

/-- Definitional formula for `PowerSeries.seriesStateSet`. -/
theorem seriesStateSet_def {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    seriesStateSet Φ = Set.range (seriesRemainder Φ) := rfl

/-- Membership in `PowerSeries.seriesStateSet Φ`. -/
@[simp, grind =]
theorem mem_seriesStateSet_iff {R : Type*} [Semiring R]
    {Φ Ψ : PowerSeries R → PowerSeries R} :
    Ψ ∈ seriesStateSet Φ ↔ ∃ u : List R, seriesRemainder Φ u = Ψ := Iff.rfl

/-- Every operator `Φ` belongs to its own state set `seriesStateSet Φ` via `[]`. -/
theorem self_mem_seriesStateSet {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    Φ ∈ seriesStateSet Φ :=
  ⟨[], seriesRemainder_nil Φ⟩

/-- Every remainder `seriesRemainder Φ u` belongs to `seriesStateSet Φ`. -/
theorem seriesRemainder_mem_seriesStateSet {R : Type*} [Semiring R]
    (Φ : PowerSeries R → PowerSeries R) (u : List R) :
    seriesRemainder Φ u ∈ seriesStateSet Φ :=
  ⟨u, rfl⟩

/-- Image of `seriesStateSet Φ` under `toOmegaMap` equals `TreeAut.omegaStateSet (toOmegaMap Φ)`. -/
theorem image_toOmegaMap_seriesStateSet {R : Type*} [Semiring R]
    (Φ : PowerSeries R → PowerSeries R) :
    toOmegaMap '' seriesStateSet Φ = TreeAut.omegaStateSet (toOmegaMap Φ) := by
  ext ξ
  simp only [Set.mem_image, mem_seriesStateSet_iff, TreeAut.mem_omegaStateSet_iff]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (toOmegaMap_seriesRemainder Φ u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨seriesRemainder Φ u, ⟨u, rfl⟩, toOmegaMap_seriesRemainder Φ u⟩

/-- A power-series operator `Φ` is finite-state if it is $\omega$-sequential and its remainder set
`seriesStateSet Φ` is finite. -/
def IsFiniteStateSeries {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) : Prop :=
  IsOmegaSequentialSeries Φ ∧ (seriesStateSet Φ).Finite

/-- Definitional unfolding of `PowerSeries.IsFiniteStateSeries`. -/
theorem isFiniteStateSeries_def {R : Type*} [Semiring R] (Φ : PowerSeries R → PowerSeries R) :
    IsFiniteStateSeries Φ = (IsOmegaSequentialSeries Φ ∧ (seriesStateSet Φ).Finite) := rfl

/-- Characterization of `PowerSeries.IsFiniteStateSeries`. -/
@[grind =]
theorem isFiniteStateSeries_iff {R : Type*} [Semiring R] {Φ : PowerSeries R → PowerSeries R} :
    IsFiniteStateSeries Φ ↔ IsOmegaSequentialSeries Φ ∧ (seriesStateSet Φ).Finite := Iff.rfl

/-- Underlying $\omega$-sequentiality of a finite-state power-series operator. -/
theorem IsFiniteStateSeries.isOmegaSequentialSeries {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} (hΦ : IsFiniteStateSeries Φ) :
    IsOmegaSequentialSeries Φ := hΦ.1

/-- Finiteness of `seriesStateSet Φ` for a finite-state power-series operator. -/
theorem IsFiniteStateSeries.finite_seriesStateSet {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} (hΦ : IsFiniteStateSeries Φ) :
    (seriesStateSet Φ).Finite := hΦ.2

/-- A power-series operator `Φ` is finite-state if and only if `toOmegaMap Φ` satisfies
`TreeAut.IsFiniteStateOmega`. -/
theorem isFiniteStateSeries_iff_isFiniteStateOmega {R : Type*} [Semiring R]
    {Φ : PowerSeries R → PowerSeries R} :
    IsFiniteStateSeries Φ ↔ TreeAut.IsFiniteStateOmega (toOmegaMap Φ) := by
  rw [isFiniteStateSeries_iff, TreeAut.isFiniteStateOmega_iff, isOmegaSequentialSeries_iff,
    ← image_toOmegaMap_seriesStateSet, Set.finite_image_iff toOmegaMap_injective.injOn]

end OmegaSequentialSeries

section AlphaMuOmegaAndGeomStateSet

/-- Additive translation `alphaSeries f` is an $\omega$-sequential operator on `PowerSeries R`. -/
theorem isOmegaSequentialSeries_alphaSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    IsOmegaSequentialSeries (alphaSeries f) := by
  rw [isOmegaSequentialSeries_iff_forall_coeff]
  intro n g h hgh k hk
  rw [alphaSeries_apply, alphaSeries_apply, coeff_add_eq, coeff_add_eq, hgh k hk]

/-- Multiplicative scaling `muSeries f` is an $\omega$-sequential operator on `PowerSeries R`. -/
theorem isOmegaSequentialSeries_muSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    IsOmegaSequentialSeries (muSeries f) := by
  rw [isOmegaSequentialSeries_iff_forall_coeff]
  intro n g h hgh k hk
  rw [muSeries_apply, muSeries_apply, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [hgh (k - i) (by omega)]

/-- The finite-word map $f_\alpha$ induced by `alphaSeries f` is an automorphism of the rooted tree
$\mathcal{T}_R$ over any commutative ring `R`. -/
theorem isTreeAut_inducedSeqSeries_alphaSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    TreeAut.IsTreeAut (inducedSeqSeries (alphaSeries f)) := by
  rw [inducedSeqSeries_def]
  refine TreeAut.IsOmegaSequential.isTreeAut_inducedSeq_of_leftInverse_rightInverse
    (isOmegaSequentialSeries_alphaSeries f)
    (isOmegaSequentialSeries_alphaSeries (-f))
    (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [toOmegaMap_apply, toOmegaMap_apply, Equiv.symm_apply_apply, alphaSeries_apply,
      alphaSeries_apply, neg_add_cancel_left, Equiv.apply_symm_apply]
  · rw [toOmegaMap_apply, toOmegaMap_apply, Equiv.symm_apply_apply, alphaSeries_apply,
      alphaSeries_apply, add_neg_cancel_left, Equiv.apply_symm_apply]

/-- The finite-word map $f_\mu$ induced by `muSeries f` is an endomorphism of the rooted tree
$\mathcal{T}_R$ over any commutative ring `R`. -/
theorem isTreeEnd_inducedSeqSeries_muSeries {R : Type*} [CommRing R] (f : PowerSeries R) :
    TreeAut.IsTreeEnd (inducedSeqSeries (muSeries f)) :=
  (TreeAut.isSequential_iff_isTreeEnd _).mp
    (isOmegaSequentialSeries_muSeries f).isSequential_inducedSeqSeries

/-- Whenever `f` is a unit in `PowerSeries R`, the induced finite-word map $f_\mu$ is an
automorphism of the rooted tree $\mathcal{T}_R$. -/
theorem isTreeAut_inducedSeqSeries_muSeries_of_isUnit {R : Type*} [CommRing R]
    {f : PowerSeries R} (hf : IsUnit f) :
    TreeAut.IsTreeAut (inducedSeqSeries (muSeries f)) := by
  rw [inducedSeqSeries_def]
  refine TreeAut.IsOmegaSequential.isTreeAut_inducedSeq_of_leftInverse_rightInverse
    (isOmegaSequentialSeries_muSeries f)
    (isOmegaSequentialSeries_muSeries (↑hf.unit⁻¹ : PowerSeries R))
    (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [toOmegaMap_apply, Equiv.symm_apply_apply, muSeries_apply, ← mul_assoc]
    have hmul : (↑hf.unit⁻¹ : PowerSeries R) * f = 1 := by
      nth_rw 2 [← hf.unit_spec]
      exact Units.inv_mul hf.unit
    rw [hmul, one_mul, Equiv.apply_symm_apply]
  · simp only [toOmegaMap_apply, Equiv.symm_apply_apply, muSeries_apply, ← mul_assoc]
    have hmul : f * (↑hf.unit⁻¹ : PowerSeries R) = 1 := by
      nth_rw 1 [← hf.unit_spec]
      exact Units.mul_inv hf.unit
    rw [hmul, one_mul, Equiv.apply_symm_apply]

/-- Prepending a single letter `r` to the coefficient sequence of `g` corresponds under
`(powerSeriesEquivSeq R).symm` to `C r + g * X`. -/
theorem powerSeriesEquivSeq_symm_omegaPrepend_singleton {R : Type*} [CommRing R]
    (r : R) (g : PowerSeries R) :
    (powerSeriesEquivSeq R).symm (WordInf.omegaPrepend [r] (powerSeriesEquivSeq R g)) =
      PowerSeries.C r + g * PowerSeries.X := by
  ext (_ | k)
  · rw [powerSeriesEquivSeq_symm_apply, coeff_mk,
      WordInf.omegaPrepend_apply_lt [r] _ (by simp)]
    simp
  · have hk : k + 1 = ([r] : List R).length + k := Nat.add_comm k 1
    conv_lhs =>
      rw [powerSeriesEquivSeq_symm_apply, coeff_mk, hk, WordInf.omegaPrepend_apply_add,
        powerSeriesEquivSeq_apply]
    simp

/-- The coefficient sequence of `C r + g * X` is `WordInf.omegaPrepend [r]` of the coefficient
sequence of `g`. -/
theorem powerSeriesEquivSeq_C_add_mul_X {R : Type*} [CommRing R] (r : R) (g : PowerSeries R) :
    powerSeriesEquivSeq R (PowerSeries.C r + g * PowerSeries.X) =
      WordInf.omegaPrepend [r] (powerSeriesEquivSeq R g) := by
  apply (powerSeriesEquivSeq R).symm.injective
  rw [Equiv.symm_apply_apply, powerSeriesEquivSeq_symm_omegaPrepend_singleton]

/-- Shifting `C a + p * X` recovers `p`. -/
@[simp, grind =]
theorem shiftSeries_C_add_mul_X {R : Type*} [CommRing R] (a : R) (p : PowerSeries R) :
    shiftSeries (PowerSeries.C a + p * PowerSeries.X) = p := by
  ext k
  rw [coeff_shiftSeries]
  simp

/-- Single-letter remainder formula `Φ_{[r]}(g) = σ(Φ(C r + g * X))` for any operator `Φ` on
`PowerSeries R`. -/
theorem seriesRemainder_singleton {R : Type*} [CommRing R]
    (Φ : PowerSeries R → PowerSeries R) (r : R) (g : PowerSeries R) :
    seriesRemainder Φ [r] g = shiftSeries (Φ (PowerSeries.C r + g * PowerSeries.X)) := by
  ext k
  have hk : ([r] : List R).length + k = k + 1 := Nat.add_comm 1 k
  rw [seriesRemainder_apply, powerSeriesEquivSeq_symm_apply, coeff_mk,
    TreeAut.omegaRemainder_apply, toOmegaMap_apply,
    powerSeriesEquivSeq_symm_omegaPrepend_singleton, powerSeriesEquivSeq_apply, hk,
    coeff_shiftSeries]

/-- Single-letter remainder of `muSeries (geomSeries R) ∘ alphaSeries (C s)` at `[r]` shifts the
additive state parameter from `s` to `s + r`. -/
@[simp, grind =]
theorem seriesRemainder_muSeries_geomSeries_comp_alphaSeries_singleton {R : Type*} [CommRing R]
    (s r : R) :
    seriesRemainder (muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C s)) [r] =
      muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C (s + r)) := by
  funext g
  rw [seriesRemainder_singleton, Function.comp_apply, alphaSeries_apply, muSeries_apply,
    geomSeries_mul_C_add]
  have hc0 : coeff 0 (PowerSeries.C r + g * PowerSeries.X) = r := by simp
  rw [hc0, shiftSeries_C_add_mul_X, shiftSeries_C_add_mul_X, Function.comp_apply,
    alphaSeries_apply, muSeries_apply]

/-- Single-letter remainder of `muSeries (geomSeries R)` at `[r]` equals
`muSeries (geomSeries R) ∘ alphaSeries (C r)`. -/
@[simp, grind =]
theorem seriesRemainder_muSeries_geomSeries_singleton {R : Type*} [CommRing R] (r : R) :
    seriesRemainder (muSeries (geomSeries R)) [r] =
      muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C r) := by
  have hzero : muSeries (geomSeries R) =
      muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C (0 : R)) := by
    funext g
    simp
  conv_lhs => rw [hzero]
  rw [seriesRemainder_muSeries_geomSeries_comp_alphaSeries_singleton, zero_add]

/-- Over every commutative ring `R`, the state set of `muSeries (geomSeries R)` equals
`{muSeries (geomSeries R) ∘ alphaSeries (C s) | s : R}`. -/
theorem seriesStateSet_muSeries_geomSeries (R : Type*) [CommRing R] :
    seriesStateSet (muSeries (geomSeries R)) =
      Set.range fun s : R ↦ muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C s) := by
  let Q : Set (PowerSeries R → PowerSeries R) :=
    Set.range fun s : R ↦ muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C s)
  have himg : toOmegaMap '' Q = TreeAut.omegaStateSet (toOmegaMap (muSeries (geomSeries R))) := by
    refine TreeAut.eq_omegaStateSet_of_mem_of_forall_singleton ?_ ?_ ?_
    · refine ⟨muSeries (geomSeries R), ⟨0, ?_⟩, rfl⟩
      funext g
      simp
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      dsimp only
      rw [← seriesRemainder_muSeries_geomSeries_singleton s, toOmegaMap_seriesRemainder]
      exact TreeAut.omegaRemainder_mem_omegaStateSet _ [s]
    · rintro r _ ⟨_, ⟨s, rfl⟩, rfl⟩
      dsimp only
      rw [← toOmegaMap_seriesRemainder,
        seriesRemainder_muSeries_geomSeries_comp_alphaSeries_singleton]
      exact ⟨_, ⟨s + r, rfl⟩, rfl⟩
  rw [← image_toOmegaMap_seriesStateSet] at himg
  exact (Set.image_eq_image toOmegaMap_injective).mp himg.symm

/-- Over every finite commutative ring `R`, multiplication `muSeries (geomSeries R)` by
`(1 - X)⁻¹` is a finite-state $\omega$-sequential operator. -/
theorem isFiniteStateSeries_muSeries_geomSeries (R : Type*) [CommRing R] [Finite R] :
    IsFiniteStateSeries (muSeries (geomSeries R)) :=
  ⟨isOmegaSequentialSeries_muSeries (geomSeries R),
    seriesStateSet_muSeries_geomSeries R ▸ Set.finite_range _⟩

end AlphaMuOmegaAndGeomStateSet

/-! ### 3. Mealy Machines $\mathcal{M}_f$ and $\mathcal{M}_2$, and Automaton Group $L$ -/

section GeomMealyMachine

/-- Postfix state set $Q_f = \{\alpha[\mathrm{C}\,s]\mu[(1 - X)^{-1}] \mid s \in R\}$ in
`(Equiv.Perm (PowerSeries R))ᵐᵒᵖ`. -/
def geomMealyStateSet (R : Type*) [CommRing R] : Set (Equiv.Perm (PowerSeries R))ᵐᵒᵖ :=
  Set.range (alphaMuPerm R)

/-- Definitional formula for `PowerSeries.geomMealyStateSet`. -/
theorem geomMealyStateSet_def (R : Type*) [CommRing R] :
    geomMealyStateSet R = Set.range (alphaMuPerm R) := rfl

/-- Membership in `PowerSeries.geomMealyStateSet R`. -/
@[simp, grind =]
theorem mem_geomMealyStateSet_iff {R : Type*} [CommRing R]
    {p : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ} :
    p ∈ geomMealyStateSet R ↔ ∃ s : R, alphaMuPerm R s = p := Iff.rfl

/-- `geomMealyStateSet R` is nonempty, witnessed by `alphaMuPerm R 0`. -/
instance instNonemptyGeomMealyStateSet (R : Type*) [CommRing R] :
    Nonempty ↥(geomMealyStateSet R) :=
  ⟨⟨alphaMuPerm R 0, 0, rfl⟩⟩

/-- Over a finite commutative ring `R`, `geomMealyStateSet R` is finite. -/
instance instFiniteGeomMealyStateSet (R : Type*) [CommRing R] [Finite R] :
    Finite ↥(geomMealyStateSet R) :=
  Set.finite_range (alphaMuPerm R)

/-- Underlying map of the postfix operator `alphaMuPerm R s` agrees with the prefix composite
`muSeries (geomSeries R) ∘ alphaSeries (C s)`. -/
theorem coe_unop_alphaMuPerm_eq (R : Type*) [CommRing R] (s : R) :
    ⇑(MulOpposite.unop (alphaMuPerm R s)) =
      muSeries (geomSeries R) ∘ alphaSeries (PowerSeries.C s) := by
  funext g
  simp

/-- Bijection between `R` and `↥(geomMealyStateSet R)` sending `s` to `alphaMuPerm R s`. -/
noncomputable def geomStateEquiv (R : Type*) [CommRing R] : R ≃ ↥(geomMealyStateSet R) :=
  Equiv.ofInjective (alphaMuPerm R) (alphaMuPerm_injective R)

/-- Definitional formula for `PowerSeries.geomStateEquiv`. -/
theorem geomStateEquiv_def (R : Type*) [CommRing R] :
    geomStateEquiv R = Equiv.ofInjective (alphaMuPerm R) (alphaMuPerm_injective R) := rfl

/-- Underlying permutation of `geomStateEquiv R s` is `alphaMuPerm R s`. -/
@[simp, grind =]
theorem coe_geomStateEquiv_apply {R : Type*} [CommRing R] (s : R) :
    ((geomStateEquiv R s : ↥(geomMealyStateSet R)) : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ) =
      alphaMuPerm R s :=
  congrArg Subtype.val (Equiv.ofInjective_apply (alphaMuPerm R) (alphaMuPerm_injective R) s)

/-- Inverse of `geomStateEquiv R` recovers the ring parameter `s` from `alphaMuPerm R s`. -/
@[simp, grind =]
theorem geomStateEquiv_symm_apply_alphaMuPerm {R : Type*} [CommRing R] (s : R) :
    (geomStateEquiv R).symm ⟨alphaMuPerm R s, ⟨s, rfl⟩⟩ = s := by
  apply (geomStateEquiv R).injective
  ext1
  simp

/-- Applying `alphaMuPerm R` to `(geomStateEquiv R).symm q` recovers `q`. -/
@[simp, grind =]
theorem alphaMuPerm_geomStateEquiv_symm {R : Type*} [CommRing R]
    (q : ↥(geomMealyStateSet R)) :
    alphaMuPerm R ((geomStateEquiv R).symm q) = (q : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ) := by
  simpa using (coe_geomStateEquiv_apply ((geomStateEquiv R).symm q)).symm

/-- The Mealy machine $\mathcal{M}_f = \langle Q_f, R, \circ, * \rangle$ associated with
$f = (1 - X)^{-1}$ over a finite commutative ring `R`, with transition
$\alpha[s]\mu[f] \circ r = \alpha[s + r]\mu[f]$ and output $\alpha[s]\mu[f] * r = s + r$. -/
noncomputable def geomMealyMachine (R : Type*) [CommRing R] [Finite R] :
    TreeAut.MealyMachine ↥(geomMealyStateSet R) R where
  step q r := geomStateEquiv R ((geomStateEquiv R).symm q + r)
  out q r := (geomStateEquiv R).symm q + r

/-- Definitional formula for `PowerSeries.geomMealyMachine`. -/
theorem geomMealyMachine_def (R : Type*) [CommRing R] [Finite R] :
    geomMealyMachine R =
      { step := fun q r ↦ geomStateEquiv R ((geomStateEquiv R).symm q + r)
        out := fun q r ↦ (geomStateEquiv R).symm q + r } := rfl

/-- State transition formula $\alpha[\mathrm{C}\,s]\mu[f] \circ r =
\alpha[\mathrm{C}\,(s + r)]\mu[f]$ of `geomMealyMachine R`. -/
@[simp, grind =]
theorem geomMealyMachine_step_alphaMuPerm {R : Type*} [CommRing R] [Finite R] (s r : R) :
    (geomMealyMachine R).step (geomStateEquiv R s) r = geomStateEquiv R (s + r) := by
  simp [geomMealyMachine]

/-- Letter output formula $\alpha[\mathrm{C}\,s]\mu[f] * r = s + r$ of `geomMealyMachine R`. -/
@[simp, grind =]
theorem geomMealyMachine_out_alphaMuPerm {R : Type*} [CommRing R] [Finite R] (s r : R) :
    (geomMealyMachine R).out (geomStateEquiv R s) r = s + r := by
  simp [geomMealyMachine]

/-- For every finite commutative ring `R`, the Mealy machine `geomMealyMachine R` is invertible. -/
theorem isInvertible_geomMealyMachine (R : Type*) [CommRing R] [Finite R] :
    (geomMealyMachine R).IsInvertible := by
  rw [TreeAut.MealyMachine.isInvertible_iff]
  intro q
  exact (Equiv.addLeft ((geomStateEquiv R).symm q)).bijective

/-- Infinite-word evaluation of `geomMealyMachine R` at state `geomStateEquiv R s` on the
coefficient sequence of `g` agrees with the postfix action of `alphaMuPerm R s` on `g`. -/
theorem evalInf_geomMealyMachine_eq (R : Type*) [CommRing R] [Finite R] (s : R)
    (g : PowerSeries R) :
    (geomMealyMachine R).evalInf (geomStateEquiv R s) (powerSeriesEquivSeq R g) =
      powerSeriesEquivSeq R ((MulOpposite.unop (alphaMuPerm R s)) g) := by
  symm
  let φ : ↥(geomMealyStateSet R) → (ℕ → R) → (ℕ → R) :=
    fun q x ↦ toOmegaMap (⇑(MulOpposite.unop (q : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ))) x
  have hφ : ∀ (q : ↥(geomMealyStateSet R)) (r : R) (x : ℕ → R),
      φ q (WordInf.omegaPrepend [r] x) =
        WordInf.omegaPrepend [(geomMealyMachine R).out q r]
          (φ ((geomMealyMachine R).step q r) x) := by
    intro q r x
    obtain ⟨t, rfl⟩ := (geomStateEquiv R).surjective q
    obtain ⟨h, rfl⟩ := (powerSeriesEquivSeq R).surjective x
    dsimp only [φ]
    rw [coe_geomStateEquiv_apply, geomMealyMachine_out_alphaMuPerm,
      geomMealyMachine_step_alphaMuPerm, coe_geomStateEquiv_apply, toOmegaMap_apply,
      powerSeriesEquivSeq_symm_omegaPrepend_singleton, unop_alphaMuPerm_apply,
      geomSeries_mul_C_add]
    have hc0 : coeff 0 (PowerSeries.C r + h * PowerSeries.X) = r := by simp
    rw [hc0, shiftSeries_C_add_mul_X, ← unop_alphaMuPerm_apply (t + r) h,
      powerSeriesEquivSeq_C_add_mul_X, toOmegaMap_powerSeriesEquivSeq]
  have heq := (geomMealyMachine R).eq_evalInf_of_apply_singleton_prepend hφ
    (geomStateEquiv R s) (powerSeriesEquivSeq R g)
  dsimp only [φ] at heq
  rwa [coe_geomStateEquiv_apply, toOmegaMap_powerSeriesEquivSeq] at heq

/-- Multiplicative equivalence conjugating permutations of `ℕ → R` into permutations of
`PowerSeries R` along `powerSeriesEquivSeq R`. -/
def powerSeriesPermCongr (R : Type*) [Semiring R] :
    Equiv.Perm (ℕ → R) ≃* Equiv.Perm (PowerSeries R) where
  toFun σ := (powerSeriesEquivSeq R).trans (σ.trans (powerSeriesEquivSeq R).symm)
  invFun τ := (powerSeriesEquivSeq R).symm.trans (τ.trans (powerSeriesEquivSeq R))
  left_inv σ := by
    apply Equiv.ext
    intro x
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  right_inv τ := by
    apply Equiv.ext
    intro g
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  map_mul' σ₁ σ₂ := by
    apply Equiv.ext
    intro g
    simp only [Equiv.Perm.mul_apply, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]

/-- Definitional formula for `PowerSeries.powerSeriesPermCongr` on a permutation `σ`. -/
theorem powerSeriesPermCongr_def {R : Type*} [Semiring R] (σ : Equiv.Perm (ℕ → R)) :
    powerSeriesPermCongr R σ =
      (powerSeriesEquivSeq R).trans (σ.trans (powerSeriesEquivSeq R).symm) := rfl

/-- Pointwise evaluation of `powerSeriesPermCongr R`. -/
@[simp, grind =]
theorem powerSeriesPermCongr_apply {R : Type*} [Semiring R]
    (σ : Equiv.Perm (ℕ → R)) (g : PowerSeries R) :
    powerSeriesPermCongr R σ g =
      (powerSeriesEquivSeq R).symm (σ (powerSeriesEquivSeq R g)) := rfl

/-- Pointwise evaluation of `(powerSeriesPermCongr R).symm`. -/
@[simp, grind =]
theorem powerSeriesPermCongr_symm_apply {R : Type*} [Semiring R]
    (τ : Equiv.Perm (PowerSeries R)) (x : ℕ → R) :
    (powerSeriesPermCongr R).symm τ x =
      powerSeriesEquivSeq R (τ ((powerSeriesEquivSeq R).symm x)) := rfl

private theorem op_powerSeriesPermCongr_stateOmegaPerm (R : Type*) [CommRing R] [Finite R]
    (q : ↥(geomMealyStateSet R)) :
    MulEquiv.op (powerSeriesPermCongr R)
        (MulOpposite.op
          ((geomMealyMachine R).stateOmegaPerm (isInvertible_geomMealyMachine R) q)) =
      (q : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ) := by
  obtain ⟨s, rfl⟩ := (geomStateEquiv R).surjective q
  rw [coe_geomStateEquiv_apply]
  apply MulOpposite.unop_injective
  apply Equiv.ext
  intro g
  change (powerSeriesEquivSeq R).symm
      ((geomMealyMachine R).stateOmegaPerm (isInvertible_geomMealyMachine R)
        (geomStateEquiv R s) (powerSeriesEquivSeq R g)) =
    (MulOpposite.unop (alphaMuPerm R s)) g
  rw [TreeAut.MealyMachine.stateOmegaPerm_apply, evalInf_geomMealyMachine_eq,
    Equiv.symm_apply_apply]

/-- The subgroup generated by the coerced states in `geomMealyStateSet R` equals `geomGroupL R`. -/
theorem closure_geomMealyStateSet_eq_geomGroupL (R : Type*) [CommRing R] :
    Subgroup.closure
        (Set.range fun q : ↥(geomMealyStateSet R) ↦ (q : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ)) =
      geomGroupL R := by
  rw [Subtype.range_coe, geomMealyStateSet_def, geomGroupL_def]

private theorem map_omegaAutomatonGroup_eq_geomGroupL (R : Type*) [CommRing R] [Finite R] :
    Subgroup.map (MulEquiv.op (powerSeriesPermCongr R)).toMonoidHom
        ((geomMealyMachine R).omegaAutomatonGroup (isInvertible_geomMealyMachine R)) =
      geomGroupL R := by
  rw [TreeAut.MealyMachine.omegaAutomatonGroup_def, MonoidHom.map_closure, ← Set.range_comp]
  have hcomp :
      ((MulEquiv.op (powerSeriesPermCongr R)).toMonoidHom ∘
        fun q : ↥(geomMealyStateSet R) ↦
          MulOpposite.op
            ((geomMealyMachine R).stateOmegaPerm (isInvertible_geomMealyMachine R) q)) =
      fun q : ↥(geomMealyStateSet R) ↦ (q : (Equiv.Perm (PowerSeries R))ᵐᵒᵖ) := by
    funext q
    exact op_powerSeriesPermCongr_stateOmegaPerm R q
  rw [hcomp, closure_geomMealyStateSet_eq_geomGroupL]

/-- Canonical group isomorphism between the word-level automaton group $\Gamma(\mathcal{M}_f)$ of
`geomMealyMachine R` and the postfix power-series group `geomGroupL R`. -/
noncomputable def geomAutomatonGroupMulEquivL (R : Type*) [CommRing R] [Finite R] :
    (geomMealyMachine R).automatonGroup (isInvertible_geomMealyMachine R) ≃* geomGroupL R :=
  ((geomMealyMachine R).automatonGroupMulEquivOmega (isInvertible_geomMealyMachine R)).trans
    (((MulEquiv.op (powerSeriesPermCongr R)).subgroupMap
      ((geomMealyMachine R).omegaAutomatonGroup (isInvertible_geomMealyMachine R))).trans
      (MulEquiv.subgroupCongr (by exact map_omegaAutomatonGroup_eq_geomGroupL R)))

/-- `geomAutomatonGroupMulEquivL R` maps the word-level state generator corresponding to `s : R`
directly to `alphaMuPerm R s`. -/
@[simp]
theorem geomAutomatonGroupMulEquivL_statePerm {R : Type*} [CommRing R] [Finite R] (s : R) :
    geomAutomatonGroupMulEquivL R
        ⟨MulOpposite.op
          ((geomMealyMachine R).statePerm (isInvertible_geomMealyMachine R) (geomStateEquiv R s)),
          Subgroup.subset_closure ⟨geomStateEquiv R s, rfl⟩⟩ =
      ⟨alphaMuPerm R s, Subgroup.subset_closure ⟨s, rfl⟩⟩ := by
  apply Subtype.ext
  have hgen := (geomMealyMachine R).automatonGroupMulEquivOmega_gen
    (isInvertible_geomMealyMachine R) (geomStateEquiv R s)
  simp only [geomAutomatonGroupMulEquivL, MulEquiv.trans_apply, hgen]
  change MulEquiv.op (powerSeriesPermCongr R)
      (MulOpposite.op
        ((geomMealyMachine R).stateOmegaPerm (isInvertible_geomMealyMachine R)
          (geomStateEquiv R s))) =
    alphaMuPerm R s
  rw [op_powerSeriesPermCongr_stateOmegaPerm, coe_geomStateEquiv_apply]

/-- The 2-state binary Mealy machine $\mathcal{M}_2 = \mathcal{M}_f$ over $\mathrm{GF}(2)$
(`ZMod 2`) generating the lamplighter group. -/
noncomputable abbrev lamplighterMealyMachine :
    TreeAut.MealyMachine ↥(geomMealyStateSet (ZMod 2)) (ZMod 2) :=
  geomMealyMachine (ZMod 2)

/-- The state set `geomMealyStateSet (ZMod 2)` of $\mathcal{M}_2$ has cardinality $2$. -/
theorem natCard_geomMealyStateSet_zmod2 :
    Nat.card ↥(geomMealyStateSet (ZMod 2)) = 2 := by
  rw [← Nat.card_congr (geomStateEquiv (ZMod 2))]
  exact Nat.card_zmod 2

/-- The two Mealy states $q = \alpha[0]\mu[f]$ and $p = \alpha[1]\mu[f]$ of $\mathcal{M}_2$ are
distinct. -/
theorem geomStateEquiv_zmod2_zero_ne_one :
    geomStateEquiv (ZMod 2) 0 ≠ geomStateEquiv (ZMod 2) 1 :=
  fun h ↦ zero_ne_one ((geomStateEquiv (ZMod 2)).injective h)

/-- Over $\mathrm{GF}(2)$, the subgroup generated by the state bijections of $\mathcal{M}_2$ in
`(Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ` equals `geomGroupL (ZMod 2)`. -/
theorem closure_geomMealyStateSet_zmod2_eq_geomGroupL :
    Subgroup.closure
        (Set.range fun q : ↥(geomMealyStateSet (ZMod 2)) ↦
          (q : (Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ)) =
      geomGroupL (ZMod 2) :=
  closure_geomMealyStateSet_eq_geomGroupL (ZMod 2)

/-- Canonical group isomorphism between the word-level automaton group $\Gamma(\mathcal{M}_2)$ and
`geomGroupL (ZMod 2)`. -/
noncomputable def lamplighterAutomatonGroupMulEquivL :
    lamplighterMealyMachine.automatonGroup (isInvertible_geomMealyMachine (ZMod 2)) ≃*
      geomGroupL (ZMod 2) :=
  geomAutomatonGroupMulEquivL (ZMod 2)

/-- Definitional formula for `PowerSeries.lamplighterAutomatonGroupMulEquivL`. -/
theorem lamplighterAutomatonGroupMulEquivL_def :
    lamplighterAutomatonGroupMulEquivL = geomAutomatonGroupMulEquivL (ZMod 2) := rfl

end GeomMealyMachine

/-! ### 4. Semidirect Decomposition and Main Theorem $\Gamma(\mathcal{M}_2) \cong L_2^a$ -/

section SemidirectAndMainTheorem

/-- Over $\mathrm{GF}(2)$, `geomGroupL (ZMod 2)` is the internal semidirect product of the normal
subgroup `geomNormalSubgroup` and the cyclic subgroup `⟨μ[(1 - X)⁻¹]⟩`. -/
theorem isInternalSemidirectProduct_geomGroupL :
    Subgroup.IsInternalSemidirectProduct
      (geomNormalSubgroup.subgroupOf (geomGroupL (ZMod 2)))
      ((Subgroup.zpowers (muPerm (geomUnit (ZMod 2)))).subgroupOf (geomGroupL (ZMod 2))) := by
  let G := geomGroupL (ZMod 2)
  let N' := geomNormalSubgroup.subgroupOf G
  let H' := (Subgroup.zpowers (muPerm (geomUnit (ZMod 2)))).subgroupOf G
  rw [Subgroup.isInternalSemidirectProduct_iff_sup_eq_top]
  refine ⟨?_, ?_, instNormalGeomNormalSubgroupOf⟩
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      ← finsuppToAlphaPerm_range] at hg
    rcases hg with ⟨⟨x, hx⟩, ⟨k, hk⟩⟩
    dsimp only at hk
    have hx' : finsuppToAlphaPerm (Multiplicative.ofAdd (Multiplicative.toAdd x)) = g.1 := hx
    rw [finsuppToAlphaPerm_apply] at hx'
    rw [muPerm_zpow] at hk
    have h0 := congrArg (fun p ↦ (MulOpposite.unop p) 0) (hx'.trans hk.symm)
    simp only [unop_alphaPerm_apply, add_zero, unop_muPerm_apply, mul_zero] at h0
    rw [h0, alphaPerm_zero] at hx'
    exact Subgroup.mem_bot.mpr (Subtype.ext hx'.symm)
  · rw [eq_top_iff]
    intro g _
    have hmemK : g.1 ∈ geomGroupK (ZMod 2) := by
      rw [geomGroupK_eq_geomGroupL]
      exact g.2
    have hall : ∀ p ∈ geomGroupK (ZMod 2), ∀ hp : p ∈ G, (⟨p, hp⟩ : G) ∈ N' ⊔ H' := by
      intro p hp
      rw [geomGroupK_def] at hp
      induction hp using Subgroup.closure_induction with
      | mem q hq =>
        rcases hq with rfl | ⟨s, rfl⟩
        · intro hq
          exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
        · intro hq
          have hn : alphaPerm (PowerSeries.C s * geomSeries (ZMod 2)) ∈ geomNormalSubgroup := by
            rw [geomNormalSubgroup_def]
            exact Subgroup.subset_closure ⟨s, 1, by simp⟩
          exact Subgroup.mem_sup_left hn
      | one =>
        intro _
        exact (N' ⊔ H').one_mem
      | mul a b ha hb iha ihb =>
        intro hab
        have haG : a ∈ G := by
          dsimp only [G]
          rw [← geomGroupK_eq_geomGroupL, geomGroupK_def]
          exact ha
        have hbG : b ∈ G := by
          dsimp only [G]
          rw [← geomGroupK_eq_geomGroupL, geomGroupK_def]
          exact hb
        exact (N' ⊔ H').mul_mem (iha haG) (ihb hbG)
      | inv a ha iha =>
        intro ha'
        have haG : a ∈ G := by
          dsimp only [G]
          rw [← geomGroupK_eq_geomGroupL, geomGroupK_def]
          exact ha
        exact (N' ⊔ H').inv_mem (iha haG)
    exact hall g.1 hmemK g.2

/-- Shift action of `Multiplicative ℤ` on `Multiplicative (ℤ →₀ ZMod 2)` sending
`Multiplicative.ofAdd κ` to domain translation by `-κ`, matching conjugation of
`geomNormalSubgroup` by `μ[(1 - X)⁻¹]^κ`. -/
noncomputable def lamplighterFinsuppShiftAction :
    Multiplicative ℤ →* MulAut (Multiplicative (ℤ →₀ ZMod 2)) where
  toFun k :=
    { toFun := fun x ↦
        Multiplicative.ofAdd
          ((Multiplicative.toAdd x).equivMapDomain (Equiv.addRight (-Multiplicative.toAdd k)))
      invFun := fun x ↦
        Multiplicative.ofAdd
          ((Multiplicative.toAdd x).equivMapDomain (Equiv.addRight (Multiplicative.toAdd k)))
      left_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        change (Multiplicative.toAdd x) ((i - Multiplicative.toAdd k) - -Multiplicative.toAdd k) =
          Multiplicative.toAdd x i
        simp
      right_inv := fun x ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        change (Multiplicative.toAdd x) ((i - -Multiplicative.toAdd k) - Multiplicative.toAdd k) =
          Multiplicative.toAdd x i
        simp
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        ext i
        rfl }
  map_one' := by
    ext x i
    change (Multiplicative.toAdd x) (i - -(0 : ℤ)) = Multiplicative.toAdd x i
    simp
  map_mul' k₁ k₂ := by
    ext x i
    change (Multiplicative.toAdd x) (i - -(Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂)) =
      (Multiplicative.toAdd x) ((i - -Multiplicative.toAdd k₁) - -Multiplicative.toAdd k₂)
    have hidx :
        i - -(Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂) =
          (i - -Multiplicative.toAdd k₁) - -Multiplicative.toAdd k₂ := by
      omega
    rw [hidx]

/-- Action of `lamplighterFinsuppShiftAction` on `Multiplicative.ofAdd` elements. -/
@[simp, grind =]
theorem lamplighterFinsuppShiftAction_apply_ofAdd (κ : ℤ) (x : ℤ →₀ ZMod 2) :
    lamplighterFinsuppShiftAction (Multiplicative.ofAdd κ) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (x.equivMapDomain (Equiv.addRight (-κ))) := rfl

/-- Coordinatewise evaluation of `lamplighterFinsuppShiftAction`. -/
@[simp, grind =]
theorem toAdd_lamplighterFinsuppShiftAction_apply (k : Multiplicative ℤ)
    (x : Multiplicative (ℤ →₀ ZMod 2)) (i : ℤ) :
    Multiplicative.toAdd (lamplighterFinsuppShiftAction k x) i =
      Multiplicative.toAdd x (i + Multiplicative.toAdd k) := by
  change (Multiplicative.toAdd x) (i - -Multiplicative.toAdd k) =
    Multiplicative.toAdd x (i + Multiplicative.toAdd k)
  rw [sub_neg_eq_add]

private theorem equivMapDomain_addRight_neg_single (κ m : ℤ) (c : ZMod 2) :
    (Finsupp.single m c).equivMapDomain (Equiv.addRight (-κ)) = Finsupp.single (m - κ) c := by
  ext i
  change (Finsupp.single m c) (i - -κ) = (Finsupp.single (m - κ) c) i
  simp only [Finsupp.single_apply, sub_neg_eq_add]
  have hiff : m = i + κ ↔ m - κ = i := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  exact if_congr hiff rfl rfl

private theorem finsuppToAlphaPerm_lamplighterFinsuppShiftAction (κ : ℤ)
    (x : Multiplicative (ℤ →₀ ZMod 2)) :
    finsuppToAlphaPerm (lamplighterFinsuppShiftAction (Multiplicative.ofAdd κ) x) =
      (muPerm (geomUnit (ZMod 2))) ^ κ * finsuppToAlphaPerm x *
        ((muPerm (geomUnit (ZMod 2))) ^ κ)⁻¹ := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := rfl
  rw [hx]
  set y := Multiplicative.toAdd x
  induction y using Finsupp.induction with
  | zero =>
    change finsuppToAlphaPerm (lamplighterFinsuppShiftAction (Multiplicative.ofAdd κ) 1) =
      (muPerm (geomUnit (ZMod 2))) ^ κ * finsuppToAlphaPerm 1 *
        ((muPerm (geomUnit (ZMod 2))) ^ κ)⁻¹
    rw [map_one, map_one, mul_one, mul_inv_cancel]
  | @single_add m c f _ _ ih =>
    rw [ofAdd_add, map_mul, map_mul, map_mul, ih]
    have hmid :
        (muPerm (geomUnit (ZMod 2))) ^ κ *
            (finsuppToAlphaPerm (Multiplicative.ofAdd (Finsupp.single m c)) *
              finsuppToAlphaPerm (Multiplicative.ofAdd f)) *
            ((muPerm (geomUnit (ZMod 2))) ^ κ)⁻¹ =
          ((muPerm (geomUnit (ZMod 2))) ^ κ *
              finsuppToAlphaPerm (Multiplicative.ofAdd (Finsupp.single m c)) *
              ((muPerm (geomUnit (ZMod 2))) ^ κ)⁻¹) *
            ((muPerm (geomUnit (ZMod 2))) ^ κ *
              finsuppToAlphaPerm (Multiplicative.ofAdd f) *
              ((muPerm (geomUnit (ZMod 2))) ^ κ)⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [hmid]
    congr 1
    rw [lamplighterFinsuppShiftAction_apply_ofAdd, equivMapDomain_addRight_neg_single,
      finsuppToAlphaPerm_apply, finsuppToAlphaPerm_apply,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      ← zpow_neg, muPerm_zpow, muPerm_zpow, muPerm_zpow_mul_alphaPerm_mul_neg,
      mul_left_comm, ← Units.val_mul, ← zpow_add, neg_add_eq_sub]

/-- Group isomorphism `geomGroupL (ZMod 2) ≃* Multiplicative (ℤ →₀ ZMod 2)
⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ`. -/
noncomputable def geomGroupLMulEquivSemidirect :
    geomGroupL (ZMod 2) ≃*
      Multiplicative (ℤ →₀ ZMod 2) ⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ :=
  let eN :=
    (Subgroup.subgroupOfEquivOfLe geomNormalSubgroup_le_geomGroupL).trans geomNormalSubgroupMulEquiv
  let eH :=
    (Subgroup.subgroupOfEquivOfLe zpowers_muPerm_le_geomGroupL).trans zpowersMuPermGeomUnitMulEquiv
  isInternalSemidirectProduct_geomGroupL.semidirectProductMulEquiv.symm.trans
    (SemidirectProduct.congr eN eH fun h ↦ by
      refine MulEquiv.ext fun n ↦ ?_
      apply eN.symm.injective
      simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      obtain ⟨k, rfl⟩ := eH.symm.surjective h
      obtain ⟨x, rfl⟩ := eN.symm.surjective n
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Subtype.ext
      apply Subtype.ext
      change (muPerm (geomUnit (ZMod 2))) ^ Multiplicative.toAdd k * finsuppToAlphaPerm x *
          ((muPerm (geomUnit (ZMod 2))) ^ Multiplicative.toAdd k)⁻¹ =
        finsuppToAlphaPerm
          (lamplighterFinsuppShiftAction (Multiplicative.ofAdd (Multiplicative.toAdd k)) x)
      exact (finsuppToAlphaPerm_lamplighterFinsuppShiftAction (Multiplicative.toAdd k) x).symm)

/-- Inverse evaluation of `geomGroupLMulEquivSemidirect` in `(Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ`
multiplies `finsuppToAlphaPerm w.left` by `(muPerm (geomUnit (ZMod 2))) ^ w.right`. -/
@[simp, grind =]
theorem coe_geomGroupLMulEquivSemidirect_symm_apply
    (w : Multiplicative (ℤ →₀ ZMod 2) ⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ) :
    (geomGroupLMulEquivSemidirect.symm w : (Equiv.Perm (PowerSeries (ZMod 2)))ᵐᵒᵖ) =
      finsuppToAlphaPerm w.left *
        (muPerm (geomUnit (ZMod 2))) ^ Multiplicative.toAdd w.right := by
  simp [geomGroupLMulEquivSemidirect]

/-- Canonical group isomorphism $\Gamma(\mathcal{M}_2) \simeq^* \bigoplus_{\mathbb{Z}}
\mathrm{GF}^+(2) \rtimes \mathbb{Z}$. -/
noncomputable def lamplighterAutomatonGroupMulEquivSemidirect :
    lamplighterMealyMachine.automatonGroup (isInvertible_geomMealyMachine (ZMod 2)) ≃*
      Multiplicative (ℤ →₀ ZMod 2) ⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ :=
  lamplighterAutomatonGroupMulEquivL.trans geomGroupLMulEquivSemidirect

/-- Definitional formula for `PowerSeries.lamplighterAutomatonGroupMulEquivSemidirect`. -/
theorem lamplighterAutomatonGroupMulEquivSemidirect_def :
    lamplighterAutomatonGroupMulEquivSemidirect =
      lamplighterAutomatonGroupMulEquivL.trans geomGroupLMulEquivSemidirect := rfl

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

private lemma zmod2_add_ne_zero_iff_xor (a b : ZMod 2) :
    a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (b ≠ 0 ∧ a = 0) := by
  revert a b
  decide

/-- Group isomorphism identifying `Multiplicative (ℤ →₀ ZMod 2)
⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ` with `LamplighterL2BarA` via
`(Multiplicative.ofAdd x, Multiplicative.ofAdd κ) ↦ LamplighterL2BarA.mk x.support κ`. -/
noncomputable def semidirectMulEquivLamplighterL2BarA :
    Multiplicative (ℤ →₀ ZMod 2) ⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ ≃*
      LamplighterL2BarA where
  toFun w :=
    LamplighterL2BarA.mk (Multiplicative.toAdd w.left).support (Multiplicative.toAdd w.right)
  invFun g :=
    ⟨Multiplicative.ofAdd (Finsupp.indicator g.unop.lamps (fun _ _ ↦ (1 : ZMod 2))),
      Multiplicative.ofAdd g.unop.pos⟩
  left_inv w := by
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    ext i
    simp only [LamplighterL2BarA.unop_mk, toAdd_ofAdd]
    by_cases hi : i ∈ (Multiplicative.toAdd w.left).support
    · rw [Finsupp.indicator_of_mem hi]
      exact ((zmod2_ne_zero_iff_eq_one _).mp (Finsupp.mem_support_iff.mp hi)).symm
    · rw [Finsupp.indicator_of_notMem hi]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  right_inv g := by
    rw [← LamplighterL2BarA.mk_unop g, LamplighterL2BarA.mk_inj]
    refine ⟨?_, rfl⟩
    ext i
    simp only [LamplighterL2BarA.unop_mk, toAdd_ofAdd, Finsupp.mem_support_iff,
      Finsupp.indicator_apply]
    split_ifs with hi
    · exact ⟨fun _ ↦ hi, fun _ ↦ one_ne_zero⟩
    · simp [hi]
  map_mul' w₁ w₂ := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      LamplighterL2BarA.mk_mul_mk, LamplighterL2BarA.mk_inj, and_true]
    ext i
    simp only [Finset.mem_symmDiff, Finset.mem_intShift_iff, Finsupp.mem_support_iff,
      Finsupp.coe_add, Pi.add_apply, toAdd_lamplighterFinsuppShiftAction_apply,
      sub_neg_eq_add, not_ne_iff]
    exact zmod2_add_ne_zero_iff_xor _ _

/-- Forward evaluation of `semidirectMulEquivLamplighterL2BarA`. -/
@[simp, grind =]
theorem semidirectMulEquivLamplighterL2BarA_apply
    (w : Multiplicative (ℤ →₀ ZMod 2) ⋊[lamplighterFinsuppShiftAction] Multiplicative ℤ) :
    semidirectMulEquivLamplighterL2BarA w =
      LamplighterL2BarA.mk (Multiplicative.toAdd w.left).support
        (Multiplicative.toAdd w.right) := rfl

/-- Inverse evaluation of `semidirectMulEquivLamplighterL2BarA`. -/
@[simp, grind =]
theorem semidirectMulEquivLamplighterL2BarA_symm_apply (g : LamplighterL2BarA) :
    semidirectMulEquivLamplighterL2BarA.symm g =
      ⟨Multiplicative.ofAdd (Finsupp.indicator g.unop.lamps (fun _ _ ↦ (1 : ZMod 2))),
        Multiplicative.ofAdd g.unop.pos⟩ := rfl

/-- Group isomorphism between the power-series group `geomGroupL (ZMod 2)` and the lamplighter
group `LamplighterL2A` ($L_2^a$). -/
noncomputable def geomGroupLMulEquivLamplighterL2A :
    geomGroupL (ZMod 2) ≃* LamplighterL2A :=
  geomGroupLMulEquivSemidirect.trans
    (semidirectMulEquivLamplighterL2BarA.trans lamplighterL2BarAMulEquivL2A)

/-- Definitional formula for `PowerSeries.geomGroupLMulEquivLamplighterL2A`. -/
theorem geomGroupLMulEquivLamplighterL2A_def :
    geomGroupLMulEquivLamplighterL2A =
      geomGroupLMulEquivSemidirect.trans
        (semidirectMulEquivLamplighterL2BarA.trans lamplighterL2BarAMulEquivL2A) := rfl

/-- Main group isomorphism $\Gamma(\mathcal{M}_2) \simeq^* L_2^a$ between the automaton group of
the 2-state binary Mealy machine `lamplighterMealyMachine` and `LamplighterL2A`. -/
noncomputable def lamplighterAutomatonGroupMulEquivLamplighterL2A :
    lamplighterMealyMachine.automatonGroup (isInvertible_geomMealyMachine (ZMod 2)) ≃*
      LamplighterL2A :=
  lamplighterAutomatonGroupMulEquivL.trans geomGroupLMulEquivLamplighterL2A

/-- Definitional formula for `PowerSeries.lamplighterAutomatonGroupMulEquivLamplighterL2A`. -/
theorem lamplighterAutomatonGroupMulEquivLamplighterL2A_def :
    lamplighterAutomatonGroupMulEquivLamplighterL2A =
      lamplighterAutomatonGroupMulEquivL.trans geomGroupLMulEquivLamplighterL2A := rfl

/-- Canonical group isomorphism between the prefix rooted-tree automaton group
`(lamplighterMealyMachine.toMealyAutomaton _).automatonGroup` and `LamplighterL2A`. -/
noncomputable def lamplighterTreeAutGroupMulEquivLamplighterL2A :
    (lamplighterMealyMachine.toMealyAutomaton
        (isInvertible_geomMealyMachine (ZMod 2))).automatonGroup ≃*
      LamplighterL2A :=
  (lamplighterMealyMachine.automatonGroupMulEquivTreeAut
      (isInvertible_geomMealyMachine (ZMod 2))).symm.trans
    lamplighterAutomatonGroupMulEquivLamplighterL2A

/-- Definitional formula for `PowerSeries.lamplighterTreeAutGroupMulEquivLamplighterL2A`. -/
theorem lamplighterTreeAutGroupMulEquivLamplighterL2A_def :
    lamplighterTreeAutGroupMulEquivLamplighterL2A =
      (lamplighterMealyMachine.automatonGroupMulEquivTreeAut
          (isInvertible_geomMealyMachine (ZMod 2))).symm.trans
        lamplighterAutomatonGroupMulEquivLamplighterL2A := rfl

/-- Canonical group isomorphism between $\Gamma(\mathcal{M}_2)$ and the standard restricted wreath
product `StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ)`. -/
noncomputable def lamplighterAutomatonGroupMulEquivStandardWreath :
    lamplighterMealyMachine.automatonGroup (isInvertible_geomMealyMachine (ZMod 2)) ≃*
      StandardRestrictedWreathProduct (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
  lamplighterAutomatonGroupMulEquivLamplighterL2A.trans lamplighterL2AMulEquivStandardWreath

/-- Definitional formula for `PowerSeries.lamplighterAutomatonGroupMulEquivStandardWreath`. -/
theorem lamplighterAutomatonGroupMulEquivStandardWreath_def :
    lamplighterAutomatonGroupMulEquivStandardWreath =
      lamplighterAutomatonGroupMulEquivLamplighterL2A.trans lamplighterL2AMulEquivStandardWreath :=
  rfl

/-- The automaton group $\Gamma(\mathcal{M}_2)$ of the 2-state binary Mealy machine is infinite. -/
instance instInfiniteLamplighterAutomatonGroup :
    Infinite (lamplighterMealyMachine.automatonGroup (isInvertible_geomMealyMachine (ZMod 2))) := by
  have hInfL2A : Infinite LamplighterL2A :=
    Infinite.of_injective (fun n : ℤ ↦ LamplighterL2A.mk ∅ n) fun m n h ↦
      (LamplighterL2A.mk_inj.mp h).2
  exact Infinite.of_injective
    lamplighterAutomatonGroupMulEquivLamplighterL2A.symm
    lamplighterAutomatonGroupMulEquivLamplighterL2A.symm.injective

/-- The two explicit state generators $q = \alpha[0]\mu[f]$ and $p = \alpha[1]\mu[f]$ of the
2-state Mealy machine $\mathcal{M}_2$ do not commute in $\Gamma(\mathcal{M}_2)$ (witnessed on the
length-$2$ binary word `[0, 0]`). -/
theorem lamplighterMealyMachine_stateGen_mul_ne_comm :
    let hInv := isInvertible_geomMealyMachine (ZMod 2)
    let qGen : lamplighterMealyMachine.automatonGroup hInv :=
      ⟨MulOpposite.op (lamplighterMealyMachine.statePerm hInv (geomStateEquiv (ZMod 2) 0)),
        Subgroup.subset_closure ⟨geomStateEquiv (ZMod 2) 0, rfl⟩⟩
    let pGen : lamplighterMealyMachine.automatonGroup hInv :=
      ⟨MulOpposite.op (lamplighterMealyMachine.statePerm hInv (geomStateEquiv (ZMod 2) 1)),
        Subgroup.subset_closure ⟨geomStateEquiv (ZMod 2) 1, rfl⟩⟩
    qGen * pGen ≠ pGen * qGen := by
  intro hInv qGen pGen hcomm
  have hw := congrArg (fun g : lamplighterMealyMachine.automatonGroup hInv ↦
      (MulOpposite.unop g.1) ([0, 0] : List (ZMod 2))) hcomm
  simp only [qGen, pGen, Subgroup.coe_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
    Equiv.Perm.mul_apply, TreeAut.MealyMachine.statePerm_apply,
    TreeAut.MealyMachine.evalWord_cons, TreeAut.MealyMachine.evalWord_nil,
    geomMealyMachine_out_alphaMuPerm, geomMealyMachine_step_alphaMuPerm, zero_add, add_zero] at hw
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11] at hw
  simp at hw

/-- The automaton group $\Gamma(\mathcal{M}_2)$ is non-abelian. -/
theorem exists_mul_ne_mul_lamplighterAutomatonGroup :
    ∃ a b : lamplighterMealyMachine.automatonGroup (isInvertible_geomMealyMachine (ZMod 2)),
      a * b ≠ b * a :=
  ⟨_, _, lamplighterMealyMachine_stateGen_mul_ne_comm⟩

/-- Under `lamplighterAutomatonGroupMulEquivLamplighterL2A`, the first Mealy state generator
$q = \alpha[0]\mu[f]$ maps to `LamplighterL2A.mk ∅ 1` (pure step $+1$). -/
@[simp]
theorem lamplighterAutomatonGroupMulEquivLamplighterL2A_statePerm_zero :
    let hInv := isInvertible_geomMealyMachine (ZMod 2)
    lamplighterAutomatonGroupMulEquivLamplighterL2A
        ⟨MulOpposite.op (lamplighterMealyMachine.statePerm hInv (geomStateEquiv (ZMod 2) 0)),
          Subgroup.subset_closure ⟨geomStateEquiv (ZMod 2) 0, rfl⟩⟩ =
      LamplighterL2A.mk ∅ 1 := by
  dsimp only [lamplighterAutomatonGroupMulEquivLamplighterL2A,
    lamplighterAutomatonGroupMulEquivL]
  rw [MulEquiv.trans_apply, geomAutomatonGroupMulEquivL_statePerm]
  apply geomGroupLMulEquivLamplighterL2A.symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  simp [geomGroupLMulEquivLamplighterL2A, alphaMuPerm_def]

/-- Under `lamplighterAutomatonGroupMulEquivLamplighterL2A`, the second Mealy state generator
$p = \alpha[1]\mu[f]$ maps to `LamplighterL2A.mk {0} 1` (lamp toggle at $0$ followed by step
$+1$). -/
@[simp]
theorem lamplighterAutomatonGroupMulEquivLamplighterL2A_statePerm_one :
    let hInv := isInvertible_geomMealyMachine (ZMod 2)
    lamplighterAutomatonGroupMulEquivLamplighterL2A
        ⟨MulOpposite.op (lamplighterMealyMachine.statePerm hInv (geomStateEquiv (ZMod 2) 1)),
          Subgroup.subset_closure ⟨geomStateEquiv (ZMod 2) 1, rfl⟩⟩ =
      LamplighterL2A.mk {0} 1 := by
  dsimp only [lamplighterAutomatonGroupMulEquivLamplighterL2A,
    lamplighterAutomatonGroupMulEquivL]
  rw [MulEquiv.trans_apply, geomAutomatonGroupMulEquivL_statePerm]
  apply geomGroupLMulEquivLamplighterL2A.symm.injective
  rw [MulEquiv.symm_apply_apply]
  apply Subtype.ext
  have hind : Finsupp.indicator ({0} : Finset ℤ) (fun _ _ ↦ (1 : ZMod 2)) =
      Finsupp.single (0 : ℤ) (1 : ZMod 2) := by
    ext i
    simp only [Finsupp.indicator_apply, Finset.mem_singleton, Finsupp.single_apply]
    have hiff : i = 0 ↔ 0 = i := eq_comm
    exact if_congr hiff rfl rfl
  simp [geomGroupLMulEquivLamplighterL2A, hind, Finsupp.sum_single_index, alphaMuPerm_def]

end SemidirectAndMainTheorem

end

end PowerSeries

end Papers.arxiv_2202_04107
