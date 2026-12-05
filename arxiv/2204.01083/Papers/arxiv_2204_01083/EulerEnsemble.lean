module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_01083.EulerThermodynamics
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Ensemble-Averaged Compressible Euler Theory, Phase Partitions, and Subcell Jump Identities

Ensemble-averaging foundations, open-set phase partitions, alternating subcell jump identities,
and piecewise-smooth phasic control-volume conservation balances for one-dimensional biphasic
compressible Euler flows, following Section 2 of Marco Petrella, Rémi Abgrall, and Siddhartha
Mishra, *On the discrete equation model for compressible multiphase fluid flows*
(`arXiv:2204.01083v1`).

## Main declarations

- **Phase partitions and ensemble averaging**:
  `Papers.«arxiv-2204.01083».IsOpenPhasePartition`,
  `Papers.«arxiv-2204.01083».phaseInterface`, `Papers.«arxiv-2204.01083».phaseIndicator`,
  `Papers.«arxiv-2204.01083».phaseInterface_subset_diff_union`,
  `Papers.«arxiv-2204.01083».phaseIndicator_add_ae_eq_one_Ioo`,
  `Papers.«arxiv-2204.01083».ensembleVolFrac`,
  `Papers.«arxiv-2204.01083».ensemblePhaseDensity`,
  `Papers.«arxiv-2204.01083».ensemblePhaseVelocity`,
  `Papers.«arxiv-2204.01083».ensemblePhasePressure`,
  `Papers.«arxiv-2204.01083».ensemblePhaseInternalEnergy`,
  `Papers.«arxiv-2204.01083».ensembleMeanTotalEnergy`,
  `Papers.«arxiv-2204.01083».ensembleMeanFlux`,
  `Papers.«arxiv-2204.01083».ensembleFluxFluctuation`,
  `Papers.«arxiv-2204.01083».ensembleConsState_decomposition`,
  `Papers.«arxiv-2204.01083».ensembleConsState_eq_of_const_velocity`,
  `Papers.«arxiv-2204.01083».ensembleFlux_decomposition`,
  `Papers.«arxiv-2204.01083».ensembleFluxFluctuation_eq_zero_of_const_velocity`.
- **Alternating subcells, interior jump sums, and phasic control-volume balance**:
  `Papers.«arxiv-2204.01083».alternatingPhase`,
  `Papers.«arxiv-2204.01083».subcellPhaseInd`, `Papers.«arxiv-2204.01083».subcellJump`,
  `Papers.«arxiv-2204.01083».subcellJump_case_one`,
  `Papers.«arxiv-2204.01083».subcellJump_case_two`,
  `Papers.«arxiv-2204.01083».interiorLagFluxSum`,
  `Papers.«arxiv-2204.01083».oddInterfacePerturbation`,
  `Papers.«arxiv-2204.01083».interiorLagFluxSum_of_even`,
  `Papers.«arxiv-2204.01083».interiorLagFluxSum_of_odd`,
  `Papers.«arxiv-2204.01083».interiorLagFluxSum_eq_add_oddInterfacePerturbation`,
  `Papers.«arxiv-2204.01083».oddInterfacePerturbation_zero_add_one`,
  `Papers.«arxiv-2204.01083».oddInterfacePerturbation_two_ne_zero`,
  `Papers.«arxiv-2204.01083».integral_interiorLagFluxSum_eq`,
  `Papers.«arxiv-2204.01083».integral_interiorLagFluxSum_mul_eq`,
  `Papers.«arxiv-2204.01083».phasicControlVolume_euler_balance`,
  `Papers.«arxiv-2204.01083».phasicControlVolume_euler_balance_constFlag`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`):
- `\label{sec:dem}`, `\label{eq:characteristi}`, `\label{EA_vars}`, `\label{EA_flux}`,
  `\label{scheme_exact}`, `\label{Tab:istances}`, and `\label{ensamble_semi-discrete}`
  (Section 2, lines 100–415).
- One-dimensional Euler equations, moving-interval Reynolds transport, stiffened-gas
  thermodynamics, and Section 5 benchmarks live in
  `Papers.«arxiv-2204.01083».EulerThermodynamics`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2204_01083

@[expose] public section

noncomputable section

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (m : Fin 3) :
    P m := by fin_cases m; exacts [h0, h1, h2]

/-! ### Open-Set Phase Partitions, Interfaces, and Ensemble Averaging -/

/-- Topological non-mixing and saturation partition of an open domain $D \subseteq \mathbb{R}$
into disjoint open phase sets $D_1, D_2$ with $D = (\overline{D_1} \cup \overline{D_2}) \setminus
\partial D$. -/
def IsOpenPhasePartition (D D₁ D₂ : Set ℝ) : Prop :=
  IsOpen D ∧ IsOpen D₁ ∧ IsOpen D₂ ∧ Disjoint D₁ D₂ ∧
    D = (closure D₁ ∪ closure D₂) \ frontier D
@[simp, grind =] theorem isOpenPhasePartition_iff {D D₁ D₂ : Set ℝ} :
    IsOpenPhasePartition D D₁ D₂ ↔ IsOpen D ∧ IsOpen D₁ ∧ IsOpen D₂ ∧ Disjoint D₁ D₂ ∧
      D = (closure D₁ ∪ closure D₂) \ frontier D := Iff.rfl

/-- Two-phase interface $I = (\overline{D_1} \cap \overline{D_2}) \setminus \partial D$. -/
def phaseInterface (D D₁ D₂ : Set ℝ) : Set ℝ := (closure D₁ ∩ closure D₂) \ frontier D
theorem phaseInterface_def (D D₁ D₂ : Set ℝ) :
    phaseInterface D D₁ D₂ = (closure D₁ ∩ closure D₂) \ frontier D := rfl

/-- Phase characteristic function $X^{(k)}(x) = \mathbf{1}_S(x) \in \{0, 1\}$. -/
def phaseIndicator (S : Set ℝ) (x : ℝ) : ℝ := Set.indicator S 1 x
theorem phaseIndicator_def (S : Set ℝ) (x : ℝ) : phaseIndicator S x = Set.indicator S 1 x := rfl
@[simp, grind =] theorem phaseIndicator_of_mem {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    phaseIndicator S x = 1 := Set.indicator_of_mem hx 1
@[simp, grind =] theorem phaseIndicator_of_notMem {S : Set ℝ} {x : ℝ} (hx : x ∉ S) :
    phaseIndicator S x = 0 := Set.indicator_of_notMem hx 1

/-- On $D_1 \cup D_2$ for disjoint phase regions, the phase indicators sum to $1$. -/
theorem phaseIndicator_add_eq_one_of_mem_union {D₁ D₂ : Set ℝ}
    (hdisj : Disjoint D₁ D₂) {x : ℝ} (hx : x ∈ D₁ ∪ D₂) :
    phaseIndicator D₁ x + phaseIndicator D₂ x = 1 := by
  rcases hx with hx1 | hx2
  · simp [hx1, Set.disjoint_left.mp hdisj hx1]
  · simp [hx2, Set.disjoint_right.mp hdisj hx2]

/-- Under `IsOpenPhasePartition D D₁ D₂`, every interface point lies in $D \setminus (D_1 \cup
D_2)$. -/
theorem phaseInterface_subset_diff_union {D D₁ D₂ : Set ℝ}
    (hpart : IsOpenPhasePartition D D₁ D₂) : phaseInterface D D₁ D₂ ⊆ D \ (D₁ ∪ D₂) := by
  rcases hpart with ⟨_, hD₁, hD₂, hdisj, hsat⟩
  intro x ⟨⟨hcl1, hcl2⟩, hfr⟩
  refine ⟨hsat.symm ▸ ⟨Or.inl hcl1, hfr⟩, ?_⟩
  rintro (hx1 | hx2)
  · rcases mem_closure_iff.mp hcl2 D₁ hD₁ hx1 with ⟨y, hy1, hy2⟩
    exact Set.disjoint_left.mp hdisj hy1 hy2
  · rcases mem_closure_iff.mp hcl1 D₂ hD₂ hx2 with ⟨y, hy2, hy1⟩
    exact Set.disjoint_left.mp hdisj hy1 hy2

/-- At any interface point of an open phase partition, both phase indicators vanish. -/
theorem phaseIndicator_eq_zero_of_mem_phaseInterface {D D₁ D₂ : Set ℝ}
    (hpart : IsOpenPhasePartition D D₁ D₂) {x : ℝ} (hx : x ∈ phaseInterface D D₁ D₂) :
    phaseIndicator D₁ x = 0 ∧ phaseIndicator D₂ x = 0 := by
  have hdiff := phaseInterface_subset_diff_union hpart hx
  exact ⟨phaseIndicator_of_notMem (fun h ↦ hdiff.2 (Or.inl h)),
    phaseIndicator_of_notMem (fun h ↦ hdiff.2 (Or.inr h))⟩

/-- Concrete open-interval partition: for $a < c < b$, $D = (a, b)$, $D_1 = (a, c)$, and
$D_2 = (c, b)$ satisfy `IsOpenPhasePartition`. -/
theorem isOpenPhasePartition_Ioo {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    IsOpenPhasePartition (Set.Ioo a b) (Set.Ioo a c) (Set.Ioo c b) := by
  have hab : a < b := hac.trans hcb
  refine ⟨isOpen_Ioo, isOpen_Ioo, isOpen_Ioo,
    Set.disjoint_left.mpr (fun _ h1 h2 ↦ by linarith [h1.2, h2.1]), ?_⟩
  rw [closure_Ioo hac.ne, closure_Ioo hcb.ne, frontier_Ioo hab]
  ext x; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hax, hxb⟩ ↦ ⟨(le_total x c).imp (⟨hax.le, ·⟩) (⟨·, hxb.le⟩), ?_⟩, ?_⟩
  · rintro (rfl | rfl) <;> linarith
  · rintro ⟨(⟨hax, hxc⟩ | ⟨hcx, hxb⟩), hne⟩
    · exact ⟨lt_of_le_of_ne hax (fun h ↦ hne (Or.inl h.symm)), lt_of_le_of_lt hxc hcb⟩
    · exact ⟨lt_of_lt_of_le hac hcx, lt_of_le_of_ne hxb (fun h ↦ hne (Or.inr h))⟩

/-- For $a < c < b$, the interface between $(a, c)$ and $(c, b)$ in $(a, b)$ is $\{c\}$. -/
theorem phaseInterface_Ioo {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    phaseInterface (Set.Ioo a b) (Set.Ioo a c) (Set.Ioo c b) = {c} := by
  have hab : a < b := hac.trans hcb
  rw [phaseInterface_def, closure_Ioo hac.ne, closure_Ioo hcb.ne, frontier_Ioo hab]
  ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨⟨_, hxc⟩, ⟨hcx, _⟩⟩, _⟩ ↦ by linarith, fun h ↦ ?_⟩
  subst h; exact ⟨⟨⟨hac.le, le_rfl⟩, ⟨le_rfl, hcb.le⟩⟩, by rintro (h | h) <;> linarith⟩

/-- For $a < c < b$, the indicators of $(a, c)$ and $(c, b)$ sum to $1$ Lebesgue-a.e. on
$(a, b)$ (`\ref{eq:characteristi}`), because the interface $\{c\}$ has measure zero. -/
theorem phaseIndicator_add_ae_eq_one_Ioo {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    (fun x ↦ phaseIndicator (Set.Ioo a c) x + phaseIndicator (Set.Ioo c b) x)
      =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)] 1 := by
  have hdisj : Disjoint (Set.Ioo a c) (Set.Ioo c b) :=
    (isOpenPhasePartition_Ioo hac hcb).2.2.2.1
  have hmem : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b), x ∈ Set.Ioo a b :=
    MeasureTheory.ae_restrict_mem measurableSet_Ioo
  have hne : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo a b), x ≠ c :=
    MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp))
  filter_upwards [hmem, hne] with x hx hxc
  refine phaseIndicator_add_eq_one_of_mem_union hdisj ?_
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · exact Or.inl ⟨hx.1, hlt⟩
  · exact Or.inr ⟨hgt, hx.2⟩

section EnsembleAveraging

variable {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)

/-- Ensemble volume fraction $\alpha_k = \int_\Omega X(\omega)\,d\mathbb{P}$. -/
def ensembleVolFrac (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂P
theorem ensembleVolFrac_def (X : Ω → ℝ) : ensembleVolFrac P X = ∫ ω, X ω ∂P := rfl

/-- Ensemble phase density $\rho_k = \mathcal{E}[X \rho] / \alpha_k$. -/
def ensemblePhaseDensity (X ρ : Ω → ℝ) : ℝ := (∫ ω, X ω * ρ ω ∂P) / ensembleVolFrac P X
theorem ensemblePhaseDensity_def (X ρ : Ω → ℝ) :
    ensemblePhaseDensity P X ρ = (∫ ω, X ω * ρ ω ∂P) / ensembleVolFrac P X := rfl

/-- Mass-weighted ensemble phase velocity $u_k = \mathcal{E}[X \rho u] / (\alpha_k \rho_k)$. -/
def ensemblePhaseVelocity (X ρ u : Ω → ℝ) : ℝ :=
  (∫ ω, X ω * ρ ω * u ω ∂P) / (ensembleVolFrac P X * ensemblePhaseDensity P X ρ)
theorem ensemblePhaseVelocity_def (X ρ u : Ω → ℝ) :
    ensemblePhaseVelocity P X ρ u =
      (∫ ω, X ω * ρ ω * u ω ∂P) / (ensembleVolFrac P X * ensemblePhaseDensity P X ρ) := rfl

/-- Ensemble phase pressure $p_k = \mathcal{E}[X p] / \alpha_k$. -/
def ensemblePhasePressure (X p : Ω → ℝ) : ℝ := (∫ ω, X ω * p ω ∂P) / ensembleVolFrac P X
theorem ensemblePhasePressure_def (X p : Ω → ℝ) :
    ensemblePhasePressure P X p = (∫ ω, X ω * p ω ∂P) / ensembleVolFrac P X := rfl

/-- Mass-weighted ensemble phase internal energy
$e_k = \mathcal{E}[X \rho e] / (\alpha_k \rho_k)$. -/
def ensemblePhaseInternalEnergy (X ρ e : Ω → ℝ) : ℝ :=
  (∫ ω, X ω * ρ ω * e ω ∂P) / (ensembleVolFrac P X * ensemblePhaseDensity P X ρ)
theorem ensemblePhaseInternalEnergy_def (X ρ e : Ω → ℝ) :
    ensemblePhaseInternalEnergy P X ρ e =
      (∫ ω, X ω * ρ ω * e ω ∂P) / (ensembleVolFrac P X * ensemblePhaseDensity P X ρ) := rfl

/-- Ensemble mean specific total energy $E_k = \frac{1}{2} u_k^2 + e_k$. -/
def ensembleMeanTotalEnergy (X ρ u e : Ω → ℝ) : ℝ :=
  (ensemblePhaseVelocity P X ρ u) ^ 2 / 2 + ensemblePhaseInternalEnergy P X ρ e
theorem ensembleMeanTotalEnergy_def (X ρ u e : Ω → ℝ) :
    ensembleMeanTotalEnergy P X ρ u e =
      (ensemblePhaseVelocity P X ρ u) ^ 2 / 2 + ensemblePhaseInternalEnergy P X ρ e := rfl

/-- Ensemble mean phase flux $\mathbf{F}_k = [\rho_k u_k, \rho_k u_k^2 + p_k,
(\rho_k E_k + p_k) u_k]^T$. -/
def ensembleMeanFlux (X ρ u p e : Ω → ℝ) : Fin 3 → ℝ :=
  eulerFlux1D (ensemblePhaseDensity P X ρ) (ensemblePhaseVelocity P X ρ u)
    (ensemblePhasePressure P X p) (ensembleMeanTotalEnergy P X ρ u e)
theorem ensembleMeanFlux_def (X ρ u p e : Ω → ℝ) :
    ensembleMeanFlux P X ρ u p e = eulerFlux1D (ensemblePhaseDensity P X ρ)
      (ensemblePhaseVelocity P X ρ u) (ensemblePhasePressure P X p)
      (ensembleMeanTotalEnergy P X ρ u e) := rfl
@[simp, grind =] theorem ensembleMeanFlux_zero (X ρ u p e : Ω → ℝ) :
    ensembleMeanFlux P X ρ u p e 0 = ensemblePhaseDensity P X ρ * ensemblePhaseVelocity P X ρ u :=
  rfl
@[simp, grind =] theorem ensembleMeanFlux_one (X ρ u p e : Ω → ℝ) :
    ensembleMeanFlux P X ρ u p e 1 = ensemblePhaseDensity P X ρ *
      (ensemblePhaseVelocity P X ρ u) ^ 2 + ensemblePhasePressure P X p := rfl
@[simp, grind =] theorem ensembleMeanFlux_two (X ρ u p e : Ω → ℝ) :
    ensembleMeanFlux P X ρ u p e 2 = (ensemblePhaseDensity P X ρ *
      ensembleMeanTotalEnergy P X ρ u e + ensemblePhasePressure P X p) *
      ensemblePhaseVelocity P X ρ u := rfl

/-- Kinetic momentum and energy flux fluctuation vector $\mathbf{F}_k^0$. -/
def ensembleFluxFluctuation (X ρ u p e : Ω → ℝ) : Fin 3 → ℝ :=
  ![0, (∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
      ensembleVolFrac P X * ensemblePhaseDensity P X ρ * (ensemblePhaseVelocity P X ρ u) ^ 2,
    (∫ ω, X ω * u ω * (ρ ω * ((u ω) ^ 2 / 2 + e ω) + p ω) ∂P) - ensembleVolFrac P X *
      ensemblePhaseVelocity P X ρ u * (ensemblePhaseDensity P X ρ *
        ensembleMeanTotalEnergy P X ρ u e + ensemblePhasePressure P X p)]
theorem ensembleFluxFluctuation_def (X ρ u p e : Ω → ℝ) :
    ensembleFluxFluctuation P X ρ u p e = ![0, (∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
      ensembleVolFrac P X * ensemblePhaseDensity P X ρ * (ensemblePhaseVelocity P X ρ u) ^ 2,
      (∫ ω, X ω * u ω * (ρ ω * ((u ω) ^ 2 / 2 + e ω) + p ω) ∂P) - ensembleVolFrac P X *
        ensemblePhaseVelocity P X ρ u * (ensemblePhaseDensity P X ρ *
          ensembleMeanTotalEnergy P X ρ u e + ensemblePhasePressure P X p)] := rfl
@[simp, grind =] theorem ensembleFluxFluctuation_zero (X ρ u p e : Ω → ℝ) :
    ensembleFluxFluctuation P X ρ u p e 0 = 0 := rfl
@[simp, grind =] theorem ensembleFluxFluctuation_one (X ρ u p e : Ω → ℝ) :
    ensembleFluxFluctuation P X ρ u p e 1 = (∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
      ensembleVolFrac P X * ensemblePhaseDensity P X ρ * (ensemblePhaseVelocity P X ρ u) ^ 2 := rfl
@[simp, grind =] theorem ensembleFluxFluctuation_two (X ρ u p e : Ω → ℝ) :
    ensembleFluxFluctuation P X ρ u p e 2 =
      (∫ ω, X ω * u ω * (ρ ω * ((u ω) ^ 2 / 2 + e ω) + p ω) ∂P) - ensembleVolFrac P X *
        ensemblePhaseVelocity P X ρ u * (ensemblePhaseDensity P X ρ *
          ensembleMeanTotalEnergy P X ρ u e + ensemblePhasePressure P X p) := rfl

/-- On a probability space, an integrable random variable valued a.e. in $[0, 1]$ has ensemble
volume fraction in $[0, 1]$. -/
theorem ensembleVolFrac_mem_Icc [MeasureTheory.IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MeasureTheory.Integrable X P) (hbdd : ∀ᵐ ω ∂P, X ω ∈ Set.Icc 0 1) :
    ensembleVolFrac P X ∈ Set.Icc 0 1 :=
  ⟨MeasureTheory.integral_nonneg_of_ae (hbdd.mono fun _ h ↦ h.1),
    (MeasureTheory.integral_mono_ae hX (MeasureTheory.integrable_const 1)
      (hbdd.mono fun _ h ↦ h.2)).trans_eq (by simp)⟩

/-- On a probability space, two integrable random indicators with $X_1 + X_2 = 1$ a.e. have
ensemble volume fractions summing to $1$. -/
theorem ensembleVolFrac_add_eq_one [MeasureTheory.IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ}
    (hX₁ : MeasureTheory.Integrable X₁ P) (hX₂ : MeasureTheory.Integrable X₂ P)
    (hsum : X₁ + X₂ =ᵐ[P] (1 : Ω → ℝ)) :
    ensembleVolFrac P X₁ + ensembleVolFrac P X₂ = 1 := by
  rw [ensembleVolFrac_def, ensembleVolFrac_def, ← MeasureTheory.integral_add hX₁ hX₂]
  exact (MeasureTheory.integral_congr_ae (hsum : (fun ω ↦ X₁ ω + X₂ ω) =ᵐ[P] _)).trans (by simp)

/-- Exact ensemble conservative-state decomposition (`\ref{EA_vars}`) across all three 1D Euler
components when $\alpha_k > 0$, $\rho_k > 0$, and the kinetic and internal energy terms are
integrable, separating $\alpha_k \mathbf{U}_k$ from the velocity-variance kinetic energy
fluctuation. -/
theorem ensembleConsState_decomposition {X ρ u e : Ω → ℝ}
    (hα : 0 < ensembleVolFrac P X) (hρ : 0 < ensemblePhaseDensity P X ρ)
    (hru2 : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω * (u ω) ^ 2) P)
    (hxre : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω * e ω) P) (m : Fin 3) :
    (∫ ω, X ω * eulerConsState (ρ ω) (u ω) ((u ω) ^ 2 / 2 + e ω) m ∂P) =
      ensembleVolFrac P X * eulerConsState (ensemblePhaseDensity P X ρ)
          (ensemblePhaseVelocity P X ρ u) (ensembleMeanTotalEnergy P X ρ u e) m +
        ![0, 0, (1 / 2 : ℝ) * ((∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
          ensembleVolFrac P X * ensemblePhaseDensity P X ρ *
            (ensemblePhaseVelocity P X ρ u) ^ 2)] m := by
  refine forall_fin_three (P := fun m ↦
    (∫ ω, X ω * eulerConsState (ρ ω) (u ω) ((u ω) ^ 2 / 2 + e ω) m ∂P) =
      ensembleVolFrac P X * eulerConsState (ensemblePhaseDensity P X ρ)
          (ensemblePhaseVelocity P X ρ u) (ensembleMeanTotalEnergy P X ρ u e) m +
        ![0, 0, (1 / 2 : ℝ) * ((∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
          ensembleVolFrac P X * ensemblePhaseDensity P X ρ *
            (ensemblePhaseVelocity P X ρ u) ^ 2)] m) ?_ ?_ ?_ m
  · simp only [eulerConsState_zero, Matrix.cons_val_zero, add_zero, ensemblePhaseDensity_def,
      mul_div_cancel₀ _ hα.ne']
  · simp only [eulerConsState_one, Matrix.cons_val_one, Matrix.cons_val_zero, add_zero,
      ensemblePhaseVelocity_def, ← mul_assoc, mul_div_cancel₀ _ (mul_pos hα hρ).ne']
  · simp only [eulerConsState_two, ensembleMeanTotalEnergy_def]
    rw [show (![0, 0, (1 / 2 : ℝ) * ((∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
        ensembleVolFrac P X * ensemblePhaseDensity P X ρ *
          (ensemblePhaseVelocity P X ρ u) ^ 2)] : Fin 3 → ℝ) 2 =
        (1 / 2 : ℝ) * ((∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
          ensembleVolFrac P X * ensemblePhaseDensity P X ρ *
            (ensemblePhaseVelocity P X ρ u) ^ 2) from rfl,
      show (fun ω ↦ X ω * (ρ ω * ((u ω) ^ 2 / 2 + e ω))) =
        fun ω ↦ (1 / 2 : ℝ) * (X ω * ρ ω * (u ω) ^ 2) + X ω * ρ ω * e ω by ext ω; ring,
      MeasureTheory.integral_add (hru2.const_mul (1 / 2 : ℝ)) hxre,
      MeasureTheory.integral_const_mul,
      show (∫ ω, X ω * ρ ω * e ω ∂P) = ensembleVolFrac P X * ensemblePhaseDensity P X ρ *
          ensemblePhaseInternalEnergy P X ρ e by
        rw [ensemblePhaseInternalEnergy_def, mul_div_cancel₀ _ (mul_pos hα hρ).ne']]
    ring

/-- Exact vanishing of the conservative-state kinetic energy fluctuation when $u(\omega) = u_0$
is constant on $\{ \omega \mid X(\omega) \ne 0 \}$, recovering
$\mathcal{E}[X^{(k)} \mathbf{U}^{(k)}] = \alpha_k \mathbf{U}_k$ (`\ref{EA_vars}`). -/
theorem ensembleConsState_eq_of_const_velocity {X ρ u e : Ω → ℝ} {u₀ : ℝ}
    (hα : 0 < ensembleVolFrac P X) (hρ : 0 < ensemblePhaseDensity P X ρ)
    (hxr : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω) P)
    (hxre : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω * e ω) P)
    (hu : ∀ ω, X ω ≠ 0 → u ω = u₀) (m : Fin 3) :
    (∫ ω, X ω * eulerConsState (ρ ω) (u ω) ((u ω) ^ 2 / 2 + e ω) m ∂P) =
      ensembleVolFrac P X * eulerConsState (ensemblePhaseDensity P X ρ)
        (ensemblePhaseVelocity P X ρ u) (ensembleMeanTotalEnergy P X ρ u e) m := by
  have hden : ensembleVolFrac P X * ensemblePhaseDensity P X ρ = ∫ ω, X ω * ρ ω ∂P :=
    mul_div_cancel₀ _ hα.ne'
  have huk : ensemblePhaseVelocity P X ρ u = u₀ := by
    have hpt : (fun ω ↦ X ω * ρ ω * u ω) = fun ω ↦ u₀ * (X ω * ρ ω) := by
      ext ω; by_cases hX : X ω = 0 <;> [simp [hX]; (rw [hu ω hX]; ring)]
    rw [ensemblePhaseVelocity_def, hpt, MeasureTheory.integral_const_mul, hden,
      mul_div_cancel_right₀ _ (hden ▸ (mul_pos hα hρ).ne')]
  have hpt2 : (fun ω ↦ X ω * ρ ω * (u ω) ^ 2) = fun ω ↦ u₀ ^ 2 * (X ω * ρ ω) := by
    ext ω; by_cases hX : X ω = 0 <;> [simp [hX]; (rw [hu ω hX]; ring)]
  have hru2 : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω * (u ω) ^ 2) P := by
    rw [hpt2]; exact hxr.const_mul (u₀ ^ 2)
  have hfluct : (∫ ω, X ω * ρ ω * (u ω) ^ 2 ∂P) -
      ensembleVolFrac P X * ensemblePhaseDensity P X ρ *
        (ensemblePhaseVelocity P X ρ u) ^ 2 = 0 := by
    rw [hpt2, MeasureTheory.integral_const_mul, huk, ← hden]; ring
  rw [ensembleConsState_decomposition P hα hρ hru2 hxre m, hfluct, mul_zero]
  fin_cases m <;> simp

/-- Exact ensemble flux decomposition $\mathcal{E}[X^{(k)} \mathbf{F}^{(k)}] =
\alpha_k \mathbf{F}_k + \mathbf{F}_k^0$ across all three 1D Euler components when $\alpha_k > 0$,
$\rho_k > 0$, and the momentum/pressure flux terms are integrable. -/
theorem ensembleFlux_decomposition {X ρ u p e : Ω → ℝ}
    (hα : 0 < ensembleVolFrac P X) (hρ : 0 < ensemblePhaseDensity P X ρ)
    (hru2 : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω * (u ω) ^ 2) P)
    (hxp : MeasureTheory.Integrable (fun ω ↦ X ω * p ω) P) (m : Fin 3) :
    (∫ ω, X ω * eulerFlux1D (ρ ω) (u ω) (p ω) ((u ω) ^ 2 / 2 + e ω) m ∂P) =
      ensembleVolFrac P X * ensembleMeanFlux P X ρ u p e m +
        ensembleFluxFluctuation P X ρ u p e m := by
  refine forall_fin_three (P := fun m ↦
    (∫ ω, X ω * eulerFlux1D (ρ ω) (u ω) (p ω) ((u ω) ^ 2 / 2 + e ω) m ∂P) =
      ensembleVolFrac P X * ensembleMeanFlux P X ρ u p e m +
        ensembleFluxFluctuation P X ρ u p e m) ?_ ?_ ?_ m
  · simp only [eulerFlux1D_zero, ensembleMeanFlux_zero, ensembleFluxFluctuation_zero, add_zero,
      ensemblePhaseVelocity_def, mul_div_cancel₀ _ (mul_pos hα hρ).ne', ← mul_assoc]
  · simp only [eulerFlux1D_one, ensembleMeanFlux_one, ensembleFluxFluctuation_one,
      ensemblePhasePressure_def]
    rw [show (fun ω ↦ X ω * (ρ ω * (u ω) ^ 2 + p ω)) =
        fun ω ↦ X ω * ρ ω * (u ω) ^ 2 + X ω * p ω by ext ω; ring,
      MeasureTheory.integral_add hru2 hxp, mul_add, mul_div_cancel₀ _ hα.ne']; ring
  · simp only [eulerFlux1D_two, ensembleMeanFlux_two, ensembleFluxFluctuation_two]
    rw [show (fun ω ↦ X ω * ((ρ ω * ((u ω) ^ 2 / 2 + e ω) + p ω) * u ω)) =
        fun ω ↦ X ω * u ω * (ρ ω * ((u ω) ^ 2 / 2 + e ω) + p ω) by ext ω; ring]; ring

/-- Exact vanishing of the kinetic momentum and energy flux fluctuation $\mathbf{F}_k^0$ when
$u(\omega) = u_0$ is constant on $\{ \omega \mid X(\omega) \ne 0 \}$. -/
theorem ensembleFluxFluctuation_eq_zero_of_const_velocity {X ρ u p e : Ω → ℝ} {u₀ : ℝ}
    (hα : 0 < ensembleVolFrac P X) (hρ : 0 < ensemblePhaseDensity P X ρ)
    (hxr : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω) P)
    (hxp : MeasureTheory.Integrable (fun ω ↦ X ω * p ω) P)
    (hxre : MeasureTheory.Integrable (fun ω ↦ X ω * ρ ω * e ω) P)
    (hu : ∀ ω, X ω ≠ 0 → u ω = u₀) : ensembleFluxFluctuation P X ρ u p e = 0 := by
  have hden : ensembleVolFrac P X * ensemblePhaseDensity P X ρ = ∫ ω, X ω * ρ ω ∂P :=
    mul_div_cancel₀ _ hα.ne'
  have huk : ensemblePhaseVelocity P X ρ u = u₀ := by
    have hpt : (fun ω ↦ X ω * ρ ω * u ω) = fun ω ↦ u₀ * (X ω * ρ ω) := by
      ext ω; by_cases hX : X ω = 0 <;> [simp [hX]; (rw [hu ω hX]; ring)]
    rw [ensemblePhaseVelocity_def, hpt, MeasureTheory.integral_const_mul, hden,
      mul_div_cancel_right₀ _ (hden ▸ (mul_pos hα hρ).ne')]
  ext m
  refine forall_fin_three (P := fun m ↦ ensembleFluxFluctuation P X ρ u p e m = 0) ?_ ?_ ?_ m
  · simp
  · simp only [ensembleFluxFluctuation_one, huk]
    have hpt : (fun ω ↦ X ω * ρ ω * (u ω) ^ 2) = fun ω ↦ u₀ ^ 2 * (X ω * ρ ω) := by
      ext ω; by_cases hX : X ω = 0 <;> [simp [hX]; (rw [hu ω hX]; ring)]
    rw [hpt, MeasureTheory.integral_const_mul, ← hden]; ring
  · simp only [ensembleFluxFluctuation_two, ensembleMeanTotalEnergy_def, huk]
    have hpt : (fun ω ↦ X ω * u ω * (ρ ω * ((u ω) ^ 2 / 2 + e ω) + p ω)) =
        fun ω ↦ (u₀ * (u₀ ^ 2 / 2)) * (X ω * ρ ω) +
          u₀ * (X ω * ρ ω * e ω) + u₀ * (X ω * p ω) := by
      ext ω; by_cases hX : X ω = 0 <;> [simp [hX]; (rw [hu ω hX]; ring)]
    have hint12 : MeasureTheory.Integrable
        (fun ω ↦ (u₀ * (u₀ ^ 2 / 2)) * (X ω * ρ ω) + u₀ * (X ω * ρ ω * e ω)) P :=
      (hxr.const_mul (u₀ * (u₀ ^ 2 / 2))).add (hxre.const_mul u₀)
    rw [hpt, MeasureTheory.integral_add hint12 (hxp.const_mul u₀),
      MeasureTheory.integral_add (hxr.const_mul (u₀ * (u₀ ^ 2 / 2))) (hxre.const_mul u₀),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, ← hden,
      show (∫ ω, X ω * ρ ω * e ω ∂P) =
        ensembleVolFrac P X * ensemblePhaseDensity P X ρ * ensemblePhaseInternalEnergy P X ρ e by
        rw [ensemblePhaseInternalEnergy_def, mul_div_cancel₀ _ (mul_pos hα hρ).ne'],
      show (∫ ω, X ω * p ω ∂P) = ensembleVolFrac P X * ensemblePhasePressure P X p by
        rw [ensemblePhasePressure_def, mul_div_cancel₀ _ hα.ne']]; ring

end EnsembleAveraging

/-! ### Alternating Subcell Realizations and Exact Interior Jump Summation -/

/-- Phase index in subcell $m$ of an alternating realization starting with `p₀` in subcell `0`. -/
def alternatingPhase (p₀ : Fin 2) (m : ℕ) : Fin 2 := if Even m then p₀ else otherPhase p₀
theorem alternatingPhase_def (p₀ : Fin 2) (m : ℕ) :
    alternatingPhase p₀ m = if Even m then p₀ else otherPhase p₀ := rfl
@[simp, grind =] theorem alternatingPhase_zero (p₀ : Fin 2) : alternatingPhase p₀ 0 = p₀ := by
  simp [alternatingPhase_def]
/-- Subcell `1` of an alternating partition starting with `p₀` carries `otherPhase p₀`. -/
@[grind =] theorem alternatingPhase_one (p₀ : Fin 2) :
    alternatingPhase p₀ 1 = otherPhase p₀ := by simp [alternatingPhase_def]
@[simp, grind =] theorem alternatingPhase_succ (p₀ : Fin 2) (m : ℕ) :
    alternatingPhase p₀ (m + 1) = otherPhase (alternatingPhase p₀ m) := by
  by_cases hm : Even m <;> simp [alternatingPhase_def, Nat.even_add_one, hm]
/-- Two-step periodicity of `alternatingPhase`. -/
@[grind =] theorem alternatingPhase_add_two (p₀ : Fin 2) (m : ℕ) :
    alternatingPhase p₀ (m + 2) = alternatingPhase p₀ m := by
  rw [show m + 2 = (m + 1) + 1 by ring, alternatingPhase_succ, alternatingPhase_succ,
    otherPhase_otherPhase]

private lemma alternatingPhase_pred_of_pos (p₀ : Fin 2) {j : ℕ} (hj : 1 ≤ j) :
    alternatingPhase p₀ (j - 1) = otherPhase (alternatingPhase p₀ j) := by
  conv_rhs => rw [← Nat.sub_add_cancel hj, alternatingPhase_succ, otherPhase_otherPhase]

private lemma alternatingPhase_otherPhase (p₀ : Fin 2) (m : ℕ) :
    alternatingPhase (otherPhase p₀) m = otherPhase (alternatingPhase p₀ m) := by
  by_cases hm : Even m <;> simp [alternatingPhase_def, hm]

/-- Indicator $X^{(k)} \in \{0, 1\}$ of phase `k` in subcell `m`. -/
def subcellPhaseInd (k p₀ : Fin 2) (m : ℕ) : ℝ := if alternatingPhase p₀ m = k then 1 else 0
theorem subcellPhaseInd_def (k p₀ : Fin 2) (m : ℕ) :
    subcellPhaseInd k p₀ m = if alternatingPhase p₀ m = k then 1 else 0 := rfl
@[simp, grind =] theorem subcellPhaseInd_of_eq {k p₀ : Fin 2} {m : ℕ}
    (h : alternatingPhase p₀ m = k) : subcellPhaseInd k p₀ m = 1 := by simp [subcellPhaseInd_def, h]
@[simp, grind =] theorem subcellPhaseInd_of_ne {k p₀ : Fin 2} {m : ℕ}
    (h : alternatingPhase p₀ m ≠ k) : subcellPhaseInd k p₀ m = 0 := by simp [subcellPhaseInd_def, h]

/-- Jump $[X^{(k)}]_j = X^{(k)}_j - X^{(k)}_{j-1}$ across the $j$-th interior interface $\xi_j$. -/
def subcellJump (k p₀ : Fin 2) (j : ℕ) : ℝ :=
  subcellPhaseInd k p₀ j - subcellPhaseInd k p₀ (j - 1)
theorem subcellJump_def (k p₀ : Fin 2) (j : ℕ) :
    subcellJump k p₀ j = subcellPhaseInd k p₀ j - subcellPhaseInd k p₀ (j - 1) := rfl

/-- First row of the alternating-subcell jump configuration: when subcell $j$ ($j \ge 1$) has
phase $k$ and $l = \mathrm{otherPhase}(k)$, subcells $(j - 1, j, j + 1)$ have phases $(l, k, l)$
and consecutive jumps $(1, -1)$. -/
theorem subcellJump_case_one {k l p₀ : Fin 2} {j : ℕ}
    (hj : 1 ≤ j) (hl : l = otherPhase k) (hjk : alternatingPhase p₀ j = k) :
    alternatingPhase p₀ (j - 1) = l ∧ alternatingPhase p₀ (j + 1) = l ∧
    subcellJump k p₀ j = 1 ∧ subcellJump k p₀ (j + 1) = -1 := by
  subst hl
  have hpred : alternatingPhase p₀ (j - 1) = otherPhase k :=
    (alternatingPhase_pred_of_pos p₀ hj).trans (congr_arg otherPhase hjk)
  have hsucc : alternatingPhase p₀ (j + 1) = otherPhase k := by rw [alternatingPhase_succ, hjk]
  refine ⟨hpred, hsucc, ?_, ?_⟩
  · rw [subcellJump_def, subcellPhaseInd_of_eq hjk,
      subcellPhaseInd_of_ne (hpred.trans_ne (otherPhase_ne k))]; ring
  · rw [subcellJump_def, Nat.add_sub_cancel,
      subcellPhaseInd_of_ne (hsucc.trans_ne (otherPhase_ne k)), subcellPhaseInd_of_eq hjk]; ring

/-- Second row of the alternating-subcell jump configuration: when subcell $j$ ($j \ge 1$) has
phase $l = \mathrm{otherPhase}(k)$, subcells $(j - 1, j, j + 1)$ have phases $(k, l, k)$ and
consecutive jumps $(-1, 1)$. -/
theorem subcellJump_case_two {k l p₀ : Fin 2} {j : ℕ}
    (hj : 1 ≤ j) (hl : l = otherPhase k) (hjl : alternatingPhase p₀ j = l) :
    alternatingPhase p₀ (j - 1) = k ∧ alternatingPhase p₀ (j + 1) = k ∧
    subcellJump k p₀ j = -1 ∧ subcellJump k p₀ (j + 1) = 1 := by
  subst hl
  have hpred : alternatingPhase p₀ (j - 1) = k := by
    rw [alternatingPhase_pred_of_pos p₀ hj, hjl, otherPhase_otherPhase]
  have hsucc : alternatingPhase p₀ (j + 1) = k := by
    rw [alternatingPhase_succ, hjl, otherPhase_otherPhase]
  refine ⟨hpred, hsucc, ?_, ?_⟩
  · rw [subcellJump_def, subcellPhaseInd_of_ne (hjl.trans_ne (otherPhase_ne k)),
      subcellPhaseInd_of_eq hpred]; ring
  · rw [subcellJump_def, Nat.add_sub_cancel, subcellPhaseInd_of_eq hsucc,
      subcellPhaseInd_of_ne (hjl.trans_ne (otherPhase_ne k))]; ring

section ModuleValued

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Sum of interior Lagrangian fluxes $\sum_{j=1}^{N-1} [X^{(k)}]_j F^{\mathrm{lag}}(U_i^{j-1},
U_i^j)$ across the $N - 1$ interior interfaces of a cell with $N$ alternating subcells. -/
def interiorLagFluxSum (Flag : Fin 2 → Fin 2 → V) (k p₀ : Fin 2) (N : ℕ) : V :=
  ∑ j ∈ Finset.Ico 1 N,
    subcellJump k p₀ j • Flag (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j)
theorem interiorLagFluxSum_def (Flag : Fin 2 → Fin 2 → V) (k p₀ : Fin 2) (N : ℕ) :
    interiorLagFluxSum Flag k p₀ N = ∑ j ∈ Finset.Ico 1 N,
      subcellJump k p₀ j • Flag (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) := rfl
@[simp, grind =] theorem interiorLagFluxSum_zero (Flag : Fin 2 → Fin 2 → V) (k p₀ : Fin 2) :
    interiorLagFluxSum Flag k p₀ 0 = 0 := by simp [interiorLagFluxSum_def]
@[simp, grind =] theorem interiorLagFluxSum_one (Flag : Fin 2 → Fin 2 → V) (k p₀ : Fin 2) :
    interiorLagFluxSum Flag k p₀ 1 = 0 := by simp [interiorLagFluxSum_def]

private lemma interiorLagFlux_term_eq (Flag : Fin 2 → Fin 2 → V) {k l p₀ : Fin 2} {j : ℕ}
    (hj : 1 ≤ j) (hl : l = otherPhase k) :
    subcellJump k p₀ j • Flag (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) =
      if alternatingPhase p₀ j = k then Flag l k else -Flag k l := by
  subst hl; by_cases hjk : alternatingPhase p₀ j = k
  · rcases subcellJump_case_one hj rfl hjk with ⟨hpred, _, hj1, _⟩; simp [hjk, hpred, hj1]
  · have hjl : alternatingPhase p₀ j = otherPhase k := eq_otherPhase_of_ne (Ne.symm hjk)
    rcases subcellJump_case_two hj rfl hjl with ⟨hpred, _, hj1, _⟩
    simp [hjl, hpred, hj1, otherPhase_ne k]

private lemma interiorLagFlux_pair_sum (Flag : Fin 2 → Fin 2 → V) {k l p₀ : Fin 2} {j : ℕ}
    (hj : 1 ≤ j) (hl : l = otherPhase k) :
    subcellJump k p₀ j • Flag (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) +
      subcellJump k p₀ (j + 1) • Flag (alternatingPhase p₀ j) (alternatingPhase p₀ (j + 1)) =
      Flag l k - Flag k l := by
  subst hl; by_cases hjk : alternatingPhase p₀ j = k
  · rcases subcellJump_case_one hj rfl hjk with ⟨hpred, hsucc, hj1, hj2⟩
    rw [hpred, hjk, hsucc, hj1, hj2, one_smul, neg_one_smul, sub_eq_add_neg]
  · have hjl : alternatingPhase p₀ j = otherPhase k := eq_otherPhase_of_ne (Ne.symm hjk)
    rcases subcellJump_case_two hj rfl hjl with ⟨hpred, hsucc, hj1, hj2⟩
    rw [hpred, hjl, hsucc, hj1, hj2, neg_one_smul, one_smul, add_comm, ← sub_eq_add_neg]

private lemma interiorLagFluxSum_succ_of_pos (Flag : Fin 2 → Fin 2 → V) (k p₀ : Fin 2) {m : ℕ}
    (hm : 1 ≤ m) : interiorLagFluxSum Flag k p₀ (m + 1) = interiorLagFluxSum Flag k p₀ m +
      subcellJump k p₀ m • Flag (alternatingPhase p₀ (m - 1)) (alternatingPhase p₀ m) := by
  rw [interiorLagFluxSum_def, interiorLagFluxSum_def, Finset.sum_Ico_succ_top hm]

private lemma interiorLagFluxSum_add_two_of_pos (Flag : Fin 2 → Fin 2 → V) {k l p₀ : Fin 2} {m : ℕ}
    (hm : 1 ≤ m) (hl : l = otherPhase k) :
    interiorLagFluxSum Flag k p₀ (m + 2) = interiorLagFluxSum Flag k p₀ m + (Flag l k - Flag k l) :=
  by rw [show m + 2 = (m + 1) + 1 by ring,
    interiorLagFluxSum_succ_of_pos Flag k p₀ (Nat.le_add_right_of_le hm),
    interiorLagFluxSum_succ_of_pos Flag k p₀ hm, Nat.add_sub_cancel, add_assoc,
    interiorLagFlux_pair_sum Flag hm hl]

/-- Odd-interface perturbation $\theta^{(k)}(\omega)$ accounting for the unpaired boundary term
when $N_{\mathrm{int}} = N - 1$ is odd. -/
def oddInterfacePerturbation (Flag : Fin 2 → Fin 2 → V) (k l p₀ : Fin 2) (N : ℕ) : V :=
  if Odd (N - 1) then
    subcellPhaseInd k p₀ (N - 1) • Flag l k - (1 - subcellPhaseInd k p₀ (N - 1)) • Flag k l -
      (1 / 2 : ℝ) • (Flag l k - Flag k l)
  else 0
theorem oddInterfacePerturbation_def (Flag : Fin 2 → Fin 2 → V) (k l p₀ : Fin 2) (N : ℕ) :
    oddInterfacePerturbation Flag k l p₀ N = if Odd (N - 1) then
      subcellPhaseInd k p₀ (N - 1) • Flag l k - (1 - subcellPhaseInd k p₀ (N - 1)) • Flag k l -
        (1 / 2 : ℝ) • (Flag l k - Flag k l)
    else 0 := rfl

private lemma oddInterfacePerturbation_of_odd_eq_smul (Flag : Fin 2 → Fin 2 → V) (k l p₀ : Fin 2)
    {N : ℕ} (hodd : Odd (N - 1)) :
    oddInterfacePerturbation Flag k l p₀ N =
      (if alternatingPhase p₀ (N - 1) = k then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) •
        (Flag l k + Flag k l) := by
  rw [oddInterfacePerturbation_def]; simp only [hodd, ↓reduceIte]
  by_cases hk : alternatingPhase p₀ (N - 1) = k
  · rw [subcellPhaseInd_of_eq hk]; simp only [hk, ↓reduceIte]
    calc (1 : ℝ) • Flag l k - (1 - 1 : ℝ) • Flag k l - (1 / 2 : ℝ) • (Flag l k - Flag k l)
        = ((1 : ℝ) - 1 / 2) • Flag l k + (1 / 2 : ℝ) • Flag k l := by
          rw [sub_self, zero_smul, sub_zero, smul_sub, sub_smul]; abel
      _ = (1 / 2 : ℝ) • (Flag l k + Flag k l) := by
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_add]
  · rw [subcellPhaseInd_of_ne hk]; simp only [hk, ↓reduceIte]
    calc (0 : ℝ) • Flag l k - (1 - 0 : ℝ) • Flag k l - (1 / 2 : ℝ) • (Flag l k - Flag k l)
        = -(1 / 2 : ℝ) • Flag l k + (-(1 : ℝ) + 1 / 2) • Flag k l := by
          rw [zero_smul, sub_zero, zero_sub, smul_sub, neg_smul, add_smul, neg_smul]; abel
      _ = -(1 / 2 : ℝ) • (Flag l k + Flag k l) := by
          rw [show -(1 : ℝ) + 1 / 2 = -(1 / 2 : ℝ) by norm_num, smul_add]

/-- Even-$N_{\mathrm{int}}$ interior Lagrangian flux identity: if $N \ge 1$, $N - 1$ is even, and
$l = \mathrm{otherPhase}(k)$, then `interiorLagFluxSum` equals
$\frac{N - 1}{2} (F^{\mathrm{lag}}(l, k) - F^{\mathrm{lag}}(k, l))$. -/
theorem interiorLagFluxSum_of_even (Flag : Fin 2 → Fin 2 → V) {k l p₀ : Fin 2} {N : ℕ}
    (hN : 1 ≤ N) (heven : Even (N - 1)) (hl : l = otherPhase k) :
    interiorLagFluxSum Flag k p₀ N = (((N - 1 : ℕ) : ℝ) / 2) • (Flag l k - Flag k l) := by
  rcases heven with ⟨q, hq⟩
  have hNeq : N = 2 * q + 1 := by omega
  subst hNeq; clear hN hq
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = (2 * q + 1) + 2 by ring,
      interiorLagFluxSum_add_two_of_pos Flag (by omega) hl, ih,
      show ((2 * q + 1 - 1 : ℕ) : ℝ) / 2 = (q : ℝ) by rw [Nat.add_sub_cancel]; push_cast; ring,
      show (((2 * q + 1 + 2 - 1 : ℕ) : ℝ) / 2) = (q : ℝ) + 1 by
        rw [show 2 * q + 1 + 2 - 1 = 2 * (q + 1) by omega]; push_cast; ring,
      add_smul, one_smul]

/-- Odd-$N_{\mathrm{int}}$ interior Lagrangian flux identity: if $N \ge 1$, $N - 1$ is odd, and
$l = \mathrm{otherPhase}(k)$, then `interiorLagFluxSum` splits into $\frac{(N - 1) - 1}{2}$ pairs
plus the right-boundary interface term. -/
theorem interiorLagFluxSum_of_odd (Flag : Fin 2 → Fin 2 → V) {k l p₀ : Fin 2} {N : ℕ}
    (hN : 1 ≤ N) (hodd : Odd (N - 1)) (hl : l = otherPhase k) :
    interiorLagFluxSum Flag k p₀ N =
      ((((N - 1) - 1 : ℕ) : ℝ) / 2) • (Flag l k - Flag k l) +
        (if alternatingPhase p₀ (N - 1) = k then Flag l k else -Flag k l) := by
  rcases hodd with ⟨q, hq⟩
  have hm : 1 ≤ N - 1 := by omega
  conv_lhs => rw [← Nat.sub_add_cancel hN]
  rw [interiorLagFluxSum_succ_of_pos Flag k p₀ hm,
    interiorLagFluxSum_of_even Flag hm ⟨q, by omega⟩ hl, interiorLagFlux_term_eq Flag hm hl]

/-- Unified interior Lagrangian flux decomposition valid for every $N \ge 1$ and
$l = \mathrm{otherPhase}(k)$, combining even and odd $N - 1$ via `oddInterfacePerturbation`. -/
theorem interiorLagFluxSum_eq_add_oddInterfacePerturbation (Flag : Fin 2 → Fin 2 → V)
    {k l p₀ : Fin 2} {N : ℕ} (hN : 1 ≤ N) (hl : l = otherPhase k) :
    interiorLagFluxSum Flag k p₀ N =
      (((N - 1 : ℕ) : ℝ) / 2) • (Flag l k - Flag k l) + oddInterfacePerturbation Flag k l p₀ N := by
  rcases Nat.even_or_odd (N - 1) with heven | hodd
  · simp only [oddInterfacePerturbation_def, Nat.not_odd_iff_even.mpr heven, ↓reduceIte, add_zero]
    exact interiorLagFluxSum_of_even Flag hN heven hl
  · rw [interiorLagFluxSum_of_odd Flag hN hodd hl, oddInterfacePerturbation_def]
    simp only [hodd, ↓reduceIte]; rcases hodd with ⟨q, hq⟩
    rw [show (((N - 1 - 1 : ℕ) : ℝ) / 2) = (((N - 1 : ℕ) : ℝ) / 2) - 1 / 2 by
      rw [Nat.cast_sub (by omega : 1 ≤ N - 1), Nat.cast_one]; ring, sub_smul]
    by_cases hk : alternatingPhase p₀ (N - 1) = k <;> simp [hk] <;> abel

/-- Symmetric boundary-phase cancellation: summing `oddInterfacePerturbation` over `p₀ = 0` and
`p₀ = 1` yields exact zero for every $N$. -/
theorem oddInterfacePerturbation_zero_add_one (Flag : Fin 2 → Fin 2 → V) (k l : Fin 2) (N : ℕ) :
    oddInterfacePerturbation Flag k l 0 N + oddInterfacePerturbation Flag k l 1 N = 0 := by
  by_cases hodd : Odd (N - 1)
  · rw [oddInterfacePerturbation_of_odd_eq_smul Flag k l 0 hodd,
      oddInterfacePerturbation_of_odd_eq_smul Flag k l 1 hodd]
    have hflip : alternatingPhase 1 (N - 1) = otherPhase (alternatingPhase 0 (N - 1)) := by
      simpa using alternatingPhase_otherPhase 0 (N - 1)
    by_cases hk0 : alternatingPhase 0 (N - 1) = k
    · have hk1 : alternatingPhase 1 (N - 1) ≠ k := by rw [hflip, hk0]; exact otherPhase_ne k
      simp only [hk0, hk1, ↓reduceIte, neg_smul]; abel
    · have hk1 : alternatingPhase 1 (N - 1) = k := by
        rw [hflip, eq_otherPhase_of_ne (Ne.symm hk0), otherPhase_otherPhase]
      simp only [hk0, hk1, ↓reduceIte, neg_smul]; abel
  · simp [oddInterfacePerturbation_def, hodd]

/-- Low-interface non-vanishing at $N = 2$ ($N_{\mathrm{int}} = 1$): whenever
$F^{\mathrm{lag}}(l, k) + F^{\mathrm{lag}}(k, l) \ne 0$, `oddInterfacePerturbation` is nonzero. -/
theorem oddInterfacePerturbation_two_ne_zero {Flag : Fin 2 → Fin 2 → V} {k l p₀ : Fin 2}
    (hsum : Flag l k + Flag k l ≠ 0) : oddInterfacePerturbation Flag k l p₀ 2 ≠ 0 := by
  rw [oddInterfacePerturbation_of_odd_eq_smul Flag k l p₀ (by decide : Odd (2 - 1))]
  intro hzero; apply hsum
  by_cases hk : alternatingPhase p₀ (2 - 1) = k <;> simp only [hk, ↓reduceIte] at hzero
  · simpa [smul_smul] using congr_arg ((2 : ℝ) • ·) hzero
  · simpa [smul_smul] using congr_arg ((-2 : ℝ) • ·) hzero

end ModuleValued

/-- Ensemble-averaged interior Lagrangian flux expectation (`\ref{ensamble_semi-discrete}`,
lines 368–374, 411): when the odd-interface perturbation $\theta^{(k)}$ has zero expectation,
the mean interior Lagrangian flux per unit cell length equals
$\mathcal{E}[(N - 1) / (2 \Delta x)] \cdot (F^{\mathrm{lag}}(l, k) - F^{\mathrm{lag}}(k, l))$. -/
theorem integral_interiorLagFluxSum_eq {Ω V : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (Flag : Fin 2 → Fin 2 → V) {k l : Fin 2} (hl : l = otherPhase k)
    (p₀ : Ω → Fin 2) (N : Ω → ℕ) (hN : ∀ ω, 1 ≤ N ω) (Δx : ℝ)
    (hN_int : MeasureTheory.Integrable (fun ω ↦ ((N ω : ℝ) - 1) / (2 * Δx)) P)
    (hpert_int :
      MeasureTheory.Integrable (fun ω ↦ oddInterfacePerturbation Flag k l (p₀ ω) (N ω)) P)
    (hpert_zero : (∫ ω, oddInterfacePerturbation Flag k l (p₀ ω) (N ω) ∂P) = 0) :
    (∫ ω, (1 / Δx) • interiorLagFluxSum Flag k (p₀ ω) (N ω) ∂P) =
      (∫ ω, ((N ω : ℝ) - 1) / (2 * Δx) ∂P) • (Flag l k - Flag k l) := by
  have hpt : (fun ω ↦ (1 / Δx) • interiorLagFluxSum Flag k (p₀ ω) (N ω)) =
      fun ω ↦ (((N ω : ℝ) - 1) / (2 * Δx)) • (Flag l k - Flag k l) +
        (1 / Δx) • oddInterfacePerturbation Flag k l (p₀ ω) (N ω) := by
    ext ω
    rw [interiorLagFluxSum_eq_add_oddInterfacePerturbation Flag (hN ω) hl, smul_add, smul_smul,
      Nat.cast_sub (hN ω), Nat.cast_one]
    congr 1; congr 1; ring
  have hint1 : MeasureTheory.Integrable
      (fun ω ↦ (((N ω : ℝ) - 1) / (2 * Δx)) • (Flag l k - Flag k l)) P :=
    hN_int.smul_const (Flag l k - Flag k l)
  have hint2 : MeasureTheory.Integrable
      (fun ω ↦ (1 / Δx) • oddInterfacePerturbation Flag k l (p₀ ω) (N ω)) P :=
    hpert_int.smul (1 / Δx)
  rw [hpt]; rw [MeasureTheory.integral_add hint1 hint2,
    integral_smul_const _ (Flag l k - Flag k l),
    MeasureTheory.integral_smul (1 / Δx), hpert_zero, smul_zero, add_zero]

/-- Scalar (`ℝ`-valued) specialization of `integral_interiorLagFluxSum_eq`. -/
theorem integral_interiorLagFluxSum_mul_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Flag : Fin 2 → Fin 2 → ℝ) {k l : Fin 2} (hl : l = otherPhase k)
    (p₀ : Ω → Fin 2) (N : Ω → ℕ) (hN : ∀ ω, 1 ≤ N ω) (Δx : ℝ)
    (hN_int : MeasureTheory.Integrable (fun ω ↦ ((N ω : ℝ) - 1) / (2 * Δx)) P)
    (hpert_int :
      MeasureTheory.Integrable (fun ω ↦ oddInterfacePerturbation Flag k l (p₀ ω) (N ω)) P)
    (hpert_zero : (∫ ω, oddInterfacePerturbation Flag k l (p₀ ω) (N ω) ∂P) = 0) :
    (∫ ω, (1 / Δx) * interiorLagFluxSum Flag k (p₀ ω) (N ω) ∂P) =
      (∫ ω, ((N ω : ℝ) - 1) / (2 * Δx) ∂P) * (Flag l k - Flag k l) := by
  simpa [smul_eq_mul] using
    integral_interiorLagFluxSum_eq P Flag hl p₀ N hN Δx hN_int hpert_int hpert_zero

/-- Piecewise-smooth multi-subcell phasic space-time conservation identity (`\ref{scheme_exact}`,
`main.tex:284-291`) for $N \ge 1$ alternating subcells $[\xi_j(r), \xi_{j+1}(r)]$ carrying
classical 1D Euler solutions `(U j, F j)` and phase indicators `subcellPhaseInd k p₀ j`.
Applying `movingSubcell_euler_balance` on each subcell and telescoping the interior interfaces
relates the time-change of the phasic cell integral plus outer boundary fluxes to the sum of
interfacial Lagrangian flux integrals weighted by `subcellJump k p₀ j`. -/
theorem phasicControlVolume_euler_balance {I Ω : Set ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {N : ℕ} (hN : 1 ≤ N) {U F : ℕ → ℝ × ℝ → Fin 3 → ℝ}
    (hsol : ∀ j < N, IsClassicalEuler1DSolution I Ω (U j) (F j))
    (hU_cont : ∀ j < N, ContinuousOn (U j) (I ×ˢ Ω))
    (hUt_cont : ∀ j < N, ∀ m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ U j (s', p.2) m) p.1) (I ×ˢ Ω))
    (hF_cont : ∀ j < N, ContinuousOn (F j) (I ×ˢ Ω))
    {ξ σ : ℕ → ℝ → ℝ} {t s : ℝ}
    (hξ : ∀ j ≤ N, ∀ r ∈ Set.uIcc t (t + s), HasDerivAt (ξ j) (σ j r) r)
    (hσ : ∀ j ≤ N, ContinuousOn (σ j) (Set.uIcc t (t + s)))
    (hrI : ∀ r ∈ Set.uIcc t (t + s), r ∈ I)
    (hxΩ : ∀ j < N, ∀ r ∈ Set.uIcc t (t + s), ∀ x ∈ Set.uIcc (ξ j r) (ξ (j + 1) r), x ∈ Ω)
    (k p₀ : Fin 2) {Flag : ℕ → Fin 2 → Fin 2 → ℝ → (Fin 3 → ℝ)}
    (hFlag : ∀ j ∈ Finset.Ico 1 N, ∀ r ∈ Set.uIcc t (t + s),
      Flag j (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) r =
        if alternatingPhase p₀ j = k then F j (r, ξ j r) - σ j r • U j (r, ξ j r)
        else F (j - 1) (r, ξ j r) - σ j r • U (j - 1) (r, ξ j r)) :
    (∑ j ∈ Finset.range N,
        ∫ x in ξ j (t + s)..ξ (j + 1) (t + s), subcellPhaseInd k p₀ j • U j (t + s, x)) -
      (∑ j ∈ Finset.range N,
        ∫ x in ξ j t..ξ (j + 1) t, subcellPhaseInd k p₀ j • U j (t, x)) +
      ((∫ r in t..t + s, subcellPhaseInd k p₀ (N - 1) •
          (F (N - 1) (r, ξ N r) - σ N r • U (N - 1) (r, ξ N r))) -
        (∫ r in t..t + s, subcellPhaseInd k p₀ 0 •
          (F 0 (r, ξ 0 r) - σ 0 r • U 0 (r, ξ 0 r)))) =
      ∑ j ∈ Finset.Ico 1 N, ∫ r in t..t + s,
        subcellJump k p₀ j • Flag j (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) r := by
  let L : ℕ → ℝ → Fin 3 → ℝ := fun j r ↦ F j (r, ξ j r) - σ j r • U j (r, ξ j r)
  let R : ℕ → ℝ → Fin 3 → ℝ := fun j r ↦ F j (r, ξ (j + 1) r) - σ (j + 1) r • U j (r, ξ (j + 1) r)
  let c : ℕ → ℝ := subcellPhaseInd k p₀
  have hpath : ∀ i ≤ N, ContinuousOn (fun r ↦ (r, ξ i r)) (Set.uIcc t (t + s)) := fun i hi ↦
    continuousOn_id.prodMk fun r hr ↦ (hξ i hi r hr).continuousAt.continuousWithinAt
  have hint_L : ∀ j < N, IntervalIntegrable (fun r ↦ L j r) MeasureTheory.volume t (t + s) :=
    fun j hj ↦ by
      have hmem : ∀ r ∈ Set.uIcc t (t + s), (r, ξ j r) ∈ I ×ˢ Ω := fun r hr ↦
        ⟨hrI r hr, hxΩ j hj r hr (ξ j r) Set.left_mem_uIcc⟩
      exact (((hF_cont j hj).comp (hpath j hj.le) hmem).sub
        ((hσ j hj.le).smul ((hU_cont j hj).comp (hpath j hj.le) hmem))).intervalIntegrable
  have hint_R : ∀ j < N, IntervalIntegrable (fun r ↦ R j r) MeasureTheory.volume t (t + s) :=
    fun j hj ↦ by
      have hmem : ∀ r ∈ Set.uIcc t (t + s), (r, ξ (j + 1) r) ∈ I ×ˢ Ω := fun r hr ↦
        ⟨hrI r hr, hxΩ j hj r hr (ξ (j + 1) r) Set.right_mem_uIcc⟩
      exact (((hF_cont j hj).comp (hpath (j + 1) hj) hmem).sub
        ((hσ (j + 1) hj).smul ((hU_cont j hj).comp (hpath (j + 1) hj) hmem))).intervalIntegrable
  have hcell : ∀ j ∈ Finset.range N,
      ((∫ x in ξ j (t + s)..ξ (j + 1) (t + s), c j • U j (t + s, x)) -
        (∫ x in ξ j t..ξ (j + 1) t, c j • U j (t, x))) +
        ((∫ r in t..t + s, c j • R j r) - (∫ r in t..t + s, c j • L j r)) = 0 :=
    fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hbal := movingSubcell_euler_balance hI hΩ (hsol j hj) (hU_cont j hj) (hUt_cont j hj)
        (hF_cont j hj) (hξ j hj.le) (hξ (j + 1) hj) (hσ j hj.le) (hσ (j + 1) hj) hrI
        (hxΩ j hj)
      have hsmul := congr_arg (c j • ·) hbal
      rw [smul_add, smul_sub, smul_zero, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul] at hsmul
      have hsplit : (∫ r in t..t + s, c j • (R j r - L j r)) =
          (∫ r in t..t + s, c j • R j r) - (∫ r in t..t + s, c j • L j r) := by
        simpa only [smul_sub, Pi.smul_apply] using intervalIntegral.integral_sub
          ((hint_R j hj).smul (c j)) ((hint_L j hj).smul (c j))
      rw [hsplit] at hsmul
      exact hsmul
  have hsum := Finset.sum_eq_zero hcell
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  have hN1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  let IR : ℕ → Fin 3 → ℝ := fun j ↦ ∫ r in t..t + s, c j • R j r
  let IL : ℕ → Fin 3 → ℝ := fun j ↦ ∫ r in t..t + s, c j • L j r
  have htel : (∑ j ∈ Finset.range N, IR j) - (∑ j ∈ Finset.range N, IL j) =
      (IR (N - 1) - IL 0) + ∑ j ∈ Finset.range (N - 1), (IR j - IL (j + 1)) := by
    conv_lhs => rw [← hN1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_sub_distrib]; abel
  have hpair : ∀ j ∈ Finset.range (N - 1), IR j - IL (j + 1) =
      -(∫ r in t..t + s, subcellJump k p₀ (j + 1) •
        Flag (j + 1) (alternatingPhase p₀ j) (alternatingPhase p₀ (j + 1)) r) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hj1 : j + 1 < N := by omega
    have hjIco : j + 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 j, hj1⟩
    have hsub_int : IR j - IL (j + 1) =
        ∫ r in t..t + s, (c j • R j r - c (j + 1) • L (j + 1) r) := by
      simpa only [Pi.smul_apply] using
        (intervalIntegral.integral_sub ((hint_R j (by omega)).smul (c j))
          ((hint_L (j + 1) hj1).smul (c (j + 1)))).symm
    have hcongr : Set.EqOn (fun r ↦ c j • R j r - c (j + 1) • L (j + 1) r)
        (fun r ↦ -(subcellJump k p₀ (j + 1) •
          Flag (j + 1) (alternatingPhase p₀ j) (alternatingPhase p₀ (j + 1)) r))
        (Set.uIcc t (t + s)) := fun r hr ↦ by
      dsimp only
      have hFl := hFlag (j + 1) hjIco r hr
      simp only [Nat.add_sub_cancel] at hFl
      have hR_eq : R j r = F j (r, ξ (j + 1) r) - σ (j + 1) r • U j (r, ξ (j + 1) r) := rfl
      have hL_eq : L (j + 1) r =
          F (j + 1) (r, ξ (j + 1) r) - σ (j + 1) r • U (j + 1) (r, ξ (j + 1) r) := rfl
      by_cases hmk : alternatingPhase p₀ (j + 1) = k
      · rcases subcellJump_case_one (Nat.le_add_left 1 j) rfl hmk with ⟨hpred, _, hj_eq, _⟩
        simp only [Nat.add_sub_cancel] at hpred
        have hcj : c j = 0 := subcellPhaseInd_of_ne (hpred.trans_ne (otherPhase_ne k))
        have hcm : c (j + 1) = 1 := subcellPhaseInd_of_eq hmk
        rw [hFl]; simp only [hcj, hcm, hj_eq, hmk, ↓reduceIte, hL_eq, zero_smul, zero_sub, one_smul]
      · have hml : alternatingPhase p₀ (j + 1) = otherPhase k := eq_otherPhase_of_ne (Ne.symm hmk)
        rcases subcellJump_case_two (Nat.le_add_left 1 j) rfl hml with ⟨hpred, _, hj_eq, _⟩
        simp only [Nat.add_sub_cancel] at hpred
        have hcj : c j = 1 := subcellPhaseInd_of_eq hpred
        have hcm : c (j + 1) = 0 := subcellPhaseInd_of_ne hmk
        rw [hFl]; simp only [hcj, hcm, hj_eq, hmk, ↓reduceIte, hR_eq, zero_smul, sub_zero, one_smul,
          neg_one_smul, neg_neg]
    rw [hsub_int, intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
  have hint_sum : ∑ j ∈ Finset.range (N - 1), (IR j - IL (j + 1)) =
      -(∑ j ∈ Finset.Ico 1 N, ∫ r in t..t + s,
        subcellJump k p₀ j • Flag j (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) r) := by
    rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib, Finset.sum_Ico_eq_sum_range]
    congr 1; apply Finset.sum_congr rfl; intro j _
    rw [show 1 + j = j + 1 by omega, Nat.add_sub_cancel]
  have hIR_end : IR (N - 1) = ∫ r in t..t + s, subcellPhaseInd k p₀ (N - 1) •
      (F (N - 1) (r, ξ N r) - σ N r • U (N - 1) (r, ξ N r)) := by
    dsimp only [IR, R, c]; rw [hN1]
  rw [htel, hint_sum, hIR_end] at hsum
  exact sub_eq_zero.mp (by linear_combination hsum)

/-- Specialization of `phasicControlVolume_euler_balance` when the interfacial Lagrangian flux
depends only on the adjacent phases `(p, q)` and is constant in `(j, r)`, recovering
`s • interiorLagFluxSum Fconst k p₀ N`. -/
theorem phasicControlVolume_euler_balance_constFlag {I Ω : Set ℝ} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {N : ℕ} (hN : 1 ≤ N) {U F : ℕ → ℝ × ℝ → Fin 3 → ℝ}
    (hsol : ∀ j < N, IsClassicalEuler1DSolution I Ω (U j) (F j))
    (hU_cont : ∀ j < N, ContinuousOn (U j) (I ×ˢ Ω))
    (hUt_cont : ∀ j < N, ∀ m : Fin 3,
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s' ↦ U j (s', p.2) m) p.1) (I ×ˢ Ω))
    (hF_cont : ∀ j < N, ContinuousOn (F j) (I ×ˢ Ω))
    {ξ σ : ℕ → ℝ → ℝ} {t s : ℝ}
    (hξ : ∀ j ≤ N, ∀ r ∈ Set.uIcc t (t + s), HasDerivAt (ξ j) (σ j r) r)
    (hσ : ∀ j ≤ N, ContinuousOn (σ j) (Set.uIcc t (t + s)))
    (hrI : ∀ r ∈ Set.uIcc t (t + s), r ∈ I)
    (hxΩ : ∀ j < N, ∀ r ∈ Set.uIcc t (t + s), ∀ x ∈ Set.uIcc (ξ j r) (ξ (j + 1) r), x ∈ Ω)
    (k p₀ : Fin 2) {Fconst : Fin 2 → Fin 2 → Fin 3 → ℝ}
    (hFlag : ∀ j ∈ Finset.Ico 1 N, ∀ r ∈ Set.uIcc t (t + s),
      Fconst (alternatingPhase p₀ (j - 1)) (alternatingPhase p₀ j) =
        if alternatingPhase p₀ j = k then F j (r, ξ j r) - σ j r • U j (r, ξ j r)
        else F (j - 1) (r, ξ j r) - σ j r • U (j - 1) (r, ξ j r)) :
    (∑ j ∈ Finset.range N,
        ∫ x in ξ j (t + s)..ξ (j + 1) (t + s), subcellPhaseInd k p₀ j • U j (t + s, x)) -
      (∑ j ∈ Finset.range N,
        ∫ x in ξ j t..ξ (j + 1) t, subcellPhaseInd k p₀ j • U j (t, x)) +
      ((∫ r in t..t + s, subcellPhaseInd k p₀ (N - 1) •
          (F (N - 1) (r, ξ N r) - σ N r • U (N - 1) (r, ξ N r))) -
        (∫ r in t..t + s, subcellPhaseInd k p₀ 0 •
          (F 0 (r, ξ 0 r) - σ 0 r • U 0 (r, ξ 0 r)))) =
      s • interiorLagFluxSum Fconst k p₀ N := by
  have hbal := phasicControlVolume_euler_balance hI hΩ hN hsol hU_cont hUt_cont hF_cont hξ hσ
    hrI hxΩ k p₀ (Flag := fun _ p q _ ↦ Fconst p q) hFlag
  rw [hbal, interiorLagFluxSum_def, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [intervalIntegral.integral_const, add_sub_cancel_left]


end

end

end Papers.arxiv_2204_01083
