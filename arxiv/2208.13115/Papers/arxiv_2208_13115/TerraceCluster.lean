module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Papers.arxiv_2208_13115.LocalTerrace
public import Papers.arxiv_2208_13115.PhaseTransition

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases

/-!
# Terrace Percolation, Cluster Boundaries, and Local Pivotal Structure

Formalizes the correspondence between forward clusters $\mathcal{C}_o$ / $\mathcal{C}_x^Q$ and
global / local terraces from Sections 2.1 and 2.4 of Holmes and Salisbury, *Percolation of
terraces, and enhancements for the orthant model* (`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».originTerraces`: the random family $\mathcal{T}_o(\omega)$ of terraces
  $\Lambda \subseteq \Omega_1(\omega)$ with $o \in \Lambda_+$.
- `Papers.«arxiv-2208.13115».ae_originTerraces_nonempty_and_cluster_eq_iInter` (`lem:terraceC`):
  for $p \in (p_c(d), 1)$, almost surely $\mathcal{T}_o$ is nonempty and
  $\mathcal{C}_o = \bigcap_{\Lambda \in \mathcal{T}_o} \Lambda_+$.
- `Papers.«arxiv-2208.13115».halfOrthantCluster_coStructure_subcritical`,
  `Papers.«arxiv-2208.13115».halfOrthantCluster_coStructure_supercritical`,
  `Papers.«arxiv-2208.13115».ae_isSaturated_halfOrthantCluster` (`prop:CoStructure`): structural
  dichotomy for $\mathcal{C}_o$ across $p \in [0, 1)$.
- `Papers.«arxiv-2208.13115».orthantPc`, `Papers.«arxiv-2208.13115».orthantPc_eq_halfOrthantPc`,
  `Papers.«arxiv-2208.13115».halfOrthantPc_eq_sInf_ae_exists_terrace`,
  `Papers.«arxiv-2208.13115».orthantPc_eq_sInf_ae_exists_terrace` (`thm:percolationofterraces`):
  critical point characterization via almost-sure existence of a terrace in $\Omega_1$.
- `Papers.«arxiv-2208.13115».boxCluster_disjoint_of_isBoxTerrace` (`lem:Qterrace_crossing`):
  $Q$-terraces in $\Omega_1$ block box-restricted paths from $\Delta_+ \cap Q$ to
  $Q \setminus \Delta_+$.
- `Papers.«arxiv-2208.13115».localCoStructure` (`lem:localCoStructure`):
  $\lambda_{\mathcal{C}_x^Q}^Q$ is a $Q$-terrace in $\mathcal{C}_x^Q \cap \Omega_1$ with matching
  upper closure when $\mathcal{C}_x^Q \ne Q$.
- `Papers.«arxiv-2208.13115».boxTerraceInterior_localCoStructure` (`lem:Qirreducible`): local
  irreducibility trichotomy for $H_\Delta^Q$ when $\Delta = \lambda_{\mathcal{C}_x^Q}^Q$.
- `Papers.«arxiv-2208.13115».pivotalSite_mem_boxTerrace_and_nbrs` (`lem:pivotalsitesandcorners`):
  pivotal sites $u \in R \setminus x_+$ lie on $\Delta$ with $u + e_i \in R \setminus \Delta$ and
  $u - e_j \in R \setminus \Delta_+$.
- `Papers.«arxiv-2208.13115».terraceCluster_witness_fin2`: concrete non-vacuity witness on
  $\mathbb{Z}^2$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`):
  - `\label{lem:terraceC}`: `originTerraces`,
    `halfOrthantCluster_eq_iInter_originTerraces_of_isGoodSet`,
    `ae_originTerraces_nonempty_and_cluster_eq_iInter`.
  - `\label{prop:CoStructure}`: `ae_isSaturated_halfOrthantCluster`,
    `halfOrthantCluster_coStructure_supercritical`,
    `halfOrthantCluster_coStructure_subcritical`.
  - `\label{thm:percolationofterraces}`: `orthantPc`, `orthantPc_eq_halfOrthantPc`,
    `halfOrthantPc_eq_sInf_ae_exists_terrace`, `orthantPc_eq_sInf_ae_exists_terrace`.
  - `\label{lem:Qterrace_crossing}`: `halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace`,
    `boxCluster_disjoint_of_isBoxTerrace`.
  - `\label{lem:localCoStructure}`: `localCoStructure`.
  - `\label{lem:Qirreducible}`: `boxTerraceInterior_localCoStructure`.
  - `\label{lem:pivotalsitesandcorners}`: `pivotalSite_mem_boxTerrace_and_nbrs`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

/-! ### Shared Zero-Density Helper -/

section PrivateHelpers

private lemma halfOrthantCluster_all_false {d : ℕ} (y : Fin d → ℤ) :
    y ∈ halfOrthantCluster (fun _ ↦ false) 0 := by
  suffices ∀ n : ℕ, ∀ z : Fin d → ℤ, Combinatorics.Grid.intL1Norm z = n →
      z ∈ halfOrthantCluster (fun _ ↦ false) 0 from
    this (Combinatorics.Grid.intL1Norm y) y rfl
  intro n; induction n with
  | zero =>
    intro z hz; rw [Combinatorics.Grid.intL1Norm_eq_zero_iff] at hz
    subst hz; exact self_mem_halfOrthantCluster _ 0
  | succ n ih =>
    intro z hz
    have hne : (0 : Fin d → ℤ) ≠ z := fun h ↦ by
      rw [← h, Combinatorics.Grid.intL1Norm_zero] at hz; omega
    obtain ⟨j, hj⟩ : ∃ j : Fin d, (0 : Fin d → ℤ) j ≠ z j := by
      by_contra! h; exact hne (funext h)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hdist : Combinatorics.Grid.intL1Norm (z - stdBasis j) = n := by
        have h1 := intL1Dist_sub_stdBasis_step (y := 0) hlt
        simp only [Combinatorics.Grid.intL1Dist_zero_left] at h1; omega
      have hstep := halfOrthantStep_add_single (fun _ : Fin d → ℤ ↦ false)
        (z - stdBasis j) j
      rw [← stdBasis_def, sub_add_cancel] at hstep
      exact Relation.ReflTransGen.tail (ih _ hdist) hstep
    · have hdist : Combinatorics.Grid.intL1Norm (z + stdBasis j) = n := by
        have h1 := intL1Dist_add_stdBasis_step (y := 0) hgt
        simp only [Combinatorics.Grid.intL1Dist_zero_left] at h1; omega
      have hstep := halfOrthantStep_sub_single (ω := fun _ : Fin d → ℤ ↦ false)
        (y := z + stdBasis j) rfl j
      rw [← stdBasis_def, add_sub_cancel_right] at hstep
      exact Relation.ReflTransGen.tail (ih _ hdist) hstep

private lemma halfOrthantPc_nonneg (d : ℕ) : 0 ≤ halfOrthantPc d := by
  have hfull : halfOrthantProb d 0 (halfOrthantFullEvent d 0) = 1 := by
    rw [halfOrthantProb_def, bernoulliHomMeasure_zero,
      Measure.dirac_apply' _ (measurableSet_halfOrthantFullEvent d 0)]
    have hmem : (fun _ : Fin d → ℤ ↦ false) ∈ halfOrthantFullEvent d 0 := by
      rw [mem_halfOrthantFullEvent, Set.eq_univ_iff_forall]
      exact halfOrthantCluster_all_false
    simp [Set.indicator_of_mem hmem]
  have hpos0 : 0 < (halfOrthantProb d 0).real (halfOrthantFullEvent d 0) := by
    rw [measureReal_def, hfull]; simp
  exact le_csSup ⟨1, fun _ ⟨hq, _⟩ ↦ hq.2⟩ ⟨⟨le_rfl, zero_le_one⟩, hpos0⟩

end PrivateHelpers

/-! ### Global Terraces and $\mathcal{C}_o$ (`lem:terraceC`, `prop:CoStructure`,
`thm:percolationofterraces`) -/

section GlobalTerracesAndCluster

/-- The random family $\mathcal{T}_o(\omega)$ of terraces $\Lambda \subseteq \Omega_1(\omega)$
with $o \in \Lambda_+$. -/
def originTerraces {d : ℕ} (ω : SiteConfig d) : Set (Set (Fin d → ℤ)) :=
  {Λ : Set (Fin d → ℤ) | IsTerrace Λ ∧ (0 : Fin d → ℤ) ∈ upperClosureZ Λ ∧ Λ ⊆ omega1 ω}

theorem originTerraces_def {d : ℕ} (ω : SiteConfig d) :
    originTerraces ω =
      {Λ : Set (Fin d → ℤ) | IsTerrace Λ ∧ (0 : Fin d → ℤ) ∈ upperClosureZ Λ ∧ Λ ⊆ omega1 ω} :=
  rfl

@[simp, grind =]
theorem mem_originTerraces {d : ℕ} {ω : SiteConfig d} {Λ : Set (Fin d → ℤ)} :
    Λ ∈ originTerraces ω ↔ IsTerrace Λ ∧ (0 : Fin d → ℤ) ∈ upperClosureZ Λ ∧ Λ ⊆ omega1 ω :=
  Iff.rfl

/-- Any terrace $\Lambda \subseteq \Omega_1(\omega)$ blocks half-orthant paths from leaving
$\Lambda_+$. -/
theorem halfOrthantCluster_subset_upperClosureZ_of_terrace {d : ℕ} [NeZero d] {ω : SiteConfig d}
    {Λ : Set (Fin d → ℤ)} (hΛ : IsTerrace Λ) (hω : Λ ⊆ omega1 ω) {x : Fin d → ℤ}
    (hx : x ∈ upperClosureZ Λ) :
    halfOrthantCluster ω x ⊆ upperClosureZ Λ := by
  intro y hy
  induction hy with
  | refl => exact hx
  | @tail u v _ hstep ih =>
    by_contra hv_not
    have hstep' : halfOrthantStep ω u v := hstep
    rw [halfOrthantStep_def, envStep_def] at hstep'
    have hv_neg : v - u ∈ negDirs d := by
      cases huω : ω u
      · rw [huω] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs] at hstep'
        rcases hstep' with ⟨i, hi⟩ | hneg
        · exfalso
          have hv_eq : v = u + stdBasis i := by
            rw [← sub_add_cancel v u, hi, add_comm, ← stdBasis_def]
          exact hv_not (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) u ih v
            (hv_eq ▸ le_add_stdBasis u i))
        · exact hneg
      · exfalso; rw [huω] at hstep'; simp only [↓reduceIte, mem_posDirs] at hstep'
        rcases hstep' with ⟨i, hi⟩
        have hv_eq : v = u + stdBasis i := by
          rw [← sub_add_cancel v u, hi, add_comm, ← stdBasis_def]
        exact hv_not (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Λ) u ih v
          (hv_eq ▸ le_add_stdBasis u i))
    have hu_false : ω u = false := eq_false_of_halfOrthantStep_sub hstep' hv_neg
    rcases hv_neg with ⟨i, hi⟩
    have hv_eq : v = u - stdBasis i := by
      rw [← sub_add_cancel v u, hi, neg_add_eq_sub, ← stdBasis_def]
    have huΛ : u ∈ Λ := hΛ.mem_iff_mem_upperClosureZ_and_exists_sub_notMem.mpr
      ⟨ih, i, hv_eq ▸ hv_not⟩
    have hu_true : ω u = true := hω huΛ
    rw [hu_false] at hu_true
    exact Bool.false_ne_true hu_true

/-- Deterministic boundary characterization: whenever $C = \mathcal{C}_o(\omega)$ is a good set,
its terrace $\lambda_C$ lies in $\mathcal{T}_o(\omega) \cap \mathcal{P}(\mathcal{C}_o(\omega))$
with $(\lambda_C)_+ = \mathcal{C}_o(\omega)$. -/
theorem terraceOf_halfOrthantCluster_mem_originTerraces {d : ℕ} [NeZero d] {ω : SiteConfig d}
    (hgood : IsGoodSet (halfOrthantCluster ω 0)) :
    terraceOf (halfOrthantCluster ω 0) ∈ originTerraces ω ∧
      terraceOf (halfOrthantCluster ω 0) ⊆ halfOrthantCluster ω 0 ∧
      upperClosureZ (terraceOf (halfOrthantCluster ω 0)) = halfOrthantCluster ω 0 := by
  let C := halfOrthantCluster ω 0
  let Λ := terraceOf C
  have hΛ : IsTerrace Λ := ⟨C, hgood, rfl⟩
  have hΛ_sub : Λ ⊆ C := terraceOf_subset_of_isGoodSet hgood
  have hpos : upperClosureZ Λ = C := (IsTerrace.eq_upperClosureZ_of_eq_terraceOf hgood rfl).symm
  have hω : Λ ⊆ omega1 ω := fun z hz ↦ by
    obtain ⟨hzC, i, hsub⟩ := (mem_terraceOf_iff_of_isGoodSet hgood).mp hz
    rw [mem_omega1]; by_contra hnot
    have hf : ω z = false := by cases h : ω z <;> simp_all
    exact hsub (Relation.ReflTransGen.tail hzC (halfOrthantStep_sub_single hf i))
  have h0_pos : (0 : Fin d → ℤ) ∈ upperClosureZ Λ := by
    rw [hpos]; exact self_mem_halfOrthantCluster ω 0
  exact ⟨⟨hΛ, h0_pos, hω⟩, hΛ_sub, hpos⟩

/-- Deterministic version of `lem:terraceC`: whenever $\mathcal{C}_o(\omega)$ is good,
$\mathcal{T}_o(\omega)$ is nonempty and $\mathcal{C}_o(\omega) = \bigcap_{\Lambda \in
\mathcal{T}_o(\omega)} \Lambda_+$. -/
theorem halfOrthantCluster_eq_iInter_originTerraces_of_isGoodSet {d : ℕ} [NeZero d]
    {ω : SiteConfig d} (hgood : IsGoodSet (halfOrthantCluster ω 0)) :
    (originTerraces ω).Nonempty ∧
      halfOrthantCluster ω 0 = ⋂ Λ ∈ originTerraces ω, upperClosureZ Λ := by
  obtain ⟨hmem, _, hpos⟩ := terraceOf_halfOrthantCluster_mem_originTerraces hgood
  refine ⟨⟨terraceOf (halfOrthantCluster ω 0), hmem⟩, Set.Subset.antisymm ?_ ?_⟩
  · exact Set.subset_iInter₂ fun Λ hΛ ↦
      halfOrthantCluster_subset_upperClosureZ_of_terrace hΛ.1 hΛ.2.2 hΛ.2.1
  · exact (Set.biInter_subset_of_mem hmem).trans hpos.subset

/-- **Lemma `lem:terraceC`**: for the half-orthant model with $d \ge 1$ and $p \in (p_c(d), 1)$,
almost surely $\mathcal{T}_o$ is nonempty and
$\mathcal{C}_o = \bigcap_{\Lambda \in \mathcal{T}_o} \Lambda_+$. -/
theorem ae_originTerraces_nonempty_and_cluster_eq_iInter {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp_gt : halfOrthantPc d < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    ∀ᵐ ω ∂halfOrthantProb d p,
      (originTerraces ω).Nonempty ∧
        halfOrthantCluster ω 0 = ⋂ Λ ∈ originTerraces ω, upperClosureZ Λ := by
  have : NeZero d := ⟨by omega⟩
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_lt (halfOrthantPc_nonneg d) hp_gt
  have hgood := ae_isGoodSet_halfOrthantCluster_of_prob_eq_zero hd hp0 hp_lt
    (halfOrthantProb_fullEvent_eq_zero_of_pc_lt hp_gt)
  filter_upwards [hgood] with ω hω
  exact halfOrthantCluster_eq_iInter_originTerraces_of_isGoodSet hω

/-- **Proposition `prop:CoStructure` part (i)**: $\mathcal{C}_o(\omega)$ is solid above for every
configuration $\omega$ (all $p \in [0, 1]$), and is saturated almost surely for every $p < 1$. -/
theorem ae_isSaturated_halfOrthantCluster {d : ℕ} {p : unitInterval} (hp_lt : (p : ℝ) < 1) :
    (∀ ω : SiteConfig d, IsSolidAbove (halfOrthantCluster ω 0)) ∧
      (∀ᵐ ω ∂halfOrthantProb d p, IsSaturated (halfOrthantCluster ω 0)) := by
  refine ⟨fun ω ↦ isSolidAbove_iff.mpr fun _ hz _ hle ↦
    halfOrthantCluster_solidAbove ω hz hle, ?_⟩
  rcases eq_or_lt_of_le p.2.1 with hp0 | hp0
  · have hp0' : p = 0 := Subtype.ext hp0.symm
    subst hp0'
    have hae : ∀ᵐ ω ∂halfOrthantProb d 0, ∀ z : Fin d → ℤ, ω z = false := by
      rw [ae_all_iff]; intro z
      rw [halfOrthantProb_def, bernoulliHomMeasure_zero, ae_dirac_iff]
      exact (measurableSet_singleton false).preimage (measurable_pi_apply z)
    filter_upwards [hae] with ω hω y i
    have hEq : ω = fun _ ↦ false := funext hω
    subst hEq
    exact ⟨0, by simpa using halfOrthantCluster_all_false y⟩
  · filter_upwards [ae_exists_add_axis_mem_halfOrthantCluster hp0 hp_lt] with ω hω y i
    obtain ⟨k, hk, _⟩ := hω 0 y i
    exact ⟨k, hk⟩

/-- **Proposition `prop:CoStructure` part (ii)**: for $d \ge 1$ and $p \in (p_c(d), 1)$, almost
surely $\mathcal{C}_o(\omega)$ is a good set, $\gamma_{\mathcal{C}_o}(x, i) = x + L_x^{(i)} e_i$,
and $\lambda_{\mathcal{C}_o} \subseteq \mathcal{C}_o \cap \Omega_1$ is a terrace with
$(\lambda_{\mathcal{C}_o})_+ = \mathcal{C}_o$. -/
theorem halfOrthantCluster_coStructure_supercritical {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp_gt : halfOrthantPc d < (p : ℝ)) (hp_lt : (p : ℝ) < 1) :
    ∀ᵐ ω ∂halfOrthantProb d p,
      let C := halfOrthantCluster ω 0
      IsGoodSet C ∧
        (∀ (x : Fin d → ℤ) (i : Fin d),
          infLineCoord C x i = ((leastCoordIn C x i : ℝ) : EReal) ∧
          terraceMap C x i = x + leastCoordIn C x i • stdBasis i) ∧
        IsTerrace (terraceOf C) ∧
        terraceOf C ⊆ C ∧
        terraceOf C ⊆ omega1 ω ∧
        upperClosureZ (terraceOf C) = C := by
  have : NeZero d := ⟨by omega⟩
  have hgood_ae := ae_isGoodSet_halfOrthantCluster_of_prob_eq_zero hd
    (lt_of_le_of_lt (halfOrthantPc_nonneg d) hp_gt)
    hp_lt (halfOrthantProb_fullEvent_eq_zero_of_pc_lt hp_gt)
  filter_upwards [hgood_ae] with ω hgood
  obtain ⟨⟨hT, _, hω⟩, hsub, hpos⟩ := terraceOf_halfOrthantCluster_mem_originTerraces hgood
  refine ⟨hgood, fun x i ↦ ⟨?_, terraceMap_def _ x i⟩, hT, hsub, hω, hpos⟩
  exact (infLineCoord_eq_coe_iff _ x i _).mpr
    (leastCoordIn_spec (hgood.isSaturated x i) (hgood.isBddBelowZ i x))

/-- **Proposition `prop:CoStructure` part (iii)**: for $d \ge 1$ and $p < p_c(d)$, almost surely
$\mathcal{C}_o(\omega) = \mathbb{Z}^d$ and $\Omega_1(\omega)$ contains no terrace. -/
theorem halfOrthantCluster_coStructure_subcritical {d : ℕ} (hd : 1 ≤ d) {p : unitInterval}
    (hp_lt : (p : ℝ) < halfOrthantPc d) :
    ∀ᵐ ω ∂halfOrthantProb d p,
      halfOrthantCluster ω 0 = Set.univ ∧
        ¬ ∃ Λ : Set (Fin d → ℤ), IsTerrace Λ ∧ Λ ⊆ omega1 ω := by
  have : NeZero d := ⟨by omega⟩
  have hae_all : ∀ᵐ ω ∂halfOrthantProb d p,
      ∀ x : Fin d → ℤ, halfOrthantCluster ω x = Set.univ := by
    rw [ae_all_iff]; intro x
    have hfull0 : ∀ᵐ ω ∂halfOrthantProb d p, ω ∈ halfOrthantFullEvent d 0 :=
      ae_halfOrthantCluster_eq_univ_of_lt_pc hd hp_lt
    have hprob0 : halfOrthantProb d p (halfOrthantFullEvent d 0) = 1 := by
      rw [ae_iff] at hfull0
      have hcompl : (halfOrthantFullEvent d 0)ᶜ =
          {ω : SiteConfig d | ¬ ω ∈ halfOrthantFullEvent d 0} := rfl
      rw [← hcompl] at hfull0
      exact (prob_compl_eq_zero_iff (measurableSet_halfOrthantFullEvent d 0)).mp hfull0
    have hprobx : halfOrthantProb d p (halfOrthantFullEvent d x) = 1 :=
      (halfOrthantProb_fullEvent_eq_origin p x).trans hprob0
    rw [ae_iff]
    have hcompl : (halfOrthantFullEvent d x)ᶜ =
        {ω : SiteConfig d | ¬ halfOrthantCluster ω x = Set.univ} := rfl
    rw [← hcompl]
    exact (prob_compl_eq_zero_iff (measurableSet_halfOrthantFullEvent d x)).mpr hprobx
  filter_upwards [hae_all] with ω hall
  refine ⟨hall 0, ?_⟩
  rintro ⟨Λ, hΛ, hω⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨k, hk⟩ := hΛ.isSaturated 0 i₀
  obtain ⟨i, hi⟩ := hΛ.exists_sub_stdBasis_notMem_upperClosureZ hk
  have hsub := halfOrthantCluster_subset_upperClosureZ_of_terrace hΛ hω (subset_upperClosureZ Λ hk)
  rw [hall (0 + k • stdBasis i₀)] at hsub
  exact hi (hsub (Set.mem_univ _))

/-- Critical point $p_c^{\mathrm{orthant}}(d)$ defined via $(\mathcal{C}_o^{\mathrm{orthant}})_+
= \mathbb{Z}^d$. -/
noncomputable def orthantPc (d : ℕ) : ℝ :=
  sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
    0 < (halfOrthantProb d ⟨p, hp⟩).real (orthantFullUpperEvent d 0)}

theorem orthantPc_def (d : ℕ) :
    orthantPc d =
      sSup {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
        0 < (halfOrthantProb d ⟨p, hp⟩).real (orthantFullUpperEvent d 0)} := rfl

/-- The orthant and half-orthant critical parameters coincide in every dimension. -/
theorem orthantPc_eq_halfOrthantPc (d : ℕ) : orthantPc d = halfOrthantPc d := by
  simp only [orthantPc_def, halfOrthantPc_def, orthantFullUpperEvent_eq_halfOrthantFullEvent]

/-- **Theorem `thm:percolationofterraces` (half-orthant model)**: for $d \ge 1$, $p_c(d)$ equals
the infimum of those $p \in [0, 1]$ for which there almost surely exists a terrace
$\Lambda \subseteq \Omega_1$. -/
theorem halfOrthantPc_eq_sInf_ae_exists_terrace {d : ℕ} (hd : 1 ≤ d) :
    halfOrthantPc d =
      sInf {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
        ∀ᵐ ω ∂halfOrthantProb d ⟨p, hp⟩, ∃ Λ : Set (Fin d → ℤ), IsTerrace Λ ∧ Λ ⊆ omega1 ω} := by
  let S : Set ℝ := {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
    ∀ᵐ ω ∂halfOrthantProb d ⟨p, hp⟩, ∃ Λ : Set (Fin d → ℤ), IsTerrace Λ ∧ Λ ⊆ omega1 ω}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    have hae : ∀ᵐ ω ∂halfOrthantProb d 1, ∀ z : Fin d → ℤ, ω z = true := by
      rw [ae_all_iff]; intro z
      rw [halfOrthantProb_def, bernoulliHomMeasure_one, ae_dirac_iff]
      exact (measurableSet_singleton true).preimage (measurable_pi_apply z)
    filter_upwards [hae] with ω hω
    let P : Set (Fin d → ℤ) := {z : Fin d → ℤ | 0 ≤ ∑ j : Fin d, z j}
    have hsum_step : ∀ (w : Fin d → ℤ) (i : Fin d) (k : ℤ),
        ∑ j : Fin d, (w + k • stdBasis i) j = (∑ j : Fin d, w j) + k := fun w i k ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        stdBasis_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
    have hP : IsGoodSet P := by
      refine ⟨fun y i ↦ ⟨-(∑ j : Fin d, y j), ?_⟩,
        isSolidAbove_iff.mpr fun z hz w hzw ↦ le_trans hz (Finset.sum_le_sum fun j _ ↦ hzw j),
        fun i y ↦ ⟨-(∑ j : Fin d, y j), fun k hk ↦ ?_⟩⟩
      · change 0 ≤ ∑ j : Fin d, (y + (-(∑ l : Fin d, y l)) • stdBasis i) j
        rw [hsum_step]; omega
      · change 0 ≤ ∑ j : Fin d, (y + k • stdBasis i) j at hk
        rw [hsum_step] at hk; omega
    refine ⟨terraceOf P, ⟨P, hP, rfl⟩, fun z _ ↦ ?_⟩
    rw [mem_omega1, hω z]
  have hpc_le : ∀ p ∈ S, halfOrthantPc d ≤ p := by
    rintro p ⟨hp, hex⟩
    by_contra! hlt
    have hno := (halfOrthantCluster_coStructure_subcritical hd (p := ⟨p, hp⟩) hlt).mono
      fun ω hω ↦ hω.2
    have hfalse : ∀ᵐ _ω ∂halfOrthantProb d ⟨p, hp⟩, False :=
      (hex.and hno).mono fun _ ⟨h1, h2⟩ ↦ h2 h1
    rw [ae_iff, show {x : SiteConfig d | ¬ False} = Set.univ from by ext; simp,
      measure_univ] at hfalse
    exact one_ne_zero hfalse
  have hle_pc : sInf S ≤ halfOrthantPc d := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt1 : halfOrthantPc d < 1 := halfOrthantPc_lt_one hd
    have hpc0 : 0 ≤ halfOrthantPc d := halfOrthantPc_nonneg d
    let qVal : ℝ := min (halfOrthantPc d + ε / 2) ((halfOrthantPc d + 1) / 2)
    have hq_gt : halfOrthantPc d < qVal := lt_min (by linarith) (by linarith)
    have hq_lt1 : qVal < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hq_mem : qVal ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hq_lt1.le⟩
    have hqS : qVal ∈ S := ⟨hq_mem,
      (halfOrthantCluster_coStructure_supercritical hd hq_gt hq_lt1).mono fun ω hω ↦
        ⟨terraceOf (halfOrthantCluster ω 0), hω.2.2.1, hω.2.2.2.2.1⟩⟩
    exact (csInf_le ⟨halfOrthantPc d, hpc_le⟩ hqS).trans (le_trans (min_le_left _ _) (by linarith))
  exact le_antisymm (le_csInf ⟨1, h1_mem⟩ hpc_le) hle_pc

/-- **Theorem `thm:percolationofterraces` (orthant model)**: for $d \ge 1$, the critical value of
the orthant model also equals the infimum of those $p \in [0, 1]$ for which there almost surely
exists a terrace $\Lambda \subseteq \Omega_1$. -/
theorem orthantPc_eq_sInf_ae_exists_terrace {d : ℕ} (hd : 1 ≤ d) :
    orthantPc d =
      sInf {p : ℝ | ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
        ∀ᵐ ω ∂halfOrthantProb d ⟨p, hp⟩, ∃ Λ : Set (Fin d → ℤ), IsTerrace Λ ∧ Λ ⊆ omega1 ω} := by
  rw [orthantPc_eq_halfOrthantPc]
  exact halfOrthantPc_eq_sInf_ae_exists_terrace hd

end GlobalTerracesAndCluster

/-! ### Local Terraces, Local Cluster Structure, and Pivotal Corners
(`lem:Qterrace_crossing`, `lem:localCoStructure`, `lem:Qirreducible`,
`lem:pivotalsitesandcorners`) -/

section LocalClusterAndPivotality

/-- A $Q$-terrace $\Delta \subseteq \Omega_1(\omega)$ prevents box-restricted half-orthant paths
starting in $\Delta_+ \cap Q$ from leaving $\Delta_+ \cap Q$. -/
theorem halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace {d : ℕ} [NeZero d]
    {a b : Fin d → ℤ} {Δ : Set (Fin d → ℤ)} {ω : SiteConfig d} {x : Fin d → ℤ}
    (hΔ : IsBoxTerrace (Set.Icc a b) Δ) (hω : Δ ⊆ omega1 ω)
    (hx : x ∈ upperClosureZ Δ ∩ Set.Icc a b) :
    halfOrthantClusterIn (Set.Icc a b) ω x ⊆ upperClosureZ Δ ∩ Set.Icc a b := by
  intro y hy
  refine ⟨?_, envClusterIn_subset_region hx.2 hy⟩
  induction hy with
  | refl => exact hx.1
  | @tail u v _ hstep ih =>
    by_contra hv_not
    have huQ : u ∈ Set.Icc a b := hstep.1
    have hvQ : v ∈ Set.Icc a b := hstep.2.1
    have hstep' : halfOrthantStep ω u v := hstep.2.2
    rw [halfOrthantStep_def, envStep_def] at hstep'
    have hv_neg : v - u ∈ negDirs d := by
      cases huω : ω u
      · rw [huω] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs] at hstep'
        rcases hstep' with ⟨i, hi⟩ | hneg
        · exfalso
          have hv_eq : v = u + stdBasis i := by
            rw [← sub_add_cancel v u, hi, add_comm, ← stdBasis_def]
          exact hv_not (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) u ih v
            (hv_eq ▸ le_add_stdBasis u i))
        · exact hneg
      · exfalso; rw [huω] at hstep'; simp only [↓reduceIte, mem_posDirs] at hstep'
        rcases hstep' with ⟨i, hi⟩
        have hv_eq : v = u + stdBasis i := by
          rw [← sub_add_cancel v u, hi, add_comm, ← stdBasis_def]
        exact hv_not (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) u ih v
          (hv_eq ▸ le_add_stdBasis u i))
    have hu_false : ω u = false := eq_false_of_halfOrthantStep_sub hstep' hv_neg
    rcases hv_neg with ⟨i, hi⟩
    have hv_eq : v = u - stdBasis i := by
      rw [← sub_add_cancel v u, hi, neg_add_eq_sub, ← stdBasis_def]
    have hu_min : u ∈ boxTerraceOf (Set.Icc a b) (upperClosureZ Δ ∩ Set.Icc a b) :=
      ⟨⟨ih, huQ⟩, i, hv_eq ▸ hvQ, fun h ↦ hv_not (hv_eq ▸ h.1)⟩
    have hu_true : ω u = true := hω (boxTerraceOf_upperClosureZ_inter_subset hΔ hu_min)
    rw [hu_false] at hu_true
    exact Bool.false_ne_true hu_true

/-- **Lemma `lem:Qterrace_crossing`**: if $\Delta \subseteq \Omega_1(\omega)$ is a $Q$-terrace on
a box $Q = [a, b]$ ($d > 0$) with $x \in \Delta_+ \cap Q$ and $y \notin \Delta_+ \cap Q$, then
$y \notin \mathcal{C}_x^Q(\omega)$. -/
theorem boxCluster_disjoint_of_isBoxTerrace {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} {ω : SiteConfig d} {x y : Fin d → ℤ}
    (hΔ : IsBoxTerrace (Set.Icc a b) Δ) (hω : Δ ⊆ omega1 ω)
    (hx : x ∈ upperClosureZ Δ ∩ Set.Icc a b) (hy : y ∉ upperClosureZ Δ ∩ Set.Icc a b) :
    y ∉ halfOrthantClusterIn (Set.Icc a b) ω x :=
  fun hmem ↦ hy (halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace hΔ hω hx hmem)

/-- **Lemma `lem:localCoStructure`**: for any $x \in Q = [a, b]$, $\mathcal{C}_x^Q(\omega)$ is
$Q$-solid above and $\Delta = \lambda_{\mathcal{C}_x^Q}^Q$ is a $Q$-terrace with
$\Delta \subseteq \mathcal{C}_x^Q \cap \Omega_1(\omega)$; moreover either $Q = \mathcal{C}_x^Q$
or $\Delta_+ = (\mathcal{C}_x^Q)_+$ (and $\Delta_+ \cap Q = \mathcal{C}_x^Q$). -/
theorem localCoStructure {d : ℕ} {a b : Fin d → ℤ} (ω : SiteConfig d) {x : Fin d → ℤ}
    (hx : x ∈ Set.Icc a b) :
    let Q := Set.Icc a b
    let C := halfOrthantClusterIn Q ω x
    let Δ := boxTerraceOf Q C
    IsBoxSolidAbove Q C ∧
      IsBoxTerrace Q Δ ∧
      Δ ⊆ C ∩ omega1 ω ∧
      (Q = C ∨ (upperClosureZ Δ = upperClosureZ C ∧ upperClosureZ Δ ∩ Q = C)) := by
  intro Q C Δ
  have hC : IsBoxSolidAbove Q C := isBoxSolidAbove_iff.mpr
    ⟨envClusterIn_subset_region hx,
      fun _ hz _ hy hle ↦ halfOrthantClusterIn_Icc_solidAbove ω hx hz hy hle⟩
  have hΔ : IsBoxTerrace Q Δ := isBoxTerrace_boxTerraceOf hC
  have hsub : Δ ⊆ C ∩ omega1 ω := fun y ⟨hyC, i, hiQ, hiNotC⟩ ↦ by
    refine ⟨hyC, ?_⟩
    rw [mem_omega1]; by_contra hnot
    have hf : ω y = false := by cases h : ω y <;> simp_all
    exact hiNotC (Relation.ReflTransGen.tail hyC
      ⟨hC.1 hyC, hiQ, halfOrthantStep_sub_single hf i⟩)
  refine ⟨hC, hΔ, hsub, ?_⟩
  by_cases hEq : Q = C
  · exact Or.inl hEq
  · right
    have hpos : upperClosureZ Δ = upperClosureZ C := upperClosureZ_boxTerraceOf hC (Ne.symm hEq)
    exact ⟨hpos, by rw [hpos, hC.2]⟩

private lemma exists_min_coordSum_in_boxTerraceInterior {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {ω : SiteConfig d} {x z : Fin d → ℤ} (hx : x ∈ Set.Icc a b)
    (hz : z ∈ boxTerraceInterior (Set.Icc a b)
      (boxTerraceOf (Set.Icc a b) (halfOrthantClusterIn (Set.Icc a b) ω x)))
    (hne : Set.Icc a b ≠ halfOrthantClusterIn (Set.Icc a b) ω x) :
    x ∈ boxTerraceOf (Set.Icc a b) (halfOrthantClusterIn (Set.Icc a b) ω x) ∧ x ≤ z := by
  let Q := Set.Icc a b
  let C := halfOrthantClusterIn Q ω x
  let Δ := boxTerraceOf Q C
  obtain ⟨hC, hΔ, hΔ_sub, hcases⟩ := localCoStructure ω hx
  have hinter : upperClosureZ Δ ∩ Q = C := (hcases.resolve_left hne).2
  let S : Set (Fin d → ℤ) := {w ∈ boxTerraceInterior Q Δ | w ≤ z}
  have hS_fin : S.Finite := by
    have hQfin : Q.Finite := (Finset.finite_toSet _).subset fun _ hw ↦ mem_boxFinset.mpr hw
    exact hQfin.subset fun w hw ↦ hΔ.subset hw.1.1
  obtain ⟨y, ⟨hy_int, hy_le⟩, hy_min⟩ :=
    Set.exists_min_image S (fun w ↦ ∑ j : Fin d, w j) hS_fin ⟨z, hz, le_rfl⟩
  have hyC : y ∈ C := (hΔ_sub hy_int.1).1
  by_cases hyx : y = x
  · subst hyx; exact ⟨hy_int.1, hy_le⟩
  · exfalso
    obtain ⟨w, hxw, hstep⟩ := (Relation.ReflTransGen.cases_tail hyC).resolve_left hyx
    have hxwC : w ∈ C := hxw
    have hstep' : halfOrthantStep ω w y := hstep.2.2
    rw [halfOrthantStep_def, envStep_def] at hstep'
    have hwy_pos : y - w ∈ posDirs d := by
      by_contra hnot_pos
      have hneg : y - w ∈ negDirs d := by
        cases hwω : ω w
        · rw [hwω] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs] at hstep'
          exact hstep'.resolve_left hnot_pos
        · rw [hwω] at hstep'; simp only [↓reduceIte] at hstep'
          exact absurd hstep' hnot_pos
      have hw_false : ω w = false := eq_false_of_halfOrthantStep_sub hstep' hneg
      rcases hneg with ⟨i, hi⟩
      have hw_eq : w = y + stdBasis i := by
        rw [← sub_add_cancel w y, show w - y = -(y - w) by abel, hi, neg_neg, ← stdBasis_def,
          add_comm]
      have hwQ : w ∈ Q := hstep.1
      rcases hy_int.2 i with hyΔ | hyNotQ
      · have hw_true : ω w = true := (hΔ_sub (hw_eq ▸ hyΔ)).2
        rw [hw_false] at hw_true; exact Bool.false_ne_true hw_true
      · exact hyNotQ (hw_eq ▸ hwQ)
    rcases hwy_pos with ⟨j, hj⟩
    have hw_eq : w = y - stdBasis j := by
      rw [← sub_add_cancel y w, hj, ← stdBasis_def]; abel
    have hwQ : w ∈ Q := hstep.1
    have hQL : IsSolidAbove (upperClosureZ Δ \ Δ) := hΔ.isSolidAbove_upperClosureZ_diff
    have hw_mem_Δ : w ∈ Δ := by
      by_contra hwNot
      have hw_diff : w ∈ upperClosureZ Δ \ Δ :=
        ⟨(hinter ▸ hxwC).1, hwNot⟩
      have hy_diff := isSolidAbove_iff.mp hQL w hw_diff y (hw_eq ▸ sub_stdBasis_le y j)
      exact hy_diff.2 hy_int.1
    have hw_int : w ∈ boxTerraceInterior Q Δ := by
      refine ⟨hw_mem_Δ, fun i ↦ ?_⟩
      by_cases hwiQ : w + stdBasis i ∈ Q
      · left
        have hwi_C : w + stdBasis i ∈ C :=
          (isBoxSolidAbove_iff.mp hC).2 w hxw _ hwiQ (le_add_stdBasis w i)
        by_cases hij : i = j
        · subst hij
          rw [hw_eq, sub_add_cancel]
          exact hy_int.1
        · have hyiQ : y + stdBasis i ∈ Q := by
            have hyQ : y ∈ Q := hΔ.subset hy_int.1
            refine ⟨hyQ.1.trans (le_add_stdBasis y i), fun k ↦ ?_⟩
            by_cases hki : k = i
            · subst hki
              have hk := hwiQ.2 k
              simp only [hw_eq, Pi.add_apply, Pi.sub_apply, stdBasis_apply, ↓reduceIte] at hk
              simp only [Pi.add_apply, stdBasis_apply, ↓reduceIte]
              omega
            · simp only [add_stdBasis_apply, hki, ↓reduceIte]; exact hyQ.2 k
          have hyiΔ : y + stdBasis i ∈ Δ := (hy_int.2 i).resolve_right (not_not.mpr hyiQ)
          by_contra hnotΔ
          have hdiff : w + stdBasis i ∈ upperClosureZ Δ \ Δ :=
            ⟨(hinter ▸ hwi_C).1, hnotΔ⟩
          have hyi_diff := isSolidAbove_iff.mp hQL _ hdiff (y + stdBasis i)
            (add_le_add_left (hw_eq ▸ sub_stdBasis_le y j) _)
          exact hyi_diff.2 hyiΔ
      · exact Or.inr hwiQ
    have hw_le_z : w ≤ z := (hw_eq ▸ sub_stdBasis_le y j).trans hy_le
    have hsum_le : ∑ r : Fin d, y r ≤ ∑ r : Fin d, w r := hy_min w ⟨hw_int, hw_le_z⟩
    have hsum_eq : ∑ r : Fin d, w r = (∑ r : Fin d, y r) - 1 := by
      rw [hw_eq]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, stdBasis_apply, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    omega

/-- **Lemma `lem:Qirreducible`**: for any $x \in Q = [a, b]$ ($d > 0$) and
$\Delta = \lambda_{\mathcal{C}_x^Q}^Q$, either $H_\Delta^Q = \varnothing$, or $x \in \Delta$ and
$H_\Delta^Q \subseteq x_+$, or $Q = \mathcal{C}_x^Q$. -/
theorem boxTerraceInterior_localCoStructure {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    (ω : SiteConfig d) {x : Fin d → ℤ} (hx : x ∈ Set.Icc a b) :
    let Q := Set.Icc a b
    let C := halfOrthantClusterIn Q ω x
    let Δ := boxTerraceOf Q C
    boxTerraceInterior Q Δ = ∅ ∨
      (x ∈ Δ ∧ boxTerraceInterior Q Δ ⊆ upperCone x) ∨
      Q = C := by
  intro Q C Δ
  by_cases hC_eq : Q = C
  · exact Or.inr (Or.inr hC_eq)
  · by_cases hH : boxTerraceInterior Q Δ = ∅
    · exact Or.inl hH
    · refine Or.inr (Or.inl ⟨?_, fun z hz ↦ ?_⟩)
      · obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hH
        exact (exists_min_coordSum_in_boxTerraceInterior hx hz₀ hC_eq).1
      · exact (exists_min_coordSum_in_boxTerraceInterior hx hz hC_eq).2

private lemma pivotal_step_eq_of_not_true {d : ℕ} {R : Set (Fin d → ℤ)} {ω : SiteConfig d}
    {u b c : Fin d → ℤ} (hstep0 : halfOrthantStepIn R (setCoord ω u false) b c)
    (hnot1 : ¬ halfOrthantStepIn R (setCoord ω u true) b c) :
    b = u ∧ ∃ j : Fin d, c = b - stdBasis j := by
  have hbu : b = u := by
    by_contra hne
    refine hnot1 ⟨hstep0.1, hstep0.2.1, ?_⟩
    have hstep0' := hstep0.2.2
    rw [envStep_def] at hstep0' ⊢
    simpa only [setCoord_of_ne ω true hne, setCoord_of_ne ω false hne] using hstep0'
  subst hbu
  have hneg : c - b ∈ negDirs d := by
    have hstep0' := hstep0.2.2
    rw [envStep_def] at hstep0'
    simp only [setCoord_same, Bool.false_eq_true, ↓reduceIte, mem_allDirs] at hstep0'
    rcases hstep0' with hpos | hneg
    · exfalso; refine hnot1 ⟨hstep0.1, hstep0.2.1, ?_⟩
      rw [envStep_def]; simp only [setCoord_same, ↓reduceIte]; exact hpos
    · exact hneg
  rcases hneg with ⟨j, hj⟩
  exact ⟨rfl, j, by rw [← sub_add_cancel c b, hj, neg_add_eq_sub, ← stdBasis_def]⟩

private lemma exists_pivotal_split_of_cluster {d : ℕ} {R : Set (Fin d → ℤ)} {ω : SiteConfig d}
    {a u z : Fin d → ℤ}
    (hz0 : z ∈ halfOrthantClusterIn R (setCoord ω u false) a)
    (hz1 : z ∉ halfOrthantClusterIn R (setCoord ω u true) a) :
    u ∈ halfOrthantClusterIn R (setCoord ω u true) a ∧
      ∃ j : Fin d, u - stdBasis j ∈ R ∧
        z ∈ halfOrthantClusterIn R (setCoord ω u true) (u - stdBasis j) := by
  let ω1 := setCoord ω u true
  let ω0 := setCoord ω u false
  change z ∈ halfOrthantClusterIn R ω0 a at hz0
  change z ∉ halfOrthantClusterIn R ω1 a at hz1
  induction hz0 with
  | refl => exact absurd (self_mem_halfOrthantClusterIn R ω1 a) hz1
  | @tail b c hbc_mem hstep ih =>
    have hstep0 : halfOrthantStepIn R ω0 b c := hstep
    by_cases hb1 : b ∈ halfOrthantClusterIn R ω1 a
    · obtain ⟨rfl, j, hcj⟩ := pivotal_step_eq_of_not_true hstep0 (fun hs ↦ hz1 (hb1.tail hs))
      exact ⟨hb1, j, hcj ▸ hstep0.2.1, hcj ▸ self_mem_halfOrthantClusterIn R ω1 c⟩
    · obtain ⟨hu1, j, hjR, hb_from⟩ := ih hb1
      by_cases hstep1 : halfOrthantStepIn R ω1 b c
      · exact ⟨hu1, j, hjR, hb_from.tail hstep1⟩
      · obtain ⟨rfl, j', hcj⟩ := pivotal_step_eq_of_not_true hstep0 hstep1
        exact ⟨hu1, j', hcj ▸ hstep0.2.1, hcj ▸ self_mem_halfOrthantClusterIn R ω1 c⟩

private lemma exists_last_neg_step_of_not_le {d : ℕ} {R : Set (Fin d → ℤ)} {ω : SiteConfig d}
    {x v : Fin d → ℤ} (hv : v ∈ halfOrthantClusterIn R ω x) (hnot : ¬ x ≤ v) :
    ∃ z ∈ halfOrthantClusterIn R ω x, ∃ i : Fin d,
      z ∈ R ∧ z - stdBasis i ∈ R ∧ ω z = false ∧ z - stdBasis i ≤ v := by
  induction hv with
  | refl => exact absurd le_rfl hnot
  | @tail b c hb hstep ih =>
    have hstep' : halfOrthantStep ω b c := hstep.2.2
    rw [halfOrthantStep_def, envStep_def] at hstep'
    by_cases hpos : c - b ∈ posDirs d
    · rcases hpos with ⟨k, hk⟩
      have hbc : c = b + stdBasis k := by
        rw [← sub_add_cancel c b, hk, add_comm, ← stdBasis_def]
      have hbnot : ¬ x ≤ b := fun hle ↦ hnot (hle.trans (hbc ▸ le_add_stdBasis b k))
      obtain ⟨z, hz, i, hzR, hsubR, hf, hle⟩ := ih hbnot
      exact ⟨z, hz, i, hzR, hsubR, hf, hle.trans (hbc ▸ le_add_stdBasis b k)⟩
    · have hneg : c - b ∈ negDirs d := by
        cases hωb : ω b
        · rw [hωb] at hstep'; simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs] at hstep'
          exact hstep'.resolve_left hpos
        · rw [hωb] at hstep'; simp only [↓reduceIte] at hstep'
          exact absurd hstep' hpos
      have hb_false : ω b = false := eq_false_of_halfOrthantStep_sub hstep' hneg
      rcases hneg with ⟨i, hi⟩
      have hbc : c = b - stdBasis i := by
        rw [← sub_add_cancel c b, hi, neg_add_eq_sub, ← stdBasis_def]
      exact ⟨b, hb, i, hstep.1, hbc ▸ hstep.2.1, hb_false, hbc ▸ le_rfl⟩

/-- **Lemma `lem:pivotalsitesandcorners`**: let $\Delta \subseteq \Omega_1(\omega)$ be an
$R$-terrace on a box $R = [a, b]$ ($d > 0$) with $x, y \in R$, $x \in \Delta_+$, and
$y \notin \Delta_+$. If $u \in R \setminus x_+$ is pivotal for $x \to y_-$ in $\omega_R$, then
$u \in \Delta$, there exists $i$ with $u + e_i \in R \setminus \Delta$, and there exists $j$ with
$u - e_j \in R \setminus \Delta_+$. -/
theorem pivotalSite_mem_boxTerrace_and_nbrs {d : ℕ} [NeZero d] {a b : Fin d → ℤ}
    {Δ : Set (Fin d → ℤ)} {ω : SiteConfig d} {x y u : Fin d → ℤ}
    (hΔ : IsBoxTerrace (Set.Icc a b) Δ) (hω : Δ ⊆ omega1 ω)
    (hxR : x ∈ Set.Icc a b) (hxΔ : x ∈ upperClosureZ Δ) (hyΔ : y ∉ upperClosureZ Δ)
    (hu_not : u ∉ upperCone x) (hpiv : IsPivotalFor (Set.Icc a b) x y u ω) :
    u ∈ Δ ∧
      (∃ i : Fin d, u + stdBasis i ∈ Set.Icc a b \ Δ) ∧
      (∃ j : Fin d, u - stdBasis j ∈ Set.Icc a b \ upperClosureZ Δ) := by
  let R := Set.Icc a b
  have huω : ω u = true := by
    by_contra hnot
    have hfalse : ω u = false := by cases h : ω u <;> simp_all
    have hself : setCoord ω u false = ω := by
      ext z; by_cases hz : z = u
      · subst hz; simp [hfalse]
      · exact setCoord_of_ne ω false hz
    obtain ⟨w, hwC, hwy⟩ := Set.not_disjoint_iff.mp hpiv.2.2
    rw [hself] at hwC
    have hwΔ := (halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace hΔ hω ⟨hxΔ, hxR⟩ hwC).1
    exact hyΔ (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) w hwΔ y hwy)
  have hω_true : setCoord ω u true = ω := by
    ext z; by_cases hz : z = u
    · subst hz; simp [huω]
    · exact setCoord_of_ne ω true hz
  obtain ⟨w, hw0, hwy⟩ := Set.not_disjoint_iff.mp hpiv.2.2
  have hw_not1 : w ∉ halfOrthantClusterIn R (setCoord ω u true) x :=
    Set.disjoint_right.mp hpiv.2.1 hwy
  obtain ⟨huC, j, hjR, hw_from⟩ := exists_pivotal_split_of_cluster hw0 hw_not1
  rw [hω_true] at huC hw_from
  have huΔ_pos : u ∈ upperClosureZ Δ :=
    (halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace hΔ hω ⟨hxΔ, hxR⟩ huC).1
  have hj_notΔ : u - stdBasis j ∉ upperClosureZ Δ := by
    intro hjΔ
    have hwΔ :=
      (halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace hΔ hω ⟨hjΔ, hjR⟩ hw_from).1
    exact hyΔ (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) w hwΔ y hwy)
  have hu_mem_Δ : u ∈ Δ := boxTerraceOf_upperClosureZ_inter_subset hΔ
    ⟨⟨huΔ_pos, hpiv.1⟩, j, hjR, fun h ↦ hj_notΔ h.1⟩
  obtain ⟨z, hzC, i, hzR, hsubR, hz_false, hzu⟩ :=
    exists_last_neg_step_of_not_le huC (by simpa [mem_upperCone] using hu_not)
  have hzΔ_pos : z ∈ upperClosureZ Δ :=
    (halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace hΔ hω ⟨hxΔ, hxR⟩ hzC).1
  have hz_notΔ : z ∉ Δ := fun hzΔ ↦ by
    have ht : ω z = true := hω hzΔ
    rw [hz_false] at ht; exact Bool.false_ne_true ht
  have hz_diff : z ∈ upperClosureZ Δ \ Δ := ⟨hzΔ_pos, hz_notΔ⟩
  have hnot_zu : ¬ z ≤ u := fun hle ↦
    (isSolidAbove_iff.mp hΔ.isSolidAbove_upperClosureZ_diff z hz_diff u hle).2 hu_mem_Δ
  have hui_lt : u i < z i := by
    by_contra! hle
    refine hnot_zu fun k ↦ ?_
    by_cases hki : k = i
    · subst hki; exact hle
    · have hk := hzu k
      simp only [sub_stdBasis_apply, hki, ↓reduceIte] at hk; exact hk
  have hui_eq : u i + 1 = z i := by
    have hk := hzu i
    simp only [sub_stdBasis_apply, ↓reduceIte] at hk; omega
  have huadd_R : u + stdBasis i ∈ R := by
    refine ⟨hpiv.1.1.trans (le_add_stdBasis u i), fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; simp only [add_stdBasis_apply, ↓reduceIte, hui_eq]; exact hzR.2 k
    · simp only [add_stdBasis_apply, hki, ↓reduceIte]; exact hpiv.1.2 k
  have hz_le_uadd : z ≤ u + stdBasis i := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp only [add_stdBasis_apply, ↓reduceIte, hui_eq, le_rfl]
    · have hk := hzu k
      simp only [sub_stdBasis_apply, hki, ↓reduceIte] at hk
      simp only [add_stdBasis_apply, hki, ↓reduceIte]; exact hk
  have huadd_notΔ : u + stdBasis i ∉ Δ :=
    (isSolidAbove_iff.mp hΔ.isSolidAbove_upperClosureZ_diff z hz_diff _ hz_le_uadd).2
  exact ⟨hu_mem_Δ, ⟨i, huadd_R, huadd_notΔ⟩, ⟨j, hjR, hj_notΔ⟩⟩

end LocalClusterAndPivotality

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Z}^2$ -/

section ConcreteWitness

/-- Concrete non-vacuity witness on $\mathbb{Z}^2$: on $R = [-1, 1]^2$ with $x = (0, 0)$,
$y = (-1, -1)$, $u = (-1, 0)$, and $\omega(z) = \mathrm{true} \iff z_0 + z_1 = -1$ (so
$\Delta = \{z \in R \mid z_0 + z_1 = -1\} \subseteq \Omega_1(\omega)$), $u \in R \setminus x_+$
is pivotal for $x \to y_-$ in $\omega_R$ and satisfies the conclusions of
`lem:Qterrace_crossing`, `lem:localCoStructure`, `lem:Qirreducible`, and
`lem:pivotalsitesandcorners`. -/
theorem terraceCluster_witness_fin2 :
    let a : Fin 2 → ℤ := fun _ ↦ -1
    let b : Fin 2 → ℤ := fun _ ↦ 1
    let x : Fin 2 → ℤ := 0
    let y : Fin 2 → ℤ := fun _ ↦ -1
    let u : Fin 2 → ℤ := -stdBasis 0
    let ω : SiteConfig 2 := fun z ↦ decide (z 0 + z 1 = -1)
    let Δ : Set (Fin 2 → ℤ) := {z ∈ Set.Icc a b | z 0 + z 1 = -1}
    IsBoxTerrace (Set.Icc a b) Δ ∧ Δ ⊆ omega1 ω ∧
      x ∈ upperClosureZ Δ ∩ Set.Icc a b ∧ y ∉ upperClosureZ Δ ∧
      u ∉ upperCone x ∧ IsPivotalFor (Set.Icc a b) x y u ω ∧
      u ∈ Δ ∧ (∃ i : Fin 2, u + stdBasis i ∈ Set.Icc a b \ Δ) ∧
      (∃ j : Fin 2, u - stdBasis j ∈ Set.Icc a b \ upperClosureZ Δ) := by
  intro a b x y u ω Δ
  let C : Set (Fin 2 → ℤ) := {z : Fin 2 → ℤ | -1 ≤ z 0 + z 1}
  have hC : IsGoodSet C := by
    refine ⟨fun w i ↦ ⟨-1 - (w 0 + w 1), ?_⟩, isSolidAbove_iff.mpr fun z hz w hzw ↦ ?_,
      fun i w ↦ ⟨-1 - (w 0 + w 1), fun k hk ↦ ?_⟩⟩
    · change -1 ≤ (w + (-1 - (w 0 + w 1)) • stdBasis i) 0 +
        (w + (-1 - (w 0 + w 1)) • stdBasis i) 1
      fin_cases i <;> simp <;> omega
    · have h0 : z 0 ≤ w 0 := hzw 0; have h1 : z 1 ≤ w 1 := hzw 1
      change -1 ≤ z 0 + z 1 at hz; change -1 ≤ w 0 + w 1; linarith
    · change -1 ≤ (w + k • stdBasis i) 0 + (w + k • stdBasis i) 1 at hk
      fin_cases i <;> simp at hk <;> omega
  have hΛ : {z : Fin 2 → ℤ | z 0 + z 1 = -1} = terraceOf C := by
    ext z; rw [mem_terraceOf_iff_of_isGoodSet hC]; simp only [C, Set.mem_ofPred_eq]
    refine ⟨fun hz ↦ ⟨by omega, 0, ?_⟩, fun ⟨hge, i, hi⟩ ↦ ?_⟩
    · simp only [sub_stdBasis_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]; omega
    · fin_cases i <;> simp at hi <;> omega
  have hΔ_terrace : IsBoxTerrace (Set.Icc a b) Δ :=
    ⟨terraceOf C, ⟨C, hC, rfl⟩, by ext z; simp [Δ, ← hΛ, and_comm]⟩
  have hω : Δ ⊆ omega1 ω := fun z hz ↦ by simp [ω, hz.2]
  have hxR : x ∈ Set.Icc a b := ⟨fun i ↦ by simp [a, x], fun i ↦ by simp [b, x]⟩
  have huR : u ∈ Set.Icc a b :=
    ⟨fun i ↦ by fin_cases i <;> simp [a, u], fun i ↦ by fin_cases i <;> simp [b, u]⟩
  have hxΔ : x ∈ upperClosureZ Δ := ⟨u, ⟨huR, by simp [u]⟩, fun i ↦ by fin_cases i <;> simp [u, x]⟩
  have hy_notΔ : y ∉ upperClosureZ Δ := by
    rintro ⟨z, hz, hzy⟩
    have h0 := hzy 0; have h1 := hzy 1
    have hsum : z 0 + z 1 = -1 := hz.2
    simp only [y] at h0 h1; omega
  have hu_not_x : u ∉ upperCone x := fun h ↦ by have h0 := h 0; simp [u, x] at h0
  have hpiv : IsPivotalFor (Set.Icc a b) x y u ω := by
    have hω_true : setCoord ω u true = ω := by
      ext z; by_cases hz : z = u
      · subst hz; simp [ω, u]
      · exact setCoord_of_ne ω true hz
    refine ⟨huR, ?_, ?_⟩
    · rw [hω_true, Set.disjoint_left]
      intro w hwC hwy
      have hwΔ := (halfOrthantClusterIn_subset_upperClosureZ_of_isBoxTerrace
        hΔ_terrace hω ⟨hxΔ, hxR⟩ hwC).1
      exact hy_notΔ (isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δ) w hwΔ y hwy)
    · rw [Set.not_disjoint_iff]
      have h0u : halfOrthantStepIn (Set.Icc a b) (setCoord ω u false) x u := by
        refine ⟨hxR, huR, ?_⟩
        rw [envStep_def, setCoord_of_ne ω false (by
          intro h; have := congr_fun h 0; simp [x, u] at this)]
        have hxω : ω x = false := by simp [ω, x]
        rw [hxω]; simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs]
        exact Or.inr ⟨0, by simp [x, u, stdBasis_def]⟩
      have huy : halfOrthantStepIn (Set.Icc a b) (setCoord ω u false) u y := by
        refine ⟨huR, ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, ?_⟩
        rw [envStep_def, setCoord_same]
        simp only [Bool.false_eq_true, ↓reduceIte, mem_allDirs]
        exact Or.inr ⟨1, by ext i; fin_cases i <;> simp [u, y]⟩
      exact ⟨y, Relation.ReflTransGen.head h0u (Relation.ReflTransGen.single huy),
        Set.mem_Iic.mpr le_rfl⟩
  obtain ⟨huΔ, hi, hj⟩ :=
    pivotalSite_mem_boxTerrace_and_nbrs hΔ_terrace hω hxR hxΔ hy_notΔ hu_not_x hpiv
  exact ⟨hΔ_terrace, hω, ⟨hxΔ, hxR⟩, hy_notΔ, hu_not_x, hpiv, huΔ, hi, hj⟩

end ConcreteWitness

end Papers.arxiv_2208_13115
