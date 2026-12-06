module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Diagram
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Logic.Relation

import Mathlib.Topology.Order.IntermediateValue

/-!
# Foundational Definitions and Diagram-Level Estimators (`arXiv:2205.14390v1`)

This module formalizes the foundational signal-model definitions and persistence-diagram
estimators for *Topological phase estimation method for reparameterized periodic functions* by
Thomas Bonis, Frédéric Chazal, Bertrand Michel, and Wojciech Reise (`arXiv:2205.14390v1`), proved
under standard Lean axioms:

- Increasing bijective reparametrizations $\gamma : [0, 1] \to [0, N]$ (`IsReparametrization`) and
  their continuous strictly increasing inverse (`reparamInv`), the additive noise model
  $S(t) = f(\gamma(t)) + W(t)$ (`noisySignal`), odometric sequences (`IsOdometricSequence`), and
  the empirical step estimator $\hat{\gamma}$ (`odometricStepEstimator`).
- Natural-number set greatest common divisors with empty-set convention $\gcd(\emptyset) = 1$
  (`natSetGcd`) and noiseless diagram multiplicity GCD $N(D)$ (`diagramGcd`).
- Persistence-diagram separation $\delta(D)$ (`diagramSeparation`) and the diagram-level
  bottleneck lower bound $\delta(D_1) / 2 \le \varepsilon$ between non-degenerate and degenerate
  diagrams (`half_diagramSeparation_le_of_isBottleneckMatched`).
- Thickened diagonals $\Delta_\tau$ (`inThickenedDiag`), closed $L^\infty$-ball multiplicities
  $\langle p \rangle_{D, \tau}$ (`ballMult`), the noisy multiplicity-GCD estimator
  $\hat{N}(D, \tau)$ (`noisyDiagramGcd`), and diagram-level ball and GCD stability under
  bottleneck matchings (`ballMult_eq_of_isBottleneckMatched`,
  `noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched`).
- Single-linkage hierarchical clustering on $D \cup \Delta$ at scale $\tau$ (`SingleLinkageStep`,
  `SingleLinkageRel`, `singleLinkageCluster`, `IsDiagFreeClusterPoint`, `clusterMult`,
  `clusteringDiagramGcd`) and its bottleneck stability
  (`clusteringDiagramGcd_eq_diagramGcd_of_isBottleneckMatched`).
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology

/-! ### Reparametrizations, additive noise model, and odometric sequences -/

/-- Predicate stating that $\gamma : \mathbb{R} \to \mathbb{R}$ restricts to a continuous,
strictly increasing bijection from $[0, 1]$ onto $[0, N]$ with $N \in \mathbb{N}_{> 0}$,
$\gamma(0) = 0$, and $\gamma(1) = N$. -/
@[nolint defsWithUnderscore]
def IsReparametrization (γ : ℝ → ℝ) (N : ℕ) : Prop :=
  0 < N ∧ StrictMonoOn γ (Set.Icc 0 1) ∧ ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = (N : ℝ)

/-- Unfolding characterization of `IsReparametrization`. -/
@[simp, grind =]
lemma isReparametrization_iff (γ : ℝ → ℝ) (N : ℕ) :
    IsReparametrization γ N ↔
      0 < N ∧ StrictMonoOn γ (Set.Icc 0 1) ∧ ContinuousOn γ (Set.Icc 0 1) ∧
        γ 0 = 0 ∧ γ 1 = (N : ℝ) := by
  rfl

/-- Positivity of the period count $N$ for `IsReparametrization γ N`. -/
lemma IsReparametrization.pos {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) : 0 < N :=
  h.1

/-- Strict monotonicity of $\gamma$ on $[0, 1]$ for `IsReparametrization γ N`. -/
lemma IsReparametrization.strictMonoOn {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) :
    StrictMonoOn γ (Set.Icc 0 1) :=
  h.2.1

/-- Continuity of $\gamma$ on $[0, 1]$ for `IsReparametrization γ N`. -/
lemma IsReparametrization.continuousOn {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) :
    ContinuousOn γ (Set.Icc 0 1) :=
  h.2.2.1

/-- Left endpoint condition $\gamma(0) = 0$ for `IsReparametrization γ N`. -/
lemma IsReparametrization.map_zero {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) :
    γ 0 = 0 :=
  h.2.2.2.1

/-- Right endpoint condition $\gamma(1) = N$ for `IsReparametrization γ N`. -/
lemma IsReparametrization.map_one {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) :
    γ 1 = (N : ℝ) :=
  h.2.2.2.2

/-- Every $t \in [0, 1]$ maps into $[0, N]$ under `IsReparametrization γ N`. -/
lemma IsReparametrization.mem_Icc_of_mem_Icc {γ : ℝ → ℝ} {N : ℕ}
    (h : IsReparametrization γ N) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    γ t ∈ Set.Icc 0 (N : ℝ) := by
  have hmono := h.strictMonoOn.monotoneOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨h.map_zero ▸ hmono h0 ht ht.1, h.map_one ▸ hmono ht h1 ht.2⟩

/-- The image of $[0, 1]$ under a reparametrization $\gamma$ equals $[0, N]$. -/
theorem IsReparametrization.image_Icc_eq {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) :
    γ '' Set.Icc 0 1 = Set.Icc 0 (N : ℝ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact h.mem_Icc_of_mem_Icc ht
  · have hivt := intermediate_value_Icc (zero_le_one' ℝ) h.continuousOn
    rwa [h.map_zero, h.map_one] at hivt

/-- A reparametrization $\gamma$ restricts to a bijection between $[0, 1]$ and $[0, N]$. -/
theorem IsReparametrization.bijOn {γ : ℝ → ℝ} {N : ℕ} (h : IsReparametrization γ N) :
    Set.BijOn γ (Set.Icc 0 1) (Set.Icc 0 (N : ℝ)) :=
  ⟨fun _ ht ↦ h.mem_Icc_of_mem_Icc ht, h.strictMonoOn.injOn,
    fun _ hy ↦ h.image_Icc_eq.symm ▸ hy⟩

/-- Inverse map $\gamma^{-1} : \mathbb{R} \to \mathbb{R}$ of a reparametrization $\gamma$ on
$[0, N]$, clamped to $0$ below $0$ and $1$ above $N$. -/
@[nolint defsWithUnderscore]
noncomputable def reparamInv (γ : ℝ → ℝ) (N : ℕ) (y : ℝ) : ℝ := by
  classical
  exact if h : y ∈ Set.Icc 0 (N : ℝ) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y then h.2.choose
    else if y ≤ 0 then 0 else 1

/-- Below $0$, `reparamInv γ N y` evaluates to $0$. -/
lemma reparamInv_of_lt_zero (γ : ℝ → ℝ) (N : ℕ) {y : ℝ} (hy : y < 0) :
    reparamInv γ N y = 0 := by
  classical
  change (if h : y ∈ Set.Icc 0 (N : ℝ) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y then h.2.choose
    else if y ≤ 0 then 0 else 1) = 0
  split_ifs with h hle
  · linarith [h.1.1]
  · rfl
  · exact absurd hy.le hle

/-- Above $N$, `reparamInv γ N y` evaluates to $1$. -/
lemma reparamInv_of_nat_lt (γ : ℝ → ℝ) (N : ℕ) {y : ℝ} (hy : (N : ℝ) < y) :
    reparamInv γ N y = 1 := by
  classical
  change (if h : y ∈ Set.Icc 0 (N : ℝ) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y then h.2.choose
    else if y ≤ 0 then 0 else 1) = 1
  split_ifs with h hle
  · linarith [h.1.2]
  · have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  · rfl

/-- For $y \in [0, N]$, `reparamInv γ N y` lies in $[0, 1]$. -/
lemma IsReparametrization.reparamInv_mem_Icc {γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) {y : ℝ} (hy : y ∈ Set.Icc 0 (N : ℝ)) :
    reparamInv γ N y ∈ Set.Icc 0 1 := by
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y := by
    have hy' : y ∈ γ '' Set.Icc 0 1 := hγ.image_Icc_eq.symm ▸ hy
    exact hy'
  classical
  change (if h : y ∈ Set.Icc 0 (N : ℝ) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y then h.2.choose
    else if y ≤ 0 then 0 else 1) ∈ Set.Icc 0 1
  split_ifs with h _ <;> first | exact h.2.choose_spec.1 | exact absurd ⟨hy, hex⟩ h

/-- Right-inverse identity $\gamma(\gamma^{-1}(y)) = y$ on $[0, N]$. -/
lemma IsReparametrization.apply_reparamInv {γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) {y : ℝ} (hy : y ∈ Set.Icc 0 (N : ℝ)) :
    γ (reparamInv γ N y) = y := by
  have hex : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y := by
    have hy' : y ∈ γ '' Set.Icc 0 1 := hγ.image_Icc_eq.symm ▸ hy
    exact hy'
  classical
  have heq : reparamInv γ N y =
      (if h : y ∈ Set.Icc 0 (N : ℝ) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t = y then h.2.choose
        else if y ≤ 0 then 0 else 1) := rfl
  rw [heq]
  split_ifs with h _ <;> first | exact h.2.choose_spec.2 | exact absurd ⟨hy, hex⟩ h

/-- Left-inverse identity $\gamma^{-1}(\gamma(t)) = t$ on $[0, 1]$. -/
lemma IsReparametrization.reparamInv_apply_self {γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    reparamInv γ N (γ t) = t := by
  have hy : γ t ∈ Set.Icc 0 (N : ℝ) := hγ.mem_Icc_of_mem_Icc ht
  exact hγ.strictMonoOn.injOn (hγ.reparamInv_mem_Icc hy) ht (hγ.apply_reparamInv hy)

/-- Characterization `t = reparamInv γ N y ↔ γ t = y` for $t \in [0, 1]$ and $y \in [0, N]$. -/
lemma IsReparametrization.eq_reparamInv_iff {γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) {t y : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 (N : ℝ)) :
    t = reparamInv γ N y ↔ γ t = y :=
  ⟨fun h ↦ h ▸ hγ.apply_reparamInv hy, fun h ↦ h ▸ (hγ.reparamInv_apply_self ht).symm⟩

/-- Endpoint evaluation `reparamInv γ N 0 = 0`. -/
lemma IsReparametrization.reparamInv_zero {γ : ℝ → ℝ} {N : ℕ} (hγ : IsReparametrization γ N) :
    reparamInv γ N 0 = 0 := by
  have h := hγ.reparamInv_apply_self (t := 0) ⟨le_rfl, zero_le_one⟩
  rwa [hγ.map_zero] at h

/-- Endpoint evaluation `reparamInv γ N (N : ℝ) = 1`. -/
lemma IsReparametrization.reparamInv_nat {γ : ℝ → ℝ} {N : ℕ} (hγ : IsReparametrization γ N) :
    reparamInv γ N (N : ℝ) = 1 := by
  have h := hγ.reparamInv_apply_self (t := 1) ⟨zero_le_one, le_rfl⟩
  rwa [hγ.map_one] at h

/-- Strict monotonicity of `reparamInv γ N` on $[0, N]$. -/
theorem IsReparametrization.strictMonoOn_reparamInv {γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) :
    StrictMonoOn (reparamInv γ N) (Set.Icc 0 (N : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hmono := hγ.strictMonoOn.monotoneOn (hγ.reparamInv_mem_Icc hy₂)
    (hγ.reparamInv_mem_Icc hy₁) hle
  rw [hγ.apply_reparamInv hy₂, hγ.apply_reparamInv hy₁] at hmono
  linarith

/-- Continuity of `reparamInv γ N` on $[0, N]$. -/
theorem IsReparametrization.continuousOn_reparamInv {γ : ℝ → ℝ} {N : ℕ}
    (hγ : IsReparametrization γ N) :
    ContinuousOn (reparamInv γ N) (Set.Icc 0 (N : ℝ)) := by
  rw [continuousOn_iff]
  intro y hy U hU hyU
  have hclosed : IsClosed ((Set.Icc (0 : ℝ) 1) \ U) :=
    isCompact_Icc.isClosed.sdiff hU
  have hcomp : IsCompact (γ '' ((Set.Icc (0 : ℝ) 1) \ U)) :=
    (isCompact_Icc.of_isClosed_subset hclosed Set.sdiff_subset).image_of_continuousOn
      (hγ.continuousOn.mono Set.sdiff_subset)
  refine ⟨(γ '' ((Set.Icc (0 : ℝ) 1) \ U))ᶜ, hcomp.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, ⟨htIcc, htU⟩, hγt⟩
    have heq : t = reparamInv γ N y := (hγ.eq_reparamInv_iff htIcc hy).mpr hγt
    exact htU (heq ▸ hyU)
  · rintro z ⟨hz_compl, hz_Icc⟩
    by_contra hzU
    exact hz_compl ⟨reparamInv γ N z, ⟨hγ.reparamInv_mem_Icc hz_Icc, hzU⟩,
      hγ.apply_reparamInv hz_Icc⟩

/-- Observed noisy signal $S(t) = f(\gamma(t)) + W(t)$. -/
@[nolint defsWithUnderscore]
def noisySignal (f γ W : ℝ → ℝ) (t : ℝ) : ℝ :=
  f (γ t) + W t

/-- Pointwise evaluation of `noisySignal`. -/
@[simp, grind =]
lemma noisySignal_apply (f γ W : ℝ → ℝ) (t : ℝ) :
    noisySignal f γ W t = f (γ t) + W t := by
  rfl

/-- Unapplied definitional equality for `noisySignal`. -/
lemma noisySignal_def (f γ W : ℝ → ℝ) :
    noisySignal f γ W = fun t ↦ f (γ t) + W t := by
  rfl

/-- With zero additive noise, `noisySignal f γ 0` reduces to $f \circ \gamma$. -/
@[simp]
lemma noisySignal_zero_right (f γ : ℝ → ℝ) :
    noisySignal f γ 0 = f ∘ γ := by
  ext t
  simp

/-- Difference between `noisySignal f γ W t` and the noiseless signal $f(\gamma(t))$. -/
lemma noisySignal_sub_comp_apply (f γ W : ℝ → ℝ) (t : ℝ) :
    noisySignal f γ W t - f (γ t) = W t := by
  simp [noisySignal]

/-- Predicate stating that $t : \mathrm{Fin}\,N \to \mathbb{R}$ is an odometric sequence in
$[0, 1]$ for $\gamma$, satisfying $\gamma(t_{i + 1}) - \gamma(t_i) = 1$ for all
$i + 1 < N$. -/
@[nolint defsWithUnderscore]
def IsOdometricSequence (γ : ℝ → ℝ) (N : ℕ) (t : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, t i ∈ Set.Icc 0 1) ∧
    ∀ (i : Fin N) (h : i.1 + 1 < N), γ (t ⟨i.1 + 1, h⟩) - γ (t i) = 1

/-- Unfolding characterization of `IsOdometricSequence`. -/
@[simp, grind =]
lemma isOdometricSequence_iff (γ : ℝ → ℝ) (N : ℕ) (t : Fin N → ℝ) :
    IsOdometricSequence γ N t ↔
      (∀ i : Fin N, t i ∈ Set.Icc 0 1) ∧
        ∀ (i : Fin N) (h : i.1 + 1 < N), γ (t ⟨i.1 + 1, h⟩) - γ (t i) = 1 := by
  rfl

/-- Every entry of an odometric sequence lies in $[0, 1]$. -/
lemma IsOdometricSequence.mem_Icc {γ : ℝ → ℝ} {N : ℕ} {t : Fin N → ℝ}
    (ht : IsOdometricSequence γ N t) (i : Fin N) :
    t i ∈ Set.Icc 0 1 :=
  ht.1 i

/-- Single-step unit increment $\gamma(t_{i+1}) - \gamma(t_i) = 1$ of an odometric sequence. -/
lemma IsOdometricSequence.step {γ : ℝ → ℝ} {N : ℕ} {t : Fin N → ℝ}
    (ht : IsOdometricSequence γ N t) (i : Fin N) (h : i.1 + 1 < N) :
    γ (t ⟨i.1 + 1, h⟩) - γ (t i) = 1 :=
  ht.2 i h

private lemma isOdometricSequence_add_nat {γ : ℝ → ℝ} {N : ℕ} {t : Fin N → ℝ}
    (ht : IsOdometricSequence γ N t) (i : Fin N) :
    ∀ (k : ℕ) (hk : i.1 + k < N), γ (t ⟨i.1 + k, hk⟩) = γ (t i) + (k : ℝ)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : i.1 + k < N := Nat.lt_of_succ_lt hk
    have hstep := ht.step ⟨i.1 + k, hk'⟩ hk
    have hind := isOdometricSequence_add_nat ht i k hk'
    have hidx : (⟨i.1 + k + 1, hk⟩ : Fin N) = ⟨i.1 + (k + 1), hk⟩ := by
      ext
      dsimp
      omega
    rw [← hidx]
    push_cast
    linarith

/-- Multi-step telescoping identity $\gamma(t_j) - \gamma(t_i) = j - i$ for an odometric
sequence. -/
theorem IsOdometricSequence.map_sub_map {γ : ℝ → ℝ} {N : ℕ} {t : Fin N → ℝ}
    (ht : IsOdometricSequence γ N t) (i j : Fin N) :
    γ (t j) - γ (t i) = (j.1 : ℝ) - (i.1 : ℝ) := by
  by_cases hij : i.1 ≤ j.1
  · have hj : j = ⟨i.1 + (j.1 - i.1), by omega⟩ := by
      ext
      dsimp
      omega
    have hadd := isOdometricSequence_add_nat ht i (j.1 - i.1) (by omega)
    have hcast : ((j.1 - i.1 : ℕ) : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := Nat.cast_sub hij
    have heq : γ (t j) = γ (t i) + ((j.1 - i.1 : ℕ) : ℝ) := by
      simpa [← hj] using hadd
    linarith
  · push Not at hij
    have hi : i = ⟨j.1 + (i.1 - j.1), by omega⟩ := by
      ext
      dsimp
      omega
    have hadd := isOdometricSequence_add_nat ht j (i.1 - j.1) (by omega)
    have hcast : ((i.1 - j.1 : ℕ) : ℝ) = (i.1 : ℝ) - (j.1 : ℝ) := Nat.cast_sub hij.le
    have heq : γ (t i) = γ (t j) + ((i.1 - j.1 : ℕ) : ℝ) := by
      simpa [← hi] using hadd
    linarith

/-- Any odometric sequence for a reparametrization $\gamma$ is strictly increasing. -/
theorem IsOdometricSequence.strictMono {γ : ℝ → ℝ} {N : ℕ} {t : Fin N → ℝ}
    (ht : IsOdometricSequence γ N t) (hγ : IsReparametrization γ N) :
    StrictMono t := by
  intro i j hij
  by_contra hle
  push Not at hle
  have hmono := hγ.strictMonoOn.monotoneOn (ht.mem_Icc j) (ht.mem_Icc i) hle
  have hsub := ht.map_sub_map i j
  have hij_cast : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
  linarith

/-- Empirical step estimator $\hat{\gamma}(s) = \sum_{i = 0}^{N - 1} \mathbf{1}_{t_i \le s}$
built from a sequence $t : \mathrm{Fin}\,N \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def odometricStepEstimator {N : ℕ} (t : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin N, if t i ≤ s then 1 else 0

/-- Pointwise evaluation of `odometricStepEstimator`. -/
@[simp, grind =]
lemma odometricStepEstimator_apply {N : ℕ} (t : Fin N → ℝ) (s : ℝ) :
    odometricStepEstimator t s = ∑ i : Fin N, if t i ≤ s then (1 : ℝ) else 0 := by
  rfl

/-- Unapplied definitional formula for `odometricStepEstimator`. -/
lemma odometricStepEstimator_def {N : ℕ} (t : Fin N → ℝ) :
    odometricStepEstimator t = fun s ↦ ∑ i : Fin N, if t i ≤ s then (1 : ℝ) else 0 := by
  rfl

/-- Monotonicity of `odometricStepEstimator t` with respect to the time parameter $s$. -/
lemma odometricStepEstimator_mono {N : ℕ} (t : Fin N → ℝ) :
    Monotone (odometricStepEstimator t) := by
  classical
  intro s₁ s₂ hs
  simp only [odometricStepEstimator_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.trans hs) h₂
  · norm_num
  · exact le_rfl

/-- Nonnegativity of `odometricStepEstimator t s`. -/
lemma odometricStepEstimator_nonneg {N : ℕ} (t : Fin N → ℝ) (s : ℝ) :
    0 ≤ odometricStepEstimator t s := by
  classical
  simp only [odometricStepEstimator_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> norm_num

/-- Upper bound `odometricStepEstimator t s ≤ N`. -/
lemma odometricStepEstimator_le_nat {N : ℕ} (t : Fin N → ℝ) (s : ℝ) :
    odometricStepEstimator t s ≤ (N : ℝ) := by
  classical
  simp only [odometricStepEstimator_apply]
  calc
    (∑ i : Fin N, if t i ≤ s then (1 : ℝ) else 0) ≤ ∑ _i : Fin N, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs <;> norm_num
    _ = (N : ℝ) := by simp

/-! ### Set GCD with empty-set convention and noiseless diagram multiplicity GCD -/

/-- Greatest common divisor of a set $A \subseteq \mathbb{N}$ with the convention
$\gcd(\emptyset) = 1$ (and value $1$ on infinite subsets). -/
@[nolint defsWithUnderscore]
noncomputable def natSetGcd (A : Set ℕ) : ℕ := by
  classical
  exact if h : A.Nonempty ∧ A.Finite then h.2.toFinset.gcd id else 1

/-- Evaluation of `natSetGcd` on a finite nonempty set as `Finset.gcd`. -/
lemma natSetGcd_eq_finset_gcd {A : Set ℕ} (hA : A.Nonempty) (hfin : A.Finite) :
    natSetGcd A = hfin.toFinset.gcd id := by
  classical
  change (if h : A.Nonempty ∧ A.Finite then h.2.toFinset.gcd id else 1) = hfin.toFinset.gcd id
  split_ifs with h
  · rfl
  · exact absurd ⟨hA, hfin⟩ h

/-- When $A$ is empty (not nonempty), `natSetGcd A = 1`. -/
lemma natSetGcd_of_not_nonempty {A : Set ℕ} (hA : ¬ A.Nonempty) :
    natSetGcd A = 1 := by
  classical
  change (if h : A.Nonempty ∧ A.Finite then h.2.toFinset.gcd id else 1) = 1
  exact dite_eq_right_iff.mpr fun h ↦ absurd h.1 hA

/-- Empty-set convention `natSetGcd ∅ = 1`. -/
@[simp]
lemma natSetGcd_empty : natSetGcd ∅ = 1 :=
  natSetGcd_of_not_nonempty Set.not_nonempty_empty

/-- Singleton evaluation `natSetGcd {n} = n`. -/
@[simp]
lemma natSetGcd_singleton (n : ℕ) : natSetGcd {n} = n := by
  rw [natSetGcd_eq_finset_gcd (Set.singleton_nonempty n) (Set.finite_singleton n)]
  simp

/-- `natSetGcd A` divides every element of $A$. -/
lemma natSetGcd_dvd {A : Set ℕ} {a : ℕ} (ha : a ∈ A) :
    natSetGcd A ∣ a := by
  by_cases hfin : A.Finite
  · rw [natSetGcd_eq_finset_gcd ⟨a, ha⟩ hfin]
    exact Finset.gcd_dvd (f := id) (hfin.mem_toFinset.mpr ha)
  · classical
    have heq : natSetGcd A = 1 := by
      change (if h : A.Nonempty ∧ A.Finite then h.2.toFinset.gcd id else 1) = 1
      exact dite_eq_right_iff.mpr fun h ↦ absurd h.2 hfin
    rw [heq]
    exact one_dvd a

/-- Universal property of `natSetGcd` on finite nonempty sets: if $k$ divides every element of
$A$, then $k$ divides `natSetGcd A`. -/
lemma dvd_natSetGcd {A : Set ℕ} (hA : A.Nonempty) (hfin : A.Finite) {k : ℕ}
    (hk : ∀ a ∈ A, k ∣ a) :
    k ∣ natSetGcd A := by
  rw [natSetGcd_eq_finset_gcd hA hfin]
  exact Finset.dvd_gcd fun a ha ↦ hk a (hfin.mem_toFinset.mp ha)

/-- Positivity of `natSetGcd A` whenever every element of $A$ is positive. -/
lemma natSetGcd_pos {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a) :
    0 < natSetGcd A := by
  by_cases h : A.Nonempty ∧ A.Finite
  · rcases h.1 with ⟨a, ha⟩
    exact Nat.pos_of_dvd_of_pos (natSetGcd_dvd ha) (hpos a ha)
  · classical
    have heq : natSetGcd A = 1 := by
      change (if h' : A.Nonempty ∧ A.Finite then h'.2.toFinset.gcd id else 1) = 1
      exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h
    omega

/-- Mutual divisibility criterion for equality of `natSetGcd` on two finite nonempty sets. -/
lemma natSetGcd_eq_of_dvd_symm {A B : Set ℕ}
    (hA : A.Nonempty) (hAfin : A.Finite) (hB : B.Nonempty) (hBfin : B.Finite)
    (hAB : ∀ b ∈ B, natSetGcd A ∣ b) (hBA : ∀ a ∈ A, natSetGcd B ∣ a) :
    natSetGcd A = natSetGcd B :=
  Nat.dvd_antisymm (dvd_natSetGcd hB hBfin hAB) (dvd_natSetGcd hA hAfin hBA)

/-- Nonnegative-integer homogeneity of `natSetGcd` on finite nonempty sets:
$\gcd(N \cdot A) = N \cdot \gcd(A)$. -/
theorem natSetGcd_image_mul {A : Set ℕ} (hA : A.Nonempty) (hfin : A.Finite) (N : ℕ) :
    natSetGcd ((fun a ↦ N * a) '' A) = N * natSetGcd A := by
  apply Nat.dvd_antisymm
  · rcases eq_or_ne N 0 with rfl | hN
    · rcases hA with ⟨a, ha⟩
      have hdvd : natSetGcd ((fun x ↦ 0 * x) '' A) ∣ 0 :=
        natSetGcd_dvd ⟨a, ha, by simp⟩
      simpa only [zero_mul] using hdvd
    · have hN_dvd : N ∣ natSetGcd ((fun a ↦ N * a) '' A) := by
        refine dvd_natSetGcd (hA.image _) (hfin.image _) ?_
        rintro _ ⟨a, _, rfl⟩
        exact dvd_mul_right N a
      rcases hN_dvd with ⟨m, hm⟩
      rw [hm]
      refine Nat.mul_dvd_mul_left N (dvd_natSetGcd hA hfin fun a ha ↦ ?_)
      have hdvd : N * m ∣ N * a := hm ▸ natSetGcd_dvd ⟨a, ha, rfl⟩
      exact (mul_dvd_mul_iff_left hN).mp hdvd
  · refine dvd_natSetGcd (hA.image _) (hfin.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Nat.mul_dvd_mul_left N (natSetGcd_dvd ha)

/-- Noiseless multiplicity-GCD estimator
$N(D) = \gcd\{\langle p \rangle_D \mid p \in \mathrm{supp}(D)\}$ of a persistence diagram $D$,
taking value $1$ when $D = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def diagramGcd (D : LocallyFiniteDiagram) : ℕ :=
  natSetGcd (D.mult '' D.supp)

/-- Definitional formula for `diagramGcd`. -/
lemma diagramGcd_def (D : LocallyFiniteDiagram) :
    diagramGcd D = natSetGcd (D.mult '' D.supp) := by
  rfl

/-- On a diagram with empty support, `diagramGcd D = 1`. -/
lemma diagramGcd_of_supp_eq_empty {D : LocallyFiniteDiagram} (h : D.supp = ∅) :
    diagramGcd D = 1 := by
  simp [diagramGcd, h]

/-- Evaluation of `diagramGcd` on the zero persistence diagram. -/
@[simp]
lemma diagramGcd_zero : diagramGcd 0 = 1 := by
  simp [diagramGcd]

/-- `diagramGcd D` is strictly positive for every persistence diagram $D$. -/
lemma diagramGcd_pos (D : LocallyFiniteDiagram) : 0 < diagramGcd D := by
  apply natSetGcd_pos
  rintro _ ⟨p, hp, rfl⟩
  exact hp

/-- `diagramGcd D` divides the multiplicity of every point $p \in \mathbb{R}^2$ in $D$. -/
lemma diagramGcd_dvd_mult (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    diagramGcd D ∣ D.mult p := by
  by_cases hp : p ∈ D.supp
  · exact natSetGcd_dvd ⟨p, hp, rfl⟩
  · simp only [LocallyFiniteDiagram.mem_supp_iff, not_lt, Nat.le_zero] at hp
    rw [hp]
    exact dvd_zero _

/-- Universal property of `diagramGcd D` when `D.supp` is nonempty and finite. -/
lemma dvd_diagramGcd {D : LocallyFiniteDiagram} (hne : D.supp.Nonempty) (hfin : D.supp.Finite)
    {k : ℕ} (hk : ∀ p ∈ D.supp, k ∣ D.mult p) :
    k ∣ diagramGcd D := by
  refine dvd_natSetGcd (hne.image _) (hfin.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hk p hp

/-- Homogeneity of `diagramGcd` under positive natural-number scalar multiplication on nonempty
finite persistence diagrams: `diagramGcd (N • D) = N * diagramGcd D`. -/
theorem diagramGcd_smul_nat {N : ℕ} (hN : 0 < N) {D : LocallyFiniteDiagram}
    (hne : D.supp.Nonempty) (hfin : D.supp.Finite) :
    diagramGcd (N • D) = N * diagramGcd D := by
  have himg : (N • D).mult '' (N • D).supp = (fun a ↦ N * a) '' (D.mult '' D.supp) := by
    rw [LocallyFiniteDiagram.supp_smul_nat hN.ne' D]
    ext m
    simp only [Set.mem_image, LocallyFiniteDiagram.smul_nat_mult]
    exact ⟨fun ⟨p, hp, hm⟩ ↦ ⟨D.mult p, ⟨p, hp, rfl⟩, hm⟩,
      fun ⟨_, ⟨p, hp, rfl⟩, hm⟩ ↦ ⟨p, hp, hm⟩⟩
  rw [diagramGcd_def, himg, natSetGcd_image_mul (hne.image _) (hfin.image _) N, ← diagramGcd_def]

/-! ### Persistence-diagram separation and distance to degenerate diagrams -/

/-- Set of pairwise off-diagonal $L^\infty$ distances and $L^\infty$ distances to the diagonal
among all points in the support of a persistence diagram $D$. -/
@[nolint defsWithUnderscore]
def diagramSepSet (D : LocallyFiniteDiagram) : Set ℝ :=
  {r | ∃ p ∈ D.supp, ∃ q ∈ D.supp, p ≠ q ∧ r = dist p q} ∪
    {r | ∃ p ∈ D.supp, r = dist p (diagonalProj p)}

/-- Definitional formula for `diagramSepSet`. -/
lemma diagramSepSet_def (D : LocallyFiniteDiagram) :
    diagramSepSet D =
      {r | ∃ p ∈ D.supp, ∃ q ∈ D.supp, p ≠ q ∧ r = dist p q} ∪
        {r | ∃ p ∈ D.supp, r = dist p (diagonalProj p)} := by
  rfl

/-- Membership characterization for `diagramSepSet D`. -/
@[simp, grind =]
lemma mem_diagramSepSet_iff (D : LocallyFiniteDiagram) (r : ℝ) :
    r ∈ diagramSepSet D ↔
      (∃ p ∈ D.supp, ∃ q ∈ D.supp, p ≠ q ∧ r = dist p q) ∨
        (∃ p ∈ D.supp, r = dist p (diagonalProj p)) := by
  rfl

private lemma diagramSepSet_elem_nonneg {D : LocallyFiniteDiagram} {r : ℝ}
    (hr : r ∈ diagramSepSet D) : 0 ≤ r := by
  rcases hr with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact dist_nonneg

/-- Separation constant $\delta(D) = \inf(\mathrm{diagramSepSet}(D))$ of a persistence diagram
$D$, measuring the minimum $L^\infty$ distance among distinct off-diagonal points and between
off-diagonal points and the diagonal $\Delta$. -/
@[nolint defsWithUnderscore]
noncomputable def diagramSeparation (D : LocallyFiniteDiagram) : ℝ :=
  sInf (diagramSepSet D)

/-- Definitional formula for `diagramSeparation`. -/
lemma diagramSeparation_def (D : LocallyFiniteDiagram) :
    diagramSeparation D = sInf (diagramSepSet D) := by
  rfl

/-- The separation set of any persistence diagram is bounded below by $0$. -/
lemma bddBelow_diagramSepSet (D : LocallyFiniteDiagram) : BddBelow (diagramSepSet D) :=
  ⟨0, fun _ hr ↦ diagramSepSet_elem_nonneg hr⟩

/-- On the zero persistence diagram, `diagramSeparation 0 = 0`. -/
@[simp]
lemma diagramSeparation_zero : diagramSeparation 0 = 0 := by
  simp [diagramSeparation, diagramSepSet]

/-- Nonnegativity of `diagramSeparation D` for every persistence diagram $D$. -/
lemma diagramSeparation_nonneg (D : LocallyFiniteDiagram) : 0 ≤ diagramSeparation D :=
  Real.sInf_nonneg fun _ hr ↦ diagramSepSet_elem_nonneg hr

/-- Every point $p \in \mathrm{supp}(D)$ lies at $L^\infty$ distance at least
`diagramSeparation D` from the diagonal projection `diagonalProj p`. -/
lemma le_dist_diagonalProj_of_mem_supp {D : LocallyFiniteDiagram} {p : ℝ × ℝ} (hp : p ∈ D.supp) :
    diagramSeparation D ≤ dist p (diagonalProj p) :=
  csInf_le (bddBelow_diagramSepSet D) (Or.inr ⟨p, hp, rfl⟩)

/-- Every point $p \in \mathrm{supp}(D)$ has persistence $p_2 - p_1 \ge 2 \cdot \delta(D)$. -/
lemma two_mul_diagramSeparation_le_pers_of_mem_supp {D : LocallyFiniteDiagram} {p : ℝ × ℝ}
    (hp : p ∈ D.supp) :
    2 * diagramSeparation D ≤ p.2 - p.1 := by
  have hle := le_dist_diagonalProj_of_mem_supp hp
  rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr (D.lt_of_mem_supp hp))] at hle
  linarith

/-- Distinct points $p, q \in \mathrm{supp}(D)$ lie at $L^\infty$ distance at least
`diagramSeparation D` from one another. -/
lemma le_dist_of_mem_supp_ne {D : LocallyFiniteDiagram} {p q : ℝ × ℝ}
    (hp : p ∈ D.supp) (hq : q ∈ D.supp) (hne : p ≠ q) :
    diagramSeparation D ≤ dist p q :=
  csInf_le (bddBelow_diagramSepSet D) (Or.inl ⟨p, hp, q, hq, hne, rfl⟩)

/-- Lower-bound characterization of `δ ≤ diagramSeparation D` when `D.supp` is nonempty. -/
lemma le_diagramSeparation_iff {D : LocallyFiniteDiagram} (hne : D.supp.Nonempty) (δ : ℝ) :
    δ ≤ diagramSeparation D ↔
      (∀ p ∈ D.supp, ∀ q ∈ D.supp, p ≠ q → δ ≤ dist p q) ∧
        (∀ p ∈ D.supp, δ ≤ dist p (diagonalProj p)) := by
  rcases hne with ⟨p₀, hp₀⟩
  have hset_ne : (diagramSepSet D).Nonempty := ⟨dist p₀ (diagonalProj p₀), Or.inr ⟨p₀, hp₀, rfl⟩⟩
  rw [diagramSeparation_def, le_csInf_iff (bddBelow_diagramSepSet D) hset_ne]
  constructor
  · intro h
    exact ⟨fun p hp q hq hne' ↦ h _ (Or.inl ⟨p, hp, q, hq, hne', rfl⟩),
      fun p hp ↦ h _ (Or.inr ⟨p, hp, rfl⟩)⟩
  · rintro ⟨hpair, hdiag⟩ r (⟨p, hp, q, hq, hne', rfl⟩ | ⟨p, hp, rfl⟩)
    · exact hpair p hp q hq hne'
    · exact hdiag p hp

/-- Positive separation forces `D.supp` to be nonempty. -/
lemma supp_nonempty_of_diagramSeparation_pos {D : LocallyFiniteDiagram}
    (hpos : 0 < diagramSeparation D) :
    D.supp.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hzero : diagramSeparation D = 0 := by
    simp [diagramSeparation, diagramSepSet, hempty]
  linarith

/-- Positive separation forces `D.supp` to be finite. -/
lemma supp_finite_of_diagramSeparation_pos {D : LocallyFiniteDiagram}
    (hpos : 0 < diagramSeparation D) :
    D.supp.Finite := by
  refine (D.finite_supp_dist_diagonalProj_gt (diagramSeparation D / 2) (by linarith)).subset ?_
  intro p hp
  exact ⟨hp, by linarith [le_dist_diagonalProj_of_mem_supp hp]⟩

/-- Every finite nonempty persistence diagram has strictly positive separation. -/
theorem diagramSeparation_pos_of_finite_nonempty {D : LocallyFiniteDiagram}
    (hfin : D.supp.Finite) (hne : D.supp.Nonempty) :
    0 < diagramSeparation D := by
  rcases hne with ⟨p₀, hp₀⟩
  have hset_ne : (diagramSepSet D).Nonempty := ⟨dist p₀ (diagonalProj p₀), Or.inr ⟨p₀, hp₀, rfl⟩⟩
  have hset_fin : (diagramSepSet D).Finite := by
    refine (((hfin.prod hfin).image fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ dist pq.1 pq.2).union
      (hfin.image fun p ↦ dist p (diagonalProj p))).subset ?_
    rintro r (⟨p, hp, q, hq, _, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨(p, q), ⟨hp, hq⟩, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  have hmem : diagramSeparation D ∈ diagramSepSet D :=
    hset_fin.isClosed.csInf_mem hset_ne (bddBelow_diagramSepSet D)
  rcases hmem with ⟨p, _, q, _, hne', hr⟩ | ⟨p, hp, hr⟩
  · rw [hr]
    exact dist_pos.mpr hne'
  · rw [hr, dist_diagonalProj, abs_of_pos (sub_pos.mpr (D.lt_of_mem_supp hp))]
    linarith [D.lt_of_mem_supp hp]

/-- Equivalence between positive separation and finite nonempty off-diagonal support. -/
theorem diagramSeparation_pos_iff {D : LocallyFiniteDiagram} :
    0 < diagramSeparation D ↔ D.supp.Finite ∧ D.supp.Nonempty :=
  ⟨fun h ↦ ⟨supp_finite_of_diagramSeparation_pos h, supp_nonempty_of_diagramSeparation_pos h⟩,
    fun ⟨hfin, hne⟩ ↦ diagramSeparation_pos_of_finite_nonempty hfin hne⟩

/-- Invariance of `diagramSeparation` under positive natural-number scalar multiplication. -/
@[simp]
theorem diagramSeparation_smul_nat {N : ℕ} (hN : 0 < N) (D : LocallyFiniteDiagram) :
    diagramSeparation (N • D) = diagramSeparation D := by
  simp [diagramSeparation, diagramSepSet, LocallyFiniteDiagram.supp_smul_nat hN.ne']

/-- **Bottleneck distance lower bound to degenerate persistence diagrams**: if $D_1$ is
non-degenerate (`diagramGcd D₁ = 1`) with separation $\delta(D_1) > 0$, and $D_2$ is degenerate
with `2 ≤ diagramGcd D₂`, then any bottleneck $\varepsilon$-matching between $D_1$ and $D_2$
satisfies $\delta(D_1) / 2 \le \varepsilon$. -/
theorem half_diagramSeparation_le_of_isBottleneckMatched {D₁ D₂ : LocallyFiniteDiagram} {ε : ℝ}
    (h₁ : diagramGcd D₁ = 1) (hsep : 0 < diagramSeparation D₁) (h₂ : 2 ≤ diagramGcd D₂)
    (hm : IsBottleneckMatched D₁ D₂ ε) :
    diagramSeparation D₁ / 2 ≤ ε := by
  have hne₁ : D₁.supp.Nonempty := supp_nonempty_of_diagramSeparation_pos hsep
  have hfin₁ : D₁.supp.Finite := supp_finite_of_diagramSeparation_pos hsep
  have hex : ∃ p₀ ∈ D₁.supp, ¬ diagramGcd D₂ ∣ D₁.mult p₀ := by
    by_contra h_all
    push Not at h_all
    have hdvd : diagramGcd D₂ ∣ diagramGcd D₁ := dvd_diagramGcd hne₁ hfin₁ h_all
    rw [h₁, Nat.dvd_one] at hdvd
    omega
  rcases hex with ⟨p₀, hp₀, hndvd⟩
  exact le_of_not_dvd_mult (fun q _ ↦ diagramGcd_dvd_mult D₂ q) hp₀ hndvd hsep
    (fun _ hp ↦ le_dist_diagonalProj_of_mem_supp hp)
    (fun _ hp _ hq hne ↦ le_dist_of_mem_supp_ne hp hq hne) ε hm

/-! ### Thickened diagonal, closed-ball multiplicity, and noisy multiplicity-GCD stability -/

/-- Membership in the $\tau$-thickened diagonal
$\Delta_\tau = \{(b, d) \in \mathbb{R}^2 \mid d - b \le 2\tau\}$. -/
@[nolint defsWithUnderscore]
def inThickenedDiag (τ : ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 - p.1 ≤ 2 * τ

/-- Unfolding characterization of `inThickenedDiag`. -/
@[simp, grind =]
lemma inThickenedDiag_iff (τ : ℝ) (p : ℝ × ℝ) :
    inThickenedDiag τ p ↔ p.2 - p.1 ≤ 2 * τ := by
  rfl

/-- Negated characterization of `inThickenedDiag`. -/
lemma not_inThickenedDiag_iff (τ : ℝ) (p : ℝ × ℝ) :
    ¬ inThickenedDiag τ p ↔ 2 * τ < p.2 - p.1 := by
  rw [inThickenedDiag_iff, not_le]

/-- Above the diagonal ($p_1 \le p_2$), `inThickenedDiag τ p` is equivalent to
$\|p - \mathrm{diagonalProj}(p)\|_\infty \le \tau$. -/
lemma inThickenedDiag_iff_dist_diagonalProj_le {τ : ℝ} {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    inThickenedDiag τ p ↔ dist p (diagonalProj p) ≤ τ := by
  rw [inThickenedDiag_iff, dist_diagonalProj, abs_of_nonneg (sub_nonneg.mpr hp)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For any point $p \in \mathrm{supp}(D)$, `inThickenedDiag τ p` holds if and only if $p$ lies
within $L^\infty$ distance $\tau$ of some point on the diagonal $\Delta$. -/
lemma exists_mem_diagonal_dist_le_iff_inThickenedDiag {D : LocallyFiniteDiagram} {τ : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ D.supp) :
    (∃ z ∈ Set.diagonal ℝ, dist p z ≤ τ) ↔ inThickenedDiag τ p := by
  rw [inThickenedDiag_iff_dist_diagonalProj_le (D.lt_of_mem_supp hp).le]
  exact ⟨fun ⟨z, hz, hdz⟩ ↦ (dist_diagonalProj_le_of_mem_diagonal p hz).trans hdz,
    fun h ↦ ⟨diagonalProj p, diagonalProj_mem_diagonal p, h⟩⟩

/-- Closed $L^\infty$-ball multiplicity $\langle p \rangle_{D, \tau} = \mu_D(B_\infty(p, \tau))$,
defined as the slot count of $D$ in the closed $L^\infty$-ball of radius $\tau$ around $p$. -/
@[nolint defsWithUnderscore]
noncomputable def ballMult (D : LocallyFiniteDiagram) (p : ℝ × ℝ) (τ : ℝ) : ℕ :=
  Nat.card {s : D.Slot // dist (D.point s) p ≤ τ}

/-- Definitional slot-count formula for `ballMult`. -/
lemma ballMult_def (D : LocallyFiniteDiagram) (p : ℝ × ℝ) (τ : ℝ) :
    ballMult D p τ = Nat.card {s : D.Slot // dist (D.point s) p ≤ τ} := by
  rfl

/-- At radius $\tau = 0$, `ballMult D p 0` equals the exact point multiplicity `D.mult p`. -/
@[simp]
lemma ballMult_zero (D : LocallyFiniteDiagram) (p : ℝ × ℝ) :
    ballMult D p 0 = D.mult p := by
  have e : {s : D.Slot // dist (D.point s) p ≤ 0} ≃ {s : D.Slot // D.point s = p} :=
    Equiv.subtypeEquivRight fun _ ↦ dist_le_zero
  rw [ballMult_def, Nat.card_congr e, Nat.card_eq_fintype_card, D.card_fiberSlot p]

/-- On the zero persistence diagram, `ballMult 0 p τ = 0`. -/
@[simp]
lemma ballMult_zero_diagram (p : ℝ × ℝ) (τ : ℝ) :
    ballMult 0 p τ = 0 := by
  let e : {s : (0 : LocallyFiniteDiagram).Slot //
      dist ((0 : LocallyFiniteDiagram).point s) p ≤ τ} ≃ Fin 0 :=
    { toFun := fun s ↦ Fin.elim0 s.1.2
      invFun := Fin.elim0
      left_inv := fun s ↦ Fin.elim0 s.1.2
      right_inv := fun i ↦ Fin.elim0 i }
  rw [ballMult_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- When $2\tau < p_2 - p_1$, only finitely many points in `D.supp` lie within $L^\infty$ distance
$\tau$ of $p$. -/
lemma finite_supp_closedBall_of_lt_pers (D : LocallyFiniteDiagram) {p : ℝ × ℝ} {τ : ℝ}
    (h : 2 * τ < p.2 - p.1) :
    {q ∈ D.supp | dist q p ≤ τ}.Finite := by
  refine (D.finite_supp_pers_gt ((p.2 - p.1 - 2 * τ) / 2) (by linarith)).subset fun q ⟨hq, hd⟩ ↦ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  have h1 : |q.1 - p.1| ≤ τ := (le_max_left _ _).trans hd
  have h2 : |q.2 - p.2| ≤ τ := (le_max_right _ _).trans hd
  rw [abs_le] at h1 h2
  exact ⟨hq, by linarith⟩

/-- Evaluation of `ballMult D p τ` as a finite multiplicity sum whenever $2\tau < p_2 - p_1$ and
`S` contains `{q ∈ D.supp | dist q p ≤ τ}`. -/
lemma ballMult_eq_sum_of_subset {D : LocallyFiniteDiagram} {p : ℝ × ℝ} {τ : ℝ}
    (h : 2 * τ < p.2 - p.1) {S : Finset (ℝ × ℝ)}
    (hS : {q ∈ D.supp | dist q p ≤ τ} ⊆ S) :
    ballMult D p τ = ∑ q ∈ S, if dist q p ≤ τ then D.mult q else 0 := by
  classical
  have hfin := finite_supp_closedBall_of_lt_pers D h
  let e : {s : D.Slot // dist (D.point s) p ≤ τ} ≃ Σ q : hfin.toFinset, Fin (D.mult q.1) :=
    { toFun := fun s ↦ ⟨⟨s.1.1, hfin.mem_toFinset.mpr ⟨Fin.pos s.1.2, s.2⟩⟩, s.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, (hfin.mem_toFinset.mp x.1.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [ballMult_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_coe_sort]
  rw [← Finset.sum_subset (s₁ := hfin.toFinset) (s₂ := S)]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd (hfin.mem_toFinset.mp hq).2 hnot).symm
  · intro q hq
    exact hS (hfin.mem_toFinset.mp hq)
  · intro q _ hqnot
    by_cases hd : dist q p ≤ τ
    · by_cases hpos : 0 < D.mult q
      · exact absurd (hfin.mem_toFinset.mpr ⟨hpos, hd⟩) hqnot
      · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hd hnot]
        omega
    · exact ite_eq_right_iff.mpr fun hd' ↦ absurd hd' hd

/-- For $p \in \mathrm{supp}(D_0)$ and $0 \le r < \delta(D_0)$, the closed ball $B_\infty(p, r)$
isolates $p$, so `ballMult D₀ p r = D₀.mult p`. -/
theorem ballMult_eq_mult_of_lt_diagramSeparation {D₀ : LocallyFiniteDiagram} {p : ℝ × ℝ}
    (hp : p ∈ D₀.supp) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < diagramSeparation D₀) :
    ballMult D₀ p r = D₀.mult p := by
  have e : {s : D₀.Slot // dist (D₀.point s) p ≤ r} ≃ {s : D₀.Slot // D₀.point s = p} :=
    Equiv.subtypeEquivRight fun s ↦
      ⟨fun hd ↦ by
        by_contra hne
        exact not_lt_of_ge (le_dist_of_mem_supp_ne (D₀.point_mem_supp s) hp hne)
          (lt_of_le_of_lt hd hr),
       fun heq ↦ by rw [heq, dist_self]; exact hr₀⟩
  rw [ballMult_def, Nat.card_congr e, Nat.card_eq_fintype_card, D₀.card_fiberSlot p]

/-- **Closed-ball multiplicity stability under bottleneck matching**: if
$\delta \le \delta(D_0)$, $0 < \tau$, $2\varepsilon \le \tau$, $\tau \le \delta / 3$, and $D_0, D$
are bottleneck $\varepsilon$-matched, then for every $p \in \mathrm{supp}(D_0)$ and every
$q \in \mathbb{R}^2$ with $\|q - p\|_\infty \le \varepsilon$, both
`ballMult D₀ p τ = D₀.mult p` and `ballMult D q τ = ballMult D₀ p τ` hold. -/
theorem ballMult_eq_of_isBottleneckMatched {D₀ D : LocallyFiniteDiagram} {δ ε τ : ℝ}
    (hδ_le : δ ≤ diagramSeparation D₀) (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3)
    (hm : IsBottleneckMatched D₀ D ε) {p q : ℝ × ℝ} (hp : p ∈ D₀.supp) (hqp : dist q p ≤ ε) :
    ballMult D₀ p τ = D₀.mult p ∧ ballMult D q τ = ballMult D₀ p τ := by
  classical
  have hself : ballMult D₀ p τ = D₀.mult p :=
    ballMult_eq_mult_of_lt_diagramSeparation hp hτ_pos.le (by linarith)
  refine ⟨hself, ?_⟩
  rcases hm with ⟨_, m, hpair, hleft, hright⟩
  have hfwd : ∀ s : {s : D₀.Slot // D₀.point s = p},
      ∃ t : {t : D.Slot // dist (D.point t) q ≤ τ}, m s.1 = some t.1 := by
    rintro ⟨s, hs⟩
    rcases hms : m s with _ | t
    · have hdiag := hleft s hms
      have hsep_p := le_dist_diagonalProj_of_mem_supp hp
      rw [hs] at hdiag
      linarith
    · have hd := hpair s t hms
      rw [hs, dist_comm p (D.point t)] at hd
      have hpq : dist p q = dist q p := dist_comm p q
      have htq : dist (D.point t) q ≤ τ := by
        linarith [dist_triangle (D.point t) p q]
      exact ⟨⟨t, htq⟩, rfl⟩
  have hbwd : ∀ t : {t : D.Slot // dist (D.point t) q ≤ τ},
      ∃ s : {s : D₀.Slot // D₀.point s = p}, m.symm t.1 = some s.1 := by
    rintro ⟨t, htq⟩
    have htp : dist (D.point t) p ≤ τ + ε := by
      linarith [dist_triangle (D.point t) q p]
    rcases hmt : m.symm t with _ | s
    · have hdiag := hright t hmt
      have hsep_p := le_dist_diagonalProj_of_mem_supp hp
      have hproj := dist_diagonalProj_le_of_mem_diagonal p
        (diagonalProj_mem_diagonal (D.point t))
      have htri := dist_triangle p (D.point t) (diagonalProj (D.point t))
      rw [dist_comm p (D.point t)] at htri
      linarith
    · have hd := hpair s t ((m.eq_some_iff (a := s) (b := t)).mp hmt)
      have hsp_dist : dist (D₀.point s) p ≤ τ + 2 * ε := by
        linarith [dist_triangle (D₀.point s) (D.point t) p]
      have hsp : D₀.point s = p := by
        by_contra hne
        have hsep_s := le_dist_of_mem_supp_ne (D₀.point_mem_supp s) hp hne
        linarith
      exact ⟨⟨s, hsp⟩, rfl⟩
  choose f hf using hfwd
  choose g hg using hbwd
  have e : {s : D₀.Slot // D₀.point s = p} ≃ {t : D.Slot // dist (D.point t) q ≤ τ} :=
    { toFun := f
      invFun := g
      left_inv := fun s ↦ Subtype.ext (Option.some.inj ((hg (f s)).symm.trans
        ((m.eq_some_iff (a := s.1) (b := (f s).1)).mpr (hf s))))
      right_inv := fun t ↦ Subtype.ext (Option.some.inj ((hf (g t)).symm.trans
        ((m.eq_some_iff (a := (g t).1) (b := t.1)).mp (hg t)))) }
  rw [hself, ballMult_def, Nat.card_congr e.symm, Nat.card_eq_fintype_card, D₀.card_fiberSlot p]

/-- Noisy multiplicity-GCD estimator
$\hat{N}(D, \tau) =
\gcd\{\langle p \rangle_{D, \tau} \mid p \in \mathrm{supp}(D) \setminus \Delta_\tau\}$
with the empty-set convention $\gcd(\emptyset) = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def noisyDiagramGcd (D : LocallyFiniteDiagram) (τ : ℝ) : ℕ :=
  natSetGcd ((fun p ↦ ballMult D p τ) '' {p ∈ D.supp | ¬ inThickenedDiag τ p})

/-- Definitional formula for `noisyDiagramGcd`. -/
lemma noisyDiagramGcd_def (D : LocallyFiniteDiagram) (τ : ℝ) :
    noisyDiagramGcd D τ =
      natSetGcd ((fun p ↦ ballMult D p τ) '' {p ∈ D.supp | ¬ inThickenedDiag τ p}) := by
  rfl

/-- At threshold $\tau = 0$, `noisyDiagramGcd D 0` coincides with `diagramGcd D`. -/
@[simp]
theorem noisyDiagramGcd_zero (D : LocallyFiniteDiagram) :
    noisyDiagramGcd D 0 = diagramGcd D := by
  have hset : {p ∈ D.supp | ¬ inThickenedDiag 0 p} = D.supp := by
    ext p
    simp only [Set.mem_ofPred_eq, not_inThickenedDiag_iff, mul_zero, sub_pos, and_iff_left_iff_imp]
    exact D.lt_of_mem_supp
  rw [noisyDiagramGcd_def, hset, diagramGcd_def]
  congr 1
  ext m
  simp [ballMult_zero]

/-- When all points of `D.supp` lie in $\Delta_\tau$, `noisyDiagramGcd D τ = 1`. -/
lemma noisyDiagramGcd_eq_one_of_forall_inThickenedDiag {D : LocallyFiniteDiagram} {τ : ℝ}
    (h : ∀ p ∈ D.supp, inThickenedDiag τ p) :
    noisyDiagramGcd D τ = 1 := by
  have hempty : {p ∈ D.supp | ¬ inThickenedDiag τ p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact h p
  rw [noisyDiagramGcd_def, hempty]
  simp

/-- On the zero persistence diagram, `noisyDiagramGcd 0 τ = 1`. -/
@[simp]
lemma noisyDiagramGcd_zero_diagram (τ : ℝ) : noisyDiagramGcd 0 τ = 1 :=
  noisyDiagramGcd_eq_one_of_forall_inThickenedDiag fun _ hp ↦ by simp at hp

private lemma exists_supp_dist_le_of_not_inThickenedDiag {D₀ D : LocallyFiniteDiagram} {ε τ : ℝ}
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hm : IsBottleneckMatched D₀ D ε)
    {q : ℝ × ℝ} (hq : q ∈ D.supp) (hnot : ¬ inThickenedDiag τ q) :
    ∃ p ∈ D₀.supp, dist q p ≤ ε := by
  rcases hm with ⟨_, m, hpair, _, hright⟩
  let t : D.Slot := ⟨q, ⟨0, hq⟩⟩
  rcases hmt : m.symm t with _ | s
  · have hdiag := hright t hmt
    have ht_pt : D.point t = q := rfl
    rw [ht_pt, dist_diagonalProj, abs_of_pos (sub_pos.mpr (D.lt_of_mem_supp hq))] at hdiag
    rw [not_inThickenedDiag_iff] at hnot
    linarith
  · refine ⟨D₀.point s, D₀.point_mem_supp s, ?_⟩
    have hd := hpair s t ((m.eq_some_iff (a := s) (b := t)).mp hmt)
    have ht_pt : D.point t = q := rfl
    rw [ht_pt, dist_comm (D₀.point s) q] at hd
    exact hd

private lemma exists_not_inThickenedDiag_dist_le_of_mem_supp {D₀ D : LocallyFiniteDiagram}
    {δ ε τ : ℝ} (hδ_le : δ ≤ diagramSeparation D₀) (hτ_pos : 0 < τ)
    (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) (hm : IsBottleneckMatched D₀ D ε)
    {p : ℝ × ℝ} (hp : p ∈ D₀.supp) :
    ∃ q ∈ D.supp, ¬ inThickenedDiag τ q ∧ dist q p ≤ ε := by
  rcases hm with ⟨_, m, hpair, hleft, _⟩
  let s : D₀.Slot := ⟨p, ⟨0, hp⟩⟩
  have hs_pt : D₀.point s = p := rfl
  rcases hms : m s with _ | t
  · have hdiag := hleft s hms
    have hsep_p := le_dist_diagonalProj_of_mem_supp hp
    rw [hs_pt] at hdiag
    linarith
  · refine ⟨D.point t, D.point_mem_supp t, ?_, ?_⟩
    · rw [not_inThickenedDiag_iff]
      have hd := hpair s t hms
      rw [hs_pt, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
      have hd1 : |p.1 - (D.point t).1| ≤ ε := (le_max_left _ _).trans hd
      have hd2 : |p.2 - (D.point t).2| ≤ ε := (le_max_right _ _).trans hd
      rw [abs_le] at hd1 hd2
      have hpers_p := two_mul_diagramSeparation_le_pers_of_mem_supp hp
      linarith
    · have hd := hpair s t hms
      rwa [hs_pt, dist_comm p (D.point t)] at hd

/-- **Stability of the noisy multiplicity-GCD estimator under bottleneck matching**: if
$\delta \le \delta(D_0)$, $0 < \tau$, $2\varepsilon \le \tau$, $\tau \le \delta / 3$, and $D_0, D$
are bottleneck $\varepsilon$-matched, then `noisyDiagramGcd D τ = diagramGcd D₀`. -/
theorem noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched {D₀ D : LocallyFiniteDiagram}
    {δ ε τ : ℝ} (hδ_le : δ ≤ diagramSeparation D₀) (hτ_pos : 0 < τ)
    (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) (hm : IsBottleneckMatched D₀ D ε) :
    noisyDiagramGcd D τ = diagramGcd D₀ := by
  have himg : (fun q ↦ ballMult D q τ) '' {q ∈ D.supp | ¬ inThickenedDiag τ q} =
      D₀.mult '' D₀.supp := by
    apply Set.Subset.antisymm
    · rintro _ ⟨q, ⟨hq, hnot⟩, rfl⟩
      obtain ⟨p, hp, hqp⟩ := exists_supp_dist_le_of_not_inThickenedDiag hτ_pos hετ hm hq hnot
      obtain ⟨hself, hball⟩ := ballMult_eq_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ hm hp hqp
      exact ⟨p, hp, (hball.trans hself).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hnot, hqp⟩ :=
        exists_not_inThickenedDiag_dist_le_of_mem_supp hδ_le hτ_pos hετ hτδ hm hp
      obtain ⟨hself, hball⟩ := ballMult_eq_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ hm hp hqp
      exact ⟨q, ⟨hq, hnot⟩, hball.trans hself⟩
  rw [noisyDiagramGcd_def, himg, ← diagramGcd_def]

/-! ### Single-linkage hierarchical clustering estimator at the diagram level -/

/-- Direct single-linkage $\tau$-step relation on $\mathrm{supp}(D)$: two off-diagonal support
points $x, y \in \mathrm{supp}(D)$ are linked in one step when $\|x - y\|_\infty \le \tau$. -/
@[nolint defsWithUnderscore]
def SingleLinkageStep (D : LocallyFiniteDiagram) (τ : ℝ) (x y : ℝ × ℝ) : Prop :=
  x ∈ D.supp ∧ y ∈ D.supp ∧ dist x y ≤ τ

/-- Unfolding characterization of `SingleLinkageStep`. -/
@[simp, grind =]
lemma singleLinkageStep_iff (D : LocallyFiniteDiagram) (τ : ℝ) (x y : ℝ × ℝ) :
    SingleLinkageStep D τ x y ↔ x ∈ D.supp ∧ y ∈ D.supp ∧ dist x y ≤ τ := by
  rfl

/-- Symmetry of `SingleLinkageStep`. -/
lemma SingleLinkageStep.symm {D : LocallyFiniteDiagram} {τ : ℝ} {x y : ℝ × ℝ}
    (h : SingleLinkageStep D τ x y) : SingleLinkageStep D τ y x :=
  ⟨h.2.1, h.1, dist_comm x y ▸ h.2.2⟩

/-- Off-diagonal single-linkage equivalence relation on $\mathrm{supp}(D)$ at scale $\tau$:
$p$ and $q$ lie in `D.supp` and are connected by a finite chain of `SingleLinkageStep D τ`
edges. -/
@[nolint defsWithUnderscore]
def SingleLinkageRel (D : LocallyFiniteDiagram) (τ : ℝ) (p q : ℝ × ℝ) : Prop :=
  p ∈ D.supp ∧ q ∈ D.supp ∧ Relation.ReflTransGen (SingleLinkageStep D τ) p q

/-- Unfolding characterization of `SingleLinkageRel`. -/
@[simp, grind =]
lemma singleLinkageRel_iff (D : LocallyFiniteDiagram) (τ : ℝ) (p q : ℝ × ℝ) :
    SingleLinkageRel D τ p q ↔
      p ∈ D.supp ∧ q ∈ D.supp ∧ Relation.ReflTransGen (SingleLinkageStep D τ) p q := by
  rfl

/-- Reflexivity of `SingleLinkageRel` on `D.supp`. -/
lemma SingleLinkageRel.refl_of_mem_supp {D : LocallyFiniteDiagram} {τ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ D.supp) : SingleLinkageRel D τ p p :=
  ⟨hp, hp, Relation.ReflTransGen.refl⟩

/-- Symmetry of `SingleLinkageRel`. -/
lemma SingleLinkageRel.symm {D : LocallyFiniteDiagram} {τ : ℝ} {p q : ℝ × ℝ}
    (h : SingleLinkageRel D τ p q) : SingleLinkageRel D τ q p := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hsymm : ∀ {a b : ℝ × ℝ},
      Relation.ReflTransGen (SingleLinkageStep D τ) a b →
        Relation.ReflTransGen (SingleLinkageStep D τ) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih
  exact hsymm h.2.2

/-- Transitivity of `SingleLinkageRel`. -/
lemma SingleLinkageRel.trans {D : LocallyFiniteDiagram} {τ : ℝ} {p q r : ℝ × ℝ}
    (hpq : SingleLinkageRel D τ p q) (hqr : SingleLinkageRel D τ q r) :
    SingleLinkageRel D τ p r :=
  ⟨hpq.1, hqr.2.1, hpq.2.2.trans hqr.2.2⟩

/-- Single-linkage off-diagonal cluster
$\{q \in \mathrm{supp}(D) \mid \mathrm{SingleLinkageRel}(D, \tau, p, q)\}$ generated by $p$ at
scale $\tau$. -/
@[nolint defsWithUnderscore]
def singleLinkageCluster (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q | SingleLinkageRel D τ p q}

/-- Definitional formula for `singleLinkageCluster`. -/
lemma singleLinkageCluster_def (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) :
    singleLinkageCluster D τ p = {q | SingleLinkageRel D τ p q} := by
  rfl

/-- Membership characterization for `singleLinkageCluster`. -/
@[simp, grind =]
lemma mem_singleLinkageCluster_iff (D : LocallyFiniteDiagram) (τ : ℝ) (p q : ℝ × ℝ) :
    q ∈ singleLinkageCluster D τ p ↔ SingleLinkageRel D τ p q := by
  rfl

/-- Every point $p \in \mathrm{supp}(D)$ belongs to its own single-linkage cluster. -/
lemma self_mem_singleLinkageCluster {D : LocallyFiniteDiagram} {τ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ D.supp) : p ∈ singleLinkageCluster D τ p :=
  SingleLinkageRel.refl_of_mem_supp hp

/-- Every single-linkage cluster is contained in `D.supp`. -/
lemma singleLinkageCluster_subset_supp (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) :
    singleLinkageCluster D τ p ⊆ D.supp :=
  fun _ hq ↦ hq.2.1

/-- Two linked points generate the exact same `singleLinkageCluster`. -/
lemma singleLinkageCluster_eq_of_singleLinkageRel {D : LocallyFiniteDiagram} {τ : ℝ} {p q : ℝ × ℝ}
    (hpq : SingleLinkageRel D τ p q) :
    singleLinkageCluster D τ p = singleLinkageCluster D τ q := by
  ext r
  exact ⟨fun hpr ↦ hpq.symm.trans hpr, fun hqr ↦ hpq.trans hqr⟩

/-- Predicate stating that $p \in \mathrm{supp}(D)$ generates a single-linkage cluster at scale
$\tau$ in $D \cup \Delta$ that is disjoint from $\Delta$, meaning no point in
`singleLinkageCluster D τ p` lies in $\Delta_\tau$. -/
@[nolint defsWithUnderscore]
def IsDiagFreeClusterPoint (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) : Prop :=
  p ∈ D.supp ∧ ∀ q ∈ singleLinkageCluster D τ p, ¬ inThickenedDiag τ q

/-- Unfolding characterization of `IsDiagFreeClusterPoint`. -/
@[simp, grind =]
lemma isDiagFreeClusterPoint_iff (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) :
    IsDiagFreeClusterPoint D τ p ↔
      p ∈ D.supp ∧ ∀ q ∈ singleLinkageCluster D τ p, ¬ inThickenedDiag τ q := by
  rfl

/-- Any `IsDiagFreeClusterPoint D τ p` lies outside $\Delta_\tau$. -/
lemma IsDiagFreeClusterPoint.not_inThickenedDiag {D : LocallyFiniteDiagram} {τ : ℝ} {p : ℝ × ℝ}
    (h : IsDiagFreeClusterPoint D τ p) : ¬ inThickenedDiag τ p :=
  h.2 p (self_mem_singleLinkageCluster h.1)

/-- Finiteness of every diagonal-free single-linkage cluster. -/
lemma finite_singleLinkageCluster_of_isDiagFreeClusterPoint {D : LocallyFiniteDiagram} {τ : ℝ}
    {p : ℝ × ℝ} (h : IsDiagFreeClusterPoint D τ p) :
    (singleLinkageCluster D τ p).Finite := by
  by_cases hτ : 0 < τ
  · refine (D.finite_supp_pers_gt (2 * τ) (by linarith)).subset fun q hq ↦ ?_
    exact ⟨hq.2.1, (not_inThickenedDiag_iff τ q).mp (h.2 q hq)⟩
  · push Not at hτ
    refine (Set.finite_singleton p).subset fun q hq ↦ ?_
    have heq : ∀ {a b : ℝ × ℝ}, Relation.ReflTransGen (SingleLinkageStep D τ) a b → a = b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hstep ih =>
        subst ih
        exact dist_le_zero.mp (hstep.2.2.trans hτ)
    exact Set.mem_singleton_iff.mpr (heq hq.2.2).symm

/-- Total multiplicity $\mu_D(A_p)$ of the single-linkage cluster generated by $p$ at scale
$\tau$, defined as the slot count over `singleLinkageCluster D τ p`. -/
@[nolint defsWithUnderscore]
noncomputable def clusterMult (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) : ℕ :=
  Nat.card {s : D.Slot // D.point s ∈ singleLinkageCluster D τ p}

/-- Definitional formula for `clusterMult`. -/
lemma clusterMult_def (D : LocallyFiniteDiagram) (τ : ℝ) (p : ℝ × ℝ) :
    clusterMult D τ p = Nat.card {s : D.Slot // D.point s ∈ singleLinkageCluster D τ p} := by
  rfl

/-- Cluster invariance of `clusterMult`: linked points have equal cluster multiplicity. -/
lemma clusterMult_eq_of_singleLinkageRel {D : LocallyFiniteDiagram} {τ : ℝ} {p q : ℝ × ℝ}
    (hpq : SingleLinkageRel D τ p q) :
    clusterMult D τ p = clusterMult D τ q := by
  simp only [clusterMult_def, singleLinkageCluster_eq_of_singleLinkageRel hpq]

/-- Evaluation of `clusterMult D τ p` as a finite multiplicity sum whenever
`singleLinkageCluster D τ p` is finite. -/
lemma clusterMult_eq_sum_of_finite {D : LocallyFiniteDiagram} {τ : ℝ} {p : ℝ × ℝ}
    (hfin : (singleLinkageCluster D τ p).Finite) :
    clusterMult D τ p = ∑ q ∈ hfin.toFinset, D.mult q := by
  let e : {s : D.Slot // D.point s ∈ singleLinkageCluster D τ p} ≃
      Σ q : hfin.toFinset, Fin (D.mult q.1) :=
    { toFun := fun s ↦ ⟨⟨s.1.1, hfin.mem_toFinset.mpr s.2⟩, s.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, hfin.mem_toFinset.mp x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [clusterMult_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_coe_sort]

/-- Single-linkage clustering multiplicity-GCD estimator
$\hat{N}_c(D, \tau) = \gcd\{\mu_D(A) \mid A \in \mathcal{A}_\tau,\, A \cap \Delta = \emptyset\}$,
with empty-set convention $\gcd(\emptyset) = 1$. -/
@[nolint defsWithUnderscore]
noncomputable def clusteringDiagramGcd (D : LocallyFiniteDiagram) (τ : ℝ) : ℕ :=
  natSetGcd ((fun p ↦ clusterMult D τ p) '' {p | IsDiagFreeClusterPoint D τ p})

/-- Definitional formula for `clusteringDiagramGcd`. -/
lemma clusteringDiagramGcd_def (D : LocallyFiniteDiagram) (τ : ℝ) :
    clusteringDiagramGcd D τ =
      natSetGcd ((fun p ↦ clusterMult D τ p) '' {p | IsDiagFreeClusterPoint D τ p}) := by
  rfl

/-- When all points of `D.supp` lie in $\Delta_\tau$, every cluster meets $\Delta$, so
`clusteringDiagramGcd D τ = 1`. -/
theorem clusteringDiagramGcd_eq_one_of_forall_inThickenedDiag {D : LocallyFiniteDiagram} {τ : ℝ}
    (h : ∀ p ∈ D.supp, inThickenedDiag τ p) :
    clusteringDiagramGcd D τ = 1 := by
  have hempty : {p | IsDiagFreeClusterPoint D τ p} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hp
    exact hp.not_inThickenedDiag (h p hp.1)
  rw [clusteringDiagramGcd_def, hempty]
  simp

/-- On the zero persistence diagram, `clusteringDiagramGcd 0 τ = 1`. -/
@[simp]
lemma clusteringDiagramGcd_zero_diagram (τ : ℝ) : clusteringDiagramGcd 0 τ = 1 :=
  clusteringDiagramGcd_eq_one_of_forall_inThickenedDiag fun _ hp ↦ by simp at hp

/-- At scale $\tau = 0$, `clusteringDiagramGcd D 0 = diagramGcd D`. -/
@[simp]
theorem clusteringDiagramGcd_zero (D : LocallyFiniteDiagram) :
    clusteringDiagramGcd D 0 = diagramGcd D := by
  have hcl : ∀ p ∈ D.supp, singleLinkageCluster D 0 p = {p} := by
    intro p hp
    ext q
    simp only [mem_singleLinkageCluster_iff, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, ?_⟩
    · have heq : ∀ {a b : ℝ × ℝ}, Relation.ReflTransGen (SingleLinkageStep D 0) a b → a = b := by
        intro a b hab
        induction hab with
        | refl => rfl
        | tail _ hstep ih =>
          subst ih
          exact dist_le_zero.mp hstep.2.2
      exact (heq hq.2.2).symm
    · rintro rfl
      exact SingleLinkageRel.refl_of_mem_supp hp
  have hset : {p | IsDiagFreeClusterPoint D 0 p} = D.supp := by
    ext p
    simp only [Set.mem_ofPred_eq, isDiagFreeClusterPoint_iff]
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
    rw [hcl p hp, Set.mem_singleton_iff] at hq
    subst hq
    rw [not_inThickenedDiag_iff, mul_zero, sub_pos]
    exact D.lt_of_mem_supp hp
  have hmult : ∀ p ∈ D.supp, clusterMult D 0 p = D.mult p := by
    intro p hp
    have e : {s : D.Slot // D.point s ∈ singleLinkageCluster D 0 p} ≃
        {s : D.Slot // D.point s = p} :=
      Equiv.subtypeEquivRight fun s ↦ by rw [hcl p hp, Set.mem_singleton_iff]
    rw [clusterMult_def, Nat.card_congr e, Nat.card_eq_fintype_card, D.card_fiberSlot p]
  rw [clusteringDiagramGcd_def, hset, diagramGcd_def]
  congr 1
  ext m
  simp only [Set.mem_image]
  exact ⟨fun ⟨p, hp, hm⟩ ↦ ⟨p, hp, (hmult p hp).symm.trans hm⟩,
    fun ⟨p, hp, hm⟩ ↦ ⟨p, hp, (hmult p hp).trans hm⟩⟩

/-- Under a bottleneck $\varepsilon$-matching with $\delta \le \delta(D_0)$, $0 < \tau$,
$2\varepsilon \le \tau$, and $\tau \le \delta / 3$, the single-linkage $\tau$-cluster of any
$q \in \mathrm{supp}(D)$ with $\|q - p\|_\infty \le \varepsilon$ ($p \in \mathrm{supp}(D_0)$)
coincides with both `{q' ∈ D.supp | dist q' p ≤ ε}` and `{q' ∈ D.supp | dist q' q ≤ τ}`. -/
theorem singleLinkageCluster_eq_closedBall_of_isBottleneckMatched {D₀ D : LocallyFiniteDiagram}
    {δ ε τ : ℝ} (hδ_le : δ ≤ diagramSeparation D₀) (hτ_pos : 0 < τ)
    (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) (hm : IsBottleneckMatched D₀ D ε)
    {p q : ℝ × ℝ} (hp : p ∈ D₀.supp) (hq : q ∈ D.supp) (hqp : dist q p ≤ ε) :
    singleLinkageCluster D τ q = {q' ∈ D.supp | dist q' p ≤ ε} ∧
      singleLinkageCluster D τ q = {q' ∈ D.supp | dist q' q ≤ τ} := by
  have hpath_le : ∀ {z : ℝ × ℝ}, Relation.ReflTransGen (SingleLinkageStep D τ) q z →
      dist z p ≤ ε := by
    intro z hpath
    induction hpath with
    | refl => exact hqp
    | @tail x y _ hstep ih =>
      have hyp : dist y p ≤ τ + ε := by
        have hyx : dist y x = dist x y := dist_comm y x
        linarith [dist_triangle y x p, hstep.2.2]
      rcases hm with ⟨_, m, hpair, _, hright⟩
      let t : D.Slot := ⟨y, ⟨0, hstep.2.1⟩⟩
      have ht_pt : D.point t = y := rfl
      rcases hmt : m.symm t with _ | s
      · have hdiag := hright t hmt
        have hsep_p := le_dist_diagonalProj_of_mem_supp hp
        have hproj := dist_diagonalProj_le_of_mem_diagonal p
          (diagonalProj_mem_diagonal y)
        have htri := dist_triangle p y (diagonalProj y)
        rw [ht_pt] at hdiag
        rw [dist_comm p y] at htri
        linarith
      · have hd := hpair s t ((m.eq_some_iff (a := s) (b := t)).mp hmt)
        rw [ht_pt] at hd
        have hsp_dist : dist (D₀.point s) p ≤ τ + 2 * ε := by
          linarith [dist_triangle (D₀.point s) y p]
        have hsp : D₀.point s = p := by
          by_contra hne
          have hsep_s := le_dist_of_mem_supp_ne (D₀.point_mem_supp s) hp hne
          linarith
        rwa [hsp, dist_comm p y] at hd
  have hcl_p : singleLinkageCluster D τ q = {q' ∈ D.supp | dist q' p ≤ ε} := by
    apply Set.Subset.antisymm
    · exact fun q' hq' ↦ ⟨hq'.2.1, hpath_le hq'.2.2⟩
    · rintro q' ⟨hq'_supp, hq'p⟩
      refine ⟨hq, hq'_supp, Relation.ReflTransGen.single ⟨hq, hq'_supp, ?_⟩⟩
      have hqq' : dist q q' ≤ dist q p + dist p q' := dist_triangle q p q'
      rw [dist_comm p q'] at hqq'
      linarith
  refine ⟨hcl_p, ?_⟩
  apply Set.Subset.antisymm
  · rw [hcl_p]
    rintro q' ⟨hq'_supp, hq'p⟩
    refine ⟨hq'_supp, ?_⟩
    have hq'q : dist q' q ≤ dist q' p + dist p q := dist_triangle q' p q
    rw [dist_comm p q] at hq'q
    linarith
  · rintro q' ⟨hq'_supp, hq'q⟩
    refine ⟨hq, hq'_supp, Relation.ReflTransGen.single ⟨hq, hq'_supp, ?_⟩⟩
    rwa [dist_comm q q']

/-- **Stability of the single-linkage clustering GCD estimator under bottleneck matching**: if
$\delta \le \delta(D_0)$, $0 < \tau$, $2\varepsilon \le \tau$, $\tau \le \delta / 3$, and $D_0, D$
are bottleneck $\varepsilon$-matched, then `clusteringDiagramGcd D τ = diagramGcd D₀`. -/
theorem clusteringDiagramGcd_eq_diagramGcd_of_isBottleneckMatched {D₀ D : LocallyFiniteDiagram}
    {δ ε τ : ℝ} (hδ_le : δ ≤ diagramSeparation D₀) (hτ_pos : 0 < τ)
    (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) (hm : IsBottleneckMatched D₀ D ε) :
    clusteringDiagramGcd D τ = diagramGcd D₀ := by
  have hpts : {q | IsDiagFreeClusterPoint D τ q} = {q ∈ D.supp | ¬ inThickenedDiag τ q} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hq ↦ ⟨hq.1, hq.not_inThickenedDiag⟩, fun ⟨hq, hnot⟩ ↦ ⟨hq, ?_⟩⟩
    obtain ⟨p, hp, hqp⟩ := exists_supp_dist_le_of_not_inThickenedDiag hτ_pos hετ hm hq hnot
    obtain ⟨hcl_p, _⟩ :=
      singleLinkageCluster_eq_closedBall_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ hm hp hq hqp
    rw [hcl_p]
    rintro q' ⟨_, hq'p⟩
    rw [not_inThickenedDiag_iff, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at *
    have hd1 : |q'.1 - p.1| ≤ ε := (le_max_left _ _).trans hq'p
    have hd2 : |q'.2 - p.2| ≤ ε := (le_max_right _ _).trans hq'p
    rw [abs_le] at hd1 hd2
    have hpers_p := two_mul_diagramSeparation_le_pers_of_mem_supp hp
    linarith
  have hmult : ∀ q ∈ {q ∈ D.supp | ¬ inThickenedDiag τ q}, clusterMult D τ q = ballMult D q τ := by
    rintro q ⟨hq, hnot⟩
    obtain ⟨p, hp, hqp⟩ := exists_supp_dist_le_of_not_inThickenedDiag hτ_pos hετ hm hq hnot
    obtain ⟨_, hcl_q⟩ :=
      singleLinkageCluster_eq_closedBall_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ hm hp hq hqp
    have e : {s : D.Slot // D.point s ∈ singleLinkageCluster D τ q} ≃
        {s : D.Slot // dist (D.point s) q ≤ τ} :=
      Equiv.subtypeEquivRight fun s ↦ by
        rw [hcl_q]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨D.point_mem_supp s, h⟩⟩
    rw [clusterMult_def, ballMult_def, Nat.card_congr e]
  have himg : (fun q ↦ clusterMult D τ q) '' {q | IsDiagFreeClusterPoint D τ q} =
      (fun q ↦ ballMult D q τ) '' {q ∈ D.supp | ¬ inThickenedDiag τ q} := by
    rw [hpts]
    ext m
    simp only [Set.mem_image]
    exact ⟨fun ⟨q, hq, hm'⟩ ↦ ⟨q, hq, (hmult q hq).symm.trans hm'⟩,
      fun ⟨q, hq, hm'⟩ ↦ ⟨q, hq, (hmult q hq).trans hm'⟩⟩
  rw [clusteringDiagramGcd_def, himg, ← noisyDiagramGcd_def,
    noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ hm]

end Papers.arxiv_2205_14390
