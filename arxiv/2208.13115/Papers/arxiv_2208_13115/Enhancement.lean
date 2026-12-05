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

public import Papers.arxiv_2208_13115.LocalModification

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Pivotal Comparison and Strict Enhancement Inequality (`prp:strictdisturbedinequality`)

Formalizes the finite-volume pivotal ratio bound (`lem:pivotalinequality`), the monotone
double-limit representation (`double_limit`), and the strict critical-point enhancement inequality
`halfOrthantPc d < disturbedPc d f` (`prp:strictdisturbedinequality`) from Section 3 of Holmes and
Salisbury, *Percolation of terraces, and enhancements for the orthant model* (`arXiv:2208.13115`).

## Main declarations

- `Papers.«arxiv-2208.13115».cubeFinset`: finite cube $Q_N \subset \mathbb{Z}^d$ as a `Finset`.
- `Papers.«arxiv-2208.13115».boxAvoidEvent`: finite-volume box non-connection event.
- `Papers.«arxiv-2208.13115».betaBox`: finite-volume non-connection probability $\beta_M^N(p, q)$.
- `Papers.«arxiv-2208.13115».exists_pivotal_ratio_bound`,
  `Papers.«arxiv-2208.13115».exists_pivotal_ratio_bound_of_mem_Ioo` (`lem:pivotalinequality`):
  uniform compact-interval and pointwise ratio bounds between expected pivotal counts outside and
  inside $V_d$.
- `Papers.«arxiv-2208.13115».tendsto_betaBox` (`double_limit`): $\lim_{M \to \infty}
  \lim_{N \to \infty} \beta_M^N(p, q) = \beta(p, q)$.
- `Papers.«arxiv-2208.13115».halfOrthantPc_lt_disturbedPc` (`prp:strictdisturbedinequality`):
  strict enhancement inequality $p_c(d) < p_c(f, d)$ for $d \ge 2$ and continuous
  $f : [0, 1] \to [0, 1]$ satisfying $f(p) < p$ on $(0, 1)$.
- `Papers.«arxiv-2208.13115».enhancement_witness_fin2`: concrete intended-domain witness on
  $\mathbb{Z}^2$ for $f(p) = p(1 - (1 - p)^3)$.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`):
  - `\label{lem:pivotalinequality}`: `exists_pivotal_ratio_bound`,
    `exists_pivotal_ratio_bound_of_mem_Ioo`.
  - `\label{double_limit}`: `tendsto_betaBox`.
  - `\label{prp:strictdisturbedinequality}`: `halfOrthantPc_lt_disturbedPc`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped Topology

/-! ### Finite-Volume Box Event and Pivotal Ratio Bound (`lem:pivotalinequality`) -/

section FiniteVolumeAndPivotalRatio

/-- Finite cube $Q_N = [-N \mathbf{1}, N \mathbf{1}] \subset \mathbb{Z}^d$ as a `Finset`. -/
def cubeFinset (d N : ℕ) : Finset (Fin d → ℤ) :=
  boxFinset (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d)

theorem cubeFinset_def (d N : ℕ) :
    cubeFinset d N = boxFinset (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d) := rfl

@[simp, grind =]
theorem coe_cubeFinset (d N : ℕ) : (cubeFinset d N : Set (Fin d → ℤ)) = cubeBox d N :=
  coe_boxFinset _ _

@[simp, grind =]
theorem mem_cubeFinset {d N : ℕ} {x : Fin d → ℤ} : x ∈ cubeFinset d N ↔ x ∈ cubeBox d N := by
  rw [← Finset.mem_coe, coe_cubeFinset]

/-- Decidable membership in `sublatticeVd d` via explicit divisibility. -/
noncomputable instance instDecidablePredMemSublatticeVd (d : ℕ) :
    DecidablePred (· ∈ sublatticeVd d) :=
  fun x ↦ decidable_of_iff ((sublatticePrime d : ℤ) ∣ sublatticeHash x)
    (mem_sublatticeVd_iff.symm)

/-- Finite-volume box non-connection event $\{o \not\to (-M \mathbf{1})_- \text{ in } Q_N\}$. -/
def boxAvoidEvent (d M N : ℕ) : Set (SiteConfig d) :=
  {ω : SiteConfig d | Disjoint (halfOrthantClusterIn (cubeBox d N) ω 0)
    (Set.Iic (-(M : ℤ) • onesVec d))}

theorem boxAvoidEvent_def (d M N : ℕ) :
    boxAvoidEvent d M N =
      {ω : SiteConfig d | Disjoint (halfOrthantClusterIn (cubeBox d N) ω 0)
        (Set.Iic (-(M : ℤ) • onesVec d))} := rfl

@[simp, grind =]
theorem mem_boxAvoidEvent {d M N : ℕ} {ω : SiteConfig d} :
    ω ∈ boxAvoidEvent d M N ↔
      Disjoint (halfOrthantClusterIn (cubeBox d N) ω 0) (Set.Iic (-(M : ℤ) • onesVec d)) :=
  Iff.rfl

theorem isUpperSet_boxAvoidEvent (d M N : ℕ) : IsUpperSet (boxAvoidEvent d M N) :=
  isUpperSet_disjoint_halfOrthantClusterIn_Iic (cubeBox d N) 0 (-(M : ℤ) • onesVec d)

theorem dependsOn_boxAvoidEvent (d M N : ℕ) : DependsOn (boxAvoidEvent d M N) (cubeFinset d N) :=
  dependsOn_disjoint_halfOrthantClusterIn_Iic _ _ 0 (-(M : ℤ) • onesVec d)

theorem measurableSet_boxAvoidEvent (d M N : ℕ) : MeasurableSet (boxAvoidEvent d M N) :=
  measurableSet_disjoint_halfOrthantClusterIn_Iic _ _ 0 (-(M : ℤ) • onesVec d)

/-- Finite-volume non-connection probability
$\beta_M^N(p, q) = \mathbb{P}_{p, q}(o \not\to (-M \mathbf{1})_- \text{ in } Q_N)$. -/
noncomputable def betaBox (d M N : ℕ) (p q : unitInterval) : ℝ :=
  (disturbedProb d p q).real (boxAvoidEvent d M N)

theorem betaBox_def (d M N : ℕ) (p q : unitInterval) :
    betaBox d M N p q = (disturbedProb d p q).real (boxAvoidEvent d M N) := rfl

private lemma zero_mem_cubeBox' (d N : ℕ) : (0 : Fin d → ℤ) ∈ cubeBox d N :=
  mem_cubeBox.mpr fun _ ↦ by simp only [Pi.zero_apply]; omega

private lemma localBoxFinset_card_le (d n : ℕ) (u : Fin d → ℤ) (N : ℕ) :
    (boxFinset (-(N : ℤ) • onesVec d ⊔ (u - (n : ℤ) • onesVec d))
      ((N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d))).card ≤ (2 * n + 1) ^ d := by
  let L : Finset (Fin d → ℤ) := boxFinset (u - (n : ℤ) • onesVec d) (u + (n : ℤ) • onesVec d)
  have hsub : boxFinset (-(N : ℤ) • onesVec d ⊔ (u - (n : ℤ) • onesVec d))
      ((N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d)) ⊆ L := fun z hz ↦ by
    rw [mem_boxFinset, Set.mem_Icc] at hz ⊢
    exact ⟨le_sup_right.trans hz.1, hz.2.trans inf_le_right⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hL : L = Fintype.piFinset fun i : Fin d ↦
      Finset.Icc (u i - (n : ℤ)) (u i + (n : ℤ)) := by
    ext z; simp only [L, mem_boxFinset, Set.mem_Icc, Fintype.mem_piFinset, Finset.mem_Icc,
      Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [hL, Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (Finset.Icc (u i - (n : ℤ)) (u i + (n : ℤ))).card = 2 * n + 1 :=
    fun i ↦ by rw [Int.card_Icc]; omega
  simp [hcard]

private lemma cubeBox_mono {d M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) : cubeBox d M₁ ⊆ cubeBox d M₂ :=
  fun _ hx ↦ mem_cubeBox.mpr fun i ↦ by have hi := mem_cubeBox.mp hx i; omega

/-- **Lemma `lem:pivotalinequality` (uniform compact-interval version)**: in dimension $d \ge 2$,
for any $n > \rho_d + 4$ and $r_1 > 0$, $r_2 < 1$ (generalizing $r_1 < r_2$), there exists
$a \in (0, \infty)$ such that for all $p, q \in [r_1, r_2]$ and all $N > M > n$,
$\mathbb{E}_{p, q}[|\mathcal{P}_M \setminus V_d|] \le a \,
\mathbb{E}_{p, q}[|\mathcal{P}_M \cap V_d|]$. -/
theorem exists_pivotal_ratio_bound {d n : ℕ} (hd : 2 ≤ d) (hn : sublatticePrime d + 4 < n)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ {p q : unitInterval}, (p : ℝ) ∈ Set.Icc r₁ r₂ →
      (q : ℝ) ∈ Set.Icc r₁ r₂ → ∀ {M N : ℕ}, n < M → M < N →
      (∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
          (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) u)) ≤
        a * (∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) u_bar)) := by
  classical
  let ρ : ℝ := min r₁ (min (1 - r₂) (1 / 2))
  have hρ0 : 0 < ρ := lt_min hr₁ (lt_min (sub_pos.mpr hr₂) (by norm_num))
  have hρ1 : ρ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρ_r1 : ρ ≤ r₁ := min_le_left _ _
  have hρ_r2 : ρ ≤ 1 - r₂ := (min_le_right _ _).trans (min_le_left _ _)
  let K : ℕ := (2 * n + 1) ^ d
  have h1mρ_pos : 0 < 1 - ρ := by linarith
  let c : ℝ := (ρ / (1 - ρ)) ^ K / 2 ^ K
  have hc_pos : 0 < c := by positivity
  let a : ℝ := (K : ℝ) / c
  have hK_pos : 0 < (K : ℝ) := by positivity
  refine ⟨a, div_pos hK_pos hc_pos, fun {p q} hp hq {M N} hnM hMN ↦ ?_⟩
  let μ := disturbedProb d p q
  let A := boxAvoidEvent d M N
  have hprof : ∀ z, ρ ≤ (disturbedProfile d p q z : ℝ) ∧ (disturbedProfile d p q z : ℝ) ≤ 1 - ρ :=
    fun z ↦ by
      by_cases hz : z ∈ sublatticeVd d
      · simp only [disturbedProfile_of_mem _ _ _ hz]
        exact ⟨hρ_r1.trans hq.1, by linarith [hq.2]⟩
      · simp only [disturbedProfile_of_notMem _ _ _ hz]
        exact ⟨hρ_r1.trans hp.1, by linarith [hp.2]⟩
  have hterm : ∀ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
      c * μ.real (pivotalSet A u) ≤
        ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d ∧
            ∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ)),
          μ.real (pivotalSet A u_bar) := fun u hu ↦ by
    have huR : u ∈ cubeBox d N := mem_cubeFinset.mp (Finset.mem_filter.mp hu).1
    let D : Finset (Fin d → ℤ) :=
      boxFinset (-(N : ℤ) • onesVec d ⊔ (u - (n : ℤ) • onesVec d))
        ((N : ℤ) • onesVec d ⊓ (u + (n : ℤ) • onesVec d))
    have hD_coe : (D : Set (Fin d → ℤ)) = localCubeBox d n u N := coe_boxFinset _ _
    let B : Finset (Fin d → ℤ) :=
      (cubeFinset d N).filter fun u_bar ↦
        u_bar ∈ sublatticeVd d ∧ ∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ)
    let Φ : SiteConfig d → SiteConfig d × (Fin d → ℤ) := fun ω ↦
      if hpiv : IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u ω then
        let h := exists_localModification_pivotal_mem_sublatticeVd hd hn hnM hMN hpiv
        (h.choose, h.choose_spec.2.choose)
      else (ω, u)
    have hmP : MeasurableSet (pivotalSet A u) :=
      measurableSet_pivotalSet (measurableSet_boxAvoidEvent d M N) u
    have hmQ : ∀ z ∈ B, MeasurableSet (pivotalSet A z) := fun z _ ↦
      measurableSet_pivotalSet (measurableSet_boxAvoidEvent d M N) z
    refine bernoulliProdMeasure_real_le_sum_of_local_surgery (disturbedProfile d p q) D
      (localBoxFinset_card_le d n u N) hρ0 hρ1 (fun z _ ↦ hprof z) B hmP hmQ Φ fun ω hω ↦ ?_
    have hpiv : IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u ω :=
      (isPivotalFor_iff_mem_pivotalSet (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u ω).mpr ⟨huR, hω⟩
    let ex := exists_localModification_pivotal_mem_sublatticeVd hd hn hnM hMN hpiv
    have hΦ_eq : Φ ω = (ex.choose, ex.choose_spec.2.choose) := dite_eq_left hpiv
    rw [hΦ_eq]
    have hagree := ex.choose_spec.1
    have hu_bar_mem : ex.choose_spec.2.choose ∈ sublatticeVd d ∩ localCubeBox d n u N :=
      ex.choose_spec.2.choose_spec.1
    have hpiv_bar := ex.choose_spec.2.choose_spec.2
    have hu_bar_Q := mem_localCubeBox.mp hu_bar_mem.2
    refine ⟨((isPivotalFor_iff_mem_pivotalSet _ _ _ _ _).mp hpiv_bar).2,
      Finset.mem_filter.mpr ⟨mem_cubeFinset.mpr hu_bar_Q.1, hu_bar_mem.1, hu_bar_Q.2⟩,
      fun z hz ↦ hagree z fun hzm ↦ hz ?_⟩
    rw [← Finset.mem_coe, hD_coe]; exact hzm
  have hsum_le :
      c * ∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d), μ.real (pivotalSet A u) ≤
      ∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
        ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d ∧
            ∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ)),
          μ.real (pivotalSet A u_bar) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u hu ↦ hterm u hu
  have hswap :
      (∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
        ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d ∧
            ∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ)),
          μ.real (pivotalSet A u_bar)) ≤
      (K : ℝ) * ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          μ.real (pivotalSet A u_bar) := by
    have hrw1 : ∀ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
        (∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d ∧
            ∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ)),
          μ.real (pivotalSet A u_bar)) =
        ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          if (∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ))
          then μ.real (pivotalSet A u_bar) else 0 := fun u _ ↦ by
      rw [← Finset.sum_filter]; congr 1; ext u_bar; simp only [Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl hrw1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun u_bar _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    let B_u : Finset (Fin d → ℤ) :=
      boxFinset (u_bar - (n : ℤ) • onesVec d) (u_bar + (n : ℤ) • onesVec d)
    have hsub : ((cubeFinset d N).filter fun u ↦ u ∉ sublatticeVd d).filter
        (fun u ↦ ∀ i : Fin d, u i - (n : ℤ) ≤ u_bar i ∧ u_bar i ≤ u i + (n : ℤ)) ⊆ B_u :=
      fun u hu ↦ by
        have hbox := (Finset.mem_filter.mp hu).2
        rw [mem_boxFinset, Set.mem_Icc]
        exact ⟨fun i ↦ by have := hbox i; simp; omega, fun i ↦ by have := hbox i; simp; omega⟩
    have hB_card : B_u.card = K := by
      have hB : B_u = Fintype.piFinset fun i : Fin d ↦
          Finset.Icc (u_bar i - (n : ℤ)) (u_bar i + (n : ℤ)) := by
        ext z; simp only [B_u, mem_boxFinset, Set.mem_Icc, Fintype.mem_piFinset, Finset.mem_Icc,
          Pi.le_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
          mul_one]
        exact ⟨fun ⟨h₁, h₂⟩ i ↦ ⟨h₁ i, h₂ i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
      rw [hB, Fintype.card_piFinset]
      have hcard : ∀ i : Fin d,
          (Finset.Icc (u_bar i - (n : ℤ)) (u_bar i + (n : ℤ))).card = 2 * n + 1 :=
        fun i ↦ by rw [Int.card_Icc]; omega
      simp [K, hcard]
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hB_card
  have hcomb := hsum_le.trans hswap
  calc
    (∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d), μ.real (pivotalSet A u))
      = (c * ∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
          μ.real (pivotalSet A u)) / c := by
        rw [mul_div_cancel_left₀ _ hc_pos.ne']
    _ ≤ ((K : ℝ) * ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          μ.real (pivotalSet A u_bar)) / c := div_le_div_of_nonneg_right hcomb hc_pos.le
    _ = a * (∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          μ.real (pivotalSet A u_bar)) := by simp only [a]; ring

/-- **Lemma `lem:pivotalinequality` (pointwise statement)**: for $d \ge 2$, $p, q \in (0, 1)$,
and $n > \rho_d + 4$, there exists $\alpha(p, q, n) \in (0, \infty)$ bounding the expected pivotal
count outside $V_d$ by $\alpha$ times the expected pivotal count inside $V_d$ across all
$N > M > n$. -/
theorem exists_pivotal_ratio_bound_of_mem_Ioo {d n : ℕ} (hd : 2 ≤ d)
    (hn : sublatticePrime d + 4 < n) {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ {M N : ℕ}, n < M → M < N →
      (∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
          (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) u)) ≤
        a * (∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) u_bar)) := by
  obtain ⟨a, ha_pos, ha⟩ := exists_pivotal_ratio_bound hd hn (lt_min hp0 hq0) (max_lt hp1 hq1)
  exact ⟨a, ha_pos, fun hnM hMN ↦
    ha ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hnM hMN⟩

end FiniteVolumeAndPivotalRatio

/-! ### Monotone Double-Limit Representation (`double_limit`) -/

section DoubleLimit

private lemma halfOrthantCluster_eq_iUnion_cubeBox {d : ℕ} (ω : SiteConfig d) :
    halfOrthantCluster ω 0 = ⋃ N : ℕ, halfOrthantClusterIn (cubeBox d N) ω 0 := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_)
    (Set.iUnion_subset fun N ↦ envClusterIn_subset_envCluster _ _ _ ω 0)
  induction hy with
  | refl => exact Set.mem_iUnion.mpr ⟨0, self_mem_halfOrthantClusterIn _ ω 0⟩
  | @tail a b hab hstep ih =>
    obtain ⟨N₁, haN₁⟩ := Set.mem_iUnion.mp ih
    let B : ℕ := ∑ i : Fin d, (b i).natAbs
    let N : ℕ := max N₁ B
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    have haN : a ∈ halfOrthantClusterIn (cubeBox d N) ω 0 :=
      envClusterIn_mono Set.Subset.rfl Set.Subset.rfl (cubeBox_mono (le_max_left _ _)) ω 0 haN₁
    have ha_R : a ∈ cubeBox d N := envClusterIn_subset_region (zero_mem_cubeBox' d N) haN
    have hb_R : b ∈ cubeBox d N := mem_cubeBox.mpr fun i ↦ by
      have hi : (b i).natAbs ≤ B :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (b j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact haN.tail ⟨ha_R, hb_R, hstep⟩

private lemma tendsto_measureReal_iInter_atTop {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hs : ∀ n, MeasurableSet (s n)) (hanti : Antitone s) :
    Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 (μ.real (⋂ n, s n))) := by
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hs n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1

private lemma tendsto_measureReal_iUnion_atTop {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s : ℕ → Set α} (hmono : Monotone s) :
    Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hmono)

/-- **Double limit identity `double_limit`**: for any $p, q \in [0, 1]$,
$\lim_{M \to \infty} \lim_{N \to \infty} \beta_M^N(p, q) = \beta(p, q)$. -/
theorem tendsto_betaBox (d : ℕ) (p q : unitInterval) :
    Tendsto (fun M ↦ limUnder atTop (fun N ↦ betaBox d M N p q)) atTop
      (𝓝 (disturbedBeta d p q)) := by
  let μ := disturbedProb d p q
  let B : ℕ → Set (SiteConfig d) := fun M ↦ ⋂ N : ℕ, boxAvoidEvent d M N
  have hlim_N : ∀ M : ℕ, Tendsto (fun N ↦ betaBox d M N p q) atTop (𝓝 (μ.real (B M))) := fun M ↦ by
    have hanti : Antitone (fun N ↦ boxAvoidEvent d M N) := fun N₁ N₂ hN ω hω ↦ by
      rw [mem_boxAvoidEvent, Set.disjoint_left] at hω ⊢
      intro w hw hws
      exact hω (envClusterIn_mono Set.Subset.rfl Set.Subset.rfl (cubeBox_mono hN) ω 0 hw) hws
    simpa only [betaBox_def, B] using
      tendsto_measureReal_iInter_atTop μ (fun N ↦ measurableSet_boxAvoidEvent d M N) hanti
  have hlimUnder_N : ∀ M : ℕ, limUnder atTop (fun N ↦ betaBox d M N p q) = μ.real (B M) :=
    fun M ↦ (hlim_N M).limUnder_eq
  simp_rw [hlimUnder_N]
  have hB_mono : Monotone B := fun M₁ M₂ hM ω hω ↦ by
    rw [Set.mem_iInter] at hω ⊢
    intro N
    have hN := hω N
    rw [mem_boxAvoidEvent, Set.disjoint_left] at hN ⊢
    intro w hw hws
    have hle : -(M₂ : ℤ) • onesVec d ≤ -(M₁ : ℤ) • onesVec d := fun i ↦ by simp; omega
    exact hN hw (le_trans hws hle)
  have hB_union : (⋃ M : ℕ, B M) = (halfOrthantFullEvent d 0)ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, B, Set.mem_iInter, mem_boxAvoidEvent, Set.mem_compl_iff,
      mem_halfOrthantFullEvent]
    constructor
    · rintro ⟨M, hM⟩ hfull
      have hy : -(M : ℤ) • onesVec d ∈ halfOrthantCluster ω 0 := by rw [hfull]; trivial
      rw [halfOrthantCluster_eq_iUnion_cubeBox] at hy
      obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hM N) hN (Set.mem_Iic.mpr le_rfl)
    · intro hnotfull
      by_contra! hall
      apply hnotfull
      rw [Set.eq_univ_iff_forall]; intro z
      let M : ℕ := ∑ i : Fin d, (z i).natAbs
      obtain ⟨N, hN⟩ := hall M
      rw [Set.not_disjoint_iff] at hN
      obtain ⟨y, hyN, hyM⟩ := hN
      have hy_cl : y ∈ halfOrthantCluster ω 0 :=
        envClusterIn_subset_envCluster _ _ _ ω 0 hyN
      have hyz : y ≤ z := fun i ↦ by
        have hyi : y i ≤ -(M : ℤ) := by
          simpa only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] using
            hyM i
        have hi : ((z i).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr
          (Finset.single_le_sum (f := fun j : Fin d ↦ (z j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        have hz_neg : -((z i).natAbs : ℤ) ≤ z i := by
          have := neg_abs_le (z i); rwa [← Int.natCast_natAbs] at this
        linarith
      exact halfOrthantCluster_solidAbove ω hy_cl hyz
  have hlim_M := tendsto_measureReal_iUnion_atTop μ hB_mono
  rw [hB_union, probReal_compl_eq_one_sub (measurableSet_halfOrthantFullEvent d 0)] at hlim_M
  exact hlim_M

end DoubleLimit

/-! ### Strict Critical-Point Inequality for Disturbed Model (`prp:strictdisturbedinequality`) -/

section StrictDisturbedInequality

private noncomputable def boxSiteMerge {d N : ℕ}
    (z : (↥((cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d)) → Bool) ×
         (↥((cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d)) → Bool)) :
    SiteConfig d := fun x ↦
  if hx1 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d) then z.1 ⟨x, hx1⟩
  else if hx2 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d) then z.2 ⟨x, hx2⟩
  else false

private lemma boxSiteMerge_dependsOn {d M N : ℕ} :
    let S₁ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d))
    let S₂ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d))
    let E : Set ((S₁ → Bool) × (S₂ → Bool)) :=
      boxSiteMerge (d := d) (N := N) ⁻¹' boxAvoidEvent d M N
    ∀ z z' : (S₁ → Bool) × (S₂ → Bool),
      (∀ e ∈ (Finset.univ : Finset S₁), z.1 e = z'.1 e) →
      (∀ x ∈ (Finset.univ : Finset S₂), z.2 x = z'.2 x) → (z ∈ E ↔ z' ∈ E) := by
  intro S₁ S₂ E z z' h1 h2
  refine dependsOn_boxAvoidEvent d M N (boxSiteMerge z) (boxSiteMerge z') fun x hx ↦ ?_
  by_cases hxVd : x ∈ sublatticeVd d
  · have hx1 : x ∉ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d) :=
      fun h ↦ (Finset.mem_filter.mp h).2 hxVd
    have hx2 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d) :=
      Finset.mem_filter.mpr ⟨hx, hxVd⟩
    dsimp only [boxSiteMerge]
    rw [dite_eq_right hx1, dite_eq_left hx2, dite_eq_right hx1, dite_eq_left hx2]
    exact h2 ⟨x, hx2⟩ (Finset.mem_univ _)
  · have hx1 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d) :=
      Finset.mem_filter.mpr ⟨hx, hxVd⟩
    dsimp only [boxSiteMerge]
    rw [dite_eq_left hx1, dite_eq_left hx1]
    exact h1 ⟨x, hx1⟩ (Finset.mem_univ _)

private lemma map_restrict_box_disturbedProb {d N : ℕ} (p q : unitInterval) :
    let S₁ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d))
    let S₂ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d))
    let e := sumArrowMeasurableEquivProdArrow S₁ S₂
    let toSum : (S₁ ⊕ S₂) → (Fin d → ℤ) := Sum.elim Subtype.val Subtype.val
    let restrictFn : SiteConfig d → (S₁ ⊕ S₂ → Bool) := fun ω k ↦ ω (toSum k)
    Measurable restrictFn ∧
      (disturbedProb d p q).map (e ∘ restrictFn) =
        (bernoulliProdMeasure (fun _ : S₁ ↦ p)).prod (bernoulliHomMeasure S₂ q) := by
  intro S₁ S₂ e toSum restrictFn
  have hmeas_rest : Measurable restrictFn :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (toSum k)
  refine ⟨hmeas_rest, ?_⟩
  have htoSum_inj : Function.Injective toSum := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h <;> dsimp [toSum] at h
    · subst h; rfl
    · exfalso; exact (Finset.mem_filter.mp hx).2 (h ▸ (Finset.mem_filter.mp hy).2)
    · exfalso; exact (Finset.mem_filter.mp hy).2 (h ▸ (Finset.mem_filter.mp hx).2)
    · subst h; rfl
  have hmap₁ : (disturbedProb d p q).map restrictFn =
      bernoulliProdMeasure (sumProfile S₂ (fun _ : S₁ ↦ p) q) := by
    rw [disturbedProb_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def,
      Measure.map_infinitePi_infinitePi_of_inj htoSum_inj]
    congr 1; ext k; rcases k with ⟨x, hx⟩ | ⟨x, hx⟩
    · simp only [toSum, Sum.elim_inl, sumProfile_inl,
        disturbedProfile_of_notMem d p q (Finset.mem_filter.mp hx).2]
    · simp only [toSum, Sum.elim_inr, sumProfile_inr,
        disturbedProfile_of_mem d p q (Finset.mem_filter.mp hx).2]
  have hmap₂ : (bernoulliProdMeasure (sumProfile S₂ (fun _ : S₁ ↦ p) q)).map e =
      (bernoulliProdMeasure (fun _ : S₁ ↦ p)).prod (bernoulliHomMeasure S₂ q) :=
    (measurePreserving_sumArrowMeasurableEquivProdArrow_sumProfile (fun _ : S₁ ↦ p) q).map_eq
  rw [← Measure.map_map e.measurable hmeas_rest, hmap₁, hmap₂]

private lemma betaBox_eq_finiteSumProd {d M N : ℕ} (p q : unitInterval) :
    let S₁ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d))
    let S₂ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d))
    let E : Set ((S₁ → Bool) × (S₂ → Bool)) :=
      boxSiteMerge (d := d) (N := N) ⁻¹' boxAvoidEvent d M N
    betaBox d M N p q =
      ((bernoulliProdMeasure (fun _ : S₁ ↦ p)).prod (bernoulliHomMeasure S₂ q)).real E := by
  intro S₁ S₂ E
  let e := sumArrowMeasurableEquivProdArrow S₁ S₂
  let toSum : (S₁ ⊕ S₂) → (Fin d → ℤ) := Sum.elim Subtype.val Subtype.val
  let restrictFn : SiteConfig d → (S₁ ⊕ S₂ → Bool) := fun ω k ↦ ω (toSum k)
  obtain ⟨hmeas_rest, hmap⟩ := map_restrict_box_disturbedProb (d := d) (N := N) p q
  have hmE : MeasurableSet E := measurableSet_prod_of_dependsOn boxSiteMerge_dependsOn
  have hpre : (e ∘ restrictFn) ⁻¹' E = boxAvoidEvent d M N := by
    ext ω; simp only [Set.mem_preimage, E, Function.comp_apply, e]
    refine dependsOn_boxAvoidEvent d M N _ ω fun x hx ↦ ?_
    by_cases hxVd : x ∈ sublatticeVd d
    · have hx1 : x ∉ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d) :=
        fun h ↦ (Finset.mem_filter.mp h).2 hxVd
      have hx2 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d) :=
        Finset.mem_filter.mpr ⟨hx, hxVd⟩
      simp [boxSiteMerge, hx1, hx2, restrictFn, toSum]
    · have hx1 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d) :=
        Finset.mem_filter.mpr ⟨hx, hxVd⟩
      simp [boxSiteMerge, hx1, restrictFn, toSum]
  rw [betaBox_def, ← hpre, ← hmap, measureReal_def, measureReal_def,
    Measure.map_apply (e.measurable.comp hmeas_rest) hmE]

private lemma prod_pivotal_eq_disturbed {d M N : ℕ} (p q : unitInterval) :
    let S₁ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d))
    let S₂ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d))
    let E : Set ((S₁ → Bool) × (S₂ → Bool)) :=
      boxSiteMerge (d := d) (N := N) ⁻¹' boxAvoidEvent d M N
    (∀ e : S₁,
        ((bernoulliProdMeasure (fun _ : S₁ ↦ p)).prod (bernoulliHomMeasure S₂ q)).real
          (edgePivotalSet E e) =
        (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) e.1)) ∧
      (∀ x : S₂,
        ((bernoulliProdMeasure (fun _ : S₁ ↦ p)).prod (bernoulliHomMeasure S₂ q)).real
          (vertexPivotalSet E x) =
        (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) x.1)) := by
  intro S₁ S₂ E
  let e := sumArrowMeasurableEquivProdArrow S₁ S₂
  let toSum : (S₁ ⊕ S₂) → (Fin d → ℤ) := Sum.elim Subtype.val Subtype.val
  let restrictFn : SiteConfig d → (S₁ ⊕ S₂ → Bool) := fun ω k ↦ ω (toSum k)
  obtain ⟨hmeas_rest, hPhi⟩ := map_restrict_box_disturbedProb (d := d) (N := N) p q
  have hmE : MeasurableSet E := measurableSet_prod_of_dependsOn boxSiteMerge_dependsOn
  have hmerge_update1 : ∀ (ω : SiteConfig d) (u : S₁) (b : Bool) (y : Fin d → ℤ),
      y ∈ cubeBox d N →
      boxSiteMerge (setCoord (e (restrictFn ω)).1 u b, (e (restrictFn ω)).2) y =
        setCoord ω u.1 b y := by
    intro ω ⟨u, hu⟩ b y hy
    have hyF : y ∈ cubeFinset d N := mem_cubeFinset.mpr hy
    by_cases hyVd : y ∈ sublatticeVd d
    · have hy1 : y ∉ (cubeFinset d N).filter (fun v ↦ v ∉ sublatticeVd d) :=
        fun h ↦ (Finset.mem_filter.mp h).2 hyVd
      have hy2 : y ∈ (cubeFinset d N).filter (fun v ↦ v ∈ sublatticeVd d) :=
        Finset.mem_filter.mpr ⟨hyF, hyVd⟩
      have hyu : y ≠ u := fun h ↦ (Finset.mem_filter.mp hu).2 (h ▸ hyVd)
      simp [boxSiteMerge, hy1, hy2, e, restrictFn, toSum, setCoord_of_ne _ _ hyu]
    · have hy1 : y ∈ (cubeFinset d N).filter (fun v ↦ v ∉ sublatticeVd d) :=
        Finset.mem_filter.mpr ⟨hyF, hyVd⟩
      by_cases hyu : y = u
      · subst hyu; simp [boxSiteMerge, hy1, e, restrictFn]
      · simp [boxSiteMerge, hy1, e, restrictFn, toSum,
          setCoord_of_ne _ _ (fun h : (⟨y, hy1⟩ : S₁) = ⟨u, hu⟩ ↦ hyu (congrArg Subtype.val h)),
          setCoord_of_ne _ _ hyu]
  have hmerge_update2 : ∀ (ω : SiteConfig d) (v : S₂) (b : Bool) (y : Fin d → ℤ),
      y ∈ cubeBox d N →
      boxSiteMerge ((e (restrictFn ω)).1, setCoord (e (restrictFn ω)).2 v b) y =
        setCoord ω v.1 b y := by
    intro ω ⟨v, hv⟩ b y hy
    have hyF : y ∈ cubeFinset d N := mem_cubeFinset.mpr hy
    by_cases hyVd : y ∈ sublatticeVd d
    · have hy1 : y ∉ (cubeFinset d N).filter (fun w ↦ w ∉ sublatticeVd d) :=
        fun h ↦ (Finset.mem_filter.mp h).2 hyVd
      have hy2 : y ∈ (cubeFinset d N).filter (fun w ↦ w ∈ sublatticeVd d) :=
        Finset.mem_filter.mpr ⟨hyF, hyVd⟩
      by_cases hyv : y = v
      · subst hyv; simp [boxSiteMerge, hy1, hy2, e, restrictFn]
      · simp [boxSiteMerge, hy1, hy2, e, restrictFn, toSum,
          setCoord_of_ne _ _ (fun h : (⟨y, hy2⟩ : S₂) = ⟨v, hv⟩ ↦ hyv (congrArg Subtype.val h)),
          setCoord_of_ne _ _ hyv]
    · have hy1 : y ∈ (cubeFinset d N).filter (fun w ↦ w ∉ sublatticeVd d) :=
        Finset.mem_filter.mpr ⟨hyF, hyVd⟩
      have hyv : y ≠ v := fun h ↦ hyVd (h ▸ (Finset.mem_filter.mp hv).2)
      simp [boxSiteMerge, hy1, e, restrictFn, toSum, setCoord_of_ne _ _ hyv]
  constructor
  · intro u
    have hm : MeasurableSet (edgePivotalSet E u) := measurableSet_edgePivotalSet hmE u
    have hpre : (e ∘ restrictFn) ⁻¹' edgePivotalSet E u = pivotalSet (boxAvoidEvent d M N) u.1 := by
      ext ω
      simp only [Set.mem_preimage, mem_edgePivotalSet, mem_pivotalSet, E, Function.comp_apply]
      rw [dependsOn_boxAvoidEvent d M N _ (setCoord ω u.1 true) (fun y hy ↦
            hmerge_update1 ω u true y (mem_cubeFinset.mp hy)),
        dependsOn_boxAvoidEvent d M N _ (setCoord ω u.1 false) (fun y hy ↦
            hmerge_update1 ω u false y (mem_cubeFinset.mp hy))]
    rw [← hPhi, measureReal_def, measureReal_def,
      Measure.map_apply (e.measurable.comp hmeas_rest) hm, hpre]
  · intro x
    have hm : MeasurableSet (vertexPivotalSet E x) := measurableSet_vertexPivotalSet hmE x
    have hpre : (e ∘ restrictFn) ⁻¹' vertexPivotalSet E x =
        pivotalSet (boxAvoidEvent d M N) x.1 := by
      ext ω
      simp only [Set.mem_preimage, mem_vertexPivotalSet, mem_pivotalSet, E, Function.comp_apply]
      rw [dependsOn_boxAvoidEvent d M N _ (setCoord ω x.1 true) (fun y hy ↦
            hmerge_update2 ω x true y (mem_cubeFinset.mp hy)),
        dependsOn_boxAvoidEvent d M N _ (setCoord ω x.1 false) (fun y hy ↦
            hmerge_update2 ω x false y (mem_cubeFinset.mp hy))]
    rw [← hPhi, measureReal_def, measureReal_def,
      Measure.map_apply (e.measurable.comp hmeas_rest) hm, hpre]

private lemma betaBox_comparison_ineq {d n : ℕ}
    {r₁ r₂ a : ℝ} (hr₁ : 0 < r₁) (hr₂ : r₂ < 1) (ha : 0 < a)
    (hpiv : ∀ {p q : unitInterval}, (p : ℝ) ∈ Set.Icc r₁ r₂ →
      (q : ℝ) ∈ Set.Icc r₁ r₂ → ∀ {M N : ℕ}, n < M → M < N →
      (∑ u ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d),
          (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) u)) ≤
        a * (∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          (disturbedProb d p q).real (pivotalSet (boxAvoidEvent d M N) u_bar)))
    {t₁ t₂ : ℝ} {s₁ s₂ : unitInterval} (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂)
    (ht1_mem : t₁ ∈ Set.Icc r₁ r₂) (ht2_mem : t₂ ∈ Set.Icc r₁ r₂)
    (hs1_mem : (s₁ : ℝ) ∈ Set.Icc r₁ r₂) (hs2_mem : (s₂ : ℝ) ∈ Set.Icc r₁ r₂)
    (hslope : t₂ - t₁ ≤ (1 / a) * ((s₂ : ℝ) - (s₁ : ℝ)))
    {M N : ℕ} (hnM : n < M) (hMN : M < N) :
    betaBox d M N ⟨t₂, le_trans hr₁.le ht2_mem.1, le_trans ht2_mem.2 hr₂.le⟩ s₁ ≤
      betaBox d M N ⟨t₁, le_trans hr₁.le ht1_mem.1, le_trans ht1_mem.2 hr₂.le⟩ s₂ := by
  let t₁u : unitInterval := ⟨t₁, le_trans hr₁.le ht1_mem.1, le_trans ht1_mem.2 hr₂.le⟩
  let t₂u : unitInterval := ⟨t₂, le_trans hr₁.le ht2_mem.1, le_trans ht2_mem.2 hr₂.le⟩
  let S₁ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d))
  let S₂ : Type := ↥((cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d))
  let E : Set ((S₁ → Bool) × (S₂ → Bool)) :=
    boxSiteMerge (d := d) (N := N) ⁻¹' boxAvoidEvent d M N
  have hE_upper : IsUpperSet E := fun z z' hle hz ↦ by
    refine isUpperSet_boxAvoidEvent d M N (fun x ↦ ?_) hz
    by_cases hx1 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∉ sublatticeVd d)
    · dsimp only [boxSiteMerge]; rw [dite_eq_left hx1, dite_eq_left hx1]
      exact hle.1 ⟨x, hx1⟩
    · by_cases hx2 : x ∈ (cubeFinset d N).filter (fun u ↦ u ∈ sublatticeVd d)
      · dsimp only [boxSiteMerge]
        rw [dite_eq_right hx1, dite_eq_left hx2, dite_eq_right hx1, dite_eq_left hx2]
        exact hle.2 ⟨x, hx2⟩
      · dsimp only [boxSiteMerge]
        rw [dite_eq_right hx1, dite_eq_right hx2, dite_eq_right hx1, dite_eq_right hx2]
  have hE_dep : ∀ z z' : (S₁ → Bool) × (S₂ → Bool),
      (∀ e ∈ (Finset.univ : Finset S₁), z.1 e = z'.1 e) →
      (∀ x ∈ (Finset.univ : Finset S₂), z.2 x = z'.2 x) → (z ∈ E ↔ z' ∈ E) :=
    boxSiteMerge_dependsOn
  let pFn : S₁ → ℝ → unitInterval := fun _ u ↦ Set.projIcc 0 1 zero_le_one u
  have hp_deriv : ∀ e ∈ (Finset.univ : Finset S₁), ∀ u ∈ Set.Icc t₁ t₂,
      HasDerivAt (fun v ↦ (pFn e v : ℝ)) 1 u := fun e _ u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le hr₁ (ht1_mem.1.trans hu.1)
    have hu1 : u < 1 := lt_of_le_of_lt (hu.2.trans ht2_mem.2) hr₂
    have hev : (fun v ↦ (pFn e v : ℝ)) =ᶠ[𝓝 u] id := by
      filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hv.1.le, hv.2.le⟩)
    exact (hasDerivAt_id u).congr_of_eventuallyEq hev
  have hcomp : ∀ u ∈ Set.Icc t₁ t₂, ∀ s ∈ Set.Icc s₁ s₂,
      (1 / a) * (∑ e ∈ (Finset.univ : Finset S₁), (1 : ℝ) *
          ((bernoulliProdMeasure (fun e ↦ pFn e u)).prod
            (bernoulliHomMeasure S₂ s)).real (edgePivotalSet E e)) ≤
        ∑ x ∈ (Finset.univ : Finset S₂),
          ((bernoulliProdMeasure (fun e ↦ pFn e u)).prod
            (bernoulliHomMeasure S₂ s)).real (vertexPivotalSet E x) := fun u hu s hs_mem ↦ by
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hr₁.le (ht1_mem.1.trans hu.1), le_trans (hu.2.trans ht2_mem.2) hr₂.le⟩
    let uu : unitInterval := ⟨u, hu01⟩
    have hpFn_eq : (fun e : S₁ ↦ pFn e u) = fun _ : S₁ ↦ uu := funext fun _ ↦
      Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hu01))
    rw [hpFn_eq]
    obtain ⟨hEdge, hVert⟩ := prod_pivotal_eq_disturbed (d := d) (M := M) (N := N) uu s
    have hL : (∑ e : S₁, (1 : ℝ) * ((bernoulliProdMeasure (fun _ : S₁ ↦ uu)).prod
        (bernoulliHomMeasure S₂ s)).real (edgePivotalSet E e)) =
        ∑ u_i ∈ (cubeFinset d N).filter (fun u_i ↦ u_i ∉ sublatticeVd d),
          (disturbedProb d uu s).real (pivotalSet (boxAvoidEvent d M N) u_i) := by
      refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans
        (Finset.sum_coe_sort ((cubeFinset d N).filter fun v ↦ v ∉ sublatticeVd d) _)
      rw [one_mul]; exact hEdge e
    have hR : (∑ x : S₂, ((bernoulliProdMeasure (fun _ : S₁ ↦ uu)).prod
        (bernoulliHomMeasure S₂ s)).real (vertexPivotalSet E x)) =
        ∑ u_bar ∈ (cubeFinset d N).filter (fun u_bar ↦ u_bar ∈ sublatticeVd d),
          (disturbedProb d uu s).real (pivotalSet (boxAvoidEvent d M N) u_bar) := by
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
        (Finset.sum_coe_sort ((cubeFinset d N).filter fun v ↦ v ∈ sublatticeVd d) _)
      exact hVert x
    rw [hL, hR]
    have hu_r : (uu : ℝ) ∈ Set.Icc r₁ r₂ := ⟨ht1_mem.1.trans hu.1, hu.2.trans ht2_mem.2⟩
    have hs_r : (s : ℝ) ∈ Set.Icc r₁ r₂ :=
      ⟨hs1_mem.1.trans (show (s₁ : ℝ) ≤ (s : ℝ) from hs_mem.1),
       (show (s : ℝ) ≤ (s₂ : ℝ) from hs_mem.2).trans hs2_mem.2⟩
    have hp := hpiv hu_r hs_r hnM hMN
    rw [one_div, inv_mul_le_iff₀ ha]
    exact hp
  have hmain := bernoulliProdMeasure_prod_le_of_pivotal_comparison hE_upper hE_dep
    ht hs (one_div_pos.mpr ha) hslope hp_deriv (fun _ _ _ _ ↦ zero_le_one) hcomp
  have hp2 : (fun e : S₁ ↦ pFn e t₂) = fun _ : S₁ ↦ t₂u := funext fun _ ↦
    Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t₂u.2))
  have hp1 : (fun e : S₁ ↦ pFn e t₁) = fun _ : S₁ ↦ t₁u := funext fun _ ↦
    Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t₁u.2))
  rw [hp2, hp1] at hmain
  rw [betaBox_eq_finiteSumProd t₂u s₁, betaBox_eq_finiteSumProd t₁u s₂]
  exact hmain

/-- **Proposition `prp:strictdisturbedinequality`**: in dimension $d \ge 2$, if
$f : [0, 1] \to [0, 1]$ is continuous and satisfies $f(p) < p$ for every $p \in (0, 1)$
(generalizing the paper's monotonicity and $f(0) = 0, f(1) = 1$ assumptions, which are not needed
for the strict inequality on the `sSup` threshold), then $p_c(d) < p_c(f, d)$. -/
theorem halfOrthantPc_lt_disturbedPc {d : ℕ} (hd : 2 ≤ d) {f : unitInterval → unitInterval}
    (hf_cont : Continuous f)
    (hf_lt : ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → (f p : ℝ) < (p : ℝ)) :
    halfOrthantPc d < disturbedPc d f := by
  have hpc_pos : 0 < halfOrthantPc d := halfOrthantPc_pos hd
  have hpc_lt1 : halfOrthantPc d < 1 := halfOrthantPc_lt_one (by omega : 1 ≤ d)
  let ε₀ : ℝ := (min (halfOrthantPc d) (1 - halfOrthantPc d)) / 4
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have h2ε₀_gt0 : 0 < halfOrthantPc d - 2 * ε₀ := by
    have : ε₀ ≤ halfOrthantPc d / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have h2ε₀_lt1 : halfOrthantPc d + 2 * ε₀ < 1 := by
    have : ε₀ ≤ (1 - halfOrthantPc d) / 4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let r₁ : ℝ := halfOrthantPc d - ε₀
  let r₂ : ℝ := halfOrthantPc d + ε₀
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_lt1 : r₂ < 1 := by linarith
  let n : ℕ := sublatticePrime d + 5
  have hn : sublatticePrime d + 4 < n := by omega
  obtain ⟨a, ha_pos, hpiv⟩ := exists_pivotal_ratio_bound hd hn hr₁_pos hr₂_lt1
  let pcu : unitInterval := ⟨halfOrthantPc d, hpc_pos.le, hpc_lt1.le⟩
  have hgap : 0 < (pcu : ℝ) - (f pcu : ℝ) := sub_pos.mpr (hf_lt pcu hpc_pos hpc_lt1)
  have hcont_at : ContinuousAt (fun x : ℝ ↦ (f (Set.projIcc 0 1 zero_le_one x) : ℝ))
      (halfOrthantPc d) :=
    (continuous_subtype_val.comp (hf_cont.comp continuous_projIcc)).continuousAt
  have hlim_zero : Tendsto (fun δ : ℝ ↦ ((halfOrthantPc d - δ / 2) - a * δ) -
      (f (Set.projIcc 0 1 zero_le_one (halfOrthantPc d + δ / 2)) : ℝ))
      (𝓝 0) (𝓝 ((pcu : ℝ) - (f pcu : ℝ))) := by
    have ht1 : Tendsto (fun δ : ℝ ↦ (halfOrthantPc d - δ / 2) - a * δ) (𝓝 0)
        (𝓝 (halfOrthantPc d)) := by
      have hc : Continuous (fun δ : ℝ ↦ (halfOrthantPc d - δ / 2) - a * δ) := by continuity
      have h0 := hc.continuousAt (x := (0 : ℝ)).tendsto
      simpa using h0
    have ht2 : Tendsto (fun δ : ℝ ↦
        (f (Set.projIcc 0 1 zero_le_one (halfOrthantPc d + δ / 2)) : ℝ))
        (𝓝 0) (𝓝 (f pcu : ℝ)) := by
      have harg : Tendsto (fun δ : ℝ ↦ halfOrthantPc d + δ / 2) (𝓝 0) (𝓝 (halfOrthantPc d)) := by
        have hc : Continuous (fun δ : ℝ ↦ halfOrthantPc d + δ / 2) := by continuity
        have h0 := hc.continuousAt (x := (0 : ℝ)).tendsto
        simpa using h0
      have hpj : Set.projIcc 0 1 zero_le_one (halfOrthantPc d) = pcu :=
        Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one pcu.2))
      have hcomp := hcont_at.tendsto.comp harg
      rw [hpj] at hcomp
      exact hcomp
    simpa [pcu] using ht1.sub ht2
  have hev_pos := hlim_zero.eventually (Ioi_mem_nhds hgap)
  rw [Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨η, hη_pos, hη_ball⟩ := hev_pos
  let δ : ℝ := min (η / 2) (ε₀ / (2 * (a + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_η : δ < η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_bound : δ * (a + 1) ≤ ε₀ / 2 := by
    have h1 : δ ≤ ε₀ / (2 * (a + 1)) := min_le_right _ _
    calc
      δ * (a + 1) ≤ (ε₀ / (2 * (a + 1))) * (a + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε₀ / 2 := by field_simp [show (a + 1 : ℝ) ≠ 0 by positivity]
  have hδ_le_eps : δ ≤ ε₀ / 2 := by nlinarith
  have haδ_le_eps : a * δ ≤ ε₀ / 2 := by nlinarith
  have hδ_ball : dist δ 0 < η := by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_η
  have h_strict_lt : (f (Set.projIcc 0 1 zero_le_one (halfOrthantPc d + δ / 2)) : ℝ) <
      (halfOrthantPc d - δ / 2) - a * δ := sub_pos.mp (hη_ball hδ_ball)
  let t₁ : ℝ := halfOrthantPc d - δ / 2
  let t₂ : ℝ := halfOrthantPc d + δ / 2
  let s₁R : ℝ := t₁ - a * δ
  let s₂R : ℝ := t₁
  have ht1_mem : t₁ ∈ Set.Icc r₁ r₂ := ⟨by dsimp [t₁, r₁]; linarith, by dsimp [t₁, r₂]; linarith⟩
  have ht2_mem : t₂ ∈ Set.Icc r₁ r₂ := ⟨by dsimp [t₂, r₁]; linarith, by dsimp [t₂, r₂]; linarith⟩
  have hs1_mem : s₁R ∈ Set.Icc r₁ r₂ :=
    ⟨by dsimp [s₁R, t₁, r₁]; linarith, by dsimp [s₁R, t₁, r₂]; nlinarith⟩
  have hs2_mem : s₂R ∈ Set.Icc r₁ r₂ := ht1_mem
  let t₁u : unitInterval := ⟨t₁, le_trans hr₁_pos.le ht1_mem.1, le_trans ht1_mem.2 hr₂_lt1.le⟩
  let t₂u : unitInterval := ⟨t₂, le_trans hr₁_pos.le ht2_mem.1, le_trans ht2_mem.2 hr₂_lt1.le⟩
  let s₁u : unitInterval := ⟨s₁R, le_trans hr₁_pos.le hs1_mem.1, le_trans hs1_mem.2 hr₂_lt1.le⟩
  let s₂u : unitInterval := t₁u
  have hf_t2_eq : (f t₂u : ℝ) = (f (Set.projIcc 0 1 zero_le_one t₂) : ℝ) := by
    have hpj : Set.projIcc 0 1 zero_le_one t₂ = t₂u :=
      Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem zero_le_one t₂u.2))
    rw [hpj]
  have h_f_lt_s1 : f t₂u ≤ s₁u := by
    change (f t₂u : ℝ) ≤ s₁R
    rw [hf_t2_eq]; exact h_strict_lt.le
  have hbox_le : ∀ {M N : ℕ}, n < M → M < N → betaBox d M N t₂u s₁u ≤ betaBox d M N t₁u s₂u :=
    fun {M N} hnM hMN ↦ betaBox_comparison_ineq hr₁_pos hr₂_lt1 ha_pos hpiv
      (by dsimp [t₁, t₂]; linarith) (by change s₁R ≤ t₁; dsimp [s₁R]; nlinarith)
      ht1_mem ht2_mem hs1_mem hs2_mem
      (by have hs_diff : (s₂u : ℝ) - (s₁u : ℝ) = a * δ := by
            change t₁ - (t₁ - a * δ) = a * δ; ring
          have ht_diff : t₂ - t₁ = δ := by dsimp [t₁, t₂]; ring
          rw [hs_diff, ht_diff, one_div, inv_mul_cancel_left₀ ha_pos.ne'])
      hnM hMN
  have hlim_le : disturbedBeta d t₂u s₁u ≤ disturbedBeta d t₁u s₂u := by
    have hL := tendsto_betaBox d t₂u s₁u
    have hR := tendsto_betaBox d t₁u s₂u
    have hM_le : ∀ M : ℕ, n < M →
        limUnder atTop (fun N ↦ betaBox d M N t₂u s₁u) ≤
          limUnder atTop (fun N ↦ betaBox d M N t₁u s₂u) := fun M hM ↦ by
      have htL : Tendsto (fun N ↦ betaBox d M N t₂u s₁u) atTop
          (𝓝 (limUnder atTop (fun N ↦ betaBox d M N t₂u s₁u))) := by
        have hanti : Antitone (fun N ↦ boxAvoidEvent d M N) := fun N₁ N₂ hN ω hω ↦ by
          rw [mem_boxAvoidEvent, Set.disjoint_left] at hω ⊢
          intro w hw hws
          exact hω (envClusterIn_mono Set.Subset.rfl Set.Subset.rfl (cubeBox_mono hN) ω 0 hw) hws
        have htd : Tendsto (fun N ↦ betaBox d M N t₂u s₁u) atTop
            (𝓝 ((disturbedProb d t₂u s₁u).real (⋂ N, boxAvoidEvent d M N))) :=
          tendsto_measureReal_iInter_atTop (disturbedProb d t₂u s₁u)
            (fun N ↦ measurableSet_boxAvoidEvent d M N) hanti
        rwa [htd.limUnder_eq]
      have htR : Tendsto (fun N ↦ betaBox d M N t₁u s₂u) atTop
          (𝓝 (limUnder atTop (fun N ↦ betaBox d M N t₁u s₂u))) := by
        have hanti : Antitone (fun N ↦ boxAvoidEvent d M N) := fun N₁ N₂ hN ω hω ↦ by
          rw [mem_boxAvoidEvent, Set.disjoint_left] at hω ⊢
          intro w hw hws
          exact hω (envClusterIn_mono Set.Subset.rfl Set.Subset.rfl (cubeBox_mono hN) ω 0 hw) hws
        have htd : Tendsto (fun N ↦ betaBox d M N t₁u s₂u) atTop
            (𝓝 ((disturbedProb d t₁u s₂u).real (⋂ N, boxAvoidEvent d M N))) :=
          tendsto_measureReal_iInter_atTop (disturbedProb d t₁u s₂u)
            (fun N ↦ measurableSet_boxAvoidEvent d M N) hanti
        rwa [htd.limUnder_eq]
      exact le_of_tendsto_of_tendsto htL htR
        (eventually_atTop.mpr ⟨M + 1, fun N hN ↦ hbox_le hM (by omega)⟩)
    exact le_of_tendsto_of_tendsto hL hR (eventually_atTop.mpr ⟨n + 1, hM_le⟩)
  have htheta_t1 : disturbedTheta d t₁u s₂u = 1 := by
    have hpc_gt : (t₁u : ℝ) < halfOrthantPc d := by dsimp [t₁u, t₁]; linarith
    have hae := ae_halfOrthantCluster_eq_univ_of_lt_pc (by omega : 1 ≤ d) hpc_gt
    have hprob1 : halfOrthantProb d t₁u (halfOrthantFullEvent d 0) = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_halfOrthantFullEvent d 0)).mp (ae_iff.mp hae)
    rw [disturbedTheta_def, disturbedProb_diag, measureReal_def, hprob1]
    simp
  have hbeta_t1 : disturbedBeta d t₁u s₂u = 0 := by rw [disturbedBeta_def, htheta_t1]; norm_num
  have hbeta_t2_nonneg : 0 ≤ disturbedBeta d t₂u s₁u := by
    rw [disturbedBeta_def]
    linarith [show disturbedTheta d t₂u s₁u ≤ 1 from measureReal_le_one]
  have hbeta_t2 : disturbedBeta d t₂u s₁u = 0 :=
    le_antisymm (hlim_le.trans_eq hbeta_t1) hbeta_t2_nonneg
  have htheta_f : disturbedTheta d t₂u (f t₂u) = 1 := by
    have h1 : disturbedTheta d t₂u s₁u = 1 := by rw [disturbedBeta_def] at hbeta_t2; linarith
    have hle : disturbedTheta d t₂u s₁u ≤ disturbedTheta d t₂u (f t₂u) :=
      disturbedTheta_anti le_rfl h_f_lt_s1
    exact le_antisymm measureReal_le_one (h1 ▸ hle)
  have hpos_f : 0 < disturbedTheta d t₂u (f t₂u) := by rw [htheta_f]; norm_num
  have hpc_le : t₂ ≤ disturbedPc d f := by
    rw [disturbedPc_def]
    refine le_csSup ⟨1, fun _ ⟨hp, _⟩ ↦ hp.2⟩ ⟨t₂u.2, hpos_f⟩
  have hlt : halfOrthantPc d < t₂ := by dsimp [t₂]; linarith
  exact lt_of_lt_of_le hlt hpc_le

end StrictDisturbedInequality

/-! ### Concrete Intended-Domain Non-Vacuity Witness on $\mathbb{Z}^2$ -/

section ConcreteWitness

private noncomputable def zetaMapTwo (p : unitInterval) : unitInterval :=
  ⟨(p : ℝ) * (1 - (1 - (p : ℝ)) ^ 3), by
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    have h1 : 0 ≤ 1 - (p : ℝ) := by linarith
    have h2 : 1 - (p : ℝ) ≤ 1 := by linarith
    have hpow0 : 0 ≤ (1 - (p : ℝ)) ^ 3 := pow_nonneg h1 3
    have hpow1 : (1 - (p : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ h1 h2
    exact ⟨mul_nonneg hp0 (by linarith), by nlinarith⟩⟩

/-- Concrete witness on $\mathbb{Z}^2$: for $f(p) = p(1 - (1 - p)^3)$, all hypotheses of
`halfOrthantPc_lt_disturbedPc` (`prp:strictdisturbedinequality`) hold on $\mathbb{Z}^2$, yielding
$p_c(2) < p_c(f, 2)$. -/
theorem enhancement_witness_fin2 :
    let f : unitInterval → unitInterval := fun p ↦
      ⟨(p : ℝ) * (1 - (1 - (p : ℝ)) ^ 3), by
        have hp0 : 0 ≤ (p : ℝ) := p.2.1
        have hp1 : (p : ℝ) ≤ 1 := p.2.2
        have h1 : 0 ≤ 1 - (p : ℝ) := by linarith
        have h2 : 1 - (p : ℝ) ≤ 1 := by linarith
        have hpow0 : 0 ≤ (1 - (p : ℝ)) ^ 3 := pow_nonneg h1 3
        have hpow1 : (1 - (p : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ h1 h2
        exact ⟨mul_nonneg hp0 (by linarith), by nlinarith⟩⟩
    Continuous f ∧ Monotone f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      (∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → (f p : ℝ) < (p : ℝ)) ∧
      halfOrthantPc 2 < disturbedPc 2 f := by
  intro f
  have hcont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.mul
      (continuous_const.sub ((continuous_const.sub continuous_subtype_val).pow 3))
  have hmono : Monotone f := fun p q hpq ↦ by
    change (p : ℝ) * (1 - (1 - (p : ℝ)) ^ 3) ≤ (q : ℝ) * (1 - (1 - (q : ℝ)) ^ 3)
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hq1 : (q : ℝ) ≤ 1 := q.2.2
    have hle : (p : ℝ) ≤ (q : ℝ) := hpq
    have h1p : 0 ≤ 1 - (p : ℝ) := by linarith [p.2.2]
    have h1q : 0 ≤ 1 - (q : ℝ) := by linarith
    have hpow : (1 - (q : ℝ)) ^ 3 ≤ (1 - (p : ℝ)) ^ 3 := pow_le_pow_left₀ h1q (by linarith) 3
    have hfac_p : 0 ≤ 1 - (1 - (p : ℝ)) ^ 3 := by nlinarith [pow_nonneg h1p 2]
    exact mul_le_mul hle (by linarith) hfac_p (by linarith)
  have hf0 : f 0 = 0 := Subtype.ext (by simp [f])
  have hf1 : f 1 = 1 := Subtype.ext (by simp [f])
  have hlt : ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → (f p : ℝ) < (p : ℝ) := by
    intro p hp0 hp1
    have hpos : 0 < (1 - (p : ℝ)) ^ 3 := pow_pos (by linarith) 3
    change (p : ℝ) * (1 - (1 - (p : ℝ)) ^ 3) < (p : ℝ)
    nlinarith
  exact ⟨hcont, hmono, hf0, hf1, hlt, halfOrthantPc_lt_disturbedPc le_rfl hcont hlt⟩

end ConcreteWitness

end Papers.arxiv_2208_13115
