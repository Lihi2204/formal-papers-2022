module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Allaart, Taylor Jones, "Box-counting
   dimension and differentiability of box-like statistically self-affine functions",
   arXiv:2208.00035v1, https://arxiv.org/abs/2208.00035v1, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126909. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2208_00035.StoppingSet

/-!
# Cube and Square Covering Numbers, Box-Counting Dimension Bridges, and Stopping-Set Bounds

This module formalizes axis-parallel cube and square covering numbers and box-counting dimensions
on $\mathbb{R}^d$ and $\mathbb{R}^2$, bridges planar box-counting dimensions to the canonical
pseudometric dimensions `Metric.upperBoxDim` and `Metric.lowerBoxDim` on $\mathbb{R} \times
\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)` via exponential scale discretization, proves the sharp
repaired stopping-set box-counting inequalities for continuous function graphs over unit
partitions, and establishes deterministic covering bounds used in the errata disproofs.

## Main declarations

* `Papers.«arxiv-2208.00035».IsAxisCube`, `Papers.«arxiv-2208.00035».HasCubeCover`,
  `Papers.«arxiv-2208.00035».cubeCoveringNumber`,
  `Papers.«arxiv-2208.00035».upperBoxCountingDim`,
  `Papers.«arxiv-2208.00035».lowerBoxCountingDim`,
  `Papers.«arxiv-2208.00035».HasBoxCountingDim`: axis-parallel cube covers, cube covering
  numbers $N_\delta(E)$, and upper/lower/exact box-counting dimensions on $\mathrm{Fin}\, d \to
  \mathbb{R}$.
* `Papers.«arxiv-2208.00035».IsPlanarSquare`,
  `Papers.«arxiv-2208.00035».HasSquareCover`,
  `Papers.«arxiv-2208.00035».squareCoveringNumber`,
  `Papers.«arxiv-2208.00035».planarUpperBoxCountingDim`,
  `Papers.«arxiv-2208.00035».planarLowerBoxCountingDim`,
  `Papers.«arxiv-2208.00035».HasPlanarBoxCountingDim`,
  `Papers.«arxiv-2208.00035».planarToFin2`: planar square specialization on
  $\mathbb{R} \times \mathbb{R}$ and exact isometric transfer to $d = 2$.
* `Papers.«arxiv-2208.00035».toEuclidean2`,
  `Papers.«arxiv-2208.00035».biLipschitzWith_toEuclidean2`,
  `Papers.«arxiv-2208.00035».hasPlanarBoxCountingDim_of_tendsto_pow`,
  `Papers.«arxiv-2208.00035».planarBoxCountingDim_bridge_of_tendsto_pow`: geometric
  discretization along $r^n$ and bi-Lipschitz bridges to `Metric.upperBoxDim` and
  `Metric.lowerBoxDim` on $\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.
* `Papers.«arxiv-2208.00035».UnitPartition.le_squareCoveringNumber_scaleStoppingSet`,
  `Papers.«arxiv-2208.00035».UnitPartition.squareCoveringNumber_scaleStoppingSet_le`,
  `UnitPartition.squareCoveringNumber_scaleStoppingSet_le_of_wordLen_eq`,
  `Papers.«arxiv-2208.00035».UnitPartition.squareCoveringNumber_scaleStoppingSet_sandwich`,
  `Papers.«arxiv-2208.00035».tendsto_log_squareCoveringNumber_of_sandwich`: deterministic
  stopping-set box-counting bounds and logarithmic dimension limit.
* `Papers.«arxiv-2208.00035».squareCoveringNumber_monotoneOn_le`,
  `Papers.«arxiv-2208.00035».sum_osc_div_le_squareCoveringNumber_of_separated`:
  staircase upper bound $N_{1/K}(G) \le 2K - 1$ for monotone $[0, 1]$-valued functions and
  separated-interval oscillation lower bound for errata counterexamples.

## Source correspondence

* `random-self-affine-functions.tex`:
  - Section 2, lines 338--349 (cube covering number $N_\delta(E)$ and upper, lower, and exact
    box-counting dimensions $\overline{\dim}_{\mathrm{B}}\, E$, $\underline{\dim}_{\mathrm{B}}\, E$,
    $\dim_{\mathrm{B}}\, E$): `IsAxisCube`, `HasCubeCover`, `cubeCoveringNumber`,
    `upperBoxCountingDim`, `lowerBoxCountingDim`, `HasBoxCountingDim`, `IsPlanarSquare`,
    `HasSquareCover`, `squareCoveringNumber`, `planarUpperBoxCountingDim`,
    `planarLowerBoxCountingDim`, `HasPlanarBoxCountingDim`.
  - `\label{counting of boxes}` (stopping-set box-counting estimates for $N_{\delta^n}(G)$ in terms
    of $X_n = \sum_{\omega \in Q_n} h_\omega l_\omega^{s-1}$):
    `UnitPartition.le_squareCoveringNumber_scaleStoppingSet`,
    `UnitPartition.squareCoveringNumber_scaleStoppingSet_le`,
    `UnitPartition.squareCoveringNumber_scaleStoppingSet_le_of_wordLen_eq`,
    `UnitPartition.squareCoveringNumber_scaleStoppingSet_sandwich`.
  - `\label{box thm}` and `\label{eq:Z-sandwich}` (exponential discretization along $\delta^n$ and
    logarithmic limit $\lim_{n \to \infty} \frac{\log N_{\delta^n}(G)}{-n \log \delta} = s$):
    `tendsto_log_squareCoveringNumber_of_sandwich`, `hasPlanarBoxCountingDim_of_tendsto_pow`,
    `planarBoxCountingDim_bridge_of_tendsto_pow`.

## Formalization notes

In `\label{counting of boxes}`, the stated prefactors $\delta^{-1}$ on the lower bound and $1$ on
the upper bound require replacement by $(\delta^{-1} + 2)^{-1}$ (accounting for boundary basic
intervals straddling a $\delta^n$-square and dividing rather than multiplying by the horizontal
overlap multiplicity) and $\delta^{1 - s}$ (accounting for $\delta^{n+1} < l_\omega \le \delta^n$
when $s > 1$ on non-uniform partitions); see `README.md#formalization-notes`. Neither
prefactor depends on $n$, so `\label{box thm}` holds unchanged.
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_00035

/-! ### Cube covering numbers and box-counting dimensions on `Fin d → ℝ` -/

/-- A subset $Q \subseteq \mathbb{R}^d$ is a closed axis-parallel cube of side length $\delta$ if
$Q = \prod_{i=0}^{d-1} [u_i, u_i + \delta]$ for some lower corner $u : \mathrm{Fin}\, d \to
\mathbb{R}$. -/
def IsAxisCube (d : ℕ) (δ : ℝ) (Q : Set (Fin d → ℝ)) : Prop :=
  ∃ u : Fin d → ℝ, Q = Set.pi Set.univ fun i ↦ Icc (u i) (u i + δ)

theorem isAxisCube_def (d : ℕ) (δ : ℝ) (Q : Set (Fin d → ℝ)) :
    IsAxisCube d δ Q = ∃ u : Fin d → ℝ, Q = Set.pi Set.univ fun i ↦ Icc (u i) (u i + δ) := rfl

@[simp, grind =]
theorem isAxisCube_iff {d : ℕ} {δ : ℝ} {Q : Set (Fin d → ℝ)} :
    IsAxisCube d δ Q ↔ ∃ u : Fin d → ℝ, Q = Set.pi Set.univ fun i ↦ Icc (u i) (u i + δ) :=
  Iff.rfl

/-- A subset $E \subseteq \mathbb{R}^d$ admits a cover by $k$ closed axis-parallel cubes of side
length $\delta$. -/
def HasCubeCover (d : ℕ) (δ : ℝ) (E : Set (Fin d → ℝ)) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set (Fin d → ℝ), (∀ j, IsAxisCube d δ (C j)) ∧ E ⊆ ⋃ j, C j

theorem hasCubeCover_def (d : ℕ) (δ : ℝ) (E : Set (Fin d → ℝ)) (k : ℕ) :
    HasCubeCover d δ E k =
      ∃ C : Fin k → Set (Fin d → ℝ), (∀ j, IsAxisCube d δ (C j)) ∧ E ⊆ ⋃ j, C j := rfl

@[simp, grind =]
theorem hasCubeCover_iff {d : ℕ} {δ : ℝ} {E : Set (Fin d → ℝ)} {k : ℕ} :
    HasCubeCover d δ E k ↔
      ∃ C : Fin k → Set (Fin d → ℝ), (∀ j, IsAxisCube d δ (C j)) ∧ E ⊆ ⋃ j, C j := Iff.rfl

@[grind .]
theorem hasCubeCover_empty (d : ℕ) (δ : ℝ) (k : ℕ) :
    HasCubeCover d δ (∅ : Set (Fin d → ℝ)) k :=
  ⟨fun _ ↦ Set.pi Set.univ fun _ ↦ Icc 0 δ, fun _ ↦ ⟨0, by simp⟩, empty_subset _⟩

/-- Monotonicity of `HasCubeCover` in the cover cardinality $k$. -/
theorem HasCubeCover.mono_nat {d : ℕ} {δ : ℝ} {E : Set (Fin d → ℝ)} {k₁ k₂ : ℕ}
    (h : HasCubeCover d δ E k₁) (hk : k₁ ≤ k₂) : HasCubeCover d δ E k₂ := by
  rcases h with ⟨C, hC, hsub⟩
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · have hE : E = ∅ := eq_empty_of_subset hsub (by simp)
    subst hE
    exact hasCubeCover_empty d δ k₂
  · refine ⟨fun j ↦ if hj : j.1 < k₁ then C ⟨j.1, hj⟩ else C ⟨0, hk₁⟩, fun j ↦ ?_,
      hsub.trans fun x hx ↦ ?_⟩
    · dsimp only
      split_ifs with hj
      · exact hC ⟨j.1, hj⟩
      · exact hC ⟨0, hk₁⟩
    · rcases mem_iUnion.mp hx with ⟨i, hxi⟩
      refine mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hk⟩, ?_⟩
      simpa [i.2] using hxi

/-- Subset monotonicity of `HasCubeCover`. -/
theorem HasCubeCover.mono_set {d : ℕ} {δ : ℝ} {E₁ E₂ : Set (Fin d → ℝ)} {k : ℕ}
    (h : HasCubeCover d δ E₂ k) (hsub : E₁ ⊆ E₂) : HasCubeCover d δ E₁ k :=
  let ⟨C, hC, hcov⟩ := h; ⟨C, hC, hsub.trans hcov⟩

/-- Scale monotonicity of `HasCubeCover`: enlarging $\delta$ preserves cube covers. -/
theorem HasCubeCover.mono_scale {d : ℕ} {δ₁ δ₂ : ℝ} {E : Set (Fin d → ℝ)} {k : ℕ}
    (h : HasCubeCover d δ₁ E k) (hδ : δ₁ ≤ δ₂) : HasCubeCover d δ₂ E k := by
  rcases h with ⟨C, hC, hcov⟩
  choose u hu using hC
  refine ⟨fun j ↦ Set.pi Set.univ fun i ↦ Icc (u j i) (u j i + δ₂), fun j ↦ ⟨u j, rfl⟩,
    hcov.trans (iUnion_mono fun j x hx ↦ ?_)⟩
  rw [hu j] at hx
  exact fun i _ ↦ ⟨(hx i trivial).1, (hx i trivial).2.trans (by linarith)⟩

/-- The minimum number $N_\delta(E)$ of closed axis-parallel cubes of side length $\delta$ needed
to cover $E \subseteq \mathbb{R}^d$. -/
noncomputable def cubeCoveringNumber (d : ℕ) (δ : ℝ) (E : Set (Fin d → ℝ)) : ℕ :=
  sInf {k : ℕ | HasCubeCover d δ E k}

theorem cubeCoveringNumber_def (d : ℕ) (δ : ℝ) (E : Set (Fin d → ℝ)) :
    cubeCoveringNumber d δ E = sInf {k : ℕ | HasCubeCover d δ E k} := rfl

@[simp, grind =]
theorem cubeCoveringNumber_empty (d : ℕ) (δ : ℝ) :
    cubeCoveringNumber d δ (∅ : Set (Fin d → ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasCubeCover_empty d δ 0))

/-- Any cube cover of $E$ of size $k$ bounds `cubeCoveringNumber d δ E` from above. -/
theorem cubeCoveringNumber_le_of_hasCubeCover {d : ℕ} {δ : ℝ} {E : Set (Fin d → ℝ)} {k : ℕ}
    (h : HasCubeCover d δ E k) : cubeCoveringNumber d δ E ≤ k :=
  Nat.sInf_le h

/-- Every bounded subset $E \subseteq \mathbb{R}^d$ admits a finite cover by closed axis-parallel
cubes of any positive side length $\delta > 0$. -/
theorem exists_hasCubeCover_of_isBounded {d : ℕ} {δ : ℝ} {E : Set (Fin d → ℝ)}
    (hE : Bornology.IsBounded E) (hδ : 0 < δ) : ∃ k : ℕ, HasCubeCover d δ E k := by
  rcases isBounded_iff_forall_norm_le.mp hE with ⟨R, hR⟩
  let M : ℝ := max R 0
  have hM0 : 0 ≤ M := le_max_right R 0
  let N : ℕ := ⌊2 * M / δ⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let e : Fin (Fintype.card (Fin d → Fin N)) ≃ (Fin d → Fin N) :=
    (Fintype.equivFin (Fin d → Fin N)).symm
  refine ⟨Fintype.card (Fin d → Fin N),
    fun j ↦ Set.pi Set.univ fun i ↦ Icc (-M + ((e j i).1 : ℝ) * δ) (-M + ((e j i).1 : ℝ) * δ + δ),
    fun j ↦ ⟨fun i ↦ -M + ((e j i).1 : ℝ) * δ, rfl⟩, fun x hx ↦ ?_⟩
  have hx_coord : ∀ i : Fin d, |x i| ≤ M := fun i ↦
    (norm_le_pi_norm x i).trans ((hR x hx).trans (le_max_left R 0))
  have hidx_lt : ∀ i : Fin d, ⌊(x i + M) / δ⌋₊ < N := fun i ↦ by
    have hle : (x i + M) / δ ≤ 2 * M / δ :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hx_coord i)).2]) hδ.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  let g : Fin d → Fin N := fun i ↦ ⟨⌊(x i + M) / δ⌋₊, hidx_lt i⟩
  refine mem_iUnion.mpr ⟨e.symm g, ?_⟩
  simp only [Equiv.apply_symm_apply, mem_univ_pi]
  intro i
  have hnonneg : 0 ≤ (x i + M) / δ :=
    div_nonneg (by linarith [(abs_le.mp (hx_coord i)).1]) hδ.le
  have hlo := (le_div_iff₀ hδ).mp (Nat.floor_le hnonneg)
  have hhi := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x i + M) / δ))
  exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩

/-- For bounded $E \subseteq \mathbb{R}^d$ and $\delta > 0$, the minimum covering number
`cubeCoveringNumber d δ E` is attained by an explicit axis-cube cover. -/
theorem hasCubeCover_cubeCoveringNumber_of_isBounded {d : ℕ} {δ : ℝ} {E : Set (Fin d → ℝ)}
    (hE : Bornology.IsBounded E) (hδ : 0 < δ) :
    HasCubeCover d δ E (cubeCoveringNumber d δ E) := by
  obtain ⟨k, hk⟩ := exists_hasCubeCover_of_isBounded hE hδ
  have hne : {n : ℕ | HasCubeCover d δ E n}.Nonempty := ⟨k, hk⟩
  exact Nat.sInf_mem hne

/-- Every nonempty bounded subset $E \subseteq \mathbb{R}^d$ has strictly positive cube covering
number at every positive scale $\delta > 0$. -/
theorem cubeCoveringNumber_pos {d : ℕ} {δ : ℝ} {E : Set (Fin d → ℝ)}
    (hE_ne : E.Nonempty) (hE : Bornology.IsBounded E) (hδ : 0 < δ) :
    0 < cubeCoveringNumber d δ E := by
  by_contra! h0
  have hcov : HasCubeCover d δ E 0 :=
    Nat.eq_zero_of_le_zero h0 ▸ hasCubeCover_cubeCoveringNumber_of_isBounded hE hδ
  rcases hcov with ⟨C, _, hsub⟩
  rcases hE_ne with ⟨x, hx⟩
  simpa using hsub hx

/-- Subset monotonicity of `cubeCoveringNumber` for bounded supersets and $\delta > 0$. -/
theorem cubeCoveringNumber_mono_set {d : ℕ} {δ : ℝ} {E₁ E₂ : Set (Fin d → ℝ)}
    (hsub : E₁ ⊆ E₂) (hE₂ : Bornology.IsBounded E₂) (hδ : 0 < δ) :
    cubeCoveringNumber d δ E₁ ≤ cubeCoveringNumber d δ E₂ :=
  cubeCoveringNumber_le_of_hasCubeCover
    ((hasCubeCover_cubeCoveringNumber_of_isBounded hE₂ hδ).mono_set hsub)

/-- Scale antitonicity of `cubeCoveringNumber` for bounded sets and $0 < \delta_1 \le \delta_2$. -/
theorem cubeCoveringNumber_anti {d : ℕ} {δ₁ δ₂ : ℝ} {E : Set (Fin d → ℝ)}
    (hE : Bornology.IsBounded E) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    cubeCoveringNumber d δ₂ E ≤ cubeCoveringNumber d δ₁ E :=
  cubeCoveringNumber_le_of_hasCubeCover
    ((hasCubeCover_cubeCoveringNumber_of_isBounded hE hδ₁).mono_scale hδ)

/-- The upper box-counting dimension $\overline{\dim}_{\mathrm{B}}\, E \in [-\infty, \infty]$ of a
subset $E \subseteq \mathbb{R}^d$, defined as
$\limsup_{\delta \to 0^+} \frac{\log N_\delta(E)}{-\log \delta}$. -/
noncomputable def upperBoxCountingDim (d : ℕ) (E : Set (Fin d → ℝ)) : EReal :=
  limsup (fun δ : ℝ ↦ ((Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
    (𝓝[>] 0)

theorem upperBoxCountingDim_def (d : ℕ) (E : Set (Fin d → ℝ)) :
    upperBoxCountingDim d E =
      limsup (fun δ : ℝ ↦ ((Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
        (𝓝[>] 0) := rfl

/-- The lower box-counting dimension $\underline{\dim}_{\mathrm{B}}\, E \in [-\infty, \infty]$ of a
subset $E \subseteq \mathbb{R}^d$, defined as
$\liminf_{\delta \to 0^+} \frac{\log N_\delta(E)}{-\log \delta}$. -/
noncomputable def lowerBoxCountingDim (d : ℕ) (E : Set (Fin d → ℝ)) : EReal :=
  liminf (fun δ : ℝ ↦ ((Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
    (𝓝[>] 0)

theorem lowerBoxCountingDim_def (d : ℕ) (E : Set (Fin d → ℝ)) :
    lowerBoxCountingDim d E =
      liminf (fun δ : ℝ ↦ ((Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
        (𝓝[>] 0) := rfl

/-- Predicate stating that $E \subseteq \mathbb{R}^d$ has box-counting dimension $s \in \mathbb{R}$,
meaning $\lim_{\delta \to 0^+} \frac{\log N_\delta(E)}{-\log \delta} = s$. -/
def HasBoxCountingDim (d : ℕ) (E : Set (Fin d → ℝ)) (s : ℝ) : Prop :=
  Tendsto (fun δ : ℝ ↦ Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ)) (𝓝[>] 0) (𝓝 s)

theorem hasBoxCountingDim_def (d : ℕ) (E : Set (Fin d → ℝ)) (s : ℝ) :
    HasBoxCountingDim d E s =
      Tendsto (fun δ : ℝ ↦ Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ))
        (𝓝[>] 0) (𝓝 s) := rfl

@[simp, grind =]
theorem hasBoxCountingDim_iff {d : ℕ} {E : Set (Fin d → ℝ)} {s : ℝ} :
    HasBoxCountingDim d E s ↔
      Tendsto (fun δ : ℝ ↦ Real.log (cubeCoveringNumber d δ E : ℝ) / (-Real.log δ))
        (𝓝[>] 0) (𝓝 s) := Iff.rfl

/-- When $E \subseteq \mathbb{R}^d$ has box-counting dimension $s$, its upper box-counting
dimension equals $(s : \mathrm{EReal})$. -/
theorem upperBoxCountingDim_eq {d : ℕ} {E : Set (Fin d → ℝ)} {s : ℝ}
    (h : HasBoxCountingDim d E s) : upperBoxCountingDim d E = (s : EReal) :=
  ((continuous_coe_real_ereal.tendsto s).comp h).limsup_eq

/-- When $E \subseteq \mathbb{R}^d$ has box-counting dimension $s$, its lower box-counting
dimension equals $(s : \mathrm{EReal})$. -/
theorem lowerBoxCountingDim_eq {d : ℕ} {E : Set (Fin d → ℝ)} {s : ℝ}
    (h : HasBoxCountingDim d E s) : lowerBoxCountingDim d E = (s : EReal) :=
  ((continuous_coe_real_ereal.tendsto s).comp h).liminf_eq

/-! ### Planar specialization on `ℝ × ℝ` and exact `d = 2` isomorphism transfer -/

/-- A subset $Q \subseteq \mathbb{R} \times \mathbb{R}$ is a closed axis-parallel square of side
length $\delta$ if $Q = [u, u + \delta] \times [v, v + \delta]$ for some $u, v \in \mathbb{R}$. -/
def IsPlanarSquare (δ : ℝ) (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ u v : ℝ, Q = Icc u (u + δ) ×ˢ Icc v (v + δ)

theorem isPlanarSquare_def (δ : ℝ) (Q : Set (ℝ × ℝ)) :
    IsPlanarSquare δ Q = ∃ u v : ℝ, Q = Icc u (u + δ) ×ˢ Icc v (v + δ) := rfl

@[simp, grind =]
theorem isPlanarSquare_iff {δ : ℝ} {Q : Set (ℝ × ℝ)} :
    IsPlanarSquare δ Q ↔ ∃ u v : ℝ, Q = Icc u (u + δ) ×ˢ Icc v (v + δ) := Iff.rfl

/-- A subset $E \subseteq \mathbb{R} \times \mathbb{R}$ admits a cover by $k$ closed axis-parallel
squares of side length $\delta$. -/
def HasSquareCover (δ : ℝ) (E : Set (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∃ C : Fin k → Set (ℝ × ℝ), (∀ j, IsPlanarSquare δ (C j)) ∧ E ⊆ ⋃ j, C j

theorem hasSquareCover_def (δ : ℝ) (E : Set (ℝ × ℝ)) (k : ℕ) :
    HasSquareCover δ E k =
      ∃ C : Fin k → Set (ℝ × ℝ), (∀ j, IsPlanarSquare δ (C j)) ∧ E ⊆ ⋃ j, C j := rfl

@[simp, grind =]
theorem hasSquareCover_iff {δ : ℝ} {E : Set (ℝ × ℝ)} {k : ℕ} :
    HasSquareCover δ E k ↔
      ∃ C : Fin k → Set (ℝ × ℝ), (∀ j, IsPlanarSquare δ (C j)) ∧ E ⊆ ⋃ j, C j := Iff.rfl

@[grind .]
theorem hasSquareCover_empty (δ : ℝ) (k : ℕ) :
    HasSquareCover δ (∅ : Set (ℝ × ℝ)) k :=
  ⟨fun _ ↦ Icc 0 δ ×ˢ Icc 0 δ, fun _ ↦ ⟨0, 0, by simp⟩, empty_subset _⟩

/-- The minimum number $N_\delta(E)$ of closed axis-parallel squares of side length $\delta$ needed
to cover $E \subseteq \mathbb{R} \times \mathbb{R}$. -/
noncomputable def squareCoveringNumber (δ : ℝ) (E : Set (ℝ × ℝ)) : ℕ :=
  sInf {k : ℕ | HasSquareCover δ E k}

theorem squareCoveringNumber_def (δ : ℝ) (E : Set (ℝ × ℝ)) :
    squareCoveringNumber δ E = sInf {k : ℕ | HasSquareCover δ E k} := rfl

@[simp, grind =]
theorem squareCoveringNumber_empty (δ : ℝ) :
    squareCoveringNumber δ (∅ : Set (ℝ × ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (hasSquareCover_empty δ 0))

/-- Any square cover of $E$ of size $k$ bounds `squareCoveringNumber δ E` from above. -/
theorem squareCoveringNumber_le_of_hasSquareCover {δ : ℝ} {E : Set (ℝ × ℝ)} {k : ℕ}
    (h : HasSquareCover δ E k) : squareCoveringNumber δ E ≤ k :=
  Nat.sInf_le h

/-- Upper box-counting dimension $\overline{\dim}_{\mathrm{B}}\, E \in [-\infty, \infty]$ of a
planar subset $E \subseteq \mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarUpperBoxCountingDim (E : Set (ℝ × ℝ)) : EReal :=
  limsup (fun δ : ℝ ↦ ((Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
    (𝓝[>] 0)

theorem planarUpperBoxCountingDim_def (E : Set (ℝ × ℝ)) :
    planarUpperBoxCountingDim E =
      limsup (fun δ : ℝ ↦ ((Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
        (𝓝[>] 0) := rfl

/-- Lower box-counting dimension $\underline{\dim}_{\mathrm{B}}\, E \in [-\infty, \infty]$ of a
planar subset $E \subseteq \mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarLowerBoxCountingDim (E : Set (ℝ × ℝ)) : EReal :=
  liminf (fun δ : ℝ ↦ ((Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
    (𝓝[>] 0)

theorem planarLowerBoxCountingDim_def (E : Set (ℝ × ℝ)) :
    planarLowerBoxCountingDim E =
      liminf (fun δ : ℝ ↦ ((Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ) : ℝ) : EReal))
        (𝓝[>] 0) := rfl

/-- Predicate stating that $E \subseteq \mathbb{R} \times \mathbb{R}$ has planar box-counting
dimension $s \in \mathbb{R}$, meaning
$\lim_{\delta \to 0^+} \frac{\log N_\delta(E)}{-\log \delta} = s$. -/
def HasPlanarBoxCountingDim (E : Set (ℝ × ℝ)) (s : ℝ) : Prop :=
  Tendsto (fun δ : ℝ ↦ Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ)) (𝓝[>] 0) (𝓝 s)

theorem hasPlanarBoxCountingDim_def (E : Set (ℝ × ℝ)) (s : ℝ) :
    HasPlanarBoxCountingDim E s =
      Tendsto (fun δ : ℝ ↦ Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ))
        (𝓝[>] 0) (𝓝 s) := rfl

@[simp, grind =]
theorem hasPlanarBoxCountingDim_iff {E : Set (ℝ × ℝ)} {s : ℝ} :
    HasPlanarBoxCountingDim E s ↔
      Tendsto (fun δ : ℝ ↦ Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ))
        (𝓝[>] 0) (𝓝 s) := Iff.rfl

/-- When $E \subseteq \mathbb{R} \times \mathbb{R}$ has planar box-counting dimension $s$, its
upper box-counting dimension equals $(s : \mathrm{EReal})$. -/
theorem planarUpperBoxCountingDim_eq {E : Set (ℝ × ℝ)} {s : ℝ}
    (h : HasPlanarBoxCountingDim E s) : planarUpperBoxCountingDim E = (s : EReal) :=
  ((continuous_coe_real_ereal.tendsto s).comp h).limsup_eq

/-- When $E \subseteq \mathbb{R} \times \mathbb{R}$ has planar box-counting dimension $s$, its
lower box-counting dimension equals $(s : \mathrm{EReal})$. -/
theorem planarLowerBoxCountingDim_eq {E : Set (ℝ × ℝ)} {s : ℝ}
    (h : HasPlanarBoxCountingDim E s) : planarLowerBoxCountingDim E = (s : EReal) :=
  ((continuous_coe_real_ereal.tendsto s).comp h).liminf_eq

/-- Canonical coordinate identification $(x, y) \mapsto ![x, y]$ from $\mathbb{R} \times \mathbb{R}$
to $\mathrm{Fin}\, 2 \to \mathbb{R}$. -/
def planarToFin2 (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]

theorem planarToFin2_def (p : ℝ × ℝ) : planarToFin2 p = ![p.1, p.2] := rfl

@[simp, grind =]
theorem planarToFin2_apply_zero (p : ℝ × ℝ) : planarToFin2 p 0 = p.1 := rfl

@[simp, grind =]
theorem planarToFin2_apply_one (p : ℝ × ℝ) : planarToFin2 p 1 = p.2 := rfl

/-- `planarToFin2` is an isometry for the `sup`-metrics on $\mathbb{R} \times \mathbb{R}$ and
$\mathrm{Fin}\, 2 \to \mathbb{R}$. -/
theorem isometry_planarToFin2 : Isometry planarToFin2 :=
  Isometry.of_dist_eq fun p q ↦ by simp [dist_pi_def, Fin.univ_succ, Prod.dist_eq]

/-- Equivalence of 2D cube covers of `planarToFin2 '' E` and planar square covers of `E`. -/
@[grind =]
theorem hasCubeCover_two_image_planarToFin2_iff {δ : ℝ} {E : Set (ℝ × ℝ)} {k : ℕ} :
    HasCubeCover 2 δ (planarToFin2 '' E) k ↔ HasSquareCover δ E k := by
  constructor
  · rintro ⟨C, hC, hcov⟩
    choose w hw using hC
    refine ⟨fun j ↦ Icc (w j 0) (w j 0 + δ) ×ˢ Icc (w j 1) (w j 1 + δ),
      fun j ↦ ⟨w j 0, w j 1, rfl⟩, fun p hp ↦ ?_⟩
    rcases mem_iUnion.mp (hcov (mem_image_of_mem planarToFin2 hp)) with ⟨j, hj⟩
    rw [hw j] at hj
    exact mem_iUnion.mpr ⟨j, hj 0 trivial, hj 1 trivial⟩
  · rintro ⟨C, hC, hcov⟩
    choose u v huv using hC
    refine ⟨fun j ↦ Set.pi Set.univ fun i ↦ Icc (![u j, v j] i) (![u j, v j] i + δ),
      fun j ↦ ⟨![u j, v j], rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rcases mem_iUnion.mp (hcov hp) with ⟨j, hj⟩
    rw [huv j] at hj
    refine mem_iUnion.mpr ⟨j, fun i _ ↦ ?_⟩
    fin_cases i
    · exact hj.1
    · exact hj.2

/-- Monotonicity of `HasSquareCover` in the cover cardinality $k$. -/
theorem HasSquareCover.mono_nat {δ : ℝ} {E : Set (ℝ × ℝ)} {k₁ k₂ : ℕ}
    (h : HasSquareCover δ E k₁) (hk : k₁ ≤ k₂) : HasSquareCover δ E k₂ :=
  hasCubeCover_two_image_planarToFin2_iff.mp
    ((hasCubeCover_two_image_planarToFin2_iff.mpr h).mono_nat hk)

/-- Subset monotonicity of `HasSquareCover`. -/
theorem HasSquareCover.mono_set {δ : ℝ} {E₁ E₂ : Set (ℝ × ℝ)} {k : ℕ}
    (h : HasSquareCover δ E₂ k) (hsub : E₁ ⊆ E₂) : HasSquareCover δ E₁ k :=
  let ⟨C, hC, hcov⟩ := h; ⟨C, hC, hsub.trans hcov⟩

/-- Scale monotonicity of `HasSquareCover`: enlarging $\delta$ preserves square covers. -/
theorem HasSquareCover.mono_scale {δ₁ δ₂ : ℝ} {E : Set (ℝ × ℝ)} {k : ℕ}
    (h : HasSquareCover δ₁ E k) (hδ : δ₁ ≤ δ₂) : HasSquareCover δ₂ E k :=
  hasCubeCover_two_image_planarToFin2_iff.mp
    ((hasCubeCover_two_image_planarToFin2_iff.mpr h).mono_scale hδ)

/-- Exact equality between the 2D cube covering number of `planarToFin2 '' E` and the planar
square covering number of `E`. -/
@[simp, grind =]
theorem cubeCoveringNumber_two_image_planarToFin2 (δ : ℝ) (E : Set (ℝ × ℝ)) :
    cubeCoveringNumber 2 δ (planarToFin2 '' E) = squareCoveringNumber δ E := by
  simp_rw [cubeCoveringNumber_def, squareCoveringNumber_def,
    hasCubeCover_two_image_planarToFin2_iff]

/-- Exact equality between the 2D upper box-counting dimension of `planarToFin2 '' E` and
`planarUpperBoxCountingDim E`. -/
@[simp, grind =]
theorem upperBoxCountingDim_two_image_planarToFin2 (E : Set (ℝ × ℝ)) :
    upperBoxCountingDim 2 (planarToFin2 '' E) = planarUpperBoxCountingDim E := by
  simp [upperBoxCountingDim_def, planarUpperBoxCountingDim_def]

/-- Exact equality between the 2D lower box-counting dimension of `planarToFin2 '' E` and
`planarLowerBoxCountingDim E`. -/
@[simp, grind =]
theorem lowerBoxCountingDim_two_image_planarToFin2 (E : Set (ℝ × ℝ)) :
    lowerBoxCountingDim 2 (planarToFin2 '' E) = planarLowerBoxCountingDim E := by
  simp [lowerBoxCountingDim_def, planarLowerBoxCountingDim_def]

/-- Equivalence between `HasBoxCountingDim 2 (planarToFin2 '' E) s` and
`HasPlanarBoxCountingDim E s`. -/
@[grind =]
theorem hasBoxCountingDim_two_image_planarToFin2_iff {E : Set (ℝ × ℝ)} {s : ℝ} :
    HasBoxCountingDim 2 (planarToFin2 '' E) s ↔ HasPlanarBoxCountingDim E s := by
  rw [hasBoxCountingDim_def, hasPlanarBoxCountingDim_def]
  simp

/-- Every bounded subset $E \subseteq \mathbb{R} \times \mathbb{R}$ admits a finite square cover
at every positive side length $\delta > 0$. -/
theorem exists_hasSquareCover_of_isBounded {δ : ℝ} {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hδ : 0 < δ) : ∃ k : ℕ, HasSquareCover δ E k := by
  have hbdd : Bornology.IsBounded (planarToFin2 '' E) :=
    isometry_planarToFin2.lipschitzWith.isBounded_image hE
  obtain ⟨k, hk⟩ := exists_hasCubeCover_of_isBounded hbdd hδ
  exact ⟨k, hasCubeCover_two_image_planarToFin2_iff.mp hk⟩

/-- For bounded $E \subseteq \mathbb{R} \times \mathbb{R}$ and $\delta > 0$,
`squareCoveringNumber δ E` is attained by an explicit planar square cover. -/
theorem hasSquareCover_squareCoveringNumber_of_isBounded {δ : ℝ} {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hδ : 0 < δ) :
    HasSquareCover δ E (squareCoveringNumber δ E) := by
  obtain ⟨k, hk⟩ := exists_hasSquareCover_of_isBounded hE hδ
  have hne : {n : ℕ | HasSquareCover δ E n}.Nonempty := ⟨k, hk⟩
  exact Nat.sInf_mem hne

/-- Every nonempty bounded subset $E \subseteq \mathbb{R} \times \mathbb{R}$ has strictly positive
square covering number for every $\delta > 0$. -/
theorem squareCoveringNumber_pos {δ : ℝ} {E : Set (ℝ × ℝ)}
    (hE_ne : E.Nonempty) (hE : Bornology.IsBounded E) (hδ : 0 < δ) :
    0 < squareCoveringNumber δ E := by
  rw [← cubeCoveringNumber_two_image_planarToFin2]
  exact cubeCoveringNumber_pos (hE_ne.image planarToFin2)
    (isometry_planarToFin2.lipschitzWith.isBounded_image hE) hδ

/-- Subset monotonicity of `squareCoveringNumber` for bounded supersets and $\delta > 0$. -/
theorem squareCoveringNumber_mono_set {δ : ℝ} {E₁ E₂ : Set (ℝ × ℝ)}
    (hsub : E₁ ⊆ E₂) (hE₂ : Bornology.IsBounded E₂) (hδ : 0 < δ) :
    squareCoveringNumber δ E₁ ≤ squareCoveringNumber δ E₂ :=
  squareCoveringNumber_le_of_hasSquareCover
    ((hasSquareCover_squareCoveringNumber_of_isBounded hE₂ hδ).mono_set hsub)

/-- Scale antitonicity of `squareCoveringNumber` for bounded sets and
$0 < \delta_1 \le \delta_2$. -/
theorem squareCoveringNumber_anti {δ₁ δ₂ : ℝ} {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    squareCoveringNumber δ₂ E ≤ squareCoveringNumber δ₁ E :=
  squareCoveringNumber_le_of_hasSquareCover
    ((hasSquareCover_squareCoveringNumber_of_isBounded hE hδ₁).mono_scale hδ)

/-! ### Bridges to `Metric.upperBoxDim` / `Metric.lowerBoxDim` and exponential discretization -/

/-- On $\mathbb{R} \times \mathbb{R}$ (with its `sup`-pseudometric), the closed ball of radius
$\delta / 2$ centered at $(u + \delta / 2, v + \delta / 2)$ equals the axis-parallel square
$[u, u + \delta] \times [v, v + \delta]$. -/
theorem closedBall_prod_eq_Icc_prod (u v δ : ℝ) :
    Metric.closedBall (u + δ / 2, v + δ / 2) (δ / 2) = Icc u (u + δ) ×ˢ Icc v (v + δ) := by
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  congr 1 <;> congr 1 <;> ring

/-- Every closed ball of radius $\delta / 2$ in $\mathbb{R} \times \mathbb{R}$ is a planar square
of side length $\delta$. -/
theorem isPlanarSquare_closedBall (p : ℝ × ℝ) (δ : ℝ) :
    IsPlanarSquare δ (Metric.closedBall p (δ / 2)) := by
  refine ⟨p.1 - δ / 2, p.2 - δ / 2, ?_⟩
  have heq : p = (p.1 - δ / 2 + δ / 2, p.2 - δ / 2 + δ / 2) := by ext <;> ring
  conv_lhs => rw [heq]
  exact closedBall_prod_eq_Icc_prod (p.1 - δ / 2) (p.2 - δ / 2) δ

/-- Internal covering-number comparison: for bounded $E \subseteq \mathbb{R} \times \mathbb{R}$ and
$\delta > 0$, `Metric.coveringNumber (Real.toNNReal δ) E ≤ squareCoveringNumber δ E`. -/
theorem coveringNumber_le_squareCoveringNumber {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) {δ : ℝ} (hδ : 0 < δ) :
    Metric.coveringNumber (Real.toNNReal δ) E ≤ squareCoveringNumber δ E := by
  classical
  obtain ⟨C, hC, hcov⟩ := hasSquareCover_squareCoveringNumber_of_isBounded hE hδ
  choose u v huv using hC
  let J : Finset (Fin (squareCoveringNumber δ E)) :=
    Finset.univ.filter fun j ↦ (E ∩ C j).Nonempty
  let g : Fin (squareCoveringNumber δ E) → ℝ × ℝ :=
    fun j ↦ if hj : (E ∩ C j).Nonempty then hj.choose else (0, 0)
  let D : Set (ℝ × ℝ) := g '' (J : Set (Fin (squareCoveringNumber δ E)))
  have hg_spec : ∀ {j}, j ∈ J → g j ∈ E ∩ C j := fun {j} hj ↦ by
    have hne : (E ∩ C j).Nonempty := (Finset.mem_filter.mp hj).2
    simp only [g, hne, ↓reduceDIte]
    exact hne.choose_spec
  have hDE : D ⊆ E := by
    rintro _ ⟨j, hj, rfl⟩
    exact (hg_spec hj).1
  have hD_cov : Metric.IsCover (Real.toNNReal δ) E D := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro p hp
    rcases mem_iUnion.mp (hcov hp) with ⟨j, hpj⟩
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨p, hp, hpj⟩⟩
    refine mem_iUnion₂.mpr ⟨g j, mem_image_of_mem g hjJ, ?_⟩
    have hgj : g j ∈ C j := (hg_spec hjJ).2
    rw [huv j] at hpj hgj
    rcases hpj with ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩
    rcases hgj with ⟨⟨hg1_lo, hg1_hi⟩, ⟨hg2_lo, hg2_hi⟩⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ hδ.le, Prod.dist_eq, Real.dist_eq,
      Real.dist_eq]
    exact max_le (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
      (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)
  have hcard : D.encard ≤ squareCoveringNumber δ E :=
    (encard_image_le g _).trans
      ((Set.encard_coe_eq_coe_finsetCard J).trans_le
        (Nat.cast_le.mpr ((Finset.card_le_univ J).trans_eq (Fintype.card_fin _))))
  exact (hD_cov.coveringNumber_le_encard hDE).trans hcard

/-- External covering-number comparison: for any $E \subseteq \mathbb{R} \times \mathbb{R}$ and
$\delta > 0$, `(squareCoveringNumber δ E : ℕ∞)` is bounded by the $\delta / 2$ external covering
number. -/
theorem squareCoveringNumber_le_externalCoveringNumber (E : Set (ℝ × ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (squareCoveringNumber δ E : ℕ∞) ≤
      Metric.externalCoveringNumber (Real.toNNReal (δ / 2)) E := by
  refine le_iInf₂ fun D hD_cov ↦ ?_
  by_cases hfin : D.Finite
  · let F : Finset (ℝ × ℝ) := hfin.toFinset
    let e : Fin F.card ≃ F := F.equivFin.symm
    have hsq : HasSquareCover δ E F.card := by
      refine ⟨fun j ↦ Metric.closedBall (e j).1 (δ / 2),
        fun j ↦ isPlanarSquare_closedBall (e j).1 δ, fun p hp ↦ ?_⟩
      rw [Metric.isCover_iff_subset_iUnion_closedBall] at hD_cov
      rcases mem_iUnion₂.mp (hD_cov hp) with ⟨q, hqD, hpq⟩
      rw [Real.coe_toNNReal _ (by positivity)] at hpq
      have hqF : q ∈ F := hfin.mem_toFinset.mpr hqD
      refine mem_iUnion.mpr ⟨e.symm ⟨q, hqF⟩, ?_⟩
      simpa using hpq
    calc
      (squareCoveringNumber δ E : ℕ∞) ≤ (F.card : ℕ∞) :=
        Nat.cast_le.mpr (squareCoveringNumber_le_of_hasSquareCover hsq)
      _ = D.encard := hfin.encard_eq_coe_toFinset_card.symm
  · rw [Set.encard_eq_top_iff.mpr hfin]
    exact le_top

/-- Packing-number comparison: for any $E \subseteq \mathbb{R} \times \mathbb{R}$ and $\delta > 0$,
`(squareCoveringNumber δ E : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (δ / 2)) E`. -/
theorem squareCoveringNumber_le_packingNumber (E : Set (ℝ × ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    (squareCoveringNumber δ E : ℕ∞) ≤ Metric.packingNumber (Real.toNNReal (δ / 2)) E :=
  (squareCoveringNumber_le_externalCoveringNumber E hδ).trans
    ((Metric.externalCoveringNumber_le_coveringNumber _ E).trans
      (Metric.coveringNumber_le_packingNumber _ E))

/-- Logarithmic `limsup` formula for `Metric.upperBoxDim` on $\mathbb{R} \times \mathbb{R}$ in
terms of `squareCoveringNumber`. -/
theorem upperBoxDim_eq_limsup_squareCoveringNumber {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) :
    Metric.upperBoxDim E =
      limsup (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ)))
        (𝓝[>] 0) :=
  Metric.upperBoxDim_eq_limsup_log_div_neg_log hE (c₁ := 1 / 2) (c₂ := 1) (r₀ := 1)
    (by norm_num) zero_lt_one zero_lt_one
    (fun ρ hρ ↦ by simpa using coveringNumber_le_squareCoveringNumber hE hρ.1)
    (fun ρ hρ ↦ by simpa [div_eq_inv_mul] using squareCoveringNumber_le_packingNumber E hρ.1)

/-- Logarithmic `liminf` formula for `Metric.lowerBoxDim` on $\mathbb{R} \times \mathbb{R}$ in
terms of `squareCoveringNumber`. -/
theorem lowerBoxDim_eq_liminf_squareCoveringNumber {E : Set (ℝ × ℝ)}
    (hE : Bornology.IsBounded E) :
    Metric.lowerBoxDim E =
      liminf (fun δ : ℝ ↦ ENNReal.ofReal (Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ)))
        (𝓝[>] 0) :=
  Metric.lowerBoxDim_eq_liminf_log_div_neg_log hE (c₁ := 1 / 2) (c₂ := 1) (r₀ := 1)
    (by norm_num) zero_lt_one zero_lt_one
    (fun ρ hρ ↦ by simpa using coveringNumber_le_squareCoveringNumber hE hρ.1)
    (fun ρ hρ ↦ by simpa [div_eq_inv_mul] using squareCoveringNumber_le_packingNumber E hρ.1)

/-- Bridge from `HasPlanarBoxCountingDim E s` to `Metric.upperBoxDim E = ENNReal.ofReal s` for
bounded planar sets. -/
theorem HasPlanarBoxCountingDim.upperBoxDim_eq {E : Set (ℝ × ℝ)} {s : ℝ}
    (h : HasPlanarBoxCountingDim E s) (hE : Bornology.IsBounded E) :
    Metric.upperBoxDim E = ENNReal.ofReal s := by
  rw [upperBoxDim_eq_limsup_squareCoveringNumber hE]
  exact ((ENNReal.continuous_ofReal.tendsto s).comp h).limsup_eq

/-- Bridge from `HasPlanarBoxCountingDim E s` to `Metric.lowerBoxDim E = ENNReal.ofReal s` for
bounded planar sets. -/
theorem HasPlanarBoxCountingDim.lowerBoxDim_eq {E : Set (ℝ × ℝ)} {s : ℝ}
    (h : HasPlanarBoxCountingDim E s) (hE : Bornology.IsBounded E) :
    Metric.lowerBoxDim E = ENNReal.ofReal s := by
  rw [lowerBoxDim_eq_liminf_squareCoveringNumber hE]
  exact ((ENNReal.continuous_ofReal.tendsto s).comp h).liminf_eq

/-- Canonical coordinate embedding $(x, y) \mapsto (x, y) \in \mathbb{R}^2$ into Euclidean
$L^2$-space `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclidean2 (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

theorem toEuclidean2_def (p : ℝ × ℝ) :
    toEuclidean2 p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2] := rfl

@[simp, grind =]
theorem toEuclidean2_apply_zero (p : ℝ × ℝ) : toEuclidean2 p 0 = p.1 := rfl

@[simp, grind =]
theorem toEuclidean2_apply_one (p : ℝ × ℝ) : toEuclidean2 p 1 = p.2 := rfl

/-- `toEuclidean2` is $(1, \sqrt{2})$-bi-Lipschitz from $\mathbb{R} \times \mathbb{R}$ (`sup`
metric) onto `EuclideanSpace ℝ (Fin 2)` ($L^2$ metric). -/
theorem biLipschitzWith_toEuclidean2 : BiLipschitzWith 1 (NNReal.sqrt 2) toEuclidean2 := by
  refine biLipschitzWith_iff_dist.mpr fun p q ↦ ?_
  have hsq_eucl : dist (toEuclidean2 p) (toEuclidean2 q) ^ 2 =
      dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    rfl
  have hd_prod : dist p q = max (dist p.1 q.1) (dist p.2 q.2) := rfl
  constructor
  · rw [NNReal.coe_one, one_mul]
    have hsq_le : dist p q ^ 2 ≤ dist (toEuclidean2 p) (toEuclidean2 q) ^ 2 := by
      rw [hsq_eucl, hd_prod]
      rcases max_choice (dist p.1 q.1) (dist p.2 q.2) with hmax | hmax <;>
        rw [hmax] <;> nlinarith [sq_nonneg (dist p.1 q.1), sq_nonneg (dist p.2 q.2)]
    nlinarith [dist_nonneg (x := p) (y := q),
      dist_nonneg (x := toEuclidean2 p) (y := toEuclidean2 q)]
  · have hsq2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by exact_mod_cast NNReal.sq_sqrt 2
    have hsq_le : dist (toEuclidean2 p) (toEuclidean2 q) ^ 2 ≤
        (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * dist p q) ^ 2 := by
      rw [hsq_eucl, mul_pow, hsq2]
      have h1 : dist p.1 q.1 ≤ dist p q := le_max_left _ _
      have h2 : dist p.2 q.2 ≤ dist p q := le_max_right _ _
      nlinarith [dist_nonneg (x := p.1) (y := q.1), dist_nonneg (x := p.2) (y := q.2)]
    have hrhs_nonneg : 0 ≤ ((NNReal.sqrt 2 : ℝ≥0) : ℝ) * dist p q := by positivity
    nlinarith [dist_nonneg (x := toEuclidean2 p) (y := toEuclidean2 q)]

/-- `toEuclidean2` preserves `Metric.upperBoxDim` of every planar set. -/
@[simp, grind =]
theorem upperBoxDim_image_toEuclidean2 (E : Set (ℝ × ℝ)) :
    Metric.upperBoxDim (toEuclidean2 '' E) = Metric.upperBoxDim E :=
  biLipschitzWith_toEuclidean2.biLipschitzOnWith.upperBoxDim_image

/-- `toEuclidean2` preserves `Metric.lowerBoxDim` of every planar set. -/
@[simp, grind =]
theorem lowerBoxDim_image_toEuclidean2 (E : Set (ℝ × ℝ)) :
    Metric.lowerBoxDim (toEuclidean2 '' E) = Metric.lowerBoxDim E :=
  biLipschitzWith_toEuclidean2.biLipschitzOnWith.lowerBoxDim_image

/-- Geometric scale discretization for planar box-counting dimension: if $E \subseteq \mathbb{R}
\times \mathbb{R}$ is nonempty and bounded, $0 < r < 1$, and
$\frac{\log N_{r^n}(E)}{-n \log r} \to s$ as $n \to \infty$, then `HasPlanarBoxCountingDim E s`
holds. -/
theorem hasPlanarBoxCountingDim_of_tendsto_pow {E : Set (ℝ × ℝ)}
    (hE_bdd : Bornology.IsBounded E) (hE_ne : E.Nonempty) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s : ℝ} (htend : Tendsto (fun n : ℕ ↦
      Real.log (squareCoveringNumber (r ^ n) E : ℝ) / (-(n : ℝ) * Real.log r)) atTop (𝓝 s)) :
    HasPlanarBoxCountingDim E s := by
  have hlog_r_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have hneg_log_r_pos : 0 < -Real.log r := neg_pos.mpr hlog_r_neg
  let idx : ℝ → ℕ := fun δ ↦ ⌊Real.log δ / Real.log r⌋₊
  have hidx_atTop : Tendsto idx (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    have hdiv_top : Tendsto (fun δ : ℝ ↦ Real.log δ / Real.log r) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using
        Real.tendsto_log_nhdsGT_zero.atBot_mul_const_of_neg (inv_lt_zero.mpr hlog_r_neg)
    filter_upwards [hdiv_top.eventually_ge_atTop (B : ℝ)] with δ hδ
    exact Nat.le_floor hδ
  let u : ℕ → ℝ := fun n ↦
    Real.log (squareCoveringNumber (r ^ n) E : ℝ) / (-(n : ℝ) * Real.log r)
  have hadd_one : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hratio_lo : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * u n) atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      refine (by simpa using hadd_one.inv₀ one_ne_zero :
          Tendsto (fun n : ℕ ↦ ((1 : ℝ) + 1 / (n : ℝ))⁻¹) atTop (𝓝 1)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    simpa only [one_mul] using h1.mul htend
  have hratio_hi : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) * u (n + 1)) atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      refine hadd_one.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    simpa only [one_mul, Function.comp_def] using h1.mul (htend.comp (tendsto_add_atTop_nat 1))
  have hbracket : ∀ {δ : ℝ}, δ ∈ Ioo 0 r →
      1 ≤ idx δ ∧ r ^ (idx δ + 1) < δ ∧ δ ≤ r ^ idx δ := by
    intro δ hδ
    have hdiv_gt_one : 1 < Real.log δ / Real.log r :=
      (one_lt_div_of_neg hlog_r_neg).mpr (Real.log_lt_log hδ.1 hδ.2)
    have hm1 : 1 ≤ idx δ := Nat.le_floor (by norm_num; exact hdiv_gt_one.le)
    have hrn1 : r ^ (idx δ + 1) < δ := by
      rw [← Real.log_lt_log_iff (pow_pos hr0 (idx δ + 1)) hδ.1, Real.log_pow]
      push_cast
      exact (div_lt_iff_of_neg hlog_r_neg).mp (Nat.lt_floor_add_one _)
    have hδ_le : δ ≤ r ^ idx δ := by
      rw [← Real.log_le_log_iff hδ.1 (pow_pos hr0 (idx δ)), Real.log_pow]
      exact (le_div_iff_of_neg hlog_r_neg).mp (Nat.floor_le (by linarith))
    exact ⟨hm1, hrn1, hδ_le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hratio_lo.comp hidx_atTop)
    (hratio_hi.comp hidx_atTop) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
    obtain ⟨hn_ge_one, hrn1_lt, hδ_le_rn⟩ := hbracket hδ
    have hn_pos : (0 : ℝ) < (idx δ : ℝ) := by positivity
    have hN_rn_pos : 0 < squareCoveringNumber (r ^ idx δ) E :=
      squareCoveringNumber_pos hE_ne hE_bdd (pow_pos hr0 (idx δ))
    have hN_mono : squareCoveringNumber (r ^ idx δ) E ≤ squareCoveringNumber δ E :=
      squareCoveringNumber_anti hE_bdd hδ.1 hδ_le_rn
    have hlog_nonneg : 0 ≤ Real.log (squareCoveringNumber (r ^ idx δ) E : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hN_rn_pos)
    have hlog_le : Real.log (squareCoveringNumber (r ^ idx δ) E : ℝ) ≤
        Real.log (squareCoveringNumber δ E : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hN_rn_pos) (Nat.cast_le.mpr hN_mono)
    have hneg_log_δ_pos : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ.1 (hδ.2.trans hr1))
    have hneg_log_δ_le : -Real.log δ ≤ ((idx δ : ℝ) + 1) * (-Real.log r) := by
      have hlt := (Real.log_lt_log (pow_pos hr0 (idx δ + 1)) hrn1_lt).trans_eq'
        (Real.log_pow r (idx δ + 1))
      push_cast at hlt
      linarith
    calc
      ((idx δ : ℝ) / ((idx δ : ℝ) + 1)) * u (idx δ)
        = Real.log (squareCoveringNumber (r ^ idx δ) E : ℝ) /
            (((idx δ : ℝ) + 1) * (-Real.log r)) := by
          dsimp [u]; field_simp [hn_pos.ne', hneg_log_r_pos.ne']
      _ ≤ Real.log (squareCoveringNumber δ E : ℝ) / (((idx δ : ℝ) + 1) * (-Real.log r)) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ ≤ Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ) :=
          div_le_div_of_nonneg_left (hlog_nonneg.trans hlog_le) hneg_log_δ_pos hneg_log_δ_le
  · filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
    obtain ⟨hn_ge_one, hrn1_lt, hδ_le_rn⟩ := hbracket hδ
    have hn_pos : (0 : ℝ) < (idx δ : ℝ) := by positivity
    have hN_δ_pos : 0 < squareCoveringNumber δ E :=
      squareCoveringNumber_pos hE_ne hE_bdd hδ.1
    have hN_mono : squareCoveringNumber δ E ≤ squareCoveringNumber (r ^ (idx δ + 1)) E :=
      squareCoveringNumber_anti hE_bdd (pow_pos hr0 (idx δ + 1)) hrn1_lt.le
    have hlog_nonneg : 0 ≤ Real.log (squareCoveringNumber δ E : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hN_δ_pos)
    have hlog_le : Real.log (squareCoveringNumber δ E : ℝ) ≤
        Real.log (squareCoveringNumber (r ^ (idx δ + 1)) E : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hN_δ_pos) (Nat.cast_le.mpr hN_mono)
    have hneg_log_δ_ge : (idx δ : ℝ) * (-Real.log r) ≤ -Real.log δ := by
      linarith [(Real.log_le_log hδ.1 hδ_le_rn).trans_eq (Real.log_pow r (idx δ))]
    calc
      Real.log (squareCoveringNumber δ E : ℝ) / (-Real.log δ)
        ≤ Real.log (squareCoveringNumber δ E : ℝ) / ((idx δ : ℝ) * (-Real.log r)) :=
          div_le_div_of_nonneg_left hlog_nonneg (by positivity) hneg_log_δ_ge
      _ ≤ Real.log (squareCoveringNumber (r ^ (idx δ + 1)) E : ℝ) /
            ((idx δ : ℝ) * (-Real.log r)) :=
          div_le_div_of_nonneg_right hlog_le (by positivity)
      _ = (((idx δ : ℝ) + 1) / (idx δ : ℝ)) * u (idx δ + 1) := by
          dsimp [u]; push_cast; field_simp [hn_pos.ne', hneg_log_r_pos.ne']

/-- Full geometric discretization and metric box-dimension bridge theorem: convergence of
$\frac{\log N_{r^n}(E)}{-n \log r}$ to $s$ for a nonempty bounded planar set $E$ and $0 < r < 1$
simultaneously establishes `HasPlanarBoxCountingDim E s` and equates `Metric.upperBoxDim` and
`Metric.lowerBoxDim` on both $\mathbb{R} \times \mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)` to
`ENNReal.ofReal s`. -/
theorem planarBoxCountingDim_bridge_of_tendsto_pow {E : Set (ℝ × ℝ)}
    (hE_bdd : Bornology.IsBounded E) (hE_ne : E.Nonempty) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {s : ℝ} (htend : Tendsto (fun n : ℕ ↦
      Real.log (squareCoveringNumber (r ^ n) E : ℝ) / (-(n : ℝ) * Real.log r)) atTop (𝓝 s)) :
    HasPlanarBoxCountingDim E s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧
      Metric.lowerBoxDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim (toEuclidean2 '' E) = ENNReal.ofReal s ∧
      Metric.lowerBoxDim (toEuclidean2 '' E) = ENNReal.ofReal s := by
  have hdim := hasPlanarBoxCountingDim_of_tendsto_pow hE_bdd hE_ne hr0 hr1 htend
  have hup := hdim.upperBoxDim_eq hE_bdd
  have hlo := hdim.lowerBoxDim_eq hE_bdd
  exact ⟨hdim, hup, hlo, (upperBoxDim_image_toEuclidean2 E).trans hup,
    (lowerBoxDim_image_toEuclidean2 E).trans hlo⟩

/-! ### Private interval-covering helpers for function graphs -/

private lemma osc_div_le_card_inter_of_squareCover {a b r : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hr : 0 < r) {k : ℕ} (u v : Fin k → ℝ)
    (hcov : (fun x ↦ (x, f x)) '' Icc a b ⊆
      ⋃ j : Fin k, Icc (u j) (u j + r) ×ˢ Icc (v j) (v j + r))
    [DecidablePred fun j : Fin k ↦ (Icc a b ∩ Icc (u j) (u j + r)).Nonempty] :
    |f b - f a| / r ≤
      ((Finset.univ.filter fun j : Fin k ↦
        (Icc a b ∩ Icc (u j) (u j + r)).Nonempty).card : ℝ) := by
  let y₁ : ℝ := min (f a) (f b)
  let y₂ : ℝ := max (f a) (f b)
  have hivt : Icc y₁ y₂ ⊆ f '' Icc a b := by
    rcases le_total (f a) (f b) with hfab | hfba
    · simpa [y₁, y₂, min_eq_left hfab, max_eq_right hfab] using intermediate_value_Icc hab hf
    · simpa [y₁, y₂, min_eq_right hfba, max_eq_left hfba] using intermediate_value_Icc' hab hf
  let J : Finset (Fin k) :=
    Finset.univ.filter fun j : Fin k ↦ (Icc a b ∩ Icc (u j) (u j + r)).Nonempty
  have hsub : Icc y₁ y₂ ⊆ ⋃ j ∈ J, Icc (v j) (v j + r) := fun y hy ↦ by
    rcases hivt hy with ⟨x, hx, rfl⟩
    rcases mem_iUnion.mp (hcov (mem_image_of_mem _ hx)) with ⟨j, hj⟩
    exact mem_iUnion₂.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨x, hx, hj.1⟩⟩, hj.2⟩
  have hvol : ENNReal.ofReal (y₂ - y₁) ≤ ENNReal.ofReal ((J.card : ℝ) * r) := calc
    ENNReal.ofReal (y₂ - y₁) = volume (Icc y₁ y₂) := Real.volume_Icc.symm
    _ ≤ volume (⋃ j ∈ J, Icc (v j) (v j + r)) := measure_mono hsub
    _ ≤ ∑ j ∈ J, volume (Icc (v j) (v j + r)) := measure_biUnion_finset_le J _
    _ = ∑ _j ∈ J, ENNReal.ofReal r :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Real.volume_Icc, add_sub_cancel_left]
    _ = ENNReal.ofReal ((J.card : ℝ) * r) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Nat.cast_nonneg J.card)]
  have hdiff : y₂ - y₁ = |f b - f a| := by
    dsimp [y₁, y₂]
    rcases le_total (f a) (f b) with hfab | hfba
    · rw [min_eq_left hfab, max_eq_right hfab, abs_of_nonneg (sub_nonneg.mpr hfab)]
    · rw [min_eq_right hfba, max_eq_left hfba, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hfba)]
  have hle : |f b - f a| ≤ (J.card : ℝ) * r := by
    rw [hdiff] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  exact (div_le_iff₀ hr).mpr hle

private lemma hasSquareCover_biUnion_finset {α : Type*} {δ : ℝ} (F : Finset α)
    (S : α → Set (ℝ × ℝ)) (k : α → ℕ) (hS : ∀ a ∈ F, HasSquareCover δ (S a) (k a)) :
    HasSquareCover δ (⋃ a ∈ F, S a) (∑ a ∈ F, k a) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a₀ F' ha₀ ih =>
    obtain ⟨C₁, hC₁, hcov₁⟩ := hS a₀ (Finset.mem_insert_self a₀ F')
    obtain ⟨C₂, hC₂, hcov₂⟩ := ih fun a ha ↦ hS a (Finset.mem_insert_of_mem ha)
    rw [Finset.sum_insert ha₀]
    refine ⟨Fin.addCases C₁ C₂, fun j ↦ ?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simpa using hC₁ i
      · simpa using hC₂ i
    · rw [Finset.set_biUnion_insert]
      rintro p (hp₁ | hp₂)
      · rcases mem_iUnion.mp (hcov₁ hp₁) with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨Fin.castAdd _ i, by simpa using hi⟩
      · rcases mem_iUnion.mp (hcov₂ hp₂) with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨Fin.natAdd _ i, by simpa using hi⟩

private lemma hasSquareCover_rect_le {a b c d r : ℝ} (hab : b - a ≤ r) (hr : 0 < r) :
    HasSquareCover r (Icc a b ×ˢ Icc c d) (⌊(d - c) / r⌋₊ + 1) := by
  let m : ℕ := ⌊(d - c) / r⌋₊ + 1
  refine ⟨fun j : Fin m ↦ Icc a (a + r) ×ˢ Icc (c + (j.1 : ℝ) * r) (c + (j.1 : ℝ) * r + r),
    fun j ↦ ⟨a, c + (j.1 : ℝ) * r, rfl⟩, fun p hp ↦ ?_⟩
  have hnonneg : 0 ≤ (p.2 - c) / r := div_nonneg (sub_nonneg.mpr hp.2.1) hr.le
  have hlt : ⌊(p.2 - c) / r⌋₊ < m :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [hp.2.2]) hr.le))
  refine mem_iUnion.mpr ⟨⟨⌊(p.2 - c) / r⌋₊, hlt⟩, ⟨hp.1.1, by linarith [hp.1.2]⟩, ?_⟩
  have hlo := (le_div_iff₀ hr).mp (Nat.floor_le hnonneg)
  have hhi := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((p.2 - c) / r))
  exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-! ### Deterministic stopping-set box-counting inequalities -/

namespace UnitPartition

section StoppingSetBoxCounting

variable {m : ℕ} (P : UnitPartition m)

/-- Sharp lower bound for the $\delta^n$-square covering number of the graph
$G = \{(x, f(x)) : x \in [0, 1]\}$ of a continuous function $f$ in terms of the stopping-set sum
$X_n = \sum_{w \in Q_n} h_w l_w^{s - 1}$ ($s \ge 1$), where $\delta = \min_i l_i$. -/
theorem le_squareCoveringNumber_scaleStoppingSet {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (n : ℕ) {h : List (Fin m) → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hosc : ∀ w ∈ P.scaleStoppingSet n, |f (P.wordRightPt w) - f (P.wordLeftPt w)| = h w) :
    ((P.minLen)⁻¹ + 2)⁻¹ * P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) ≤
      (squareCoveringNumber (P.minLen ^ n) ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) := by
  classical
  set G : Set (ℝ × ℝ) := (fun x ↦ (x, f x)) '' Icc 0 1
  set r : ℝ := P.minLen ^ n
  have hr : 0 < r := pow_pos P.minLen_pos n
  have hG_bdd : Bornology.IsBounded G :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf)).isBounded
  set k : ℕ := squareCoveringNumber r G
  obtain ⟨C, hC, hcov⟩ := hasSquareCover_squareCoveringNumber_of_isBounded hG_bdd hr
  choose u v huv using hC
  have hw_bound : ∀ w ∈ P.scaleStoppingSet n,
      h w / r ≤
        ((Finset.univ.filter fun j : Fin k ↦
          (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc (u j) (u j + r)).Nonempty).card : ℝ) := by
    intro w hw
    have hIw : Icc (P.wordLeftPt w) (P.wordRightPt w) ⊆ Icc 0 1 := fun x hx ↦
      ⟨(P.wordLeftPt_nonneg w).trans hx.1, hx.2.trans (P.wordRightPt_le_one w)⟩
    rw [← hosc w hw]
    refine osc_div_le_card_inter_of_squareCover (P.wordLeftPt_le_wordRightPt w) (hf.mono hIw) hr
      u v ?_
    refine (image_mono hIw).trans (hcov.trans (iUnion_mono fun j ↦ ?_))
    rw [huv j]
  have hsum_osc :
      ∑ w ∈ P.scaleStoppingSet n, h w / r ≤ (k : ℝ) * ((P.minLen)⁻¹ + 2) := by
    calc
      ∑ w ∈ P.scaleStoppingSet n, h w / r
        ≤ ∑ w ∈ P.scaleStoppingSet n,
            ((Finset.univ.filter fun j : Fin k ↦
              (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc (u j) (u j + r)).Nonempty).card : ℝ) :=
          Finset.sum_le_sum hw_bound
      _ = ∑ w ∈ P.scaleStoppingSet n, ∑ j : Fin k,
            if (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc (u j) (u j + r)).Nonempty
              then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun w _ ↦ by rw [Finset.card_filter]; push_cast; rfl
      _ = ∑ j : Fin k, ∑ w ∈ P.scaleStoppingSet n,
            if (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc (u j) (u j + r)).Nonempty
              then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ j : Fin k,
            (((P.scaleStoppingSet n).filter fun w ↦
              (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc (u j) (u j + r)).Nonempty).card : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_filter]; push_cast; rfl
      _ ≤ ∑ _j : Fin k, ((P.minLen)⁻¹ + 2) :=
          Finset.sum_le_sum fun j _ ↦ P.card_scaleStoppingSet_inter_Icc_le n (u j)
      _ = (k : ℝ) * ((P.minLen)⁻¹ + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hX_le : P.minLen ^ (-(n : ℝ) * s) *
      (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) ≤
      ∑ w ∈ P.scaleStoppingSet n, h w / r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hhw_nonneg : 0 ≤ h w := hosc w hw ▸ abs_nonneg _
    have hlen_pow : P.wordLen w ^ (s - 1) ≤ r ^ (s - 1) :=
      Real.rpow_le_rpow (P.wordLen_nonneg w) (P.wordLen_le_pow_minLen hw) (sub_nonneg.mpr hs)
    have hrpow_id : P.minLen ^ (-(n : ℝ) * s) * r ^ (s - 1) = r⁻¹ := by
      dsimp [r]
      rw [← Real.rpow_natCast P.minLen n, ← Real.rpow_mul P.minLen_nonneg,
        ← Real.rpow_add P.minLen_pos, ← Real.rpow_neg P.minLen_nonneg]
      congr 1
      ring
    calc
      P.minLen ^ (-(n : ℝ) * s) * (h w * P.wordLen w ^ (s - 1))
        = h w * (P.minLen ^ (-(n : ℝ) * s) * P.wordLen w ^ (s - 1)) := by ring
      _ ≤ h w * (P.minLen ^ (-(n : ℝ) * s) * r ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlen_pow (Real.rpow_nonneg P.minLen_nonneg _)) hhw_nonneg
      _ = h w / r := by rw [hrpow_id, div_eq_mul_inv]
  have hpos : 0 < (P.minLen)⁻¹ + 2 := by positivity [P.minLen_pos]
  calc
    ((P.minLen)⁻¹ + 2)⁻¹ * P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1))
      = ((P.minLen)⁻¹ + 2)⁻¹ *
          (P.minLen ^ (-(n : ℝ) * s) *
            ∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) := by ring
    _ ≤ ((P.minLen)⁻¹ + 2)⁻¹ * ∑ w ∈ P.scaleStoppingSet n, h w / r :=
        mul_le_mul_of_nonneg_left hX_le (inv_nonneg.mpr hpos.le)
    _ ≤ ((P.minLen)⁻¹ + 2)⁻¹ * ((k : ℝ) * ((P.minLen)⁻¹ + 2)) :=
        mul_le_mul_of_nonneg_left hsum_osc (inv_nonneg.mpr hpos.le)
    _ = (k : ℝ) := by field_simp [hpos.ne']

/-- Intermediate stopping-set upper bound $N_{\delta^n}(G) \le \sum_{w \in Q_n} h_w / \delta^n +
\# Q_n$ when $f$ remains within its endpoint values on each $[b_w, b_{w'}]$. -/
private lemma squareCoveringNumber_scaleStoppingSet_le_sum_add_card {f : ℝ → ℝ} (n : ℕ)
    {h : List (Fin m) → ℝ}
    (hosc : ∀ w ∈ P.scaleStoppingSet n, |f (P.wordRightPt w) - f (P.wordLeftPt w)| = h w)
    (hmem : ∀ w ∈ P.scaleStoppingSet n, ∀ x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w),
      f x ∈ Icc (min (f (P.wordLeftPt w)) (f (P.wordRightPt w)))
        (max (f (P.wordLeftPt w)) (f (P.wordRightPt w)))) :
    (squareCoveringNumber (P.minLen ^ n) ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) ≤
      (∑ w ∈ P.scaleStoppingSet n, h w / P.minLen ^ n) + ((P.scaleStoppingSet n).card : ℝ) := by
  set G : Set (ℝ × ℝ) := (fun x ↦ (x, f x)) '' Icc 0 1
  set r : ℝ := P.minLen ^ n
  have hr : 0 < r := pow_pos P.minLen_pos n
  let rect : List (Fin m) → Set (ℝ × ℝ) := fun w ↦
    Icc (P.wordLeftPt w) (P.wordRightPt w) ×ˢ
      Icc (min (f (P.wordLeftPt w)) (f (P.wordRightPt w)))
        (max (f (P.wordLeftPt w)) (f (P.wordRightPt w)))
  let kw : List (Fin m) → ℕ := fun w ↦ ⌊h w / r⌋₊ + 1
  have hrect_cov : ∀ w ∈ P.scaleStoppingSet n, HasSquareCover r (rect w) (kw w) := by
    intro w hw
    have hdiff : max (f (P.wordLeftPt w)) (f (P.wordRightPt w)) -
        min (f (P.wordLeftPt w)) (f (P.wordRightPt w)) = h w := by
      rw [← hosc w hw]
      rcases le_total (f (P.wordLeftPt w)) (f (P.wordRightPt w)) with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [max_eq_left hge, min_eq_right hge, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hw_width : P.wordRightPt w - P.wordLeftPt w ≤ r := by
      simpa [P.wordRightPt_sub_wordLeftPt] using P.wordLen_le_pow_minLen hw
    have hkw : kw w =
        ⌊(max (f (P.wordLeftPt w)) (f (P.wordRightPt w)) -
            min (f (P.wordLeftPt w)) (f (P.wordRightPt w))) / r⌋₊ + 1 := by
      dsimp [kw]; rw [hdiff]
    rw [hkw]
    exact hasSquareCover_rect_le hw_width hr
  have hG_sub : G ⊆ ⋃ w ∈ P.scaleStoppingSet n, rect w := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_u : x ∈ ⋃ w ∈ P.scaleStoppingSet n, Icc (P.wordLeftPt w) (P.wordRightPt w) := by
      rwa [P.biUnion_wordIcc_of_isStoppingCut (P.isStoppingCut_scaleStoppingSet n)]
    rcases mem_iUnion₂.mp hx_u with ⟨w, hw, hxw⟩
    exact mem_iUnion₂.mpr ⟨w, hw, hxw, hmem w hw x hxw⟩
  have hG_cov : HasSquareCover r G (∑ w ∈ P.scaleStoppingSet n, kw w) :=
    (hasSquareCover_biUnion_finset (P.scaleStoppingSet n) rect kw hrect_cov).mono_set hG_sub
  calc
    (squareCoveringNumber r G : ℝ)
      ≤ ((∑ w ∈ P.scaleStoppingSet n, kw w : ℕ) : ℝ) :=
        Nat.cast_le.mpr (squareCoveringNumber_le_of_hasSquareCover hG_cov)
    _ = ∑ w ∈ P.scaleStoppingSet n, ((kw w : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ∑ w ∈ P.scaleStoppingSet n, (h w / r + 1) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hhw0 : 0 ≤ h w / r := div_nonneg (hosc w hw ▸ abs_nonneg _) hr.le
        dsimp [kw]
        push_cast
        linarith [Nat.floor_le hhw0]
    _ = (∑ w ∈ P.scaleStoppingSet n, h w / r) + ((P.scaleStoppingSet n).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Sharp upper bound for the $\delta^n$-square covering number of the graph
$G = \{(x, f(x)) : x \in [0, 1]\}$ when $f$ stays within its endpoint range on every basic interval
$[b_w, b_{w'}]$ ($w \in Q_n$) and $s \ge 1$. -/
theorem squareCoveringNumber_scaleStoppingSet_le {f : ℝ → ℝ} (n : ℕ) {h : List (Fin m) → ℝ}
    {s : ℝ} (hs : 1 ≤ s)
    (hosc : ∀ w ∈ P.scaleStoppingSet n, |f (P.wordRightPt w) - f (P.wordLeftPt w)| = h w)
    (hmem : ∀ w ∈ P.scaleStoppingSet n, ∀ x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w),
      f x ∈ Icc (min (f (P.wordLeftPt w)) (f (P.wordRightPt w)))
        (max (f (P.wordLeftPt w)) (f (P.wordRightPt w)))) :
    (squareCoveringNumber (P.minLen ^ n) ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) ≤
      P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) +
      (P.minLen ^ (n + 1))⁻¹ := by
  have hN_le_sum := P.squareCoveringNumber_scaleStoppingSet_le_sum_add_card n hosc hmem
  have hsum_le_X : ∑ w ∈ P.scaleStoppingSet n, h w / P.minLen ^ n ≤
      P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hhw_nonneg : 0 ≤ h w := hosc w hw ▸ abs_nonneg _
    have hpow_le : (P.minLen ^ (n + 1)) ^ (s - 1) ≤ P.wordLen w ^ (s - 1) :=
      Real.rpow_le_rpow (pow_nonneg P.minLen_nonneg _) (P.pow_succ_minLen_lt_wordLen hw).le
        (sub_nonneg.mpr hs)
    have hrpow_id : P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) *
        (P.minLen ^ (n + 1)) ^ (s - 1) = (P.minLen ^ n)⁻¹ := by
      rw [← Real.rpow_natCast P.minLen (n + 1), ← Real.rpow_natCast P.minLen n,
        ← Real.rpow_mul P.minLen_nonneg, ← Real.rpow_add P.minLen_pos,
        ← Real.rpow_add P.minLen_pos, ← Real.rpow_neg P.minLen_nonneg]
      congr 1
      push_cast
      ring
    have hc_nonneg : 0 ≤ P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) :=
      mul_nonneg (Real.rpow_nonneg P.minLen_nonneg _) (Real.rpow_nonneg P.minLen_nonneg _)
    calc
      h w / P.minLen ^ n = h w *
          (P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) * (P.minLen ^ (n + 1)) ^ (s - 1)) := by
        rw [hrpow_id, div_eq_mul_inv]
      _ ≤ h w * (P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) * P.wordLen w ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hc_nonneg) hhw_nonneg
      _ = P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) * (h w * P.wordLen w ^ (s - 1)) := by
          ring
  linarith [P.card_scaleStoppingSet_le n]

/-- Refined stopping-set upper bound when every $w \in Q_n$ has exact length $l_w = \delta^n$
(such as `uniformPartition`), eliminating the $\delta^{1 - s}$ prefactor. -/
theorem squareCoveringNumber_scaleStoppingSet_le_of_wordLen_eq {f : ℝ → ℝ} (n : ℕ)
    {h : List (Fin m) → ℝ} (s : ℝ)
    (hosc : ∀ w ∈ P.scaleStoppingSet n, |f (P.wordRightPt w) - f (P.wordLeftPt w)| = h w)
    (hmem : ∀ w ∈ P.scaleStoppingSet n, ∀ x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w),
      f x ∈ Icc (min (f (P.wordLeftPt w)) (f (P.wordRightPt w)))
        (max (f (P.wordLeftPt w)) (f (P.wordRightPt w))))
    (hlen : ∀ w ∈ P.scaleStoppingSet n, P.wordLen w = P.minLen ^ n) :
    (squareCoveringNumber (P.minLen ^ n) ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) ≤
      P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) +
      (P.minLen ^ (n + 1))⁻¹ := by
  have hN_le_sum := P.squareCoveringNumber_scaleStoppingSet_le_sum_add_card n hosc hmem
  have hsum_eq_X : ∑ w ∈ P.scaleStoppingSet n, h w / P.minLen ^ n =
      P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hlen w hw]
    have hrpow_id : P.minLen ^ (-(n : ℝ) * s) * (P.minLen ^ n) ^ (s - 1) = (P.minLen ^ n)⁻¹ := by
      rw [← Real.rpow_natCast P.minLen n, ← Real.rpow_mul P.minLen_nonneg,
        ← Real.rpow_add P.minLen_pos, ← Real.rpow_neg P.minLen_nonneg]
      congr 1
      ring
    calc
      h w / P.minLen ^ n = h w * (P.minLen ^ (-(n : ℝ) * s) * (P.minLen ^ n) ^ (s - 1)) := by
        rw [hrpow_id, div_eq_mul_inv]
      _ = P.minLen ^ (-(n : ℝ) * s) * (h w * (P.minLen ^ n) ^ (s - 1)) := by ring
  linarith [P.card_scaleStoppingSet_le n]

/-- Combined two-sided stopping-set sandwich for the $\delta^n$-square covering number of the graph
$G = \{(x, f(x)) : x \in [0, 1]\}$ ($s \ge 1$). -/
theorem squareCoveringNumber_scaleStoppingSet_sandwich {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (n : ℕ) {h : List (Fin m) → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hosc : ∀ w ∈ P.scaleStoppingSet n, |f (P.wordRightPt w) - f (P.wordLeftPt w)| = h w)
    (hmem : ∀ w ∈ P.scaleStoppingSet n, ∀ x ∈ Icc (P.wordLeftPt w) (P.wordRightPt w),
      f x ∈ Icc (min (f (P.wordLeftPt w)) (f (P.wordRightPt w)))
        (max (f (P.wordLeftPt w)) (f (P.wordRightPt w)))) :
    ((P.minLen)⁻¹ + 2)⁻¹ * P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) ≤
      (squareCoveringNumber (P.minLen ^ n) ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) ∧
    (squareCoveringNumber (P.minLen ^ n) ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) ≤
      P.minLen ^ (1 - s) * P.minLen ^ (-(n : ℝ) * s) *
        (∑ w ∈ P.scaleStoppingSet n, h w * P.wordLen w ^ (s - 1)) +
      (P.minLen ^ (n + 1))⁻¹ :=
  ⟨P.le_squareCoveringNumber_scaleStoppingSet hf n hs hosc,
    P.squareCoveringNumber_scaleStoppingSet_le n hs hosc hmem⟩

end StoppingSetBoxCounting

end UnitPartition

/-- Asymptotic logarithmic dimension limit from the two-sided stopping-set sandwich: if
$0 < \delta < 1$, $1 \le s$, $0 < M < N$, $M < X_n < N$ eventually, and $N_{\delta^n}(G)$ satisfies
the repaired stopping-set bounds eventually, then
$\frac{\log N_{\delta^n}(G)}{-n \log \delta} \to s$ as $n \to \infty$. -/
theorem tendsto_log_squareCoveringNumber_of_sandwich (G : Set (ℝ × ℝ)) {δ s : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : 1 ≤ s) (X : ℕ → ℝ) {M N : ℝ} (hM0 : 0 < M) (hMN : M < N)
    (hX : ∀ᶠ n : ℕ in atTop, M < X n ∧ X n < N)
    (hN_bounds : ∀ᶠ n : ℕ in atTop,
      (δ⁻¹ + 2)⁻¹ * δ ^ (-(n : ℝ) * s) * X n ≤ (squareCoveringNumber (δ ^ n) G : ℝ) ∧
      (squareCoveringNumber (δ ^ n) G : ℝ) ≤
        δ ^ (1 - s) * δ ^ (-(n : ℝ) * s) * X n + (δ ^ (n + 1))⁻¹) :
    Tendsto
      (fun n : ℕ ↦ Real.log (squareCoveringNumber (δ ^ n) G : ℝ) / (-(n : ℝ) * Real.log δ))
      atTop (𝓝 s) := by
  have hN0 : 0 < N := hM0.trans hMN
  have hlog_δ_neg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hneg_log_δ_pos : 0 < -Real.log δ := neg_pos.mpr hlog_δ_neg
  let c₁ : ℝ := (δ⁻¹ + 2)⁻¹ * M
  let c₂ : ℝ := δ ^ (1 - s) * N + δ⁻¹
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hlim_aux : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ Real.log c / (-(n : ℝ) * Real.log δ) + s) atTop (𝓝 s) := fun c ↦ by
    have hzero :
        Tendsto (fun n : ℕ ↦ (Real.log c / (-Real.log δ)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log c / (-Real.log δ))
    have hzero' : Tendsto (fun n : ℕ ↦ Real.log c / (-(n : ℝ) * Real.log δ)) atTop (𝓝 0) := by
      refine hzero.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hlog_δ_neg.ne']
    simpa only [zero_add] using hzero'.add_const s
  have hlog_expand : ∀ {c : ℝ} {n : ℕ}, 0 < c → 1 ≤ n →
      Real.log (c * δ ^ (-(n : ℝ) * s)) / (-(n : ℝ) * Real.log δ) =
        Real.log c / (-(n : ℝ) * Real.log δ) + s := fun {c n} hc hn ↦ by
    have hdenom_pos : 0 < -(n : ℝ) * Real.log δ := by
      have : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    have hrpow_pos : 0 < δ ^ (-(n : ℝ) * s) := Real.rpow_pos_of_pos hδ0 _
    rw [Real.log_mul hc.ne' hrpow_pos.ne', Real.log_rpow hδ0, add_div]
    congr 1
    calc
      -(n : ℝ) * s * Real.log δ / (-(n : ℝ) * Real.log δ)
        = s * (-(n : ℝ) * Real.log δ) / (-(n : ℝ) * Real.log δ) := by ring
      _ = s := mul_div_cancel_right₀ s hdenom_pos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_aux c₁) (hlim_aux c₂) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hX, hN_bounds] with n hn hXn hNn
    have hdenom_pos : 0 < -(n : ℝ) * Real.log δ := by
      have : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    have hrpow_pos : 0 < δ ^ (-(n : ℝ) * s) := Real.rpow_pos_of_pos hδ0 _
    have hlo_val : c₁ * δ ^ (-(n : ℝ) * s) ≤ (squareCoveringNumber (δ ^ n) G : ℝ) := by
      have h1 : c₁ * δ ^ (-(n : ℝ) * s) ≤ (δ⁻¹ + 2)⁻¹ * δ ^ (-(n : ℝ) * s) * X n := by
        dsimp [c₁]
        have : 0 < (δ⁻¹ + 2)⁻¹ * δ ^ (-(n : ℝ) * s) := by positivity
        nlinarith [hXn.1]
      exact h1.trans hNn.1
    rw [← hlog_expand hc₁_pos hn]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos hc₁_pos hrpow_pos) hlo_val) hdenom_pos.le
  · filter_upwards [eventually_ge_atTop 1, hX, hN_bounds] with n hn hXn hNn
    have hdenom_pos : 0 < -(n : ℝ) * Real.log δ := by
      have : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    have hN_pos : 0 < (squareCoveringNumber (δ ^ n) G : ℝ) := by
      have : 0 < (δ⁻¹ + 2)⁻¹ * δ ^ (-(n : ℝ) * s) * X n := by
        have hXpos : 0 < X n := hM0.trans hXn.1
        positivity
      exact this.trans_le hNn.1
    have htail_le : (δ ^ (n + 1))⁻¹ ≤ δ⁻¹ * δ ^ (-(n : ℝ) * s) := by
      have hrpow_le : δ ^ (-(n : ℝ)) ≤ δ ^ (-(n : ℝ) * s) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le (by nlinarith)
      rw [pow_succ', mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg hδ0.le]
      exact mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hδ0.le)
    have hhi_val : (squareCoveringNumber (δ ^ n) G : ℝ) ≤ c₂ * δ ^ (-(n : ℝ) * s) := by
      have h1 : δ ^ (1 - s) * δ ^ (-(n : ℝ) * s) * X n ≤
          δ ^ (1 - s) * N * δ ^ (-(n : ℝ) * s) := by
        have : 0 < δ ^ (1 - s) * δ ^ (-(n : ℝ) * s) := by positivity
        nlinarith [hXn.2]
      dsimp [c₂]
      linarith [hNn.2]
    rw [← hlog_expand hc₂_pos hn]
    exact div_le_div_of_nonneg_right (Real.log_le_log hN_pos hhi_val) hdenom_pos.le

/-! ### Deterministic covering lemmas for errata disproofs -/

private lemma sum_range_sub_add_one_of_mono {c : ℕ → ℕ} {K : ℕ}
    (hc : ∀ i < K, c i ≤ c (i + 1)) :
    ∑ i ∈ Finset.range K, (c (i + 1) - c i + 1) = c K - c 0 + K := by
  induction K with
  | zero => simp
  | succ r ih =>
    have hcr : c 0 ≤ c r := by
      clear ih
      induction r with
      | zero => exact le_rfl
      | succ t iht => exact (iht fun i hi ↦ hc i (by omega)).trans (hc t (by omega))
    have hstep : c r ≤ c (r + 1) := hc r (by omega)
    rw [Finset.sum_range_succ, ih fun i hi ↦ hc i (by omega)]
    omega

/-- Staircase covering bound for monotone graphs: for any function $f : \mathbb{R} \to \mathbb{R}$
that is monotone on $[0, 1]$ with $f([0, 1]) \subseteq [0, 1]$ and any integer $K \ge 1$, the graph
$\{(x, f(x)) : x \in [0, 1]\}$ can be covered by at most $2K - 1$ closed squares of side length
$1 / K$. -/
theorem squareCoveringNumber_monotoneOn_le {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc 0 1))
    (hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) {K : ℕ} (hK : 1 ≤ K) :
    squareCoveringNumber (1 / (K : ℝ)) ((fun x ↦ (x, f x)) '' Icc 0 1) ≤ 2 * K - 1 := by
  let δ : ℝ := 1 / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hgrid_mem : ∀ r ≤ K, (r : ℝ) * δ ∈ Icc (0 : ℝ) 1 := fun r hr ↦ by
    refine ⟨by positivity, ?_⟩
    dsimp [δ]
    rw [mul_one_div, div_le_one hK_pos]
    exact_mod_cast hr
  let idx : ℝ → ℕ := fun y ↦ min ⌊y * (K : ℝ)⌋₊ (K - 1)
  have hidx_mono : Monotone idx := fun y₁ y₂ hy ↦
    min_le_min_right (K - 1) (Nat.floor_mono (mul_le_mul_of_nonneg_right hy hK_pos.le))
  have hidx_lt : ∀ y : ℝ, idx y < K := fun y ↦
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hidx_mem : ∀ {y : ℝ}, y ∈ Icc (0 : ℝ) 1 →
      y ∈ Icc ((idx y : ℝ) * δ) ((idx y : ℝ) * δ + δ) := by
    intro y hy
    by_cases hfl : ⌊y * (K : ℝ)⌋₊ ≤ K - 1
    · have hidx_eq : idx y = ⌊y * (K : ℝ)⌋₊ := min_eq_left hfl
      rw [hidx_eq]
      have hlo : (⌊y * (K : ℝ)⌋₊ : ℝ) ≤ y * (K : ℝ) := Nat.floor_le (by positivity [hy.1])
      have hhi : y * (K : ℝ) < (⌊y * (K : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [δ]
      exact ⟨(div_le_iff₀ hK_pos).mpr hlo |>.trans_eq' (by ring),
        ((lt_div_iff₀ hK_pos).mpr hhi).le.trans_eq (by ring)⟩
    · have hfl_ge : K ≤ ⌊y * (K : ℝ)⌋₊ := by omega
      have hyK_ge : (K : ℝ) ≤ y * (K : ℝ) :=
        (Nat.cast_le.mpr hfl_ge).trans (Nat.floor_le (by positivity [hy.1]))
      have hy_eq : y = 1 := le_antisymm hy.2 (by nlinarith)
      have hidx_eq : idx y = K - 1 := min_eq_right (le_of_lt (not_le.mp hfl))
      rw [hidx_eq, hy_eq, Nat.cast_sub hK]
      push_cast
      dsimp [δ]
      refine ⟨?_, ?_⟩
      · rw [mul_one_div, div_le_one hK_pos]
        linarith
      · field_simp [hK_pos.ne']
        linarith
  let c : ℕ → ℕ := fun r ↦ idx (f ((r : ℝ) * δ))
  have hc_mono : ∀ i < K, c i ≤ c (i + 1) := fun i hi ↦
    hidx_mono (hf_mono (hgrid_mem i (by omega)) (hgrid_mem (i + 1) (by omega))
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hδ_pos.le))
  let B : Finset (ℕ × ℕ) :=
    (Finset.range K).biUnion fun i ↦ (Finset.Icc (c i) (c (i + 1))).image fun j ↦ (i, j)
  have hB_card : B.card ≤ 2 * K - 1 := by
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
        (fun i ↦ (Finset.Icc (c i) (c (i + 1))).image fun j ↦ (i, j)) := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    have hcard_eq : B.card = c K - c 0 + K := by
      rw [Finset.card_biUnion hdisj]
      have hcongr : ∑ i ∈ Finset.range K,
          ((Finset.Icc (c i) (c (i + 1))).image fun j ↦ (i, j)).card =
          ∑ i ∈ Finset.range K, (c (i + 1) - c i + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Nat.card_Icc]
        have hci := hc_mono i (Finset.mem_range.mp hi)
        omega
      rw [hcongr, sum_range_sub_add_one_of_mono hc_mono]
    have hcK_le : c K ≤ K - 1 := min_le_right _ _
    omega
  let e : Fin B.card ≃ B := B.equivFin.symm
  have hcov : HasSquareCover δ ((fun x ↦ (x, f x)) '' Icc 0 1) B.card := by
    refine ⟨fun k ↦ Icc (((e k).1.1 : ℝ) * δ) (((e k).1.1 : ℝ) * δ + δ) ×ˢ
        Icc (((e k).1.2 : ℝ) * δ) (((e k).1.2 : ℝ) * δ + δ),
      fun k ↦ ⟨((e k).1.1 : ℝ) * δ, ((e k).1.2 : ℝ) * δ, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    let i : ℕ := idx x
    let j : ℕ := idx (f x)
    have hi_lt : i < K := hidx_lt x
    have hxi : x ∈ Icc ((i : ℝ) * δ) ((i : ℝ) * δ + δ) := hidx_mem hx
    have hfxj : f x ∈ Icc ((j : ℝ) * δ) ((j : ℝ) * δ + δ) := hidx_mem (hf_mem x hx)
    have hright_eq : ((i + 1 : ℕ) : ℝ) * δ = (i : ℝ) * δ + δ := by push_cast; ring
    have hci_le : c i ≤ j := hidx_mono (hf_mono (hgrid_mem i (by omega)) hx hxi.1)
    have hj_le : j ≤ c (i + 1) :=
      hidx_mono (hf_mono hx (hgrid_mem (i + 1) (by omega)) (hxi.2.trans_eq hright_eq.symm))
    have hij_mem : (i, j) ∈ B := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_image.mpr
        ⟨j, Finset.mem_Icc.mpr ⟨hci_le, hj_le⟩, rfl⟩⟩
    refine mem_iUnion.mpr ⟨e.symm ⟨(i, j), hij_mem⟩, ?_⟩
    simpa using Set.mk_mem_prod hxi hfxj
  exact (squareCoveringNumber_le_of_hasSquareCover hcov).trans hB_card

/-- Separated-interval oscillation lower bound: if $F$ is a finite set of words whose closed basic
intervals $[b_w, b_{w'}]$ are pairwise horizontally separated by strictly more than $r > 0$, then
for any continuous $f : [0, 1] \to \mathbb{R}$,
$\sum_{w \in F} |f(b_{w'}) - f(b_w)| / r \le N_r(\{(x, f(x)) : x \in [0, 1]\})$. -/
theorem sum_osc_div_le_squareCoveringNumber_of_separated {m : ℕ} (P : UnitPartition m)
    (F : Finset (List (Fin m))) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v →
      ∀ x ∈ Icc (P.wordLeftPt u) (P.wordRightPt u),
        ∀ y ∈ Icc (P.wordLeftPt v) (P.wordRightPt v), r < |x - y|) :
    ∑ w ∈ F, |f (P.wordRightPt w) - f (P.wordLeftPt w)| / r ≤
      (squareCoveringNumber r ((fun x ↦ (x, f x)) '' Icc 0 1) : ℝ) := by
  classical
  set G : Set (ℝ × ℝ) := (fun x ↦ (x, f x)) '' Icc 0 1
  have hG_bdd : Bornology.IsBounded G :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hf)).isBounded
  set k : ℕ := squareCoveringNumber r G
  obtain ⟨C, hC, hcov⟩ := hasSquareCover_squareCoveringNumber_of_isBounded hG_bdd hr
  choose u v huv using hC
  let J : List (Fin m) → Finset (Fin k) := fun w ↦
    Finset.univ.filter fun j : Fin k ↦
      (Icc (P.wordLeftPt w) (P.wordRightPt w) ∩ Icc (u j) (u j + r)).Nonempty
  have hw_le : ∀ w ∈ F, |f (P.wordRightPt w) - f (P.wordLeftPt w)| / r ≤ ((J w).card : ℝ) := by
    intro w _
    have hIw : Icc (P.wordLeftPt w) (P.wordRightPt w) ⊆ Icc 0 1 := fun x hx ↦
      ⟨(P.wordLeftPt_nonneg w).trans hx.1, hx.2.trans (P.wordRightPt_le_one w)⟩
    refine osc_div_le_card_inter_of_squareCover (P.wordLeftPt_le_wordRightPt w) (hf.mono hIw) hr
      u v ?_
    refine (image_mono hIw).trans (hcov.trans (iUnion_mono fun j ↦ ?_))
    rw [huv j]
  have hdisj : (F : Set (List (Fin m))).PairwiseDisjoint J := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨x, hx_w, hx_u⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨y, hy_w, hy_u⟩
    have hgt : r < |x - y| := hsep w₁ hw₁ w₂ hw₂ hne x hx_w y hy_w
    have hle : |x - y| ≤ r := abs_sub_le_iff.mpr
      ⟨by linarith [hx_u.2, hy_u.1], by linarith [hy_u.2, hx_u.1]⟩
    linarith
  have hcard_le : (F.biUnion J).card ≤ k :=
    (Finset.card_le_univ (F.biUnion J)).trans_eq (Fintype.card_fin k)
  calc
    ∑ w ∈ F, |f (P.wordRightPt w) - f (P.wordLeftPt w)| / r
      ≤ ∑ w ∈ F, ((J w).card : ℝ) := Finset.sum_le_sum hw_le
    _ = ((∑ w ∈ F, (J w).card : ℕ) : ℝ) := (Nat.cast_sum F fun w ↦ (J w).card).symm
    _ = ((F.biUnion J).card : ℝ) := by rw [Finset.card_biUnion hdisj]
    _ ≤ (k : ℝ) := Nat.cast_le.mpr hcard_le

end Papers.arxiv_2208_00035

end
