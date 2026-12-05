module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of weak
   solutions to the Riemann problem for degenerate nonlinear diffusion equation",
   arXiv:2210.16546v1, https://arxiv.org/abs/2210.16546. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16546.PhaseProfile
public import Mathlib.Topology.Order.Compact

/-!
# Compactness of Entropy Sublevel Sets and Existence of Phase Transitions

This module formalizes Lemma 1, estimate, compactness of the
sublevel sets $\{\bar\xi \in \Omega \mid E(\bar\xi) \le c\}$, and the existence of a global
minimizer of the discrete phase entropy $E(\bar\xi)$ solving the nonlinear flux-balance system
from Evgeny Yu. Panov, *On the structure of weak solutions to the Riemann problem
for degenerate nonlinear diffusion equation* (`arXiv:2210.16546v1`).

## Main declarations

* `Papers.arxiv_2210_16546.minPhaseWeight` and
  `Papers.arxiv_2210_16546.entropySublevelDelta`: the minimum phase weight
  $m = \min_{k} a_k^2 (u_{k+1} - u_k) > 0$ and the lower-bound constant
  $\delta = \exp(-c / m) > 0$ from `\label{7}`.
* `Papers.arxiv_2210_16546.entropySublevel_phaseErfDiff_ge`: estimate `\label{7}`,
  $F(\xi_{k+1}/a_k) - F(\xi_k/a_k) \ge \delta = \exp(-c / m) > 0$.
* `Papers.arxiv_2210_16546.entropySublevel_coord_gap_ge` and
  `Papers.arxiv_2210_16546.exists_entropySublevel_coord_bound`: the uniform coordinate bound
  $\|\bar\xi\|_\infty \le r$ and gap estimate $\xi_{j+1} - \xi_j \ge \delta_1 = \delta \min_k a_k$.
* `Papers.arxiv_2210_16546.isCompact_phaseEntropy_sublevel`: Lemma 1, proving
  that the sublevel sets $\{\bar\xi \in \Omega \mid E(\bar\xi) \le c\}$ are compact for every
  $c \in \mathbb{R}$.
* `Papers.arxiv_2210_16546.exists_isMinOn_phaseEntropy` and
  `Papers.arxiv_2210_16546.exists_nondegenerateFluxBalance`: existence of a global minimum of
  $E(\bar\xi)$ on $\Omega$ solving system `\label{4}`.

## Source correspondence

* `\label{lem1}` and `\label{7}` (`main.tex`, lines 74–99):
  compactness of sublevel sets $E(\bar\xi) \le c$ and existence of global minimum solving
  `\label{4}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology BigOperators

/-! ### Lemma 1: Compactness of entropy sublevel sets and existence of global minimum -/

/-- The minimum phase weight $m = \min_{k=0,\dots,n} a_k^2 (u_{k+1} - u_k)$ appearing in the proof
of Lemma 1 (`main.tex`, line 87). -/
def minPhaseWeight {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image fun k : Fin (n + 1) => (a k) ^ 2 * (u k.succ - u k.castSucc)).min'
    (Finset.univ_nonempty.image _)

theorem minPhaseWeight_le {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    minPhaseWeight u a ≤ (a k) ^ 2 * (u k.succ - u k.castSucc) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

/-- Strict positivity $m = \min_{k} a_k^2 (u_{k+1} - u_k) > 0$ when $u$ is strictly increasing and
$a_k > 0$ (`main.tex`, line 87). -/
theorem minPhaseWeight_pos {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    0 < minPhaseWeight u a := by
  rw [minPhaseWeight, Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
  exact mul_pos (sq_pos_of_pos (ha k)) (sub_pos.2 (hu Fin.castSucc_lt_succ))

/-- The lower-bound constant $\delta = \exp(-c / m) > 0$ from estimate `\label{7}` (`main.tex`,
line 85). -/
def entropySublevelDelta {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ) (c : ℝ) : ℝ :=
  rexp (-c / minPhaseWeight u a)

theorem entropySublevelDelta_pos {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (c : ℝ) :
    0 < entropySublevelDelta u a c :=
  Real.exp_pos _

/-- Each positive summand of the entropy is bounded above by the total entropy $E(\bar\xi)$
(`main.tex`, lines 80–82). -/
theorem phaseEntropyTerm_le_phaseEntropy {n : ℕ} (hn : 0 < n) {u : Fin (n + 2) → ℝ}
    (hu : StrictMono u) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) (k : Fin (n + 1)) :
    phaseEntropyTerm u a ξ k ≤ phaseEntropy u a ξ := by
  rw [phaseEntropy_def]
  exact Finset.single_le_sum (fun j _ => (phaseEntropyTerm_pos hn hu ha hξ j).le)
    (Finset.mem_univ k)

/-- Estimate `\label{7}` (`main.tex`, line 85): if $\bar\xi \in \Omega$ satisfies
$E(\bar\xi) \le c$, then for every $k \in \{0, \dots, n\}$,
$$F(\xi_{k+1}/a_k) - F(\xi_k/a_k) \ge \delta = \exp(-c / m) > 0.$$ -/
theorem entropySublevel_phaseErfDiff_ge {n : ℕ} (hn : 0 < n) {u : Fin (n + 2) → ℝ}
    (hu : StrictMono u) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) {c : ℝ}
    (hc : phaseEntropy u a ξ ≤ c) (k : Fin (n + 1)) :
    entropySublevelDelta u a c ≤ rightPhaseErf a ξ k - leftPhaseErf a ξ k := by
  have hterm : phaseEntropyTerm u a ξ k ≤ c :=
    (phaseEntropyTerm_le_phaseEntropy hn hu ha hξ k).trans hc
  have hlog_neg : 0 < -Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) :=
    neg_pos.2 (log_phaseErfDiff_lt_zero hn ha hξ k)
  have hm_le : minPhaseWeight u a * (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) ≤
      phaseEntropyTerm u a ξ k := by
    rw [phaseEntropyTerm_def]
    have h1 := mul_le_mul_of_nonneg_right (minPhaseWeight_le u a k) hlog_neg.le
    linarith
  have hm_pos : 0 < minPhaseWeight u a := minPhaseWeight_pos hu ha
  have hlog_ge : -c / minPhaseWeight u a ≤ Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) := by
    rw [div_le_iff₀ hm_pos]
    linarith
  rw [entropySublevelDelta, ← Real.exp_log (phaseErfDiff_pos ha hξ k)]
  exact Real.exp_le_exp.2 hlog_ge

/-- The minimum diffusion coefficient $\min_{k=0,\dots,n} a_k$ (`main.tex`, line 92). -/
def minDiffusionCoeff {n : ℕ} (a : Fin (n + 1) → ℝ) : ℝ :=
  (Finset.univ.image a).min' (Finset.univ_nonempty.image _)

theorem minDiffusionCoeff_le {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    minDiffusionCoeff a ≤ a k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

theorem minDiffusionCoeff_pos {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    0 < minDiffusionCoeff a := by
  rw [minDiffusionCoeff, Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
  exact ha k

/-- Separation estimate $\xi_{j+1} - \xi_j \ge \delta_1 = \delta \min_k a_k$ for adjacent transition
coordinates in a sublevel set $E(\bar\xi) \le c$ (`main.tex`, lines 88–92). -/
theorem entropySublevel_coord_gap_ge {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 < a k) {ξ : Fin (m + 1) → ℝ}
    (hξ : ξ ∈ orderedPhaseDomain (m + 1)) {c : ℝ} (hc : phaseEntropy u a ξ ≤ c)
    (j : Fin m) :
    entropySublevelDelta u a c * minDiffusionCoeff a ≤ ξ j.succ - ξ j.castSucc := by
  have hξ_mono : StrictMono ξ := mem_orderedPhaseDomain_iff.1 hξ
  let k : Fin (m + 2) := j.castSucc.succ
  have hk_right : rightPhaseErf a ξ k = heatError (ξ j.succ / a k) := by
    have hcast : k = j.succ.castSucc := by
      ext
      simp [k]
    rw [hcast, rightPhaseErf_castSucc]
  have hk_left : leftPhaseErf a ξ k = heatError (ξ j.castSucc / a k) :=
    leftPhaseErf_succ a ξ j.castSucc
  have hdelta : entropySublevelDelta u a c ≤ rightPhaseErf a ξ k - leftPhaseErf a ξ k :=
    entropySublevel_phaseErfDiff_ge (Nat.succ_pos m) hu ha hξ hc k
  rw [hk_right, hk_left] at hdelta
  have hle : ξ j.castSucc / a k ≤ ξ j.succ / a k :=
    div_le_div_of_nonneg_right (hξ_mono Fin.castSucc_lt_succ).le (ha k).le
  have hlip : heatError (ξ j.succ / a k) - heatError (ξ j.castSucc / a k) ≤
      (ξ j.succ - ξ j.castSucc) / a k := by
    rw [sub_div]
    exact heatError_sub_le hle
  have h1 : entropySublevelDelta u a c * a k ≤ ξ j.succ - ξ j.castSucc :=
    (le_div_iff₀ (ha k)).1 (hdelta.trans hlip)
  have h2 : entropySublevelDelta u a c * minDiffusionCoeff a ≤ entropySublevelDelta u a c * a k :=
    mul_le_mul_of_nonneg_left (minDiffusionCoeff_le a k) (entropySublevelDelta_pos u a c).le
  exact h2.trans h1

/-- Uniform coordinate bound $|\xi_i| \le r$ for all $i \in \{1, \dots, n\}$ in a sublevel set
$E(\bar\xi) \le c$ (`main.tex`, lines 87–88). -/
theorem exists_entropySublevel_coord_bound {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 < a k) (c : ℝ) :
    ∃ r > 0, ∀ ξ ∈ orderedPhaseDomain (m + 1), phaseEntropy u a ξ ≤ c →
      ∀ i : Fin (m + 1), |ξ i| ≤ r := by
  let δ := entropySublevelDelta u a c
  have hδ : 0 < δ := entropySublevelDelta_pos u a c
  obtain ⟨R, hR⟩ := (tendsto_heatError_atBot.eventually (gt_mem_nhds hδ)).exists
  let R₀ : ℝ := max 1 (-R)
  let r : ℝ := R₀ * max (a 0) (a (Fin.last (m + 1)))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 (-R))
  have hr_pos : 0 < r :=
    mul_pos hR₀_pos (lt_of_lt_of_le (ha 0) (le_max_left _ _))
  refine ⟨r, hr_pos, fun ξ hξ hc i => ?_⟩
  have hξ_mono : StrictMono ξ := mem_orderedPhaseDomain_iff.1 hξ
  have hR_le : -R₀ ≤ R := by
    have : -R ≤ R₀ := le_max_right 1 (-R)
    linarith
  have hF_R₀ : heatError (-R₀) < δ :=
    (monotone_heatError hR_le).trans_lt hR
  -- Lower bound on ξ 0 from k = 0
  have hk0 : δ ≤ rightPhaseErf a ξ 0 - leftPhaseErf a ξ 0 :=
    entropySublevel_phaseErfDiff_ge (Nat.succ_pos m) hu ha hξ hc 0
  have h0_eq : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  rw [leftPhaseErf_zero, sub_zero, h0_eq, rightPhaseErf_castSucc] at hk0
  have hξ0_div : -R₀ < ξ 0 / a 0 :=
    strictMono_heatError.lt_iff_lt.1 (hF_R₀.trans_le hk0)
  have hξ0 : -r ≤ ξ 0 := by
    have h1 : -(R₀ * a 0) < ξ 0 := by
      have := (lt_div_iff₀ (ha 0)).1 hξ0_div
      linarith
    have h2 : R₀ * a 0 ≤ r :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hR₀_pos.le
    linarith
  -- Upper bound on ξ (Fin.last m) from k = Fin.last (m + 1)
  have hkn : δ ≤ rightPhaseErf a ξ (Fin.last (m + 1)) - leftPhaseErf a ξ (Fin.last (m + 1)) :=
    entropySublevel_phaseErfDiff_ge (Nat.succ_pos m) hu ha hξ hc (Fin.last (m + 1))
  have hlast_eq : (Fin.last (m + 1)) = (Fin.last m).succ := by
    ext
    simp
  rw [rightPhaseErf_last, hlast_eq, leftPhaseErf_succ, ← hlast_eq,
    ← heatError_neg] at hkn
  have hξn_div : -R₀ < -(ξ (Fin.last m) / a (Fin.last (m + 1))) :=
    strictMono_heatError.lt_iff_lt.1 (hF_R₀.trans_le hkn)
  have hξn : ξ (Fin.last m) ≤ r := by
    have h1 : ξ (Fin.last m) < R₀ * a (Fin.last (m + 1)) := by
      have hdiv_lt : ξ (Fin.last m) / a (Fin.last (m + 1)) < R₀ := by linarith
      exact (div_lt_iff₀ (ha (Fin.last (m + 1)))).1 hdiv_lt
    have h2 : R₀ * a (Fin.last (m + 1)) ≤ r :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hR₀_pos.le
    linarith
  -- All coordinates lie between ξ 0 and ξ (Fin.last m)
  have h_low : ξ 0 ≤ ξ i := hξ_mono.monotone (Fin.zero_le i)
  have h_high : ξ i ≤ ξ (Fin.last m) := hξ_mono.monotone (Fin.le_last i)
  exact abs_le.2 ⟨hξ0.trans h_low, h_high.trans hξn⟩

/-- The compact bounding polyhedron
$$K = \{\bar\xi \in \mathbb{R}^n \mid \|\bar\xi\|_\infty \le r,\ \xi_{j+1} - \xi_j \ge \delta_1\}$$
constructed in the proof of Lemma 1 (`main.tex`, lines 93–95). -/
def compactPhaseBox (m : ℕ) (r δ₁ : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {ξ : Fin (m + 1) → ℝ |
    (∀ i : Fin (m + 1), |ξ i| ≤ r) ∧
      (∀ j : Fin m, δ₁ ≤ ξ j.succ - ξ j.castSucc)}

/-- For $\delta_1 > 0$, every tuple in `compactPhaseBox m r δ₁` is strictly increasing and thus lies
in $\Omega = \mathrm{orderedPhaseDomain}\,(m + 1)$. -/
theorem compactPhaseBox_subset_orderedPhaseDomain {m : ℕ} {r δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    compactPhaseBox m r δ₁ ⊆ orderedPhaseDomain (m + 1) := by
  intro ξ hξ
  rw [mem_orderedPhaseDomain_iff, Fin.strictMono_iff_lt_succ]
  intro j
  have hgap := hξ.2 j
  linarith

/-- The bounding polyhedron `compactPhaseBox m r δ₁` is compact in $\mathbb{R}^{m+1}$ (`main.tex`,
lines 93–96). -/
theorem isCompact_compactPhaseBox (m : ℕ) (r δ₁ : ℝ) :
    IsCompact (compactPhaseBox m r δ₁) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (m + 1) => Icc (-r) r) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : compactPhaseBox m r δ₁ ⊆ Set.pi Set.univ fun _ : Fin (m + 1) => Icc (-r) r := by
    intro ξ hξ i _
    exact abs_le.1 (hξ.1 i)
  have hclosed : IsClosed (compactPhaseBox m r δ₁) := by
    have hEq : compactPhaseBox m r δ₁ =
        (⋂ i : Fin (m + 1), {ξ : Fin (m + 1) → ℝ | |ξ i| ≤ r}) ∩
          (⋂ j : Fin m, {ξ : Fin (m + 1) → ℝ | δ₁ ≤ ξ j.succ - ξ j.castSucc}) := by
      ext ξ
      simp [compactPhaseBox]
    rw [hEq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const
    · exact isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j.succ).sub (continuous_apply j.castSucc))
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Lemma 1** (`\label{lem1}`, `main.tex`, lines 74–97): for each constant $c \in \mathbb{R}$, the
entropy sublevel set $\{\bar\xi \in \Omega \mid E(\bar\xi) \le c\}$ is compact. -/
theorem isCompact_phaseEntropy_sublevel {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) (c : ℝ) :
    IsCompact {ξ ∈ orderedPhaseDomain n | phaseEntropy u a ξ ≤ c} := by
  rcases n with _ | m
  · exact (Set.toFinite _).isCompact
  · obtain ⟨r, _, hr⟩ := exists_entropySublevel_coord_bound hu ha c
    let δ₁ := entropySublevelDelta u a c * minDiffusionCoeff a
    have hδ₁ : 0 < δ₁ :=
      mul_pos (entropySublevelDelta_pos u a c) (minDiffusionCoeff_pos ha)
    have hK_sub : compactPhaseBox m r δ₁ ⊆ orderedPhaseDomain (m + 1) :=
      compactPhaseBox_subset_orderedPhaseDomain hδ₁
    have hsub : {ξ ∈ orderedPhaseDomain (m + 1) | phaseEntropy u a ξ ≤ c} ⊆
        compactPhaseBox m r δ₁ := by
      intro ξ ⟨hξ, hc⟩
      exact ⟨hr ξ hξ hc, entropySublevel_coord_gap_ge hu ha hξ hc⟩
    have hcont : ContinuousOn (phaseEntropy u a) (compactPhaseBox m r δ₁) :=
      (continuousOn_phaseEntropy u ha).mono hK_sub
    have : CompactSpace (compactPhaseBox m r δ₁) :=
      isCompact_iff_compactSpace.1 (isCompact_compactPhaseBox m r δ₁)
    have hclosed_sub : IsClosed {x : compactPhaseBox m r δ₁ | phaseEntropy u a x.1 ≤ c} :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.1 hcont) continuous_const
    have hcomp_img :
        IsCompact (Subtype.val '' {x : compactPhaseBox m r δ₁ | phaseEntropy u a x.1 ≤ c}) :=
      hclosed_sub.isCompact.image continuous_subtype_val
    have hEq : {ξ ∈ orderedPhaseDomain (m + 1) | phaseEntropy u a ξ ≤ c} =
        Subtype.val '' {x : compactPhaseBox m r δ₁ | phaseEntropy u a x.1 ≤ c} := by
      ext ξ
      constructor
      · intro h
        exact ⟨⟨ξ, hsub h⟩, h.2, rfl⟩
      · rintro ⟨⟨η, hη⟩, hc, rfl⟩
        exact ⟨hK_sub hη, hc⟩
    rwa [hEq]

/-- Existence of a global minimizer $\bar\xi_0 \in \Omega$ of the entropy $E(\bar\xi)$ (`main.tex`,
lines 98–99). -/
theorem exists_isMinOn_phaseEntropy {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    ∃ ξ₀ ∈ orderedPhaseDomain n, IsMinOn (phaseEntropy u a) (orderedPhaseDomain n) ξ₀ := by
  obtain ⟨ξ_init, hξ_init⟩ := orderedPhaseDomain_nonempty n
  let c := phaseEntropy u a ξ_init
  let S := {ξ ∈ orderedPhaseDomain n | phaseEntropy u a ξ ≤ c}
  have hS_compact : IsCompact S := isCompact_phaseEntropy_sublevel hu ha c
  have hS_nonempty : S.Nonempty := ⟨ξ_init, hξ_init, le_rfl⟩
  have hS_cont : ContinuousOn (phaseEntropy u a) S :=
    (continuousOn_phaseEntropy u ha).mono fun _ h => h.1
  obtain ⟨ξ₀, ⟨hξ₀_dom, hξ₀_le⟩, hmin⟩ :=
    hS_compact.exists_isMinOn hS_nonempty hS_cont
  refine ⟨ξ₀, hξ₀_dom, fun ξ hξ => ?_⟩
  by_cases hle : phaseEntropy u a ξ ≤ c
  · exact hmin ⟨hξ, hle⟩
  · exact hξ₀_le.trans (le_of_not_ge hle)

/-- Every global minimizer $\bar\xi_0 \in \Omega$ of $E(\bar\xi)$ satisfies
$\nabla E(\bar\xi_0) = 0$ and is a solution of the nonlinear flux-balance system `\label{4}`
(`main.tex`, lines 98–99). -/
theorem nondegenerateFluxBalance_of_isMinOn_phaseEntropy {n : ℕ} (u : Fin (n + 2) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) {ξ₀ : Fin n → ℝ}
    (hξ₀ : ξ₀ ∈ orderedPhaseDomain n)
    (hmin : IsMinOn (phaseEntropy u a) (orderedPhaseDomain n) ξ₀) :
    nondegenerateFluxBalance u a ξ₀ := by
  have hloc : IsLocalMin (phaseEntropy u a) ξ₀ :=
    hmin.isLocalMin ((isOpen_orderedPhaseDomain n).mem_nhds hξ₀)
  exact (fderiv_phaseEntropy_eq_zero_iff u ha hξ₀).1 hloc.fderiv_eq_zero

/-- Existence of a solution $\bar\xi_0 \in \Omega$ to the nonlinear flux-balance system
`\label{4}` (`main.tex`, line 99). -/
theorem exists_nondegenerateFluxBalance {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : StrictMono u)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) :
    ∃ ξ₀ ∈ orderedPhaseDomain n, nondegenerateFluxBalance u a ξ₀ := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := exists_isMinOn_phaseEntropy hu ha
  exact ⟨ξ₀, hξ₀, nondegenerateFluxBalance_of_isMinOn_phaseEntropy u ha hξ₀ hmin⟩

end Papers.arxiv_2210_16546

end
