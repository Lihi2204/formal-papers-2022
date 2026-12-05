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

public import Papers.arxiv_2210_16546.EntropyConvexity

/-!
# Degenerate Diffusion Phases, Stefan Jump Relations, and General Phase Entropy

This module formalizes the degenerate diffusion cases ($a_k = 0$ on boundary intervals $k = 0, n$
or inner intervals $0 < k < n$), the resulting Stefan-type Rankine-Hugoniot jump relations across
strong discontinuities, the general discrete entropy function, and its strict
convexity, compact sublevel sets, and unique global minimizer from Evgeny Yu. Panov,
*On the structure of weak solutions to the Riemann problem for degenerate nonlinear diffusion
equation* (`arXiv:2210.16546v1`).

## Main declarations

* `Papers.arxiv_2210_16546.leftBoundaryStefanJump`,
  `Papers.arxiv_2210_16546.rightBoundaryStefanJump`, and
  `Papers.arxiv_2210_16546.innerDegenerateStefanJump`: the Stefan-type jump relations at
  strong discontinuities when $a_0 = 0$, $a_n = 0$, or $a_k = 0$ ($0 < k < n$).
* `Papers.arxiv_2210_16546.degeneratePhaseCoord`,
  `Papers.arxiv_2210_16546.degenerateEntropyTerm`, and
  `Papers.arxiv_2210_16546.degenerateEntropy`: the general discrete entropy
  replacing logarithmic terms on degenerate intervals ($a_k = 0$) by quadratic terms
  $(u_{k+1} - u_k) \xi_k^2 / 4$.
* `Papers.arxiv_2210_16546.degeneratePhaseDomain`,
  `Papers.arxiv_2210_16546.strictConvexOn_degenerateEntropy`,
  `Papers.arxiv_2210_16546.isCompact_degenerateEntropy_sublevel`,
  `Papers.arxiv_2210_16546.exists_isMinOn_degenerateEntropy`,
  `Papers.arxiv_2210_16546.isMinOn_degenerateEntropy_unique`, and
  `Papers.arxiv_2210_16546.existsUnique_isMinOn_degenerateEntropy`: the admissible domain for
  transition coordinates (identifying $\xi_k = \xi_{k+1}$ on inner degenerate intervals), strict
  convexity, compactness of sublevel sets (Lemma 1), and existence and uniqueness of the global
  minimizer of the general entropy.
* `Papers.arxiv_2210_16546.degenerateEntropyPartial`,
  `Papers.arxiv_2210_16546.mergedInnerEntropyPartial`,
  `Papers.arxiv_2210_16546.degenerateEntropyPartial_zero_eq_zero_iff_leftBoundaryStefanJump`,
  `Papers.arxiv_2210_16546.degenerateEntropyPartial_last_eq_zero_iff_rightBoundaryStefanJump`,
  and `Papers.arxiv_2210_16546.mergedInnerEntropyPartial_eq_zero_iff_innerDegenerateStefanJump`:
  exact reduction of the boundary and inner Stefan jump conditions to the critical-point
  equations $\nabla E(\bar\xi) = 0$.

## Source correspondence

* `main.tex`, lines 134–145: boundary degeneration ($a_0 = 0$ or
  $a_n = 0$), Stefan relations at $\xi_1$ and $\xi_n$, and preservation of Lemma 1 and Lemma 2.
* `\label{ent}` (`main.tex`, lines 146–160): inner interval
  degeneration ($a_k = 0$ for $0 < k < n$), merged strong discontinuity $\xi_k = \xi_{k+1}$,
  general entropy formula, strict convexity, and unique minimum.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology BigOperators

/-! ### Stefan-type jump relations at strong discontinuities (`main.tex`, lines 134–153) -/

/-- When $a_k = 0$ on $[u_k, u_{k+1}]$, the flux primitive $A(u)$ with $A'(u) = a_k^2 = 0$ is
constant on $[u_k, u_{k+1}]$, so the first Rankine-Hugoniot condition $[A(u)] = 0$ is
automatically satisfied across the strong discontinuity jumping from $u_k$ to $u_{k+1}$
(`main.tex`, line 143). -/
theorem flux_jump_zero_of_degenerate_interval {A : ℝ → ℝ} {uLeft uRight : ℝ}
    (hA : ∀ u ∈ Ioo uLeft uRight, HasDerivAt A 0 u)
    (hcont : ContinuousOn A (Icc uLeft uRight)) (hle : uLeft ≤ uRight) :
    A uRight - A uLeft = 0 := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rcases exists_hasDerivAt_eq_slope A (fun _ => (0 : ℝ)) hlt hcont hA with ⟨c, _, hc⟩
    exact (div_eq_zero_iff.1 hc.symm).resolve_right (sub_ne_zero.2 hlt.ne')
  · exact sub_self _

/-- The Stefan-type jump relation at $\xi_1$ when $a_0 = 0$ and $a_1 > 0$ (`main.tex`, line 136):
$$-(u_1 - u_-) \frac{\xi_1}{2} =
  \frac{a_1 (u_2 - u_1) F'(\xi_1 / a_1)}{F(\xi_2 / a_1) - F(\xi_1 / a_1)}.$$ -/
def leftBoundaryStefanJump {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) : Prop :=
  -(u 1 - u 0) * (ξ 0) / 2 =
    a 1 * (u 2 - u 1) * deriv heatError (ξ 0 / a 1) /
      (rightPhaseErf a ξ 1 - leftPhaseErf a ξ 1)

/-- The left boundary Stefan condition (`main.tex`, line 136) is equivalent to the self-similar
Rankine-Hugoniot condition $[v]\,\xi_1 / 2 + [(A \circ v)'] = 0$ with jump $[v] = u_1 - u_-$ and
diffusive flux jump $[(A \circ v)'] = (A \circ v)'(\xi_1+) - 0$. -/
theorem leftBoundaryStefanJump_iff_rankineHugoniot {m : ℕ} (u : Fin (m + 3) → ℝ)
    (a : Fin (m + 2) → ℝ) (ξ : Fin (m + 1) → ℝ) :
    leftBoundaryStefanJump u a ξ ↔
      rankineHugoniotJump (u 1 - u 0)
        (a 1 * (u 2 - u 1) * deriv heatError (ξ 0 / a 1) /
          (rightPhaseErf a ξ 1 - leftPhaseErf a ξ 1)) (ξ 0) := by
  rw [leftBoundaryStefanJump, rankineHugoniotJump_iff]
  have h1 : -(u 1 - u 0) * ξ 0 / 2 = -((u 1 - u 0) * ξ 0 / 2) := by ring
  rw [h1]

/-- The Stefan-type jump relation at $\xi_n$ when $a_n = 0$ and $a_{n-1} > 0$ (`main.tex`,
line 140):
$$(u_+ - u_n) \frac{\xi_n}{2} =
  \frac{a_{n-1} (u_n - u_{n-1}) F'(\xi_n / a_{n-1})}
    {F(\xi_n / a_{n-1}) - F(\xi_{n-1} / a_{n-1})}.$$ -/
def rightBoundaryStefanJump {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) : Prop :=
  (u (Fin.last (m + 2)) - u (Fin.last (m + 1)).castSucc) * (ξ (Fin.last m)) / 2 =
    a (Fin.last m).castSucc *
      (u (Fin.last m).castSucc.succ - u (Fin.last m).castSucc.castSucc) *
      deriv heatError (ξ (Fin.last m) / a (Fin.last m).castSucc) /
      (rightPhaseErf a ξ (Fin.last m).castSucc - leftPhaseErf a ξ (Fin.last m).castSucc)

/-- The right boundary Stefan condition (`main.tex`, line 140) is equivalent to the self-similar
Rankine-Hugoniot condition $[v]\,\xi_n / 2 + [(A \circ v)'] = 0$ with jump $[v] = u_+ - u_n$ and
diffusive flux jump $[(A \circ v)'] = 0 - (A \circ v)'(\xi_n-)$. -/
theorem rightBoundaryStefanJump_iff_rankineHugoniot {m : ℕ} (u : Fin (m + 3) → ℝ)
    (a : Fin (m + 2) → ℝ) (ξ : Fin (m + 1) → ℝ) :
    rightBoundaryStefanJump u a ξ ↔
      rankineHugoniotJump (u (Fin.last (m + 2)) - u (Fin.last (m + 1)).castSucc)
        (-(a (Fin.last m).castSucc *
          (u (Fin.last m).castSucc.succ - u (Fin.last m).castSucc.castSucc) *
          deriv heatError (ξ (Fin.last m) / a (Fin.last m).castSucc) /
          (rightPhaseErf a ξ (Fin.last m).castSucc -
            leftPhaseErf a ξ (Fin.last m).castSucc))) (ξ (Fin.last m)) := by
  rw [rightBoundaryStefanJump, rankineHugoniotJump_iff]
  constructor <;> intro h <;> linarith

/-- The Stefan-type jump relation across a merged inner strong discontinuity $\xi_k = \xi_{k+1}$
when $a_k = 0$ ($0 < k < n$, `main.tex`, lines 150–151):
$$-(u_{k+1} - u_k) \frac{\xi_k}{2} =
  \frac{a_{k+1}(u_{k+2} - u_{k+1}) F'(\xi_k / a_{k+1})}{F(\xi_{k+2}/a_{k+1}) - F(\xi_k/a_{k+1})} -
  \frac{a_{k-1}(u_k - u_{k-1}) F'(\xi_k / a_{k-1})}{F(\xi_k/a_{k-1}) - F(\xi_{k-1}/a_{k-1})}.$$ -/
def innerDegenerateStefanJump {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) (j : Fin m) : Prop :=
  -(u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * (ξ j.castSucc) / 2 =
    a j.succ.succ * (u j.succ.succ.succ - u j.succ.succ.castSucc) *
      deriv heatError (ξ j.succ / a j.succ.succ) /
      (rightPhaseErf a ξ j.succ.succ - leftPhaseErf a ξ j.succ.succ) -
    a j.castSucc.castSucc * (u j.castSucc.castSucc.succ - u j.castSucc.castSucc.castSucc) *
      deriv heatError (ξ j.castSucc / a j.castSucc.castSucc) /
      (rightPhaseErf a ξ j.castSucc.castSucc - leftPhaseErf a ξ j.castSucc.castSucc)

/-- The inner degenerate Stefan relation (`main.tex`, lines 150–151) is equivalent to the
self-similar Rankine-Hugoniot condition $[v]\,\xi_k / 2 + [(A \circ v)'] = 0$ across the merged
discontinuity $\xi_k = \xi_{k+1}$ with jump $[v] = u_{k+1} - u_k$. -/
theorem innerDegenerateStefanJump_iff_rankineHugoniot {m : ℕ} (u : Fin (m + 3) → ℝ)
    (a : Fin (m + 2) → ℝ) (ξ : Fin (m + 1) → ℝ) (j : Fin m) :
    innerDegenerateStefanJump u a ξ j ↔
      rankineHugoniotJump (u j.castSucc.succ.succ - u j.castSucc.succ.castSucc)
        (a j.succ.succ * (u j.succ.succ.succ - u j.succ.succ.castSucc) *
            deriv heatError (ξ j.succ / a j.succ.succ) /
            (rightPhaseErf a ξ j.succ.succ - leftPhaseErf a ξ j.succ.succ) -
          a j.castSucc.castSucc *
            (u j.castSucc.castSucc.succ - u j.castSucc.castSucc.castSucc) *
            deriv heatError (ξ j.castSucc / a j.castSucc.castSucc) /
            (rightPhaseErf a ξ j.castSucc.castSucc -
              leftPhaseErf a ξ j.castSucc.castSucc)) (ξ j.castSucc) := by
  rw [innerDegenerateStefanJump, rankineHugoniotJump_iff]
  have h1 :
      -(u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * ξ j.castSucc / 2 =
        -((u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * ξ j.castSucc / 2) := by
    ring
  rw [h1]

/-! ### General discrete entropy function (`\label{ent}`, `main.tex`, lines 154–160) -/

/-- The transition coordinate $\xi_k$ associated with a degenerate phase interval
$k \in \{0, \dots, n\}$ in formula `\label{ent}` (`main.tex`, lines 144 and 155): for $k = 0$ it is
$\xi_1$ (`ξ 0`), and for $k = i + 1$ ($i \in \{0, \dots, n-1\}$) it is $\xi_{i+1}$ (`ξ i`, where
$\xi_k = \xi_{k+1}$ when $0 < k < n$ and $a_k = 0$). -/
def degeneratePhaseCoord {n : ℕ} (ξ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  match n, ξ, k with
  | 0, _, _ => 0
  | _ + 1, ξ, k => Fin.cases (ξ 0) (fun i => ξ i) k

@[simp]
theorem degeneratePhaseCoord_zero_left {m : ℕ} (ξ : Fin (m + 1) → ℝ) :
    degeneratePhaseCoord ξ 0 = ξ 0 := by
  simp [degeneratePhaseCoord]

@[simp]
theorem degeneratePhaseCoord_succ {m : ℕ} (ξ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    degeneratePhaseCoord ξ i.succ = ξ i := by
  simp [degeneratePhaseCoord]

/-- Continuity of the coordinate projection $\bar\xi \mapsto \xi_k$ on each phase interval $k$. -/
theorem continuous_degeneratePhaseCoord {m : ℕ} (k : Fin (m + 2)) :
    Continuous (fun ξ : Fin (m + 1) → ℝ => degeneratePhaseCoord ξ k) := by
  induction k using Fin.cases with
  | zero => simpa using continuous_apply (0 : Fin (m + 1))
  | succ i => simpa using continuous_apply i

/-- The $k$-th summand of the general degenerate entropy function (`\label{ent}`, `main.tex`,
lines 154–156):
$$E_k(\bar\xi) = \begin{cases}
  -a_k^2 (u_{k+1} - u_k) \ln(F(\xi_{k+1}/a_k) - F(\xi_k/a_k)), & a_k > 0, \\
  (u_{k+1} - u_k) \xi_k^2 / 4, & a_k = 0.
\end{cases}$$ -/
def degenerateEntropyTerm {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  if a k = 0 then
    (u k.succ - u k.castSucc) * (degeneratePhaseCoord ξ k) ^ 2 / 4
  else
    phaseEntropyTerm u a ξ k

theorem degenerateEntropyTerm_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    degenerateEntropyTerm u a ξ k =
      if a k = 0 then
        (u k.succ - u k.castSucc) * (degeneratePhaseCoord ξ k) ^ 2 / 4
      else
        phaseEntropyTerm u a ξ k := by rfl

@[simp]
theorem degenerateEntropyTerm_of_eq_zero {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) {k : Fin (n + 1)} (hk : a k = 0) :
    degenerateEntropyTerm u a ξ k =
      (u k.succ - u k.castSucc) * (degeneratePhaseCoord ξ k) ^ 2 / 4 := by
  simp [degenerateEntropyTerm, hk]

@[simp]
theorem degenerateEntropyTerm_of_ne_zero {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) {k : Fin (n + 1)} (hk : a k ≠ 0) :
    degenerateEntropyTerm u a ξ k = phaseEntropyTerm u a ξ k := by
  simp [degenerateEntropyTerm, hk]

/-- The general discrete phase entropy (`\label{ent}`, `main.tex`, lines 154–156):
$$E(\xi_1, \dots, \xi_n) =
  -\sum_{k : a_k > 0} a_k^2 (u_{k+1} - u_k) \ln(F(\xi_{k+1}/a_k) - F(\xi_k/a_k)) +
  \sum_{k : a_k = 0} (u_{k+1} - u_k) \frac{\xi_k^2}{4}.$$ -/
def degenerateEntropy {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), degenerateEntropyTerm u a ξ k

theorem degenerateEntropy_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) :
    degenerateEntropy u a ξ = ∑ k : Fin (n + 1), degenerateEntropyTerm u a ξ k := by rfl

/-- Partition of `degenerateEntropy` into the sum over nondegenerate intervals ($a_k \neq 0$) and
the sum over degenerate intervals ($a_k = 0$), matching equation `\label{ent}` (`main.tex`,
lines 154–156). -/
theorem degenerateEntropy_eq_filter_add_filter {n : ℕ} (u : Fin (n + 2) → ℝ)
    (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) :
    degenerateEntropy u a ξ =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => a k ≠ 0),
        phaseEntropyTerm u a ξ k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => a k = 0),
        (u k.succ - u k.castSucc) * (degeneratePhaseCoord ξ k) ^ 2 / 4) := by
  rw [degenerateEntropy_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (n + 1) => a k ≠ 0)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    exact degenerateEntropyTerm_of_ne_zero u a ξ (Finset.mem_filter.1 hk).2
  · refine Finset.sum_congr (by ext k; simp) fun k hk => ?_
    have hk0 : a k = 0 := by simpa using (Finset.mem_filter.1 hk).2
    exact degenerateEntropyTerm_of_eq_zero u a ξ hk0

/-- When all diffusion coefficients are positive ($a_k > 0$), `degenerateEntropy` coincides with
the nondegenerate entropy `phaseEntropy`. -/
@[simp]
theorem degenerateEntropy_eq_phaseEntropy {n : ℕ} (u : Fin (n + 2) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) (ξ : Fin n → ℝ) :
    degenerateEntropy u a ξ = phaseEntropy u a ξ := by
  rw [degenerateEntropy_def, phaseEntropy_def]
  exact Finset.sum_congr rfl fun k _ => degenerateEntropyTerm_of_ne_zero u a ξ (ha k).ne'

/-- The admissible phase domain for possibly degenerate diffusion (`main.tex`, lines 147–158):
adjacent coordinates satisfy $\xi_j = \xi_{j+1}$ whenever the inner interval $k = j + 1$ has
$a_k = 0$, and $\xi_j < \xi_{j+1}$ whenever $a_k > 0$. -/
def degeneratePhaseDomain {m : ℕ} (a : Fin (m + 2) → ℝ) : Set (Fin (m + 1) → ℝ) :=
  {ξ : Fin (m + 1) → ℝ |
    ∀ j : Fin m,
      if a j.castSucc.succ = 0 then ξ j.castSucc = ξ j.succ else ξ j.castSucc < ξ j.succ}

@[simp]
theorem mem_degeneratePhaseDomain_iff {m : ℕ} {a : Fin (m + 2) → ℝ} {ξ : Fin (m + 1) → ℝ} :
    ξ ∈ degeneratePhaseDomain a ↔
      ∀ j : Fin m,
        if a j.castSucc.succ = 0 then ξ j.castSucc = ξ j.succ else ξ j.castSucc < ξ j.succ :=
  Iff.rfl

/-- Every vector in `degeneratePhaseDomain a` has nondecreasing coordinates
$\xi_1 \le \cdots \le \xi_n$. -/
theorem monotone_of_mem_degeneratePhaseDomain {m : ℕ} {a : Fin (m + 2) → ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) :
    Monotone ξ := by
  refine Fin.monotone_iff_le_succ.2 fun j => ?_
  have hj := hξ j
  split_ifs at hj <;> linarith

/-- Explicit sample point in `degeneratePhaseDomain a` defined inductively by $\xi_0 = 0$ and
$\xi_{j+1} = \xi_j$ if $a_{j+1} = 0$, $\xi_{j+1} = \xi_j + 1$ if $a_{j+1} \neq 0$. -/
def sampleDegeneratePhase {m : ℕ} (a : Fin (m + 2) → ℝ) : Fin (m + 1) → ℝ :=
  Fin.induction 0 (fun j prev => if a j.castSucc.succ = 0 then prev else prev + 1)

theorem sampleDegeneratePhase_mem_degeneratePhaseDomain {m : ℕ} (a : Fin (m + 2) → ℝ) :
    sampleDegeneratePhase a ∈ degeneratePhaseDomain a := by
  intro j
  have hsucc : sampleDegeneratePhase a j.succ =
      if a j.castSucc.succ = 0 then sampleDegeneratePhase a j.castSucc
      else sampleDegeneratePhase a j.castSucc + 1 :=
    Fin.induction_succ _ _ j
  rw [hsucc]
  split_ifs <;> linarith

theorem degeneratePhaseDomain_nonempty {m : ℕ} (a : Fin (m + 2) → ℝ) :
    (degeneratePhaseDomain a).Nonempty :=
  ⟨sampleDegeneratePhase a, sampleDegeneratePhase_mem_degeneratePhaseDomain a⟩

theorem convex_degeneratePhaseDomain {m : ℕ} (a : Fin (m + 2) → ℝ) :
    Convex ℝ (degeneratePhaseDomain a) := by
  intro ξ hξ η hη t₁ t₂ ht₁ ht₂ ht j
  have h1 := hξ j
  have h2 := hη j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs at h1 h2 ⊢ with hj
  · rw [h1, h2]
  · rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
    · have ht₂' : t₂ = 1 := by linarith
      subst ht₂'; linarith
    · rcases eq_or_lt_of_le ht₂ with rfl | ht₂'
      · have ht₁'' : t₁ = 1 := by linarith
        subst ht₁''; linarith
      · nlinarith

/-- When all inner intervals have positive diffusion ($a_k > 0$ for $0 < k < n$, allowing boundary
degeneration $a_0 = 0$ or $a_n = 0$, `main.tex`, lines 134–145), `degeneratePhaseDomain a`
coincides with the open domain $\Omega = \mathrm{orderedPhaseDomain}\,(m + 1)$. -/
theorem degeneratePhaseDomain_eq_orderedPhaseDomain_of_inner_pos {m : ℕ}
    {a : Fin (m + 2) → ℝ} (hinner : ∀ j : Fin m, 0 < a j.castSucc.succ) :
    degeneratePhaseDomain a = orderedPhaseDomain (m + 1) := by
  ext ξ
  rw [mem_orderedPhaseDomain_iff, Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun j => ?_
  simp [(hinner j).ne']

/-- On any nondegenerate interval $k$ ($a_k \neq 0$ with $a_k \ge 0$), every
$\bar\xi \in \mathrm{degeneratePhaseDomain}\,a$ has positive error-function increment
$F(\xi_{k+1}/a_k) - F(\xi_k/a_k) > 0$. -/
theorem phaseErfDiff_pos_of_mem_degeneratePhaseDomain {m : ℕ} {a : Fin (m + 2) → ℝ}
    (ha : ∀ k, 0 ≤ a k) {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    {k : Fin (m + 2)} (hk0 : a k ≠ 0) :
    0 < rightPhaseErf a ξ k - leftPhaseErf a ξ k := by
  have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hk0)
  induction k using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [leftPhaseErf_zero, sub_zero, h0, rightPhaseErf_castSucc]
    exact heatError_pos _
  | succ i =>
    rw [leftPhaseErf_succ]
    induction i using Fin.lastCases with
    | last =>
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
      rw [hlast, rightPhaseErf_last]
      linarith [heatError_lt_one (ξ (Fin.last m) / a (Fin.last (m + 1)))]
    | cast j =>
      have hcast : j.castSucc.succ = j.succ.castSucc := by ext; simp
      rw [hcast, rightPhaseErf_castSucc]
      have hξj := hξ j
      simp only [hk0, ↓reduceIte] at hξj
      exact heatError_sub_pos (div_lt_div_of_pos_right hξj hak)

/-- Continuity of `degenerateEntropy u a` on `degeneratePhaseDomain a`. -/
theorem continuousOn_degenerateEntropy {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ContinuousOn (degenerateEntropy u a) (degeneratePhaseDomain a) := by
  intro ξ hξ
  refine ContinuousAt.continuousWithinAt ?_
  have hsum : ContinuousAt (∑ k ∈ (Finset.univ : Finset (Fin (m + 2))),
      fun η : Fin (m + 1) → ℝ => degenerateEntropyTerm u a η k) ξ := by
    refine Finset.sum_induction _ (fun f => ContinuousAt f ξ)
      (fun _ _ hf hg => hf.add hg) continuousAt_const fun k _ => ?_
    by_cases hk0 : a k = 0
    · have heq : (fun η => degenerateEntropyTerm u a η k) =
          fun η => (u k.succ - u k.castSucc) * (degeneratePhaseCoord η k) ^ 2 / 4 := by
        ext η; exact degenerateEntropyTerm_of_eq_zero u a η hk0
      rw [heq]
      exact ((continuous_const.mul ((continuous_degeneratePhaseCoord k).pow 2)).div_const
        4).continuousAt
    · have heq : (fun η => degenerateEntropyTerm u a η k) =
          fun η => -(a k) ^ 2 * (u k.succ - u k.castSucc) *
            Real.log (rightPhaseErf a η k - leftPhaseErf a η k) := by
        ext η; rw [degenerateEntropyTerm_of_ne_zero u a η hk0, phaseEntropyTerm_def]
      rw [heq]
      refine continuousAt_const.mul (ContinuousAt.log ?_
        (phaseErfDiff_pos_of_mem_degeneratePhaseDomain ha hξ hk0).ne')
      exact ((continuous_rightPhaseErf a k).sub (continuous_leftPhaseErf a k)).continuousAt
  convert hsum using 1
  ext η
  simp [degenerateEntropy_def]

/-- Strict convexity of the quadratic function $x \mapsto c x^2 / 4$ on $\mathbb{R}$ for $c > 0$. -/
theorem strictConvexOn_quad_quarter {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ univ (fun x : ℝ => c * x ^ 2 / 4) := by
  have hderiv1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ => c * s ^ 2 / 4) (c * (2 * x ^ (2 - 1)) / 4) x :=
    fun x => ((hasDerivAt_pow 2 x).const_mul c).div_const 4
  have hderiv2 :
      ∀ x : ℝ, HasDerivAt (deriv (fun s : ℝ => c * s ^ 2 / 4)) (c * (2 * 1) / 4) x := by
    intro x
    have hcongr : deriv (fun s : ℝ => c * s ^ 2 / 4) = fun s => c * (2 * s) / 4 := by
      ext s; have h1 := (hderiv1 s).deriv; simp [h1]
    rw [hcongr]
    exact (((hasDerivAt_id x).const_mul 2).const_mul c).div_const 4
  refine strictConvexOn_of_deriv2_pos' convex_univ
    (fun x _ => (hderiv1 x).continuousAt.continuousWithinAt) fun x _ => ?_
  change 0 < deriv (deriv (fun s : ℝ => c * s ^ 2 / 4)) x
  rw [(hderiv2 x).deriv]
  linarith

/-- Each summand `degenerateEntropyTerm u a · k` is convex on `degeneratePhaseDomain a`
(`main.tex`, lines 144 and 159). -/
theorem convexOn_degenerateEntropyTerm {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) (k : Fin (m + 2)) :
    ConvexOn ℝ (degeneratePhaseDomain a) (fun ξ => degenerateEntropyTerm u a ξ k) := by
  refine ⟨convex_degeneratePhaseDomain a, fun ξ hξ η hη t₁ t₂ ht₁ ht₂ ht => ?_⟩
  dsimp only
  by_cases hk0 : a k = 0
  · rw [degenerateEntropyTerm_of_eq_zero u a _ hk0, degenerateEntropyTerm_of_eq_zero u a _ hk0,
      degenerateEntropyTerm_of_eq_zero u a _ hk0]
    have hu' : 0 < u k.succ - u k.castSucc := sub_pos.2 (hu Fin.castSucc_lt_succ)
    have hq := (strictConvexOn_quad_quarter hu').convexOn.2 trivial trivial ht₁ ht₂ ht
      (x := degeneratePhaseCoord ξ k) (y := degeneratePhaseCoord η k)
    have hlin : degeneratePhaseCoord (t₁ • ξ + t₂ • η) k =
        t₁ • degeneratePhaseCoord ξ k + t₂ • degeneratePhaseCoord η k := by
      induction k using Fin.cases <;> simp [Pi.add_apply, Pi.smul_apply]
    dsimp only at hq
    rwa [hlin]
  · rw [degenerateEntropyTerm_of_ne_zero u a _ hk0, degenerateEntropyTerm_of_ne_zero u a _ hk0,
      degenerateEntropyTerm_of_ne_zero u a _ hk0]
    have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hk0)
    have hw : 0 ≤ (a k) ^ 2 * (u k.succ - u k.castSucc) :=
      mul_nonneg (sq_nonneg _) (sub_pos.2 (hu Fin.castSucc_lt_succ)).le
    have hlog_ineq :
        -Real.log (rightPhaseErf a (t₁ • ξ + t₂ • η) k - leftPhaseErf a (t₁ • ξ + t₂ • η) k) ≤
          t₁ * (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) +
            t₂ * (-Real.log (rightPhaseErf a η k - leftPhaseErf a η k)) := by
      induction k using Fin.cases with
      | zero =>
        rw [leftPhaseErf_zero, leftPhaseErf_zero, leftPhaseErf_zero, sub_zero, sub_zero, sub_zero]
        have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [h0, rightPhaseErf_castSucc, rightPhaseErf_castSucc, rightPhaseErf_castSucc]
        have h := strictConvexOn_neg_log_heatError.convexOn.2 trivial trivial ht₁ ht₂ ht
          (x := ξ 0 / a (0 : Fin (m + 1)).castSucc) (y := η 0 / a (0 : Fin (m + 1)).castSucc)
        have hlin : (t₁ • ξ + t₂ • η) 0 / a (0 : Fin (m + 1)).castSucc =
            t₁ • (ξ 0 / a (0 : Fin (m + 1)).castSucc) +
              t₂ • (η 0 / a (0 : Fin (m + 1)).castSucc) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        dsimp only at h; rw [hlin]; simpa only [smul_eq_mul] using h
      | succ i =>
        rw [leftPhaseErf_succ, leftPhaseErf_succ, leftPhaseErf_succ]
        induction i using Fin.lastCases with
        | last =>
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [hlast, rightPhaseErf_last, rightPhaseErf_last, rightPhaseErf_last]
          have h := strictConvexOn_neg_log_one_sub_heatError.convexOn.2 trivial trivial ht₁ ht₂ ht
            (x := ξ (Fin.last m) / a (Fin.last (m + 1)))
            (y := η (Fin.last m) / a (Fin.last (m + 1)))
          have hlin : (t₁ • ξ + t₂ • η) (Fin.last m) / a (Fin.last (m + 1)) =
              t₁ • (ξ (Fin.last m) / a (Fin.last (m + 1))) +
                t₂ • (η (Fin.last m) / a (Fin.last (m + 1))) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          dsimp only at h; rw [hlin]; simpa only [smul_eq_mul] using h
        | cast j =>
          let k' : Fin (m + 2) := j.castSucc.succ
          have hcast : j.castSucc.succ = j.succ.castSucc := by ext; simp
          rw [hcast, rightPhaseErf_castSucc, rightPhaseErf_castSucc, rightPhaseErf_castSucc,
            ← hcast]
          have hξj := hξ j; have hηj := hη j
          simp only [hk0, ↓reduceIte] at hξj hηj
          have hp : (ξ j.succ / a k', ξ j.castSucc / a k') ∈ upperHalfPlane :=
            mem_upperHalfPlane_iff.2 (div_lt_div_of_pos_right hξj hak)
          have hq : (η j.succ / a k', η j.castSucc / a k') ∈ upperHalfPlane :=
            mem_upperHalfPlane_iff.2 (div_lt_div_of_pos_right hηj hak)
          have h := convexOn_logErfDiff.2 hp hq ht₁ ht₂ ht
          have hlin1 : (t₁ • ξ + t₂ • η) j.succ / a k' =
              t₁ * (ξ j.succ / a k') + t₂ * (η j.succ / a k') := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          have hlin2 : (t₁ • ξ + t₂ • η) j.castSucc / a k' =
              t₁ * (ξ j.castSucc / a k') + t₂ * (η j.castSucc / a k') := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          simp only [logErfDiff_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at h
          rwa [hlin1, hlin2]
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq hw
    simp only [phaseEntropyTerm_def, smul_eq_mul] at hmul ⊢
    linarith

/-- Strict convexity of the general degenerate entropy on
`degeneratePhaseDomain a` (`main.tex`, lines 144 and 159). -/
theorem strictConvexOn_degenerateEntropy {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) :
    StrictConvexOn ℝ (degeneratePhaseDomain a) (degenerateEntropy u a) := by
  refine ⟨convex_degeneratePhaseDomain a, fun ξ hξ η hη hξη t₁ t₂ ht₁ ht₂ ht => ?_⟩
  have hex : ∃ i : Fin (m + 1), ξ i ≠ η i := by
    by_contra h; push Not at h; exact hξη (funext h)
  rcases hex with ⟨i, hi⟩
  simp only [smul_eq_mul]
  rw [degenerateEntropy_def, degenerateEntropy_def, degenerateEntropy_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  by_cases hisucc : a i.succ = 0
  · refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i.succ, Finset.mem_univ _, ?_⟩
    · simpa only [smul_eq_mul] using
        (convexOn_degenerateEntropyTerm hu ha k).2 hξ hη ht₁.le ht₂.le ht
    · rw [degenerateEntropyTerm_of_eq_zero u a _ hisucc,
        degenerateEntropyTerm_of_eq_zero u a _ hisucc,
        degenerateEntropyTerm_of_eq_zero u a _ hisucc]
      simp only [degeneratePhaseCoord_succ, Pi.add_apply, Pi.smul_apply]
      have hu' : 0 < u i.succ.succ - u i.succ.castSucc := sub_pos.2 (hu Fin.castSucc_lt_succ)
      simpa only [smul_eq_mul] using
        (strictConvexOn_quad_quarter hu').2 trivial trivial hi ht₁ ht₂ ht
  · refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i.castSucc, Finset.mem_univ _, ?_⟩
    · simpa only [smul_eq_mul] using
        (convexOn_degenerateEntropyTerm hu ha k).2 hξ hη ht₁.le ht₂.le ht
    · let k : Fin (m + 2) := i.castSucc
      by_cases hk0 : a k = 0
      · rw [degenerateEntropyTerm_of_eq_zero u a _ hk0,
          degenerateEntropyTerm_of_eq_zero u a _ hk0,
          degenerateEntropyTerm_of_eq_zero u a _ hk0]
        induction i using Fin.cases with
        | zero =>
          have hk_zero : k = 0 := rfl
          rw [hk_zero, degeneratePhaseCoord_zero_left, degeneratePhaseCoord_zero_left,
            degeneratePhaseCoord_zero_left]
          have hu' : 0 < u (0 : Fin (m + 2)).succ - u (0 : Fin (m + 2)).castSucc :=
            sub_pos.2 (hu Fin.castSucc_lt_succ)
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            (strictConvexOn_quad_quarter hu').2 trivial trivial hi ht₁ ht₂ ht
        | succ j =>
          have hcast : j.succ.castSucc = j.castSucc.succ := by ext; simp
          have hξj := hξ j; have hηj := hη j
          rw [← hcast] at hξj hηj
          simp only [k, hk0, ↓reduceIte] at hξj hηj
          change (u j.succ.castSucc.succ - u j.succ.castSucc.castSucc) *
              (degeneratePhaseCoord (t₁ • ξ + t₂ • η) j.succ.castSucc) ^ 2 / 4 <
            t₁ * ((u j.succ.castSucc.succ - u j.succ.castSucc.castSucc) *
                (degeneratePhaseCoord ξ j.succ.castSucc) ^ 2 / 4) +
              t₂ * ((u j.succ.castSucc.succ - u j.succ.castSucc.castSucc) *
                (degeneratePhaseCoord η j.succ.castSucc) ^ 2 / 4)
          rw [hcast, degeneratePhaseCoord_succ, degeneratePhaseCoord_succ,
            degeneratePhaseCoord_succ]
          have hij_ne : ξ j.castSucc ≠ η j.castSucc := by rw [hξj, hηj]; exact hi
          have hu' : 0 < u j.castSucc.succ.succ - u j.castSucc.succ.castSucc :=
            sub_pos.2 (hu Fin.castSucc_lt_succ)
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            (strictConvexOn_quad_quarter hu').2 trivial trivial hij_ne ht₁ ht₂ ht
      · rw [degenerateEntropyTerm_of_ne_zero u a _ hk0,
          degenerateEntropyTerm_of_ne_zero u a _ hk0,
          degenerateEntropyTerm_of_ne_zero u a _ hk0]
        have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hk0)
        have hw : 0 < (a k) ^ 2 * (u k.succ - u k.castSucc) :=
          mul_pos (sq_pos_of_pos hak) (sub_pos.2 (hu Fin.castSucc_lt_succ))
        have hne_div : ξ i / a k ≠ η i / a k := fun h => hi ((div_left_inj₀ hak.ne').1 h)
        have hlog_lt :
            -Real.log (rightPhaseErf a (t₁ • ξ + t₂ • η) k -
                leftPhaseErf a (t₁ • ξ + t₂ • η) k) <
              t₁ * (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) +
                t₂ * (-Real.log (rightPhaseErf a η k - leftPhaseErf a η k)) := by
          dsimp only [k]
          rw [rightPhaseErf_castSucc, rightPhaseErf_castSucc, rightPhaseErf_castSucc]
          induction i using Fin.cases with
          | zero =>
            have hk_zero : (0 : Fin (m + 1)).castSucc = 0 := rfl
            rw [hk_zero, leftPhaseErf_zero, leftPhaseErf_zero, leftPhaseErf_zero,
              sub_zero, sub_zero, sub_zero]
            have hne0 : ξ 0 / a 0 ≠ η 0 / a 0 := hne_div
            have hlin : (t₁ • ξ + t₂ • η) 0 / a 0 = t₁ • (ξ 0 / a 0) + t₂ • (η 0 / a 0) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hlin]
            have h := strictConvexOn_neg_log_heatError.2 trivial trivial hne0 ht₁ ht₂ ht
            dsimp only at h; simpa only [smul_eq_mul] using h
          | succ j =>
            have hk_eq : j.succ.castSucc = j.castSucc.succ := by ext; simp
            rw [hk_eq, leftPhaseErf_succ, leftPhaseErf_succ, leftPhaseErf_succ, ← hk_eq]
            have hξj := hξ j; have hηj := hη j
            rw [← hk_eq] at hξj hηj
            simp only [k, hk0, ↓reduceIte] at hξj hηj
            have hp : (ξ j.succ / a j.succ.castSucc, ξ j.castSucc / a j.succ.castSucc) ∈
                upperHalfPlane :=
              mem_upperHalfPlane_iff.2 (div_lt_div_of_pos_right hξj hak)
            have hq : (η j.succ / a j.succ.castSucc, η j.castSucc / a j.succ.castSucc) ∈
                upperHalfPlane :=
              mem_upperHalfPlane_iff.2 (div_lt_div_of_pos_right hηj hak)
            have hpq : (ξ j.succ / a j.succ.castSucc, ξ j.castSucc / a j.succ.castSucc) ≠
                (η j.succ / a j.succ.castSucc, η j.castSucc / a j.succ.castSucc) :=
              fun h => hne_div (congrArg Prod.fst h)
            have h := strictConvexOn_logErfDiff.2 hp hq hpq ht₁ ht₂ ht
            have hlin1 : (t₁ • ξ + t₂ • η) j.succ / a j.succ.castSucc =
                t₁ * (ξ j.succ / a j.succ.castSucc) + t₂ * (η j.succ / a j.succ.castSucc) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hlin2 : (t₁ • ξ + t₂ • η) j.castSucc / a j.succ.castSucc =
                t₁ * (ξ j.castSucc / a j.succ.castSucc) +
                  t₂ * (η j.castSucc / a j.succ.castSucc) := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            simp only [logErfDiff_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at h
            rwa [hlin1, hlin2]
        have hmul := mul_lt_mul_of_pos_left hlog_lt hw
        simp only [phaseEntropyTerm_def] at hmul ⊢
        linarith

/-- Uniqueness of the global minimizer of `degenerateEntropy` on `degeneratePhaseDomain a`,
guaranteed by strict convexity (`main.tex`, lines 144 and 159). -/
theorem isMinOn_degenerateEntropy_unique {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ₁ ξ₂ : Fin (m + 1) → ℝ}
    (hξ₁ : ξ₁ ∈ degeneratePhaseDomain a)
    (hmin₁ : IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ₁)
    (hξ₂ : ξ₂ ∈ degeneratePhaseDomain a)
    (hmin₂ : IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ₂) :
    ξ₁ = ξ₂ := by
  by_contra hne
  have hsc := (strictConvexOn_degenerateEntropy hu ha).2
  have hstrict := hsc hξ₁ hξ₂ hne
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hmid_mem : (1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂ ∈ degeneratePhaseDomain a :=
    (convex_degeneratePhaseDomain a) hξ₁ hξ₂ (by norm_num) (by norm_num) (by norm_num)
  have hle1 : degenerateEntropy u a ξ₁ ≤
      degenerateEntropy u a ((1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂) := hmin₁ hmid_mem
  have hle2 : degenerateEntropy u a ξ₂ ≤
      degenerateEntropy u a ((1 / 2 : ℝ) • ξ₁ + (1 / 2 : ℝ) • ξ₂) := hmin₂ hmid_mem
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Nonnegativity of every summand `degenerateEntropyTerm u a ξ k ≥ 0` on `degeneratePhaseDomain a`
(`main.tex`, lines 144 and 155). -/
theorem degenerateEntropyTerm_nonneg {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) (k : Fin (m + 2)) :
    0 ≤ degenerateEntropyTerm u a ξ k := by
  have hu' : 0 < u k.succ - u k.castSucc := sub_pos.2 (hu Fin.castSucc_lt_succ)
  rw [degenerateEntropyTerm_def]
  split_ifs with hk0
  · positivity
  · have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hk0)
    have hdiff_pos := phaseErfDiff_pos_of_mem_degeneratePhaseDomain ha hξ hk0
    have hdiff_lt := phaseErfDiff_lt_one (Nat.succ_pos m) a ξ k
    have hlog : Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) < 0 :=
      Real.log_neg hdiff_pos hdiff_lt
    rw [phaseEntropyTerm_def]
    have h1 : 0 < (a k) ^ 2 * (u k.succ - u k.castSucc) *
        (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) :=
      mul_pos (mul_pos (sq_pos_of_pos hak) hu') (neg_pos.2 hlog)
    linarith

/-! ### Compactness of sublevel sets and existence of the unique global minimizer -/

theorem degenerateEntropyTerm_le_degenerateEntropy {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) (k : Fin (m + 2)) :
    degenerateEntropyTerm u a ξ k ≤ degenerateEntropy u a ξ :=
  Finset.single_le_sum (fun l _ => degenerateEntropyTerm_nonneg hu ha hξ l) (Finset.mem_univ k)

theorem abs_degeneratePhaseCoord_le_of_eq_zero {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} {ξ : Fin (m + 1) → ℝ}
    {k : Fin (m + 2)} (hk0 : a k = 0) {c : ℝ} (hc : degenerateEntropyTerm u a ξ k ≤ c) :
    |degeneratePhaseCoord ξ k| ≤ √(4 * max c 0 / (u k.succ - u k.castSucc)) := by
  have hu' : 0 < u k.succ - u k.castSucc := sub_pos.2 (hu Fin.castSucc_lt_succ)
  rw [degenerateEntropyTerm_of_eq_zero u a ξ hk0] at hc
  have hle : (degeneratePhaseCoord ξ k) ^ 2 ≤ 4 * max c 0 / (u k.succ - u k.castSucc) := by
    rw [le_div_iff₀ hu', mul_comm (4 : ℝ)]
    linarith [le_max_left c 0]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Per-interval lower bound $\delta_k(c) = \exp(-\max(c, 0) / (a_k^2 (u_{k+1} - u_k))) > 0$ on
$F(\xi_{k+1}/a_k) - F(\xi_k/a_k)$ for nondegenerate intervals in `{E(ξ) ≤ c}`. -/
def degenerateTermDelta {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (c : ℝ) (k : Fin (m + 2)) : ℝ :=
  Real.exp (-max c 0 / ((a k) ^ 2 * (u k.succ - u k.castSucc)))

theorem degenerateTermDelta_pos {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (c : ℝ) (k : Fin (m + 2)) :
    0 < degenerateTermDelta u a c k :=
  Real.exp_pos _

theorem phaseErfDiff_ge_degenerateTermDelta {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    {k : Fin (m + 2)} (hkne : a k ≠ 0) {c : ℝ} (hc : degenerateEntropyTerm u a ξ k ≤ c) :
    degenerateTermDelta u a c k ≤ rightPhaseErf a ξ k - leftPhaseErf a ξ k := by
  have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hkne)
  have hu' : 0 < u k.succ - u k.castSucc := sub_pos.2 (hu Fin.castSucc_lt_succ)
  have hw : 0 < (a k) ^ 2 * (u k.succ - u k.castSucc) := mul_pos (sq_pos_of_pos hak) hu'
  have hdiff := phaseErfDiff_pos_of_mem_degeneratePhaseDomain ha hξ hkne
  rw [degenerateEntropyTerm_of_ne_zero u a ξ hkne, phaseEntropyTerm_def] at hc
  have hlog : -max c 0 / ((a k) ^ 2 * (u k.succ - u k.castSucc)) ≤
      Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) := by
    rw [div_le_iff₀ hw]
    linarith [le_max_left c 0]
  rw [degenerateTermDelta, ← Real.exp_log hdiff]
  exact Real.exp_le_exp.2 hlog

theorem inner_coord_gap_ge_of_degenerateEntropy_le {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    {c : ℝ} (hc : degenerateEntropy u a ξ ≤ c) (j : Fin m)
    (hkne : a j.castSucc.succ ≠ 0) :
    a j.castSucc.succ * degenerateTermDelta u a c j.castSucc.succ ≤
      ξ j.succ - ξ j.castSucc := by
  let k := j.castSucc.succ
  have hak : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hkne)
  have hterm := (degenerateEntropyTerm_le_degenerateEntropy hu ha hξ k).trans hc
  have hdelta := phaseErfDiff_ge_degenerateTermDelta hu ha hξ hkne hterm
  have hcast : j.castSucc.succ = j.succ.castSucc := by ext; simp
  rw [leftPhaseErf_succ, hcast, rightPhaseErf_castSucc, ← hcast] at hdelta
  have hξ_mono := monotone_of_mem_degeneratePhaseDomain hξ
  have hle : ξ j.castSucc / a k ≤ ξ j.succ / a k :=
    div_le_div_of_nonneg_right (hξ_mono Fin.castSucc_lt_succ.le) hak.le
  have hlip : heatError (ξ j.succ / a k) - heatError (ξ j.castSucc / a k) ≤
      (ξ j.succ - ξ j.castSucc) / a k := by
    rw [sub_div]; exact heatError_sub_le hle
  have h1 := (le_div_iff₀ hak).1 (hdelta.trans hlip)
  linarith

theorem exists_degenerateEntropySublevel_coord_bound {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) (c : ℝ) :
    ∃ r > 0, ∀ ξ ∈ degeneratePhaseDomain a, degenerateEntropy u a ξ ≤ c →
      ∀ i : Fin (m + 1), |ξ i| ≤ r := by
  obtain ⟨R₀, hR₀⟩ := (tendsto_heatError_atBot.eventually
    (gt_mem_nhds (degenerateTermDelta_pos u a c 0))).exists
  obtain ⟨R₁, hR₁⟩ := (tendsto_heatError_atBot.eventually
    (gt_mem_nhds (degenerateTermDelta_pos u a c (Fin.last (m + 1))))).exists
  let B₀ := max (max 1 (-R₀) * a 0)
    (√(4 * max c 0 / (u (0 : Fin (m + 2)).succ - u (0 : Fin (m + 2)).castSucc)))
  let B₁ := max (max 1 (-R₁) * a (Fin.last (m + 1)))
    (√(4 * max c 0 / (u (Fin.last (m + 2)) - u (Fin.last (m + 1)).castSucc)))
  let r := max 1 (max B₀ B₁)
  refine ⟨r, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ξ hξ hc i => ?_⟩
  have hξ_mono := monotone_of_mem_degeneratePhaseDomain hξ
  have hrB₀ : B₀ ≤ r := (le_max_left B₀ B₁).trans (le_max_right 1 _)
  have hrB₁ : B₁ ≤ r := (le_max_right B₀ B₁).trans (le_max_right 1 _)
  have hξ0 : -r ≤ ξ 0 := by
    have hterm0 := (degenerateEntropyTerm_le_degenerateEntropy hu ha hξ 0).trans hc
    by_cases ha0 : a 0 = 0
    · have habs := abs_degeneratePhaseCoord_le_of_eq_zero hu ha0 hterm0
      rw [degeneratePhaseCoord_zero_left] at habs
      have hle : √(4 * max c 0 / (u (0 : Fin (m + 2)).succ - u (0 : Fin (m + 2)).castSucc)) ≤ r :=
        (le_max_right _ _).trans hrB₀
      linarith [(abs_le.1 habs).1]
    · have hak0 : 0 < a 0 := lt_of_le_of_ne (ha 0) (Ne.symm ha0)
      have hdelta0 := phaseErfDiff_ge_degenerateTermDelta hu ha hξ ha0 hterm0
      have h0_eq : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [leftPhaseErf_zero, sub_zero, h0_eq, rightPhaseErf_castSucc] at hdelta0
      have hF : heatError (-max 1 (-R₀)) < degenerateTermDelta u a c 0 :=
        (monotone_heatError (by linarith [le_max_right 1 (-R₀)])).trans_lt hR₀
      have hlt := (lt_div_iff₀ hak0).1 (strictMono_heatError.lt_iff_lt.1 (hF.trans_le hdelta0))
      have hle : max 1 (-R₀) * a 0 ≤ r := (le_max_left _ _).trans hrB₀
      linarith
  have hξn : ξ (Fin.last m) ≤ r := by
    have htermn :=
      (degenerateEntropyTerm_le_degenerateEntropy hu ha hξ (Fin.last (m + 1))).trans hc
    by_cases han : a (Fin.last (m + 1)) = 0
    · have habs := abs_degeneratePhaseCoord_le_of_eq_zero hu han htermn
      have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := by ext; simp
      rw [hlast_eq, degeneratePhaseCoord_succ] at habs
      have hsu : (Fin.last m).succ.succ = Fin.last (m + 2) := by ext; simp
      have hcu : (Fin.last m).succ.castSucc = (Fin.last (m + 1)).castSucc := by ext; simp
      rw [hsu, hcu] at habs
      have hle : √(4 * max c 0 / (u (Fin.last (m + 2)) - u (Fin.last (m + 1)).castSucc)) ≤ r :=
        (le_max_right _ _).trans hrB₁
      linarith [(abs_le.1 habs).2]
    · have hakn : 0 < a (Fin.last (m + 1)) := lt_of_le_of_ne (ha _) (Ne.symm han)
      have hdeltan := phaseErfDiff_ge_degenerateTermDelta hu ha hξ han htermn
      have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := by ext; simp
      rw [rightPhaseErf_last, hlast_eq, leftPhaseErf_succ, ← hlast_eq, ← heatError_neg] at hdeltan
      have hF : heatError (-max 1 (-R₁)) < degenerateTermDelta u a c (Fin.last (m + 1)) :=
        (monotone_heatError (by linarith [le_max_right 1 (-R₁)])).trans_lt hR₁
      have hlt : -max 1 (-R₁) < -(ξ (Fin.last m) / a (Fin.last (m + 1))) :=
        strictMono_heatError.lt_iff_lt.1 (hF.trans_le hdeltan)
      have hlt' : ξ (Fin.last m) < max 1 (-R₁) * a (Fin.last (m + 1)) :=
        (div_lt_iff₀ hakn).1 (by linarith)
      have hle : max 1 (-R₁) * a (Fin.last (m + 1)) ≤ r := (le_max_left _ _).trans hrB₁
      linarith
  exact abs_le.2 ⟨hξ0.trans (hξ_mono (Fin.zero_le i)), (hξ_mono (Fin.le_last i)).trans hξn⟩

/-- Compact bounding polyhedron inside `degeneratePhaseDomain a` containing the sublevel set
`{ξ ∈ degeneratePhaseDomain a | degenerateEntropy u a ξ ≤ c}`. -/
def compactDegeneratePhaseBox {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (c r : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {ξ : Fin (m + 1) → ℝ |
    (∀ i : Fin (m + 1), |ξ i| ≤ r) ∧
      (∀ j : Fin m,
        if a j.castSucc.succ = 0 then ξ j.castSucc = ξ j.succ
        else a j.castSucc.succ * degenerateTermDelta u a c j.castSucc.succ ≤
          ξ j.succ - ξ j.castSucc)}

theorem compactDegeneratePhaseBox_subset_degeneratePhaseDomain {m : ℕ}
    (u : Fin (m + 3) → ℝ) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) (c r : ℝ) :
    compactDegeneratePhaseBox u a c r ⊆ degeneratePhaseDomain a := by
  intro ξ hξ j
  have hj := hξ.2 j
  split_ifs at hj ⊢ with hk0
  · exact hj
  · have hak : 0 < a j.castSucc.succ := lt_of_le_of_ne (ha _) (Ne.symm hk0)
    have hpos : 0 < a j.castSucc.succ * degenerateTermDelta u a c j.castSucc.succ :=
      mul_pos hak (degenerateTermDelta_pos u a c j.castSucc.succ)
    linarith

theorem isCompact_compactDegeneratePhaseBox {m : ℕ} (u : Fin (m + 3) → ℝ)
    (a : Fin (m + 2) → ℝ) (c r : ℝ) :
    IsCompact (compactDegeneratePhaseBox u a c r) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (m + 1) => Icc (-r) r) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : compactDegeneratePhaseBox u a c r ⊆
      Set.pi Set.univ fun _ : Fin (m + 1) => Icc (-r) r :=
    fun ξ hξ i _ => abs_le.1 (hξ.1 i)
  have hclosed : IsClosed (compactDegeneratePhaseBox u a c r) := by
    have hEq : compactDegeneratePhaseBox u a c r =
        (⋂ i : Fin (m + 1), {ξ : Fin (m + 1) → ℝ | |ξ i| ≤ r}) ∩
          (⋂ j : Fin m, {ξ : Fin (m + 1) → ℝ |
            if a j.castSucc.succ = 0 then ξ j.castSucc = ξ j.succ
            else a j.castSucc.succ * degenerateTermDelta u a c j.castSucc.succ ≤
              ξ j.succ - ξ j.castSucc}) := by
      ext ξ; simp [compactDegeneratePhaseBox]
    rw [hEq]
    refine IsClosed.inter
      (isClosed_iInter fun i =>
        isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const)
      (isClosed_iInter fun j => ?_)
    by_cases hk0 : a j.castSucc.succ = 0
    · simp only [hk0, ↓reduceIte]
      exact isClosed_eq (continuous_apply j.castSucc) (continuous_apply j.succ)
    · simp only [hk0, ↓reduceIte]
      exact isClosed_le continuous_const
        ((continuous_apply j.succ).sub (continuous_apply j.castSucc))
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Lemma 1 for general degenerate entropy** (`main.tex`, lines 144 and 159): for each
$c \in \mathbb{R}$, the sublevel set
$\{\bar\xi \in \mathrm{degeneratePhaseDomain}\,a \mid E(\bar\xi) \le c\}$ is compact. -/
theorem isCompact_degenerateEntropy_sublevel {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) (c : ℝ) :
    IsCompact {ξ ∈ degeneratePhaseDomain a | degenerateEntropy u a ξ ≤ c} := by
  obtain ⟨r, _, hr⟩ := exists_degenerateEntropySublevel_coord_bound hu ha c
  let K := compactDegeneratePhaseBox u a c r
  have hK_sub : K ⊆ degeneratePhaseDomain a :=
    compactDegeneratePhaseBox_subset_degeneratePhaseDomain u ha c r
  have hsub : {ξ ∈ degeneratePhaseDomain a | degenerateEntropy u a ξ ≤ c} ⊆ K := by
    intro ξ ⟨hξ, hc⟩
    refine ⟨hr ξ hξ hc, fun j => ?_⟩
    by_cases hk0 : a j.castSucc.succ = 0
    · have hj := hξ j
      simpa [hk0] using hj
    · simp only [hk0, ↓reduceIte]
      exact inner_coord_gap_ge_of_degenerateEntropy_le hu ha hξ hc j hk0
  have hcont : ContinuousOn (degenerateEntropy u a) K :=
    (continuousOn_degenerateEntropy u ha).mono hK_sub
  have : CompactSpace K :=
    isCompact_iff_compactSpace.1 (isCompact_compactDegeneratePhaseBox u a c r)
  have hclosed_sub : IsClosed {x : K | degenerateEntropy u a x.1 ≤ c} :=
    isClosed_le (continuousOn_iff_continuous_domRestrict.1 hcont) continuous_const
  have hcomp_img :
      IsCompact (Subtype.val '' {x : K | degenerateEntropy u a x.1 ≤ c}) :=
    hclosed_sub.isCompact.image continuous_subtype_val
  have hEq : {ξ ∈ degeneratePhaseDomain a | degenerateEntropy u a ξ ≤ c} =
      Subtype.val '' {x : K | degenerateEntropy u a x.1 ≤ c} := by
    ext ξ
    constructor
    · intro h; exact ⟨⟨ξ, hsub h⟩, h.2, rfl⟩
    · rintro ⟨⟨η, hη⟩, hc, rfl⟩; exact ⟨hK_sub hη, hc⟩
  rwa [hEq]

/-- Existence of a global minimizer $\bar\xi_0 \in \mathrm{degeneratePhaseDomain}\,a$ of the
general degenerate entropy (`\label{ent}`, `main.tex`, lines 144 and 159). -/
theorem exists_isMinOn_degenerateEntropy {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∃ ξ₀ ∈ degeneratePhaseDomain a,
      IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ₀ := by
  obtain ⟨ξ_init, hξ_init⟩ := degeneratePhaseDomain_nonempty a
  let c := degenerateEntropy u a ξ_init
  let S := {ξ ∈ degeneratePhaseDomain a | degenerateEntropy u a ξ ≤ c}
  have hS_compact : IsCompact S := isCompact_degenerateEntropy_sublevel hu ha c
  have hS_nonempty : S.Nonempty := ⟨ξ_init, hξ_init, le_rfl⟩
  have hS_cont : ContinuousOn (degenerateEntropy u a) S :=
    (continuousOn_degenerateEntropy u ha).mono fun _ h => h.1
  obtain ⟨ξ₀, ⟨hξ₀_dom, hξ₀_le⟩, hmin⟩ :=
    hS_compact.exists_isMinOn hS_nonempty hS_cont
  refine ⟨ξ₀, hξ₀_dom, fun ξ hξ => ?_⟩
  by_cases hle : degenerateEntropy u a ξ ≤ c
  · exact hmin ⟨hξ, hle⟩
  · exact hξ₀_le.trans (le_of_not_ge hle)

/-- Existence and uniqueness of the global minimizer $\bar\xi_0$ of the general degenerate
entropy on `degeneratePhaseDomain a` (`main.tex`, lines 144 and 159–160). -/
theorem existsUnique_isMinOn_degenerateEntropy {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k) :
    ∃! ξ₀, ξ₀ ∈ degeneratePhaseDomain a ∧
      IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ₀ := by
  obtain ⟨ξ₀, hξ₀, hmin₀⟩ := exists_isMinOn_degenerateEntropy hu ha
  refine ⟨ξ₀, ⟨hξ₀, hmin₀⟩, fun ξ ⟨hξ, hmin⟩ => ?_⟩
  exact isMinOn_degenerateEntropy_unique hu ha hξ hmin hξ₀ hmin₀

/-! ### Partial derivatives and Stefan jump equivalence -/

/-- The $i$-th partial derivative of `degenerateEntropy` when inner intervals are nondegenerate
($a_k > 0$ for $0 < k < n$, allowing boundary degeneration $a_0 = 0$ or $a_n = 0$, `main.tex`,
lines 134–145). -/
def degenerateEntropyPartial {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (if a i.succ = 0 then
    (u i.succ.succ - u i.succ.castSucc) * (ξ i) / 2
  else
    a i.succ * (u i.succ.succ - u i.succ.castSucc) *
      deriv heatError (ξ i / a i.succ) /
      (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ)) -
  (if a i.castSucc = 0 then
    -((u i.castSucc.succ - u i.castSucc.castSucc) * (ξ i) / 2)
  else
    a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
      deriv heatError (ξ i / a i.castSucc) /
      (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc))

theorem degenerateEntropyPartial_def {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    degenerateEntropyPartial u a ξ i =
      (if a i.succ = 0 then
        (u i.succ.succ - u i.succ.castSucc) * (ξ i) / 2
      else
        a i.succ * (u i.succ.succ - u i.succ.castSucc) *
          deriv heatError (ξ i / a i.succ) /
          (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ)) -
      (if a i.castSucc = 0 then
        -((u i.castSucc.succ - u i.castSucc.castSucc) * (ξ i) / 2)
      else
        a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
          deriv heatError (ξ i / a i.castSucc) /
          (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc)) := by rfl

/-- When $a_0 = 0$ and $a_1 > 0$, vanishing of the first partial derivative
`degenerateEntropyPartial u a ξ 0 = 0` is equivalent to the left boundary Stefan relation
`leftBoundaryStefanJump u a ξ` (`main.tex`, lines 136 and 144). -/
theorem degenerateEntropyPartial_zero_eq_zero_iff_leftBoundaryStefanJump {m : ℕ}
    (u : Fin (m + 3) → ℝ) {a : Fin (m + 2) → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 ≠ 0)
    (ξ : Fin (m + 1) → ℝ) :
    degenerateEntropyPartial u a ξ 0 = 0 ↔ leftBoundaryStefanJump u a ξ := by
  have hcast0 : (0 : Fin (m + 1)).castSucc = 0 := rfl
  have hsucc0 : (0 : Fin (m + 1)).succ = 1 := rfl
  have hu0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
  have hu1 : (0 : Fin (m + 2)).succ = (1 : Fin (m + 3)) := rfl
  have hu1' : (1 : Fin (m + 2)).castSucc = (1 : Fin (m + 3)) := rfl
  have hu2 : (1 : Fin (m + 2)).succ = (2 : Fin (m + 3)) := rfl
  simp only [degenerateEntropyPartial, leftBoundaryStefanJump, hcast0, hsucc0,
    ha0, ha1, ↓reduceIte, hu0, hu1, hu1', hu2]
  have hring : -((u 1 - u 0) * ξ 0 / 2) = -(u 1 - u 0) * ξ 0 / 2 := by ring
  rw [hring]
  constructor <;> intro h <;> linarith

/-- When $a_n = 0$ and $a_{n-1} > 0$, vanishing of the last partial derivative
`degenerateEntropyPartial u a ξ (Fin.last m) = 0` is equivalent to the right boundary Stefan
relation `rightBoundaryStefanJump u a ξ` (`main.tex`, lines 140 and 144). -/
theorem degenerateEntropyPartial_last_eq_zero_iff_rightBoundaryStefanJump {m : ℕ}
    (u : Fin (m + 3) → ℝ) {a : Fin (m + 2) → ℝ}
    (han : a (Fin.last (m + 1)) = 0) (han1 : a (Fin.last m).castSucc ≠ 0)
    (ξ : Fin (m + 1) → ℝ) :
    degenerateEntropyPartial u a ξ (Fin.last m) = 0 ↔ rightBoundaryStefanJump u a ξ := by
  have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
  have hulast : (Fin.last (m + 1)).succ = Fin.last (m + 2) := by ext; simp
  simp only [degenerateEntropyPartial, rightBoundaryStefanJump, hsucc_last,
    han, han1, ↓reduceIte, hulast]
  constructor <;> intro h <;> linarith

/-- The partial derivative of `degenerateEntropy` with respect to a merged inner
transition coordinate $\xi_k = \xi_{k+1}$ across a degenerate inner interval $k = j + 1$ with
$a_k = 0$ and neighboring nondegenerate intervals $a_{k-1} > 0$, $a_{k+1} > 0$ (`main.tex`,
lines 150–157). -/
def mergedInnerEntropyPartial {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) (j : Fin m) : ℝ :=
  (u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * (ξ j.castSucc) / 2 +
    a j.succ.succ * (u j.succ.succ.succ - u j.succ.succ.castSucc) *
      deriv heatError (ξ j.succ / a j.succ.succ) /
      (rightPhaseErf a ξ j.succ.succ - leftPhaseErf a ξ j.succ.succ) -
    a j.castSucc.castSucc * (u j.castSucc.castSucc.succ - u j.castSucc.castSucc.castSucc) *
      deriv heatError (ξ j.castSucc / a j.castSucc.castSucc) /
      (rightPhaseErf a ξ j.castSucc.castSucc - leftPhaseErf a ξ j.castSucc.castSucc)

theorem mergedInnerEntropyPartial_def {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) (j : Fin m) :
    mergedInnerEntropyPartial u a ξ j =
      (u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * (ξ j.castSucc) / 2 +
        a j.succ.succ * (u j.succ.succ.succ - u j.succ.succ.castSucc) *
          deriv heatError (ξ j.succ / a j.succ.succ) /
          (rightPhaseErf a ξ j.succ.succ - leftPhaseErf a ξ j.succ.succ) -
        a j.castSucc.castSucc * (u j.castSucc.castSucc.succ - u j.castSucc.castSucc.castSucc) *
          deriv heatError (ξ j.castSucc / a j.castSucc.castSucc) /
          (rightPhaseErf a ξ j.castSucc.castSucc - leftPhaseErf a ξ j.castSucc.castSucc) := by
  rfl

/-- Vanishing of the merged inner partial derivative `mergedInnerEntropyPartial u a ξ j = 0` is
equivalent to the inner Stefan relation `innerDegenerateStefanJump u a ξ j` (`main.tex`,
lines 150–158). -/
theorem mergedInnerEntropyPartial_eq_zero_iff_innerDegenerateStefanJump {m : ℕ}
    (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ) (ξ : Fin (m + 1) → ℝ) (j : Fin m) :
    mergedInnerEntropyPartial u a ξ j = 0 ↔ innerDegenerateStefanJump u a ξ j := by
  dsimp only [mergedInnerEntropyPartial, innerDegenerateStefanJump]
  have h1 :
      -(u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * ξ j.castSucc / 2 =
        -((u j.castSucc.succ.succ - u j.castSucc.succ.castSucc) * ξ j.castSucc / 2) := by
    ring
  rw [h1]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2210_16546

end

