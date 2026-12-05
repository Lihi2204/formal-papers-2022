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

public import Papers.arxiv_2210_16546.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Basic

/-!
# Piecewise Smooth Phase Profile, Flux Balance System, and Discrete Phase Entropy

This module formalizes the open convex phase domain $\Omega = \{\bar\xi \in \mathbb{R}^n \mid
\xi_1 < \dots < \xi_n\}$, the piecewise smooth self-similar phase profile $v(\xi)$,
the nonlinear flux-continuity balance system, the discrete phase entropy function
$E(\bar\xi)$, the strict positivity inequality $E(\bar\xi) > 0$, and
the Fréchet derivative equivalence $\nabla E(\bar\xi) = 0 \iff \text{(4)}$ from
Evgeny Yu. Panov, *On the structure of weak solutions to the Riemann problem for degenerate
nonlinear diffusion equation* (`arXiv:2210.16546v1`).

## Main declarations

* `Papers.arxiv_2210_16546.orderedPhaseDomain`: the open convex domain
  $\Omega = \{\bar\xi \in \mathbb{R}^n \mid \xi_1 < \cdots < \xi_n\}$.
* `Papers.arxiv_2210_16546.leftPhaseErf` and `Papers.arxiv_2210_16546.rightPhaseErf`: the
  left and right error-function endpoint values $F(\xi_k / a_k)$ and $F(\xi_{k+1} / a_k)$ with the
  boundary conventions $F(-\infty) = 0$ and $F(+\infty) = 1$.
* `Papers.arxiv_2210_16546.phaseBranchProfile`: the piecewise smooth self-similar solution
  branch `\label{3}` on the $k$-th phase interval.
* `Papers.arxiv_2210_16546.nondegenerateFluxBalance`: the nonlinear flux-continuity system
  `\label{4}` at the phase transition lines $\xi_1, \dots, \xi_n$.
* `Papers.arxiv_2210_16546.phaseEntropy`: the discrete phase entropy function $E(\bar\xi)$
  `\label{5}`.
* `Papers.arxiv_2210_16546.log_phaseErfDiff_lt_zero` and
  `Papers.arxiv_2210_16546.phaseEntropy_pos`: inequality `\label{6}` and strict positivity
  $E(\bar\xi) > 0$.
* `Papers.arxiv_2210_16546.hasFDerivAt_phaseEntropy` and
  `Papers.arxiv_2210_16546.fderiv_phaseEntropy_eq_zero_iff`: equivalence between critical points
  $\nabla E(\bar\xi) = 0$ and the nonlinear flux-balance system `\label{4}`.

## Source correspondence

* `\label{3}` (`main.tex`, lines 53–57): explicit piecewise
  smooth self-similar profile $v(\xi)$ on $(\xi_k, \xi_{k+1})$.
* `\label{4}` (`main.tex`, lines 59–62): nonlinear system for
  phase transition coordinates $\xi_1 < \dots < \xi_n$.
* `\label{5}` (`main.tex`, lines 65–68): entropy function
  $E(\bar\xi)$ on the convex open domain $\Omega$.
* `\label{6}` (`main.tex`, lines 69–72): strict negativity of the
  logarithmic increments and positivity $E(\bar\xi) > 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real
open scoped Topology BigOperators

/-! ### Phase domain $\Omega$, piecewise profile (3), flux balance (4), and entropy (5) -/

/-- The open convex domain $\Omega = \{\bar\xi = (\xi_1, \dots, \xi_n) \in \mathbb{R}^n \mid
\xi_1 < \dots < \xi_n\}$ of strictly ordered phase transition coordinates (`main.tex`,
line 68). -/
def orderedPhaseDomain (n : ℕ) : Set (Fin n → ℝ) :=
  {ξ : Fin n → ℝ | StrictMono ξ}

theorem orderedPhaseDomain_def (n : ℕ) :
    orderedPhaseDomain n = {ξ : Fin n → ℝ | StrictMono ξ} := by rfl

@[simp]
theorem mem_orderedPhaseDomain_iff {n : ℕ} {ξ : Fin n → ℝ} :
    ξ ∈ orderedPhaseDomain n ↔ StrictMono ξ := Iff.rfl

/-- The phase domain $\Omega$ is convex (`main.tex`, line 68). -/
theorem convex_orderedPhaseDomain (n : ℕ) : Convex ℝ (orderedPhaseDomain n) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ t₁ t₂ ht₁ ht₂ ht i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁'
  · have ht₂' : t₂ = 1 := by linarith
    subst ht₂'
    simp [hξ₂ hij]
  · rcases eq_or_lt_of_le ht₂ with rfl | ht₂'
    · have ht₁'' : t₁ = 1 := by linarith
      subst ht₁''
      simp [hξ₁ hij]
    · exact add_lt_add (mul_lt_mul_of_pos_left (hξ₁ hij) ht₁')
        (mul_lt_mul_of_pos_left (hξ₂ hij) ht₂')

/-- The phase domain $\Omega$ is open in $\mathbb{R}^n$ (`main.tex`, line 68). -/
theorem isOpen_orderedPhaseDomain (n : ℕ) : IsOpen (orderedPhaseDomain n) := by
  have hEq : orderedPhaseDomain n =
      ⋂ p : {p : Fin n × Fin n // p.1 < p.2}, {ξ : Fin n → ℝ | ξ p.1.1 < ξ p.1.2} := by
    ext ξ
    simp only [mem_orderedPhaseDomain_iff, StrictMono, mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall, Prod.forall]
  rw [hEq]
  exact isOpen_iInter_of_finite fun p => isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)

/-- The canonical strictly increasing tuple $i \mapsto i$ belongs to $\Omega$. -/
theorem natCast_mem_orderedPhaseDomain (n : ℕ) :
    (fun i : Fin n => (i.1 : ℝ)) ∈ orderedPhaseDomain n :=
  fun _ _ hij => Nat.cast_lt.2 hij

/-- The phase domain $\Omega$ is nonempty for every $n \in \mathbb{N}$. -/
theorem orderedPhaseDomain_nonempty (n : ℕ) : (orderedPhaseDomain n).Nonempty :=
  ⟨fun i : Fin n => (i.1 : ℝ), natCast_mem_orderedPhaseDomain n⟩

/-- The left endpoint value $F(\xi_k / a_k)$ on the $k$-th phase interval ($k \in \{0, \dots, n\}$),
with the boundary convention $F(\xi_0 / a_0) = F(-\infty) = 0$ for $k = 0$ (`main.tex`,
line 57). -/
def leftPhaseErf {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  Fin.cases 0 (fun i => heatError (ξ i / a i.succ)) k

theorem leftPhaseErf_def {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    leftPhaseErf a ξ k = Fin.cases 0 (fun i => heatError (ξ i / a i.succ)) k := by rfl

@[simp]
theorem leftPhaseErf_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) :
    leftPhaseErf a ξ 0 = 0 :=
  Fin.cases_zero

@[simp]
theorem leftPhaseErf_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    leftPhaseErf a ξ i.succ = heatError (ξ i / a i.succ) :=
  Fin.cases_succ i

/-- The right endpoint value $F(\xi_{k+1} / a_k)$ on the $k$-th phase interval
($k \in \{0, \dots, n\}$), with the boundary convention $F(\xi_{n+1} / a_n) = F(+\infty) = 1$ for
$k = n$ (`main.tex`, line 57). -/
def rightPhaseErf {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  Fin.lastCases 1 (fun i => heatError (ξ i / a i.castSucc)) k

theorem rightPhaseErf_def {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    rightPhaseErf a ξ k = Fin.lastCases 1 (fun i => heatError (ξ i / a i.castSucc)) k := by rfl

@[simp]
theorem rightPhaseErf_last {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) :
    rightPhaseErf a ξ (Fin.last n) = 1 :=
  Fin.lastCases_last

@[simp]
theorem rightPhaseErf_castSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    rightPhaseErf a ξ i.castSucc = heatError (ξ i / a i.castSucc) :=
  Fin.lastCases_castSucc i

/-- On every phase interval $k \in \{0, \dots, n\}$, the left error-function endpoint
$F(\xi_k / a_k)$ is strictly less than the right endpoint $F(\xi_{k+1} / a_k)$. -/
theorem leftPhaseErf_lt_rightPhaseErf {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) (k : Fin (n + 1)) :
    leftPhaseErf a ξ k < rightPhaseErf a ξ k := by
  rcases n with _ | m
  · fin_cases k
    change (0 : ℝ) < 1
    exact zero_lt_one
  · induction k using Fin.cases with
    | zero =>
      rw [leftPhaseErf_zero]
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, rightPhaseErf_castSucc]
      exact heatError_pos _
    | succ i =>
      rw [leftPhaseErf_succ]
      induction i using Fin.lastCases with
      | last =>
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
          ext
          simp
        rw [hlast, rightPhaseErf_last]
        exact heatError_lt_one _
      | cast j =>
        have hcast : j.castSucc.succ = j.succ.castSucc := by
          ext
          simp
        rw [hcast, rightPhaseErf_castSucc]
        apply strictMono_heatError
        exact div_lt_div_of_pos_right (hξ Fin.castSucc_lt_succ) (ha _)

/-- For $\bar\xi \in \Omega$ and $a_k > 0$, the error-function increment
$F(\xi_{k+1}/a_k) - F(\xi_k/a_k)$ on every phase interval $k \in \{0, \dots, n\}$ is strictly
positive. -/
theorem phaseErfDiff_pos {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) (k : Fin (n + 1)) :
    0 < rightPhaseErf a ξ k - leftPhaseErf a ξ k :=
  sub_pos.2 (leftPhaseErf_lt_rightPhaseErf ha hξ k)

/-- For $n \ge 1$, $\bar\xi \in \Omega$, and $a_k > 0$, the error-function increment
$F(\xi_{k+1}/a_k) - F(\xi_k/a_k)$ on every phase interval $k \in \{0, \dots, n\}$ is strictly less
than $1$. -/
theorem phaseErfDiff_lt_one {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    rightPhaseErf a ξ k - leftPhaseErf a ξ k < 1 := by
  rcases n with _ | m
  · exact (lt_irrefl 0 hn).elim
  · induction k using Fin.cases with
    | zero =>
      rw [leftPhaseErf_zero, sub_zero]
      have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0, rightPhaseErf_castSucc]
      exact heatError_lt_one _
    | succ i =>
      rw [leftPhaseErf_succ]
      induction i using Fin.lastCases with
      | last =>
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
          ext
          simp
        rw [hlast, rightPhaseErf_last]
        linarith [heatError_pos (ξ (Fin.last m) / a (Fin.last (m + 1)))]
      | cast j =>
        have hcast : j.castSucc.succ = j.succ.castSucc := by
          ext
          simp
        rw [hcast, rightPhaseErf_castSucc]
        exact heatError_sub_lt_one _ _

/-- The piecewise smooth self-similar solution branch (`\label{3}`, `main.tex`, lines 53–56) on the
$k$-th phase interval $(\xi_k, \xi_{k+1})$:
$$v_k(\xi) = u_k + \frac{u_{k+1} - u_k}{F(\xi_{k+1}/a_k) - F(\xi_k/a_k)}
  (F(\xi/a_k) - F(\xi_k/a_k)).$$ -/
def phaseBranchProfile {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) (x : ℝ) : ℝ :=
  u k.castSucc +
    (u k.succ - u k.castSucc) / (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
      (heatError (x / a k) - leftPhaseErf a ξ k)

theorem phaseBranchProfile_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) (x : ℝ) :
    phaseBranchProfile u a ξ k x =
      u k.castSucc +
        (u k.succ - u k.castSucc) / (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
          (heatError (x / a k) - leftPhaseErf a ξ k) := by rfl

/-- At the transition coordinate $x = \xi_i$, the right-hand branch ($k = i.\mathrm{succ}$) takes
the threshold value $u_{i+1}$, confirming continuity $[u] = 0$ across $\xi = \xi_i$ (`main.tex`,
line 58). -/
@[simp]
theorem phaseBranchProfile_succ_at_transition {n : ℕ} (u : Fin (n + 2) → ℝ)
    (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    phaseBranchProfile u a ξ i.succ (ξ i) = u i.succ.castSucc := by
  simp [phaseBranchProfile]

/-- At the transition coordinate $x = \xi_i$, the left-hand branch ($k = i.\mathrm{castSucc}$) also
takes the threshold value $u_{i+1}$, confirming continuity $v_{i}(\xi_i) = v_{i+1}(\xi_i) = u_{i+1}$
(`main.tex`, line 58). -/
theorem phaseBranchProfile_castSucc_at_transition {n : ℕ} (u : Fin (n + 2) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k) {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n)
    (i : Fin n) :
    phaseBranchProfile u a ξ i.castSucc (ξ i) = u i.succ.castSucc := by
  have hne : (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc) ≠ 0 :=
    (phaseErfDiff_pos ha hξ i.castSucc).ne'
  rw [phaseBranchProfile_def, ← rightPhaseErf_castSucc a ξ i, div_mul_cancel₀ _ hne,
    add_sub_cancel]
  rfl

/-- Derivative of the $k$-th phase branch $v_k(x)$ with respect to $x$. -/
theorem hasDerivAt_phaseBranchProfile {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) (x : ℝ) :
    HasDerivAt (phaseBranchProfile u a ξ k)
      ((u k.succ - u k.castSucc) / (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        (deriv heatError (x / a k) / a k)) x := by
  have hdiv : HasDerivAt (fun s : ℝ => s / a k) (1 / a k) x := by
    simpa using (hasDerivAt_id x).div_const (a k)
  have h2 : HasDerivAt heatError (deriv heatError (x / a k)) (x / a k) :=
    (hasDerivAt_heatError (x / a k)).congr_deriv (deriv_heatError _).symm
  have hcomp := h2.comp x hdiv
  have hsub := hcomp.sub_const (leftPhaseErf a ξ k)
  have hmul : HasDerivAt (phaseBranchProfile u a ξ k)
      ((u k.succ - u k.castSucc) / (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        (deriv heatError (x / a k) * (1 / a k))) x :=
    (hsub.const_mul
      ((u k.succ - u k.castSucc) / (rightPhaseErf a ξ k - leftPhaseErf a ξ k))).const_add
      (u k.castSucc)
  refine hmul.congr_deriv ?_
  ring

/-- Each smooth branch $v_k(\xi)$ of `\label{3}` solves the self-similar linear diffusion ODE
$a_k^2 v_k''(\xi) = -(\xi / 2) v_k'(\xi)$ (`main.tex`, lines 50–56). -/
theorem phaseBranchProfile_satisfies_selfSimilar_heat_ode {n : ℕ} (u : Fin (n + 2) → ℝ)
    (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (k : Fin (n + 1)) (hak : a k ≠ 0) (x : ℝ) :
    (a k) ^ 2 * deriv (deriv (phaseBranchProfile u a ξ k)) x =
      -(x / 2) * deriv (phaseBranchProfile u a ξ k) x := by
  let C₁ : ℝ := (u k.succ - u k.castSucc) / (rightPhaseErf a ξ k - leftPhaseErf a ξ k)
  let C₂ : ℝ := u k.castSucc - C₁ * leftPhaseErf a ξ k
  have hEq : phaseBranchProfile u a ξ k = fun s => C₁ * heatError (s / a k) + C₂ := by
    ext s
    rw [phaseBranchProfile_def]
    dsimp only [C₁, C₂]
    ring
  rw [hEq]
  exact selfSimilar_heat_ode_of_affine_heatError hak C₁ C₂ x

/-- The leftmost branch $v_0(\xi)$ of `\label{3}` approaches the left Riemann datum $u_0 = u_-$
as $\xi \to -\infty$ (`main.tex`, lines 48 and 53–57). -/
theorem tendsto_phaseBranchProfile_zero_atBot {n : ℕ} (u : Fin (n + 2) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha0 : 0 < a 0) (ξ : Fin n → ℝ) :
    Tendsto (phaseBranchProfile u a ξ 0) atBot (𝓝 (u 0)) := by
  have hdiv : Tendsto (fun x : ℝ => x / a 0) atBot atBot :=
    Tendsto.atBot_div_const ha0 tendsto_id
  have hF : Tendsto (fun x : ℝ => heatError (x / a 0)) atBot (𝓝 0) :=
    tendsto_heatError_atBot.comp hdiv
  have hlim :
      Tendsto (fun x : ℝ => u 0 + (u 1 - u 0) / rightPhaseErf a ξ 0 * heatError (x / a 0))
        atBot (𝓝 (u 0 + (u 1 - u 0) / rightPhaseErf a ξ 0 * 0)) :=
    (hF.const_mul _).const_add (u 0)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr fun x => ?_
  rw [phaseBranchProfile_def, leftPhaseErf_zero, sub_zero, sub_zero]
  rfl

/-- The rightmost branch $v_n(\xi)$ of `\label{3}` approaches the right Riemann datum
$u_{n+1} = u_+$ as $\xi \to +\infty$ (`main.tex`, lines 48 and 53–57). -/
theorem tendsto_phaseBranchProfile_last_atTop {n : ℕ} (u : Fin (n + 2) → ℝ)
    {a : Fin (n + 1) → ℝ} (han : 0 < a (Fin.last n)) {ξ : Fin n → ℝ}
    (hdiff : 0 < rightPhaseErf a ξ (Fin.last n) - leftPhaseErf a ξ (Fin.last n)) :
    Tendsto (phaseBranchProfile u a ξ (Fin.last n)) atTop (𝓝 (u (Fin.last (n + 1)))) := by
  have hdiv : Tendsto (fun x : ℝ => x / a (Fin.last n)) atTop atTop :=
    Tendsto.atTop_div_const han tendsto_id
  have hF : Tendsto (fun x : ℝ => heatError (x / a (Fin.last n))) atTop (𝓝 1) :=
    tendsto_heatError_atTop.comp hdiv
  have hlim :
      Tendsto
        (fun x : ℝ =>
          u (Fin.last n).castSucc +
            (u (Fin.last n).succ - u (Fin.last n).castSucc) /
              (1 - leftPhaseErf a ξ (Fin.last n)) *
              (heatError (x / a (Fin.last n)) - leftPhaseErf a ξ (Fin.last n)))
        atTop
        (𝓝 (u (Fin.last n).castSucc +
          (u (Fin.last n).succ - u (Fin.last n).castSucc) /
            (1 - leftPhaseErf a ξ (Fin.last n)) *
            (1 - leftPhaseErf a ξ (Fin.last n)))) :=
    ((hF.sub_const _).const_mul _).const_add _
  have hne : (1 - leftPhaseErf a ξ (Fin.last n)) ≠ 0 := by
    rw [← rightPhaseErf_last a ξ]
    exact hdiff.ne'
  rw [div_mul_cancel₀ _ hne, add_sub_cancel] at hlim
  have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
  rw [hlast_succ] at hlim
  refine hlim.congr fun x => ?_
  rw [phaseBranchProfile_def, rightPhaseErf_last, hlast_succ]


/-- The nonlinear flux-balance system (`\label{4}`, `main.tex`, lines 59–62) expressing
$[(A \circ v)'_\xi]_{\xi_i} = 0$ at each phase transition line $\xi_i$ ($i \in \{1, \dots, n\}$):
$$\frac{a_k (u_{k+1} - u_k) F'(\xi_k / a_k)}{F(\xi_{k+1}/a_k) - F(\xi_k/a_k)} =
  \frac{a_{k-1} (u_k - u_{k-1}) F'(\xi_k / a_{k-1})}{F(\xi_k/a_{k-1}) - F(\xi_{k-1}/a_{k-1})}.$$ -/
def nondegenerateFluxBalance {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    a i.succ * (u i.succ.succ - u i.succ.castSucc) *
        deriv heatError (ξ i / a i.succ) /
        (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ) =
      a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
        deriv heatError (ξ i / a i.castSucc) /
        (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc)

theorem nondegenerateFluxBalance_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) :
    nondegenerateFluxBalance u a ξ ↔
      ∀ i : Fin n,
        a i.succ * (u i.succ.succ - u i.succ.castSucc) *
            deriv heatError (ξ i / a i.succ) /
            (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ) =
          a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
            deriv heatError (ξ i / a i.castSucc) /
            (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc) := Iff.rfl

/-- Equivalence between continuity of the diffusive flux
$a_k^2 v'_k(\xi_k) = a_{k-1}^2 v'_{k-1}(\xi_k)$ across every phase transition line $\xi_k$
(`\label{RG}`, `main.tex`, line 58) and the nonlinear system `nondegenerateFluxBalance`. -/
theorem flux_deriv_continuity_iff_nondegenerateFluxBalance {n : ℕ} (u : Fin (n + 2) → ℝ)
    {a : Fin (n + 1) → ℝ} (ha : ∀ k, a k ≠ 0) (ξ : Fin n → ℝ) :
    (∀ i : Fin n,
      (a i.succ) ^ 2 * deriv (phaseBranchProfile u a ξ i.succ) (ξ i) =
        (a i.castSucc) ^ 2 * deriv (phaseBranchProfile u a ξ i.castSucc) (ξ i)) ↔
      nondegenerateFluxBalance u a ξ := by
  refine forall_congr' fun i => ?_
  rw [(hasDerivAt_phaseBranchProfile u a ξ i.succ (ξ i)).deriv,
    (hasDerivAt_phaseBranchProfile u a ξ i.castSucc (ξ i)).deriv]
  have h1 := ha i.succ
  have h2 := ha i.castSucc
  constructor <;> intro h
  · convert h using 1 <;> field_simp
  · convert h using 1 <;> field_simp

/-- The $k$-th summand of the discrete phase entropy function $E(\bar\xi)$ (`\label{5}`,
`main.tex`, line 66):
$$-a_k^2 (u_{k+1} - u_k) \ln(F(\xi_{k+1}/a_k) - F(\xi_k/a_k)).$$ -/
def phaseEntropyTerm {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) : ℝ :=
  -(a k) ^ 2 * (u k.succ - u k.castSucc) *
    Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)

theorem phaseEntropyTerm_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    phaseEntropyTerm u a ξ k =
      -(a k) ^ 2 * (u k.succ - u k.castSucc) *
        Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) := by rfl

/-- The discrete phase entropy function (`\label{5}`, `main.tex`, lines 65–67):
$$E(\bar\xi) = -\sum_{k=0}^{n} a_k^2 (u_{k+1} - u_k) \ln(F(\xi_{k+1}/a_k) - F(\xi_k/a_k)).$$ -/
def phaseEntropy {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), phaseEntropyTerm u a ξ k

theorem phaseEntropy_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) :
    phaseEntropy u a ξ = ∑ k : Fin (n + 1), phaseEntropyTerm u a ξ k := by rfl

/-- Inequality `\label{6}` (`main.tex`, line 70): for $n \ge 1$, $\bar\xi \in \Omega$, and
$a_k > 0$, every logarithmic increment $\ln(F(\xi_{k+1}/a_k) - F(\xi_k/a_k))$ is strictly
negative. -/
theorem log_phaseErfDiff_lt_zero {n : ℕ} (hn : 0 < n) {a : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n)
    (k : Fin (n + 1)) :
    Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) < 0 :=
  Real.log_neg (phaseErfDiff_pos ha hξ k) (phaseErfDiff_lt_one hn a ξ k)

/-- Every summand of $E(\bar\xi)$ is strictly positive for $n \ge 1$, strictly increasing phase
thresholds $u_0 < \dots < u_{n+1}$, positive diffusions $a_k > 0$, and $\bar\xi \in \Omega$
(`main.tex`, lines 69–72). -/
theorem phaseEntropyTerm_pos {n : ℕ} (hn : 0 < n) {u : Fin (n + 2) → ℝ}
    (hu : StrictMono u) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) (k : Fin (n + 1)) :
    0 < phaseEntropyTerm u a ξ k := by
  rw [phaseEntropyTerm_def]
  have hlog : 0 < -Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k) :=
    neg_pos.2 (log_phaseErfDiff_lt_zero hn ha hξ k)
  have hu' : 0 < u k.succ - u k.castSucc :=
    sub_pos.2 (hu Fin.castSucc_lt_succ)
  have ha' : 0 < (a k) ^ 2 := sq_pos_of_pos (ha k)
  have hprod : 0 < (a k) ^ 2 * (u k.succ - u k.castSucc) *
      (-Real.log (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) :=
    mul_pos (mul_pos ha' hu') hlog
  linarith

/-- Strict positivity $E(\bar\xi) > 0$ of the entropy on $\Omega$ (`main.tex`, line 72). -/
theorem phaseEntropy_pos {n : ℕ} (hn : 0 < n) {u : Fin (n + 2) → ℝ}
    (hu : StrictMono u) {a : Fin (n + 1) → ℝ} (ha : ∀ k, 0 < a k)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) :
    0 < phaseEntropy u a ξ :=
  Finset.sum_pos (fun k _ => phaseEntropyTerm_pos hn hu ha hξ k) Finset.univ_nonempty

/-! ### Fréchet derivative of the entropy and equivalence $\nabla E(\bar\xi) = 0 \iff \text{(4)}$ -/

/-- Continuity of `leftPhaseErf` in $\bar\xi$. -/
@[fun_prop]
theorem continuous_leftPhaseErf {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    Continuous (fun ξ : Fin n → ℝ => leftPhaseErf a ξ k) := by
  induction k using Fin.cases with
  | zero =>
    simp_rw [leftPhaseErf_zero]
    exact continuous_const
  | succ i =>
    simp_rw [leftPhaseErf_succ]
    have hcoord : Continuous (fun ξ : Fin n → ℝ => ξ i / a i.succ) := by fun_prop
    exact continuous_heatError.comp hcoord

/-- Continuity of `rightPhaseErf` in $\bar\xi$. -/
@[fun_prop]
theorem continuous_rightPhaseErf {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    Continuous (fun ξ : Fin n → ℝ => rightPhaseErf a ξ k) := by
  induction k using Fin.lastCases with
  | last =>
    simp_rw [rightPhaseErf_last]
    exact continuous_const
  | cast i =>
    simp_rw [rightPhaseErf_castSucc]
    have hcoord : Continuous (fun ξ : Fin n → ℝ => ξ i / a i.castSucc) := by fun_prop
    exact continuous_heatError.comp hcoord

/-- Coordinate projection as a continuous linear functional on $\mathbb{R}^n$. -/
abbrev coordProj {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n => ℝ) i

/-- Fréchet derivative of `leftPhaseErf` at $\bar\xi$ on interval $k$. -/
def leftPhaseFDeriv {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ)
    (k : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  Fin.cases (0 : (Fin n → ℝ) →L[ℝ] ℝ)
    (fun i => (deriv heatError (ξ i / a i.succ) / a i.succ) • coordProj i) k

@[simp]
theorem leftPhaseFDeriv_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) :
    leftPhaseFDeriv a ξ 0 = 0 :=
  Fin.cases_zero

@[simp]
theorem leftPhaseFDeriv_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    leftPhaseFDeriv a ξ i.succ =
      (deriv heatError (ξ i / a i.succ) / a i.succ) • coordProj i :=
  Fin.cases_succ i

/-- Fréchet derivative of `rightPhaseErf` at $\bar\xi$ on interval $k$. -/
def rightPhaseFDeriv {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ)
    (k : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] ℝ :=
  Fin.lastCases (0 : (Fin n → ℝ) →L[ℝ] ℝ)
    (fun i => (deriv heatError (ξ i / a i.castSucc) / a i.castSucc) • coordProj i) k

@[simp]
theorem rightPhaseFDeriv_last {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) :
    rightPhaseFDeriv a ξ (Fin.last n) = 0 :=
  Fin.lastCases_last

@[simp]
theorem rightPhaseFDeriv_castSucc {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    rightPhaseFDeriv a ξ i.castSucc =
      (deriv heatError (ξ i / a i.castSucc) / a i.castSucc) • coordProj i :=
  Fin.lastCases_castSucc i

/-- Fréchet differentiability of `leftPhaseErf` at $\bar\xi$. -/
theorem hasFDerivAt_leftPhaseErf {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    HasFDerivAt (fun η : Fin n → ℝ => leftPhaseErf a η k)
      (leftPhaseFDeriv a ξ k) ξ := by
  induction k using Fin.cases with
  | zero =>
    simp_rw [leftPhaseErf_zero, leftPhaseFDeriv_zero]
    exact hasFDerivAt_const (0 : ℝ) ξ
  | succ i =>
    simp_rw [leftPhaseErf_succ, leftPhaseFDeriv_succ]
    have hproj : HasFDerivAt (fun η : Fin n → ℝ => η i) (coordProj i) ξ :=
      (coordProj i).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => s / a i.succ) (1 / a i.succ) (ξ i) := by
      simpa using (hasDerivAt_id (ξ i)).div_const (a i.succ)
    have h2 : HasDerivAt heatError (deriv heatError (ξ i / a i.succ)) (ξ i / a i.succ) :=
      (hasDerivAt_heatError (ξ i / a i.succ)).congr_deriv (deriv_heatError _).symm
    have hcomp := h2.comp (ξ i) h1
    have hdiv : HasDerivAt (fun s : ℝ => heatError (s / a i.succ))
        (deriv heatError (ξ i / a i.succ) / a i.succ) (ξ i) := by
      refine hcomp.congr_deriv ?_
      ring
    have hres := hdiv.comp_hasFDerivAt ξ hproj
    exact hres

/-- Fréchet differentiability of `rightPhaseErf` at $\bar\xi$. -/
theorem hasFDerivAt_rightPhaseErf {n : ℕ} (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (k : Fin (n + 1)) :
    HasFDerivAt (fun η : Fin n → ℝ => rightPhaseErf a η k)
      (rightPhaseFDeriv a ξ k) ξ := by
  induction k using Fin.lastCases with
  | last =>
    simp_rw [rightPhaseErf_last, rightPhaseFDeriv_last]
    exact hasFDerivAt_const (1 : ℝ) ξ
  | cast i =>
    simp_rw [rightPhaseErf_castSucc, rightPhaseFDeriv_castSucc]
    have hproj : HasFDerivAt (fun η : Fin n → ℝ => η i) (coordProj i) ξ :=
      (coordProj i).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => s / a i.castSucc) (1 / a i.castSucc) (ξ i) := by
      simpa using (hasDerivAt_id (ξ i)).div_const (a i.castSucc)
    have h2 : HasDerivAt heatError (deriv heatError (ξ i / a i.castSucc)) (ξ i / a i.castSucc) :=
      (hasDerivAt_heatError (ξ i / a i.castSucc)).congr_deriv (deriv_heatError _).symm
    have hcomp := h2.comp (ξ i) h1
    have hdiv : HasDerivAt (fun s : ℝ => heatError (s / a i.castSucc))
        (deriv heatError (ξ i / a i.castSucc) / a i.castSucc) (ξ i) := by
      refine hcomp.congr_deriv ?_
      ring
    have hres := hdiv.comp_hasFDerivAt ξ hproj
    exact hres

/-- The $i$-th partial derivative of the discrete entropy $E(\bar\xi)$ (`main.tex`, lines 63–67):
$$\frac{\partial E}{\partial \xi_i}(\bar\xi) =
  \frac{a_{i+1}(u_{i+2}-u_{i+1}) F'(\xi_i/a_{i+1})}{F(\xi_{i+2}/a_{i+1}) - F(\xi_i/a_{i+1})} -
  \frac{a_i(u_{i+1}-u_i) F'(\xi_i/a_i)}{F(\xi_i/a_i) - F(\xi_{i-1}/a_i)}.$$ -/
def phaseEntropyPartial {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (i : Fin n) : ℝ :=
  a i.succ * (u i.succ.succ - u i.succ.castSucc) *
      deriv heatError (ξ i / a i.succ) /
      (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ) -
    a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
      deriv heatError (ξ i / a i.castSucc) /
      (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc)

theorem phaseEntropyPartial_def {n : ℕ} (u : Fin (n + 2) → ℝ) (a : Fin (n + 1) → ℝ)
    (ξ : Fin n → ℝ) (i : Fin n) :
    phaseEntropyPartial u a ξ i =
      a i.succ * (u i.succ.succ - u i.succ.castSucc) *
          deriv heatError (ξ i / a i.succ) /
          (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ) -
        a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
          deriv heatError (ξ i / a i.castSucc) /
          (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc) := by rfl

/-- Fréchet differentiability of the entropy $E(\bar\xi)$ at every $\bar\xi \in \Omega$, with
directional derivative $\sum_{i=1}^{n} \frac{\partial E}{\partial \xi_i}(\bar\xi)\,h_i$. -/
theorem hasFDerivAt_phaseEntropy {n : ℕ} (u : Fin (n + 2) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) :
    HasFDerivAt (phaseEntropy u a)
      (∑ i : Fin n, phaseEntropyPartial u a ξ i • coordProj i) ξ := by
  have ha_ne : ∀ k, a k ≠ 0 := fun k => (ha k).ne'
  have hterm : ∀ k : Fin (n + 1),
      HasFDerivAt (fun η : Fin n → ℝ => phaseEntropyTerm u a η k)
        ((-(a k) ^ 2 * (u k.succ - u k.castSucc) /
            (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) •
          (rightPhaseFDeriv a ξ k - leftPhaseFDeriv a ξ k)) ξ := by
    intro k
    have hdiff : HasFDerivAt (fun η : Fin n → ℝ => rightPhaseErf a η k - leftPhaseErf a η k)
        (rightPhaseFDeriv a ξ k - leftPhaseFDeriv a ξ k) ξ :=
      (hasFDerivAt_rightPhaseErf a ξ k).sub (hasFDerivAt_leftPhaseErf a ξ k)
    have hlog := hdiff.log (phaseErfDiff_pos ha hξ k).ne'
    have hmul : HasFDerivAt (fun η : Fin n → ℝ => phaseEntropyTerm u a η k)
        ((-(a k) ^ 2 * (u k.succ - u k.castSucc)) •
          ((rightPhaseErf a ξ k - leftPhaseErf a ξ k)⁻¹ •
            (rightPhaseFDeriv a ξ k - leftPhaseFDeriv a ξ k))) ξ :=
      hlog.const_mul (-(a k) ^ 2 * (u k.succ - u k.castSucc))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => hterm k
  have hsum' : HasFDerivAt (phaseEntropy u a)
      (∑ k : Fin (n + 1),
        (-(a k) ^ 2 * (u k.succ - u k.castSucc) /
            (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) •
          (rightPhaseFDeriv a ξ k - leftPhaseFDeriv a ξ k)) ξ := by
    convert hsum using 1
    ext η
    simp [phaseEntropy]
  refine hsum'.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, FunLike.coe_sub,
    Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hR :
      (∑ k : Fin (n + 1),
        -(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        rightPhaseFDeriv a ξ k v) =
      ∑ i : Fin n,
        (-(a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
          deriv heatError (ξ i / a i.castSucc) /
          (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc))) * v i := by
    rw [Fin.sum_univ_castSucc]
    simp only [rightPhaseFDeriv_last, zero_apply, mul_zero, add_zero,
      rightPhaseFDeriv_castSucc, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ha_ne i.castSucc
    field_simp
  have hL :
      (∑ k : Fin (n + 1),
        -(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        leftPhaseFDeriv a ξ k v) =
      ∑ i : Fin n,
        (-(a i.succ * (u i.succ.succ - u i.succ.castSucc) *
          deriv heatError (ξ i / a i.succ) /
          (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ))) * v i := by
    rw [Fin.sum_univ_succ]
    simp only [leftPhaseFDeriv_zero, zero_apply, mul_zero, zero_add,
      leftPhaseFDeriv_succ, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ha_ne i.succ
    field_simp
  have hsplit :
      (∑ k : Fin (n + 1),
        -(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        (rightPhaseFDeriv a ξ k v - leftPhaseFDeriv a ξ k v)) =
      (∑ k : Fin (n + 1),
        -(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        rightPhaseFDeriv a ξ k v) -
      (∑ k : Fin (n + 1),
        -(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k) *
        leftPhaseFDeriv a ξ k v) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit, hR, hL, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [phaseEntropyPartial_def]
  ring

/-- Continuity of the phase entropy $E(\bar\xi)$ on the domain $\Omega$ (`main.tex`,
lines 68 and 96). -/
theorem continuousOn_phaseEntropy {n : ℕ} (u : Fin (n + 2) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) :
    ContinuousOn (phaseEntropy u a) (orderedPhaseDomain n) :=
  fun _ hξ => (hasFDerivAt_phaseEntropy u ha hξ).continuousAt.continuousWithinAt

/-- The nonlinear flux-balance system `\label{4}` is equivalent to $\nabla E(\bar\xi) = 0$
(`main.tex`, lines 63–64). -/
theorem fderiv_phaseEntropy_eq_zero_iff {n : ℕ} (u : Fin (n + 2) → ℝ) {a : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) {ξ : Fin n → ℝ} (hξ : ξ ∈ orderedPhaseDomain n) :
    fderiv ℝ (phaseEntropy u a) ξ = 0 ↔ nondegenerateFluxBalance u a ξ := by
  rw [(hasFDerivAt_phaseEntropy u ha hξ).fderiv]
  constructor
  · intro h i
    have hi := ContinuousLinearMap.ext_iff.1 h (Pi.single i (1 : ℝ))
    simp only [FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
    rw [phaseEntropyPartial_def, sub_eq_zero] at hi
    exact hi
  · intro h
    ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [phaseEntropyPartial_def, sub_eq_zero.2 (h i), zero_mul]

end Papers.arxiv_2210_16546

end
