module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, "Multiscale
   linearization of nonautonomous systems", arXiv:2203.03694, https://arxiv.org/abs/2203.03694,
   DOI: https://doi.org/10.1017/prm.2022.63. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.Discrete

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Discrete-Time Multiscale Nonautonomous Linearization

Formalization of the discrete-time multiscale linearization theory (Section 2; the concrete
five-dimensional example `\label{EXM}` is formalized in `Papers.«arxiv-2203.03694».Examples`) of
Lucas Backes and Davor Dragičević, *Multiscale linearization of nonautonomous systems*
(`arXiv:2203.03694`).

Given a sequence of continuous linear automorphisms $A_n : X \simeq_L X$ on a real Banach space $X$,
a finite disjoint splitting $K = K^s \sqcup K^u \sqcup K^c$ with mutually orthogonal continuous
projections $P^k_n$ summing to the identity, Green-sum bounds with positive weights $\lambda_k,
\mu^k_n, \nu^k_n$ along $K^s \cup K^u$, and nonlinear perturbations $f_n : X \to X$ such that each
$A_n + f_n$ is a homeomorphism and $P^k_n f_{n-1}$ is $\nu^k_n$-bounded and $\mu^k_n$-Lipschitz for
$k \in K^s \cup K^u$, contraction condition $\sum_{k \in K^s \cup K^u} \lambda_k < 1$ yields
boundedly-deviating continuous quasi-conjugacies $H_n, \bar H_n : X \to X$ with center defects
$\tau_n, \bar\tau_n$ taking values in $\bigoplus_{k \in K^c} P^k_{n+1}(X)$. When $K^c = \emptyset$
or $P^k_n f_{n-1} = 0$ on $K^c$, $H_n$ and $\bar H_n$ are mutually inverse homeomorphisms
conjugating both the one-step maps and two-sided evolution cocycles of $x_{n+1} = A_n x_n$ and
$x_{n+1} = A_n x_n + f_n(x_n)$. Instantiating on two complementary directions with exponential
dichotomy recovers Palmer's discrete-time linearization theorem.

## Main declarations

- `Papers.«arxiv-2203.03694».discreteEvolEquiv_succ_left`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_succ_right`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_comp`: two-sided linear cocycle identities
  for `Dynamics.discreteEvolEquiv` across all `l, m, n : ℕ`.
- `Papers.«arxiv-2203.03694».homeomorphCocycle`,
  `Papers.«arxiv-2203.03694».homeomorphCocycle_succ_left`,
  `Papers.«arxiv-2203.03694».homeomorphCocycle_succ_right`,
  `Papers.«arxiv-2203.03694».homeomorphCocycle_comp`: two-sided homeomorphism cocycle
  $\mathcal{F}(m, n)$ associated to a sequence of homeomorphisms $F_n : Y \to Y$.
- `Papers.«arxiv-2203.03694».IsDiscreteMultiscale`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.isIdempotentElem`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.sup_range_eq_top`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.iSupIndep_range`: discrete multiscale
  projection splitting and its derived idempotence and internal direct-sum range decomposition.
- `Papers.«arxiv-2203.03694».HasDiscreteStandingAssumptions`: standing Green-sum
  assumptions along stable and unstable scales with explicit `Summable` guards on infinite
  unstable series.
- `Papers.«arxiv-2203.03694».discrete_multiscale_linearization`: main discrete-time
  multiscale quasi-conjugacy and topological conjugacy theorem on an arbitrary real Banach space.
- `Papers.«arxiv-2203.03694».palmer_discrete_linearization`: specialization to a
  two-direction discrete exponential dichotomy recovering Palmer's discrete linearization theorem.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{DT}`, lines 140–569;
the concrete 5-dimensional example `\label{EXM}` in lines 275–291 is formalized in
`Papers.«arxiv-2203.03694».Examples`):

- `\label{P}` (lines 141–150): `Dynamics.discreteEvolEquiv`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_succ_left`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_succ_left_apply`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_succ_right`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_succ_right_apply`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_comp_apply`,
  `Papers.«arxiv-2203.03694».discreteEvolEquiv_comp`; and lines 426–433:
  `Papers.«arxiv-2203.03694».homeomorphCocycle`,
  `Papers.«arxiv-2203.03694».homeomorphCocycle_succ_left`,
  `Papers.«arxiv-2203.03694».homeomorphCocycle_succ_right`,
  `Papers.«arxiv-2203.03694».homeomorphCocycle_comp`.
- `\label{Multi}` and `\label{split}` (lines 152–165):
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.isIdempotentElem`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.proj_idem_apply`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.sup_range_eq_top`,
  `Papers.«arxiv-2203.03694».IsDiscreteMultiscale.iSupIndep_range`.
- `\label{eq: multi c1}`, `\label{eq: multi c2}`, `\label{eq: multi c3}`, `\label{eq: multi c4}`
  (lines 174–192): `Papers.«arxiv-2203.03694».HasDiscreteStandingAssumptions`.
- `\label{theo: lienarization}` (lines 198–244 and proof in lines 295–569, including
  `\label{eq: conjug proof}`, `\label{eq: Hn sol of Fn}`, `\label{eq: barHn sol of An}`):
  `Papers.«arxiv-2203.03694».discrete_multiscale_linearization`.
- `\label{remm}` (lines 256–266):
  `Papers.«arxiv-2203.03694».palmer_discrete_linearization`.
-/

public section

namespace Papers.arxiv_2203_03694

/-! ### Two-sided linear evolution cocycle -/

section DiscreteEvolEquiv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Left one-step cocycle relation for the two-sided linear evolution automorphism:
`Φ_A(m + 1, n) = A_m ∘ Φ_A(m, n)` for all `m, n : ℕ`. -/
lemma discreteEvolEquiv_succ_left (A : ℕ → X ≃L[ℝ] X) (m n : ℕ) :
    Dynamics.discreteEvolEquiv A (m + 1) n =
      (Dynamics.discreteEvolEquiv A m n).trans (A m) := by
  ext x
  by_cases hnm : n ≤ m
  · have hnm' : n ≤ m + 1 := Nat.le_succ_of_le hnm
    change ((Dynamics.discreteEvolEquiv A (m + 1) n : X ≃L[ℝ] X) : X →L[ℝ] X) x =
      A m (((Dynamics.discreteEvolEquiv A m n : X ≃L[ℝ] X) : X →L[ℝ] X) x)
    rw [Dynamics.discreteEvolEquiv_toCLM_of_le A hnm',
      Dynamics.discreteEvolEquiv_toCLM_of_le A hnm,
      Dynamics.discreteEvol_succ_left _ hnm, ContinuousLinearMap.comp_apply]
    rfl
  · have hmn : m + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnm)
    have hmle : m ≤ n := Nat.le_of_succ_le hmn
    have hstep : Dynamics.discreteEvolEquiv A n (m + 1)
        (A m (Dynamics.discreteEvolEquiv A m n x)) = x := by
      let y := Dynamics.discreteEvolEquiv A m n x
      have hy : ((Dynamics.discreteEvolEquiv A n (m + 1) : X ≃L[ℝ] X) : X →L[ℝ] X) (A m y) =
          ((Dynamics.discreteEvolEquiv A n m : X ≃L[ℝ] X) : X →L[ℝ] X) y := by
        rw [Dynamics.discreteEvolEquiv_toCLM_of_le A hmn,
          Dynamics.discreteEvolEquiv_toCLM_of_le A hmle]
        exact DFunLike.congr_fun (Dynamics.discreteEvol_succ_right
          (fun k ↦ (A k : X →L[ℝ] X)) hmn) y
      calc
        Dynamics.discreteEvolEquiv A n (m + 1) (A m y) =
            Dynamics.discreteEvolEquiv A n m y := hy
        _ = (Dynamics.discreteEvolEquiv A m n).symm (Dynamics.discreteEvolEquiv A m n x) := by
            rw [Dynamics.discreteEvolEquiv_symm]
        _ = x := (Dynamics.discreteEvolEquiv A m n).symm_apply_apply x
    calc
      Dynamics.discreteEvolEquiv A (m + 1) n x =
          (Dynamics.discreteEvolEquiv A n (m + 1)).symm x := by
          rw [Dynamics.discreteEvolEquiv_symm]
      _ = (Dynamics.discreteEvolEquiv A n (m + 1)).symm
            (Dynamics.discreteEvolEquiv A n (m + 1)
              (A m (Dynamics.discreteEvolEquiv A m n x))) := by
          rw [hstep]
      _ = ((Dynamics.discreteEvolEquiv A m n).trans (A m)) x :=
          (Dynamics.discreteEvolEquiv A n (m + 1)).symm_apply_apply _

/-- Pointwise left one-step cocycle relation `Φ_A(m + 1, n) x = A_m (Φ_A(m, n) x)` for all
`m, n : ℕ` and `x : X`. -/
lemma discreteEvolEquiv_succ_left_apply (A : ℕ → X ≃L[ℝ] X) (m n : ℕ) (x : X) :
    Dynamics.discreteEvolEquiv A (m + 1) n x = A m (Dynamics.discreteEvolEquiv A m n x) := by
  rw [discreteEvolEquiv_succ_left]
  rfl

/-- Pointwise right one-step cocycle relation `Φ_A(m, n + 1) (A_n x) = Φ_A(m, n) x` for all
`m, n : ℕ` and `x : X`. -/
lemma discreteEvolEquiv_succ_right_apply (A : ℕ → X ≃L[ℝ] X) (m n : ℕ) (x : X) :
    Dynamics.discreteEvolEquiv A m (n + 1) (A n x) = Dynamics.discreteEvolEquiv A m n x := by
  set y := Dynamics.discreteEvolEquiv A m n x
  have hy : Dynamics.discreteEvolEquiv A n m y = x := by
    rw [← Dynamics.discreteEvolEquiv_symm]
    exact (Dynamics.discreteEvolEquiv A m n).symm_apply_apply x
  have h1 : Dynamics.discreteEvolEquiv A (n + 1) m y = A n x := by
    rw [discreteEvolEquiv_succ_left_apply, hy]
  calc
    Dynamics.discreteEvolEquiv A m (n + 1) (A n x) =
        (Dynamics.discreteEvolEquiv A (n + 1) m).symm
          (Dynamics.discreteEvolEquiv A (n + 1) m y) := by
        rw [Dynamics.discreteEvolEquiv_symm, h1]
    _ = y := (Dynamics.discreteEvolEquiv A (n + 1) m).symm_apply_apply y

/-- Right one-step cocycle relation `(A_n).trans (Φ_A(m, n + 1)) = Φ_A(m, n)` for all
`m, n : ℕ`. -/
lemma discreteEvolEquiv_succ_right (A : ℕ → X ≃L[ℝ] X) (m n : ℕ) :
    (A n).trans (Dynamics.discreteEvolEquiv A m (n + 1)) = Dynamics.discreteEvolEquiv A m n := by
  ext x
  exact discreteEvolEquiv_succ_right_apply A m n x

/-- Pointwise two-sided cocycle composition law `Φ_A(l, m) (Φ_A(m, n) x) = Φ_A(l, n) x` for all
`l, m, n : ℕ` and `x : X`. -/
lemma discreteEvolEquiv_comp_apply (A : ℕ → X ≃L[ℝ] X) (l m n : ℕ) (x : X) :
    Dynamics.discreteEvolEquiv A l m (Dynamics.discreteEvolEquiv A m n x) =
      Dynamics.discreteEvolEquiv A l n x := by
  by_cases hml : m ≤ l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hml
    clear hml
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, discreteEvolEquiv_succ_left_apply, ih,
        ← discreteEvolEquiv_succ_left_apply]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hml))
    clear hml
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, discreteEvolEquiv_succ_left_apply A (l + d) n,
        discreteEvolEquiv_succ_right_apply, ih]

/-- Two-sided cocycle composition law `(Φ_A(m, n)).trans (Φ_A(l, m)) = Φ_A(l, n)` for all
`l, m, n : ℕ`. -/
lemma discreteEvolEquiv_comp (A : ℕ → X ≃L[ℝ] X) (l m n : ℕ) :
    (Dynamics.discreteEvolEquiv A m n).trans (Dynamics.discreteEvolEquiv A l m) =
      Dynamics.discreteEvolEquiv A l n := by
  ext x
  exact discreteEvolEquiv_comp_apply A l m n x

end DiscreteEvolEquiv

/-! ### Two-sided homeomorphism cocycle -/

section HomeomorphCocycle

variable {Y : Type*} [TopologicalSpace Y]

/-- Auxiliary forward homeomorphism recursion `F_{k+d-1} ∘ ⋯ ∘ F_k` by induction on the step count
`d : ℕ`. -/
noncomputable def homeomorphCocycleAux (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n))
    (k : ℕ) : ℕ → Y ≃ₜ Y
  | 0 => Homeomorph.refl Y
  | d + 1 => (homeomorphCocycleAux F hF k d).trans (hF (k + d)).homeomorph

/-- The two-sided homeomorphism cocycle `𝓕(m, n) : Y ≃ₜ Y` generated by a sequence of maps
`F : ℕ → Y → Y` such that each `F n` is a homeomorphism. -/
noncomputable def homeomorphCocycle (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n))
    (m n : ℕ) : Y ≃ₜ Y :=
  if n ≤ m then homeomorphCocycleAux F hF n (m - n)
  else (homeomorphCocycleAux F hF m (n - m)).symm

/-- Unfolding equation for `homeomorphCocycle`. -/
lemma homeomorphCocycle_def (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n)) (m n : ℕ) :
    homeomorphCocycle F hF m n =
      if n ≤ m then homeomorphCocycleAux F hF n (m - n)
      else (homeomorphCocycleAux F hF m (n - m)).symm := by rfl

/-- At equal indices, `homeomorphCocycle F hF n n` is the identity homeomorphism. -/
@[simp, grind =]
lemma homeomorphCocycle_self (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n)) (n : ℕ) :
    homeomorphCocycle F hF n n = Homeomorph.refl Y := by
  simp [homeomorphCocycle, homeomorphCocycleAux]

/-- Inverting `homeomorphCocycle F hF m n` swaps the time arguments `m` and `n`. -/
lemma homeomorphCocycle_symm (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n)) (m n : ℕ) :
    (homeomorphCocycle F hF m n).symm = homeomorphCocycle F hF n m := by
  by_cases hnm : n ≤ m
  · rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp
    · rw [homeomorphCocycle, ite_eq_left_of_eq_true _ _ (eq_true hnm),
        homeomorphCocycle, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hlt))]
  · have hmn : m ≤ n := le_of_lt (not_le.mp hnm)
    rw [homeomorphCocycle, ite_eq_right_of_eq_false _ _ (eq_false hnm), Homeomorph.symm_symm,
      homeomorphCocycle, ite_eq_left_of_eq_true _ _ (eq_true hmn)]

private lemma homeomorphCocycleAux_succ_right_apply (F : ℕ → Y → Y)
    (hF : ∀ n : ℕ, IsHomeomorph (F n)) (k d : ℕ) (x : Y) :
    homeomorphCocycleAux F hF (k + 1) d (F k x) =
      homeomorphCocycleAux F hF k (d + 1) x := by
  induction d with
  | zero => simp [homeomorphCocycleAux]
  | succ d ih =>
    have hadd : k + 1 + d = k + (d + 1) := by omega
    simp only [homeomorphCocycleAux, Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply,
      ih, hadd]

/-- Left one-step cocycle relation for `homeomorphCocycle` across all `m, n : ℕ`. -/
lemma homeomorphCocycle_succ_left (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n)) (m n : ℕ) :
    homeomorphCocycle F hF (m + 1) n =
      (homeomorphCocycle F hF m n).trans (hF m).homeomorph := by
  ext x
  by_cases hnm : n ≤ m
  · have hnm' : n ≤ m + 1 := Nat.le_succ_of_le hnm
    have hsub : m + 1 - n = (m - n) + 1 := by omega
    have hadd : n + (m - n) = m := by omega
    rw [homeomorphCocycle, ite_eq_left_of_eq_true _ _ (eq_true hnm'),
      homeomorphCocycle, ite_eq_left_of_eq_true _ _ (eq_true hnm), hsub]
    simp only [homeomorphCocycleAux, Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply, hadd]
  · have hmn : m + 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_not_ge hnm)
    have hsub : n - m = (n - (m + 1)) + 1 := by omega
    have h2 : homeomorphCocycle F hF (m + 1) n x =
        (homeomorphCocycleAux F hF (m + 1) (n - (m + 1))).symm x := by
      rcases eq_or_lt_of_le hmn with hEq | hlt
      · subst hEq
        simp [homeomorphCocycleAux]
      · rw [homeomorphCocycle, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr hlt))]
    have hinv : homeomorphCocycleAux F hF (m + 1) (n - (m + 1))
        (F m (homeomorphCocycle F hF m n x)) = x := by
      rw [homeomorphCocycleAux_succ_right_apply, ← hsub,
        homeomorphCocycle, ite_eq_right_of_eq_false _ _ (eq_false hnm),
        Homeomorph.apply_symm_apply]
    simp only [Homeomorph.trans_apply, IsHomeomorph.homeomorph_apply, h2]
    calc
      (homeomorphCocycleAux F hF (m + 1) (n - (m + 1))).symm x =
          (homeomorphCocycleAux F hF (m + 1) (n - (m + 1))).symm
            (homeomorphCocycleAux F hF (m + 1) (n - (m + 1))
              (F m (homeomorphCocycle F hF m n x))) := by rw [hinv]
      _ = F m (homeomorphCocycle F hF m n x) := Homeomorph.symm_apply_apply _ _

/-- Pointwise left one-step cocycle relation `𝓕(m + 1, n) x = F m (𝓕(m, n) x)` for all
`m, n : ℕ` and `x : Y`. -/
lemma homeomorphCocycle_succ_left_apply (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n))
    (m n : ℕ) (x : Y) :
    homeomorphCocycle F hF (m + 1) n x = F m (homeomorphCocycle F hF m n x) := by
  rw [homeomorphCocycle_succ_left]
  simp

/-- Pointwise right one-step cocycle relation `𝓕(m, n + 1) (F n x) = 𝓕(m, n) x` for all
`m, n : ℕ` and `x : Y`. -/
lemma homeomorphCocycle_succ_right_apply (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n))
    (m n : ℕ) (x : Y) :
    homeomorphCocycle F hF m (n + 1) (F n x) = homeomorphCocycle F hF m n x := by
  set y := homeomorphCocycle F hF m n x
  have hy : homeomorphCocycle F hF n m y = x := by
    rw [← homeomorphCocycle_symm]
    exact (homeomorphCocycle F hF m n).symm_apply_apply x
  have h1 : homeomorphCocycle F hF (n + 1) m y = F n x := by
    rw [homeomorphCocycle_succ_left_apply, hy]
  calc
    homeomorphCocycle F hF m (n + 1) (F n x) =
        (homeomorphCocycle F hF (n + 1) m).symm (homeomorphCocycle F hF (n + 1) m y) := by
        rw [homeomorphCocycle_symm, h1]
    _ = y := (homeomorphCocycle F hF (n + 1) m).symm_apply_apply y

/-- Right one-step cocycle relation `(hF n).homeomorph.trans (𝓕(m, n + 1)) = 𝓕(m, n)` for all
`m, n : ℕ`. -/
lemma homeomorphCocycle_succ_right (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n)) (m n : ℕ) :
    (hF n).homeomorph.trans (homeomorphCocycle F hF m (n + 1)) = homeomorphCocycle F hF m n := by
  ext x
  simpa using homeomorphCocycle_succ_right_apply F hF m n x

/-- Pointwise two-sided cocycle composition law `𝓕(l, m) (𝓕(m, n) x) = 𝓕(l, n) x` for all
`l, m, n : ℕ` and `x : Y`. -/
lemma homeomorphCocycle_comp_apply (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n))
    (l m n : ℕ) (x : Y) :
    homeomorphCocycle F hF l m (homeomorphCocycle F hF m n x) =
      homeomorphCocycle F hF l n x := by
  by_cases hml : m ≤ l
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hml
    clear hml
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, homeomorphCocycle_succ_left_apply F hF, ih,
        ← homeomorphCocycle_succ_left_apply F hF]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hml))
    clear hml
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, homeomorphCocycle_succ_left_apply F hF (l + d) n,
        homeomorphCocycle_succ_right_apply, ih]

/-- Two-sided cocycle composition law `(𝓕(m, n)).trans (𝓕(l, m)) = 𝓕(l, n)` for all
`l, m, n : ℕ`. -/
lemma homeomorphCocycle_comp (F : ℕ → Y → Y) (hF : ∀ n : ℕ, IsHomeomorph (F n)) (l m n : ℕ) :
    (homeomorphCocycle F hF m n).trans (homeomorphCocycle F hF l m) =
      homeomorphCocycle F hF l n := by
  ext x
  exact homeomorphCocycle_comp_apply F hF l m n x

end HomeomorphCocycle

/-! ### Discrete multiscale projections and standing assumptions -/

section Multiscale

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A discrete-time multiscale decomposition indexed by pairwise disjoint finite sets `Ks`, `Ku`,
`Kc` consists of continuous linear operators `P k n : X →L[ℝ] X` summing to the identity at every
time `n : ℕ` and satisfying pairwise orthogonality `(P k n).comp (P l n) = 0` for distinct indices
`k ≠ l` in `Ks ∪ Ku ∪ Kc`. -/
def IsDiscreteMultiscale {ι : Type*} (Ks Ku Kc : Finset ι)
    (P : ι → ℕ → X →L[ℝ] X) : Prop :=
  Disjoint Ks Ku ∧ Disjoint Ks Kc ∧ Disjoint Ku Kc ∧
  (∀ n : ℕ, (∑ k ∈ Ks, P k n) + (∑ k ∈ Ku, P k n) + (∑ k ∈ Kc, P k n) =
    ContinuousLinearMap.id ℝ X) ∧
  (∀ n : ℕ, ∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc → ∀ l, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc →
    k ≠ l → (P k n).comp (P l n) = 0)

/-- Unfolding equivalence for `IsDiscreteMultiscale`. -/
lemma isDiscreteMultiscale_def {ι : Type*} (Ks Ku Kc : Finset ι)
    (P : ι → ℕ → X →L[ℝ] X) :
    IsDiscreteMultiscale Ks Ku Kc P ↔
      Disjoint Ks Ku ∧ Disjoint Ks Kc ∧ Disjoint Ku Kc ∧
      (∀ n : ℕ, (∑ k ∈ Ks, P k n) + (∑ k ∈ Ku, P k n) + (∑ k ∈ Kc, P k n) =
        ContinuousLinearMap.id ℝ X) ∧
      (∀ n : ℕ, ∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc → ∀ l, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc →
        k ≠ l → (P k n).comp (P l n) = 0) := by rfl

/-- Simp/grind characterization of `IsDiscreteMultiscale`. -/
@[simp, grind =]
lemma isDiscreteMultiscale_iff {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℕ → X →L[ℝ] X} :
    IsDiscreteMultiscale Ks Ku Kc P ↔
      Disjoint Ks Ku ∧ Disjoint Ks Kc ∧ Disjoint Ku Kc ∧
      (∀ n : ℕ, (∑ k ∈ Ks, P k n) + (∑ k ∈ Ku, P k n) + (∑ k ∈ Kc, P k n) =
        ContinuousLinearMap.id ℝ X) ∧
      (∀ n : ℕ, ∀ k, k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc → ∀ l, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc →
        k ≠ l → (P k n).comp (P l n) = 0) := by rfl

/-- Every operator `P k n` in a discrete multiscale family (`k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc`) is
idempotent, derived from the resolution of the identity and pairwise orthogonality. -/
theorem IsDiscreteMultiscale.isIdempotentElem {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℕ → X →L[ℝ] X} (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc) (n : ℕ) :
    IsIdempotentElem (P k n) := by
  classical
  rcases hmulti with ⟨hdsu, hdsc, hduc, hsum, horth⟩
  let K : Finset ι := Ks ∪ Ku ∪ Kc
  have hdisj_su_c : Disjoint (Ks ∪ Ku) Kc := Finset.disjoint_union_left.mpr ⟨hdsc, hduc⟩
  have hKsum : ∑ l ∈ K, P l n = ContinuousLinearMap.id ℝ X := by
    rw [Finset.sum_union hdisj_su_c, Finset.sum_union hdsu]
    exact hsum n
  have hkK : k ∈ K := by
    simp only [K, Finset.mem_union]
    tauto
  have hmem : ∀ l ∈ K, l ∈ Ks ∨ l ∈ Ku ∨ l ∈ Kc := by
    intro l hl
    simp only [K, Finset.mem_union] at hl
    tauto
  ext x
  have hKx : ∑ l ∈ K, P l n x = x := by
    simpa only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hKsum x
  change P k n (P k n x) = P k n x
  calc
    P k n (P k n x) = ∑ l ∈ K, P k n (P l n x) := by
      symm
      refine Finset.sum_eq_single k (fun l hl hlk ↦ ?_) (fun hk' ↦ absurd hkK hk')
      simpa using DFunLike.congr_fun (horth n k hk l (hmem l hl) hlk.symm) x
    _ = P k n (∑ l ∈ K, P l n x) := (map_sum (P k n) _ _).symm
    _ = P k n x := by rw [hKx]

/-- Pointwise idempotence `P k n (P k n x) = P k n x` for any `k` in `Ks ∪ Ku ∪ Kc`. -/
theorem IsDiscreteMultiscale.proj_idem_apply {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℕ → X →L[ℝ] X} (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc) (n : ℕ) (x : X) :
    P k n (P k n x) = P k n x :=
  DFunLike.congr_fun (hmulti.isIdempotentElem hk n) x

/-- The ranges `X_k(n) = P^k_n(X)` across `Ks`, `Ku`, and `Kc` span the whole space `X` at every
time `n : ℕ`. -/
theorem IsDiscreteMultiscale.sup_range_eq_top {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℕ → X →L[ℝ] X} (hmulti : IsDiscreteMultiscale Ks Ku Kc P) (n : ℕ) :
    (⨆ k ∈ Ks, LinearMap.range (P k n : X →ₗ[ℝ] X)) ⊔
      (⨆ k ∈ Ku, LinearMap.range (P k n : X →ₗ[ℝ] X)) ⊔
      (⨆ k ∈ Kc, LinearMap.range (P k n : X →ₗ[ℝ] X)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : ((∑ k ∈ Ks, P k n) + (∑ k ∈ Ku, P k n) + (∑ k ∈ Kc, P k n)) x = x := by
    rw [hmulti.2.2.2.1 n, ContinuousLinearMap.id_apply]
  rw [← hx]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply]
  have hmem_finset : ∀ (S : Finset ι),
      (∑ k ∈ S, P k n x) ∈ ⨆ k ∈ S, LinearMap.range (P k n : X →ₗ[ℝ] X) := by
    intro S
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    exact (le_iSup₂ (f := fun k (_ : k ∈ S) ↦ LinearMap.range (P k n : X →ₗ[ℝ] X)) k hk)
      ⟨x, rfl⟩
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (hmem_finset Ks) (hmem_finset Ku))
    (hmem_finset Kc)

/-- The ranges `X_k(n) = P^k_n(X)` indexed by `{k : ι // k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc}` are
independent submodules (`X = ⨁_{k ∈ K} X_k(n)`). -/
theorem IsDiscreteMultiscale.iSupIndep_range {ι : Type*} {Ks Ku Kc : Finset ι}
    {P : ι → ℕ → X →L[ℝ] X} (hmulti : IsDiscreteMultiscale Ks Ku Kc P) (n : ℕ) :
    iSupIndep (fun k : {k : ι // k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc} ↦
      LinearMap.range (P k.1 n : X →ₗ[ℝ] X)) := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hsup
  rcases hx with ⟨y, rfl⟩
  have hidem : P i.1 n (P i.1 n y) = P i.1 n y := hmulti.proj_idem_apply i.2 n y
  have hle_ker : (⨆ (j : {k : ι // k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc}) (_ : j ≠ i),
      LinearMap.range (P j.1 n : X →ₗ[ℝ] X)) ≤ LinearMap.ker (P i.1 n : X →ₗ[ℝ] X) := by
    refine iSup₂_le fun j hji ↦ ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    have hval_ne : i.1 ≠ j.1 := fun hEq ↦ hji (Subtype.ext hEq.symm)
    have hzero := DFunLike.congr_fun (hmulti.2.2.2.2 n i.1 i.2 j.1 j.2 hval_ne) z
    simpa using hzero
  have hker : P i.1 n (P i.1 n y) = 0 := hle_ker hsup
  exact hidem.symm.trans hker

/-- Standing Green-sum assumptions for discrete multiscale linearization: positivity of the
weights `lam k`, `μ k n`, `ν k n` on `Ks ∪ Ku`, uniform boundedness of the `ν`-weighted Green sums
and `lam k`-bounds on the `μ`-weighted Green sums on `Ks` and `Ku` (with explicit `Summable`
hypotheses for the infinite `Ku` series). -/
def HasDiscreteStandingAssumptions {ι : Type*} (A : ℕ → X ≃L[ℝ] X)
    (Ks Ku : Finset ι) (P : ι → ℕ → X →L[ℝ] X) (lam : ι → ℝ) (μ ν : ι → ℕ → ℝ) : Prop :=
  (∀ k, k ∈ Ks ∨ k ∈ Ku → 0 < lam k ∧ (∀ n : ℕ, 0 < μ k n) ∧ (∀ n : ℕ, 0 < ν k n)) ∧
  (∀ k ∈ Ks,
    (∃ C : ℝ, ∀ n : ℕ,
      (∑ l ∈ Finset.Icc 1 n,
        ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * ν k l) ≤ C) ∧
    (∀ n : ℕ,
      (∑ l ∈ Finset.Icc 1 n,
        ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * μ k l) ≤ lam k)) ∧
  (∀ k ∈ Ku,
    (∀ n : ℕ, Summable (fun j : ℕ ↦
      ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
        ν k (n + 1 + j))) ∧
    (∃ C : ℝ, ∀ n : ℕ,
      (∑' j : ℕ,
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
          ν k (n + 1 + j)) ≤ C) ∧
    (∀ n : ℕ, Summable (fun j : ℕ ↦
      ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
        μ k (n + 1 + j))) ∧
    (∀ n : ℕ,
      (∑' j : ℕ,
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
          μ k (n + 1 + j)) ≤ lam k))

/-- Unfolding equivalence for `HasDiscreteStandingAssumptions`. -/
lemma hasDiscreteStandingAssumptions_def {ι : Type*} (A : ℕ → X ≃L[ℝ] X)
    (Ks Ku : Finset ι) (P : ι → ℕ → X →L[ℝ] X) (lam : ι → ℝ) (μ ν : ι → ℕ → ℝ) :
    HasDiscreteStandingAssumptions A Ks Ku P lam μ ν ↔
      (∀ k, k ∈ Ks ∨ k ∈ Ku → 0 < lam k ∧ (∀ n : ℕ, 0 < μ k n) ∧ (∀ n : ℕ, 0 < ν k n)) ∧
      (∀ k ∈ Ks,
        (∃ C : ℝ, ∀ n : ℕ,
          (∑ l ∈ Finset.Icc 1 n,
            ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * ν k l) ≤ C) ∧
        (∀ n : ℕ,
          (∑ l ∈ Finset.Icc 1 n,
            ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * μ k l) ≤ lam k)) ∧
      (∀ k ∈ Ku,
        (∀ n : ℕ, Summable (fun j : ℕ ↦
          ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
            ν k (n + 1 + j))) ∧
        (∃ C : ℝ, ∀ n : ℕ,
          (∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              ν k (n + 1 + j)) ≤ C) ∧
        (∀ n : ℕ, Summable (fun j : ℕ ↦
          ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
            μ k (n + 1 + j))) ∧
        (∀ n : ℕ,
          (∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              μ k (n + 1 + j)) ≤ lam k)) := by rfl

/-- Simp/grind characterization of `HasDiscreteStandingAssumptions`. -/
@[simp, grind =]
lemma hasDiscreteStandingAssumptions_iff {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku : Finset ι} {P : ι → ℕ → X →L[ℝ] X} {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ} :
    HasDiscreteStandingAssumptions A Ks Ku P lam μ ν ↔
      (∀ k, k ∈ Ks ∨ k ∈ Ku → 0 < lam k ∧ (∀ n : ℕ, 0 < μ k n) ∧ (∀ n : ℕ, 0 < ν k n)) ∧
      (∀ k ∈ Ks,
        (∃ C : ℝ, ∀ n : ℕ,
          (∑ l ∈ Finset.Icc 1 n,
            ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * ν k l) ≤ C) ∧
        (∀ n : ℕ,
          (∑ l ∈ Finset.Icc 1 n,
            ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * μ k l) ≤ lam k)) ∧
      (∀ k ∈ Ku,
        (∀ n : ℕ, Summable (fun j : ℕ ↦
          ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
            ν k (n + 1 + j))) ∧
        (∃ C : ℝ, ∀ n : ℕ,
          (∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              ν k (n + 1 + j)) ≤ C) ∧
        (∀ n : ℕ, Summable (fun j : ℕ ↦
          ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
            μ k (n + 1 + j))) ∧
        (∀ n : ℕ,
          (∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              μ k (n + 1 + j)) ≤ lam k)) := by rfl

end Multiscale

/-! ### Main discrete multiscale linearization theorem and Palmer's specialization -/

private lemma cocycle_intertwine {Z : Type*} {Φ Ψ : ℕ → ℕ → Z → Z} {G₁ G₂ K : ℕ → Z → Z}
    (hself₁ : ∀ n x, Φ n n x = x)
    (hself₂ : ∀ n x, Ψ n n x = x)
    (hsucc₁ : ∀ m n x, Φ (m + 1) n x = G₁ m (Φ m n x))
    (hsucc₂ : ∀ m n x, Ψ (m + 1) n x = G₂ m (Ψ m n x))
    (hcomp₁ : ∀ l m n x, Φ l m (Φ m n x) = Φ l n x)
    (hcomp₂ : ∀ l m n x, Ψ l m (Ψ m n x) = Ψ l n x)
    (hconj : ∀ m x, K (m + 1) (G₁ m x) = G₂ m (K m x)) :
    ∀ m n : ℕ, ∀ x : Z, K m (Φ m n x) = Ψ m n (K n x) := by
  have hfwd : ∀ n d : ℕ, ∀ x : Z, K (n + d) (Φ (n + d) n x) = Ψ (n + d) n (K n x) := by
    intro n d
    induction d with
    | zero =>
      intro x
      simp [hself₁, hself₂]
    | succ d ih =>
      intro x
      rw [← Nat.add_assoc, hsucc₁, hconj, ih, ← hsucc₂]
  intro m n x
  by_cases hnm : n ≤ m
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact hfwd n d x
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hnm))
    have hrev := hfwd m d (Φ m (m + d) x)
    rw [hcomp₁, hself₁] at hrev
    calc
      K m (Φ m (m + d) x) = Ψ m (m + d) (Ψ (m + d) m (K m (Φ m (m + d) x))) := by
        rw [hcomp₂, hself₂]
      _ = Ψ m (m + d) (K (m + d) x) := by rw [← hrev]

section Linearization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private def greenStable {ι : Type*} (A : ℕ → X ≃L[ℝ] X) (P : ι → ℕ → X →L[ℝ] X)
    (f : ℕ → X → X) (φ : ℕ → ℕ → X → X) (k : ι) (n : ℕ) (x : X) : X :=
  ∑ l ∈ Finset.Icc 1 n,
    Dynamics.discreteEvolEquiv A n l (P k l (f (l - 1) (φ (l - 1) n x)))

private noncomputable def greenUnstable {ι : Type*} (A : ℕ → X ≃L[ℝ] X) (P : ι → ℕ → X →L[ℝ] X)
    (f : ℕ → X → X) (φ : ℕ → ℕ → X → X) (k : ι) (n : ℕ) (x : X) : X :=
  -∑' j : ℕ,
    Dynamics.discreteEvolEquiv A n (n + 1 + j)
      (P k (n + 1 + j) (f (n + j) (φ (n + j) n x)))

private noncomputable def greenTotal {ι : Type*} (A : ℕ → X ≃L[ℝ] X) (Ks Ku : Finset ι)
    (P : ι → ℕ → X →L[ℝ] X) (f : ℕ → X → X) (φ : ℕ → ℕ → X → X) (n : ℕ) (x : X) : X :=
  (∑ k ∈ Ks, greenStable A P f φ k n x) + (∑ k ∈ Ku, greenUnstable A P f φ k n x)

private lemma norm_evol_proj_apply_le {ι : Type*} (A : ℕ → X ≃L[ℝ] X)
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku) (n l : ℕ) (z : X) :
    ‖Dynamics.discreteEvolEquiv A n l (P k l z)‖ ≤
      ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * ‖P k l z‖ := by
  have hk' : k ∈ Ks ∨ k ∈ Ku ∨ k ∈ Kc := hk.elim Or.inl (Or.inr ∘ Or.inl)
  have hidem : P k l (P k l z) = P k l z := hmulti.proj_idem_apply hk' l z
  calc
    ‖Dynamics.discreteEvolEquiv A n l (P k l z)‖ =
        ‖((Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)) (P k l z)‖ := by
      change ‖Dynamics.discreteEvolEquiv A n l (P k l z)‖ =
        ‖Dynamics.discreteEvolEquiv A n l (P k l (P k l z))‖
      rw [hidem]
    _ ≤ ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * ‖P k l z‖ :=
      ((Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)).le_opNorm (P k l z)

private lemma norm_evol_proj_sub_le {ι : Type*} (A : ℕ → X ≃L[ℝ] X)
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {k : ι} (hk : k ∈ Ks ∨ k ∈ Ku) (n l : ℕ) (z₁ z₂ : X) :
    ‖Dynamics.discreteEvolEquiv A n l (P k l z₁) -
        Dynamics.discreteEvolEquiv A n l (P k l z₂)‖ ≤
      ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ *
        ‖P k l z₁ - P k l z₂‖ := by
  have heq : Dynamics.discreteEvolEquiv A n l (P k l z₁) -
      Dynamics.discreteEvolEquiv A n l (P k l z₂) =
      Dynamics.discreteEvolEquiv A n l (P k l (z₁ - z₂)) := by
    rw [map_sub, map_sub]
  rw [heq, ← map_sub (P k l)]
  exact norm_evol_proj_apply_le A hmulti hk n l (z₁ - z₂)

private lemma greenUnstable_term_norm_le {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {ν : ι → ℕ → ℝ} {f : ℕ → X → X}
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    (φ : ℕ → ℕ → X → X) {k : ι} (hk : k ∈ Ku) (n j : ℕ) (x : X) :
    ‖Dynamics.discreteEvolEquiv A n (n + 1 + j)
        (P k (n + 1 + j) (f (n + j) (φ (n + j) n x)))‖ ≤
      ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
        ν k (n + 1 + j) := by
  have hsub : (n + 1 + j) - 1 = n + j := by omega
  calc
    ‖Dynamics.discreteEvolEquiv A n (n + 1 + j)
        (P k (n + 1 + j) (f (n + j) (φ (n + j) n x)))‖ ≤
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
          ‖P k (n + 1 + j) (f (n + j) (φ (n + j) n x))‖ :=
      norm_evol_proj_apply_le A hmulti (Or.inr hk) n (n + 1 + j) _
    _ ≤ ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
          ν k (n + 1 + j) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa [hsub] using hf_bound k (Or.inr hk) (n + 1 + j) (by omega) (φ (n + j) n x)

private lemma exists_greenTotal_bound {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X}
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℕ → ℕ → X → X) (n : ℕ) (x : X),
      ‖greenTotal A Ks Ku P f φ n x‖ ≤ C := by
  classical
  let Cs : ι → ℝ := fun k ↦
    if hk : k ∈ Ks then max 0 (Classical.choose (hstand.2.1 k hk).1) else 0
  let Cu : ι → ℝ := fun k ↦
    if hk : k ∈ Ku then max 0 (Classical.choose (hstand.2.2 k hk).2.1) else 0
  have hCs_nonneg : ∀ k ∈ Ks, 0 ≤ Cs k := fun k hk ↦ by simp [Cs, hk]
  have hCu_nonneg : ∀ k ∈ Ku, 0 ≤ Cu k := fun k hk ↦ by simp [Cu, hk]
  refine ⟨(∑ k ∈ Ks, Cs k) + (∑ k ∈ Ku, Cu k),
    add_nonneg (Finset.sum_nonneg hCs_nonneg) (Finset.sum_nonneg hCu_nonneg), fun φ n x ↦ ?_⟩
  have hstab : ∀ k ∈ Ks, ‖greenStable A P f φ k n x‖ ≤ Cs k := by
    intro k hk
    have hCk := Classical.choose_spec (hstand.2.1 k hk).1 n
    calc
      ‖greenStable A P f φ k n x‖ ≤
          ∑ l ∈ Finset.Icc 1 n,
            ‖Dynamics.discreteEvolEquiv A n l (P k l (f (l - 1) (φ (l - 1) n x)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.Icc 1 n,
            ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * ν k l := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        exact (norm_evol_proj_apply_le A hmulti (Or.inl hk) n l _).trans
          (mul_le_mul_of_nonneg_left (hf_bound k (Or.inl hk) l hl1 _) (norm_nonneg _))
      _ ≤ Classical.choose (hstand.2.1 k hk).1 := hCk
      _ ≤ Cs k := by simp [Cs, hk]
  have hunstab : ∀ k ∈ Ku, ‖greenUnstable A P f φ k n x‖ ≤ Cu k := by
    intro k hk
    have hCk := Classical.choose_spec (hstand.2.2 k hk).2.1 n
    have hsum := (hstand.2.2 k hk).1 n
    rw [greenUnstable, norm_neg]
    calc
      ‖∑' j : ℕ, Dynamics.discreteEvolEquiv A n (n + 1 + j)
          (P k (n + 1 + j) (f (n + j) (φ (n + j) n x)))‖ ≤
          ∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              ν k (n + 1 + j) :=
        tsum_of_norm_bounded hsum.hasSum fun j ↦
          greenUnstable_term_norm_le hmulti hf_bound φ hk n j x
      _ ≤ Classical.choose (hstand.2.2 k hk).2.1 := hCk
      _ ≤ Cu k := by simp [Cu, hk]
  calc
    ‖greenTotal A Ks Ku P f φ n x‖ ≤
        ‖∑ k ∈ Ks, greenStable A P f φ k n x‖ + ‖∑ k ∈ Ku, greenUnstable A P f φ k n x‖ :=
      norm_add_le _ _
    _ ≤ (∑ k ∈ Ks, ‖greenStable A P f φ k n x‖) + (∑ k ∈ Ku, ‖greenUnstable A P f φ k n x‖) :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ k ∈ Ks, Cs k) + (∑ k ∈ Ku, Cu k) :=
      add_le_add (Finset.sum_le_sum hstab) (Finset.sum_le_sum hunstab)

private lemma palmer_standing_assumptions
    {A : ℕ → X ≃L[ℝ] X} {P Q : ℕ → X →L[ℝ] X}
    {D α : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hdich_s : ∀ m n : ℕ, n ≤ m →
      ‖(Dynamics.discreteEvolEquiv A m n : X →L[ℝ] X).comp (P n)‖ ≤
        D * Real.exp (-α * ((m : ℝ) - n)))
    (hdich_u : ∀ m n : ℕ, m ≤ n →
      ‖(Dynamics.discreteEvolEquiv A m n : X →L[ℝ] X).comp (Q n)‖ ≤
        D * Real.exp (-α * ((n : ℝ) - m)))
    {ν₀ μ₀ : ℝ} (hν₀ : 0 < ν₀) (hμ₀ : 0 < μ₀) :
    HasDiscreteStandingAssumptions A ({true} : Finset Bool) ({false} : Finset Bool)
      (fun b n ↦ if b then P n else Q n)
      (fun b ↦ if b then μ₀ * (D / (1 - Real.exp (-α)))
        else μ₀ * (D * Real.exp (-α) / (1 - Real.exp (-α))))
      (fun _ _ ↦ μ₀) (fun _ _ ↦ ν₀) := by
  let r : ℝ := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hone_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hgeom_fin : ∀ n : ℕ, (∑ d ∈ Finset.range n, r ^ d) ≤ 1 / (1 - r) := by
    have hid : ∀ n : ℕ, (1 - r) * (∑ d ∈ Finset.range n, r ^ d) = 1 - r ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    intro n
    rw [le_div_iff₀ hone_sub_pos, mul_comm, hid n]
    linarith [pow_nonneg (le_of_lt hr_pos) n]
  have hstab_sum : ∀ (w : ℝ), 0 ≤ w → ∀ n : ℕ,
      (∑ l ∈ Finset.Icc 1 n,
        ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P l)‖ * w) ≤
        w * (D / (1 - r)) := by
    intro w hw n
    have hbij : (∑ l ∈ Finset.Icc 1 n, r ^ (n - l)) = ∑ d ∈ Finset.range n, r ^ d := by
      refine Finset.sum_bij (fun l _ ↦ n - l) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ hEq ↦ ?_)
        (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hl
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_Icc] at hl₁ hl₂
        omega
      · rw [Finset.mem_range] at hd
        exact ⟨n - d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    calc
      (∑ l ∈ Finset.Icc 1 n,
          ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P l)‖ * w) ≤
          ∑ l ∈ Finset.Icc 1 n, (D * w) * r ^ (n - l) := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
        have hexp : Real.exp (-α * ((n : ℝ) - l)) = r ^ (n - l) := by
          have hcast : (n : ℝ) - (l : ℝ) = ((n - l : ℕ) : ℝ) := (Nat.cast_sub hln).symm
          rw [hcast, show -α * ((n - l : ℕ) : ℝ) = ((n - l : ℕ) : ℝ) * (-α) by ring,
            Real.exp_nat_mul]
        have h1 := mul_le_mul_of_nonneg_right (hdich_s n l hln) hw
        rw [hexp] at h1
        linarith
      _ = (D * w) * (∑ l ∈ Finset.Icc 1 n, r ^ (n - l)) := (Finset.mul_sum _ _ _).symm
      _ = (D * w) * (∑ d ∈ Finset.range n, r ^ d) := by rw [hbij]
      _ ≤ (D * w) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (hgeom_fin n) (mul_nonneg (le_of_lt hD) hw)
      _ = w * (D / (1 - r)) := by ring
  have hunstab_sum : ∀ (w : ℝ), 0 ≤ w → ∀ n : ℕ,
      Summable (fun j : ℕ ↦
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (Q (n + 1 + j))‖ * w) ∧
      (∑' j : ℕ,
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (Q (n + 1 + j))‖ * w) ≤
        w * (D * r / (1 - r)) := by
    intro w hw n
    have hhas : HasSum (fun j : ℕ ↦ (D * w * r) * r ^ j) ((D * w * r) * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt_one).mul_left (D * w * r)
    have hterm_le : ∀ j : ℕ,
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (Q (n + 1 + j))‖ * w ≤
          (D * w * r) * r ^ j := by
      intro j
      have hle : n ≤ n + 1 + j := by omega
      have hexp : Real.exp (-α * (((n + 1 + j : ℕ) : ℝ) - n)) = r * r ^ j := by
        have hcast : ((n + 1 + j : ℕ) : ℝ) - (n : ℝ) = ((j + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        rw [hcast, show -α * ((j + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (-α) by ring,
          Real.exp_nat_mul, pow_succ']
      have h1 := mul_le_mul_of_nonneg_right (hdich_u n (n + 1 + j) hle) hw
      rw [hexp] at h1
      linarith
    have hterm_nonneg : ∀ j : ℕ,
        0 ≤ ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp
          (Q (n + 1 + j))‖ * w := fun _ ↦ mul_nonneg (norm_nonneg _) hw
    have hsumm : Summable (fun j : ℕ ↦
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (Q (n + 1 + j))‖ * w) :=
      Summable.of_nonneg_of_le hterm_nonneg hterm_le hhas.summable
    refine ⟨hsumm, ?_⟩
    have hnorm_le : ‖∑' j : ℕ,
        ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (Q (n + 1 + j))‖ * w‖ ≤
        (D * w * r) * (1 - r)⁻¹ := by
      refine tsum_of_norm_bounded hhas fun j ↦ ?_
      rw [Real.norm_of_nonneg (hterm_nonneg j)]
      exact hterm_le j
    calc
      (∑' j : ℕ,
          ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (Q (n + 1 + j))‖ * w) ≤
          ‖∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp
              (Q (n + 1 + j))‖ * w‖ := le_abs_self _
      _ ≤ (D * w * r) * (1 - r)⁻¹ := hnorm_le
      _ = w * (D * r / (1 - r)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    rcases k with _ | _
    · exact ⟨by change 0 < μ₀ * (D * r / (1 - r)); positivity, fun _ ↦ hμ₀, fun _ ↦ hν₀⟩
    · exact ⟨by change 0 < μ₀ * (D / (1 - r)); positivity, fun _ ↦ hμ₀, fun _ ↦ hν₀⟩
  · intro k hk
    simp only [Finset.mem_singleton] at hk
    subst hk
    simp only [↓reduceIte]
    exact ⟨⟨ν₀ * (D / (1 - r)), hstab_sum ν₀ (le_of_lt hν₀)⟩, hstab_sum μ₀ (le_of_lt hμ₀)⟩
  · intro k hk
    simp only [Finset.mem_singleton] at hk
    subst hk
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun n ↦ (hunstab_sum ν₀ (le_of_lt hν₀) n).1,
      ⟨ν₀ * (D * r / (1 - r)), fun n ↦ (hunstab_sum ν₀ (le_of_lt hν₀) n).2⟩,
      fun n ↦ (hunstab_sum μ₀ (le_of_lt hμ₀) n).1,
      fun n ↦ (hunstab_sum μ₀ (le_of_lt hμ₀) n).2⟩

variable [CompleteSpace X]

private lemma summable_greenUnstable_term {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X}
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    (φ : ℕ → ℕ → X → X) {k : ι} (hk : k ∈ Ku) (n : ℕ) (x : X) :
    Summable (fun j : ℕ ↦
      Dynamics.discreteEvolEquiv A n (n + 1 + j)
        (P k (n + 1 + j) (f (n + j) (φ (n + j) n x)))) :=
  Summable.of_norm_bounded ((hstand.2.2 k hk).1 n) fun j ↦
    greenUnstable_term_norm_le hmulti hf_bound φ hk n j x

private lemma continuous_greenTotal {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X} (hf_cont : ∀ n : ℕ, Continuous (f n))
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    {φ : ℕ → ℕ → X → X} (hφ : ∀ m n : ℕ, Continuous (φ m n)) (n : ℕ) :
    Continuous (greenTotal A Ks Ku P f φ n) := by
  unfold greenTotal
  refine Continuous.add (continuous_finsetSum _ fun k _ ↦ ?_)
    (continuous_finsetSum _ fun k hk ↦ ?_)
  · unfold greenStable
    refine continuous_finsetSum _ fun l _ ↦ ?_
    exact (Dynamics.discreteEvolEquiv A n l).continuous.comp
      ((P k l).continuous.comp ((hf_cont (l - 1)).comp (hφ (l - 1) n)))
  · unfold greenUnstable
    refine Continuous.neg (continuous_tsum (fun j ↦ ?_) ((hstand.2.2 k hk).1 n) fun j x ↦
      greenUnstable_term_norm_le hmulti hf_bound φ hk n j x)
    exact (Dynamics.discreteEvolEquiv A n (n + 1 + j)).continuous.comp
      ((P k (n + 1 + j)).continuous.comp ((hf_cont (n + j)).comp (hφ (n + j) n)))

private lemma greenTotal_sub_norm_le {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X}
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖P k n (f (n - 1) x) - P k n (f (n - 1) y)‖ ≤ μ k n * ‖x - y‖)
    {φ₁ φ₂ : ℕ → ℕ → X → X} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ m n : ℕ, ∀ x : X, ‖φ₁ m n x - φ₂ m n x‖ ≤ M) (n : ℕ) (x : X) :
    ‖greenTotal A Ks Ku P f φ₁ n x - greenTotal A Ks Ku P f φ₂ n x‖ ≤
      ((∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)) * M := by
  have hstab : ∀ k ∈ Ks,
      ‖greenStable A P f φ₁ k n x - greenStable A P f φ₂ k n x‖ ≤ lam k * M := by
    intro k hk
    rw [greenStable, greenStable, ← Finset.sum_sub_distrib]
    calc
      ‖∑ l ∈ Finset.Icc 1 n,
          (Dynamics.discreteEvolEquiv A n l (P k l (f (l - 1) (φ₁ (l - 1) n x))) -
            Dynamics.discreteEvolEquiv A n l (P k l (f (l - 1) (φ₂ (l - 1) n x))))‖ ≤
          ∑ l ∈ Finset.Icc 1 n,
            (‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * μ k l) * M := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hμpos : 0 ≤ μ k l := le_of_lt ((hstand.1 k (Or.inl hk)).2.1 l)
        have h1 := norm_evol_proj_sub_le A hmulti (Or.inl hk) n l
          (f (l - 1) (φ₁ (l - 1) n x)) (f (l - 1) (φ₂ (l - 1) n x))
        have h2 := (hf_lip k (Or.inl hk) l hl1 _ _).trans
          (mul_le_mul_of_nonneg_left (hφ (l - 1) n x) hμpos)
        simpa [mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = (∑ l ∈ Finset.Icc 1 n,
            ‖(Dynamics.discreteEvolEquiv A n l : X →L[ℝ] X).comp (P k l)‖ * μ k l) * M :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ lam k * M := mul_le_mul_of_nonneg_right ((hstand.2.1 k hk).2 n) hM
  have hunstab : ∀ k ∈ Ku,
      ‖greenUnstable A P f φ₁ k n x - greenUnstable A P f φ₂ k n x‖ ≤ lam k * M := by
    intro k hk
    have hs₁ := summable_greenUnstable_term hmulti hstand hf_bound φ₁ hk n x
    have hs₂ := summable_greenUnstable_term hmulti hstand hf_bound φ₂ hk n x
    have hμsum : Summable (fun j : ℕ ↦
        (‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
          μ k (n + 1 + j)) * M) := ((hstand.2.2 k hk).2.2.1 n).mul_right M
    rw [greenUnstable, greenUnstable, neg_sub_neg, ← hs₂.tsum_sub hs₁]
    calc
      ‖∑' j : ℕ,
          (Dynamics.discreteEvolEquiv A n (n + 1 + j)
              (P k (n + 1 + j) (f (n + j) (φ₂ (n + j) n x))) -
            Dynamics.discreteEvolEquiv A n (n + 1 + j)
              (P k (n + 1 + j) (f (n + j) (φ₁ (n + j) n x))))‖ ≤
          ∑' j : ℕ,
            (‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              μ k (n + 1 + j)) * M := by
        refine tsum_of_norm_bounded hμsum.hasSum fun j ↦ ?_
        have hsub : (n + 1 + j) - 1 = n + j := by omega
        have hμpos : 0 ≤ μ k (n + 1 + j) := le_of_lt ((hstand.1 k (Or.inr hk)).2.1 (n + 1 + j))
        have h1 := norm_evol_proj_sub_le A hmulti (Or.inr hk) n (n + 1 + j)
          (f (n + j) (φ₂ (n + j) n x)) (f (n + j) (φ₁ (n + j) n x))
        have hlip : ‖P k (n + 1 + j) (f (n + j) (φ₂ (n + j) n x)) -
            P k (n + 1 + j) (f (n + j) (φ₁ (n + j) n x))‖ ≤
            μ k (n + 1 + j) * M := by
          have hraw := hf_lip k (Or.inr hk) (n + 1 + j) (by omega)
            (φ₂ (n + j) n x) (φ₁ (n + j) n x)
          rw [hsub, norm_sub_rev (φ₂ (n + j) n x)] at hraw
          exact hraw.trans (mul_le_mul_of_nonneg_left (hφ (n + j) n x) hμpos)
        simpa [mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left hlip (norm_nonneg _))
      _ = (∑' j : ℕ,
            ‖(Dynamics.discreteEvolEquiv A n (n + 1 + j) : X →L[ℝ] X).comp (P k (n + 1 + j))‖ *
              μ k (n + 1 + j)) * M := tsum_mul_right
      _ ≤ lam k * M := mul_le_mul_of_nonneg_right ((hstand.2.2 k hk).2.2.2 n) hM
  have hsplit : greenTotal A Ks Ku P f φ₁ n x - greenTotal A Ks Ku P f φ₂ n x =
      (∑ k ∈ Ks, (greenStable A P f φ₁ k n x - greenStable A P f φ₂ k n x)) +
      (∑ k ∈ Ku, (greenUnstable A P f φ₁ k n x - greenUnstable A P f φ₂ k n x)) := by
    simp only [greenTotal, Finset.sum_sub_distrib]
    abel
  rw [hsplit]
  calc
    ‖(∑ k ∈ Ks, (greenStable A P f φ₁ k n x - greenStable A P f φ₂ k n x)) +
        (∑ k ∈ Ku, (greenUnstable A P f φ₁ k n x - greenUnstable A P f φ₂ k n x))‖ ≤
        (∑ k ∈ Ks, ‖greenStable A P f φ₁ k n x - greenStable A P f φ₂ k n x‖) +
        (∑ k ∈ Ku, ‖greenUnstable A P f φ₁ k n x - greenUnstable A P f φ₂ k n x‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
    _ ≤ (∑ k ∈ Ks, lam k * M) + (∑ k ∈ Ku, lam k * M) :=
      add_le_add (Finset.sum_le_sum hstab) (Finset.sum_le_sum hunstab)
    _ = ((∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)) * M := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]

private lemma greenTotal_succ_apply {ι : Type*} {A : ℕ → X ≃L[ℝ] X}
    {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X}
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    {G : ℕ → X → X} {φ : ℕ → ℕ → X → X}
    (hφ_step : ∀ m n : ℕ, ∀ x : X, φ m (n + 1) (G n x) = φ m n x) (n : ℕ) (x : X) :
    greenTotal A Ks Ku P f φ (n + 1) (G n x) =
      A n (greenTotal A Ks Ku P f φ n x) + f n (φ n n x) -
        ∑ k ∈ Kc, P k (n + 1) (f n (φ n n x)) := by
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext l
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  have hstab : ∀ k ∈ Ks,
      greenStable A P f φ k (n + 1) (G n x) =
        A n (greenStable A P f φ k n x) + P k (n + 1) (f n (φ n n x)) := by
    intro k _
    rw [greenStable, hIcc, Finset.sum_insert hnotMem]
    simp only [Nat.add_sub_cancel, hφ_step, Dynamics.discreteEvolEquiv_self,
      ContinuousLinearEquiv.refl_apply]
    have htail : (∑ l ∈ Finset.Icc 1 n,
        Dynamics.discreteEvolEquiv A (n + 1) l (P k l (f (l - 1) (φ (l - 1) n x)))) =
        A n (greenStable A P f φ k n x) := by
      rw [greenStable, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact discreteEvolEquiv_succ_left_apply A n l _
    rw [htail, add_comm]
  have hunstab : ∀ k ∈ Ku,
      greenUnstable A P f φ k (n + 1) (G n x) =
        A n (greenUnstable A P f φ k n x) + P k (n + 1) (f n (φ n n x)) := by
    intro k hk
    let s : ℕ → X := fun j ↦
      Dynamics.discreteEvolEquiv A n (n + 1 + j)
        (P k (n + 1 + j) (f (n + j) (φ (n + j) n x)))
    have hs : Summable s := summable_greenUnstable_term hmulti hstand hf_bound φ hk n x
    have hs_shift : Summable (fun j : ℕ ↦ s (j + 1)) := (summable_nat_add_iff 1).mpr hs
    have hterm : ∀ j : ℕ,
        Dynamics.discreteEvolEquiv A (n + 1) (n + 1 + 1 + j)
          (P k (n + 1 + 1 + j) (f (n + 1 + j) (φ (n + 1 + j) (n + 1) (G n x)))) =
          (A n : X →L[ℝ] X) (s (j + 1)) := by
      intro j
      have hidx1 : n + 1 + 1 + j = n + 1 + (j + 1) := by omega
      have hidx2 : n + 1 + j = n + (j + 1) := by omega
      rw [hφ_step, hidx1, hidx2, discreteEvolEquiv_succ_left_apply]
      rfl
    have hs0 : A n (s 0) = P k (n + 1) (f n (φ n n x)) := by
      dsimp only [s]
      simp only [Nat.add_zero, ← discreteEvolEquiv_succ_left_apply,
        Dynamics.discreteEvolEquiv_self, ContinuousLinearEquiv.refl_apply]
    have hsplit_s : ∑' j : ℕ, s j = s 0 + ∑' j : ℕ, s (j + 1) := hs.tsum_eq_zero_add
    have hmap : ∑' j : ℕ, (A n : X →L[ℝ] X) (s (j + 1)) =
        A n (∑' j : ℕ, s (j + 1)) := ((A n : X →L[ℝ] X).map_tsum hs_shift).symm
    change -∑' j : ℕ,
        Dynamics.discreteEvolEquiv A (n + 1) (n + 1 + 1 + j)
          (P k (n + 1 + 1 + j) (f (n + 1 + j) (φ (n + 1 + j) (n + 1) (G n x)))) =
      A n (-∑' j : ℕ, s j) + P k (n + 1) (f n (φ n n x))
    simp_rw [hterm]
    rw [hmap, ← hs0, map_neg]
    have hlin : A n (s 0) + A n (∑' j : ℕ, s (j + 1)) = A n (∑' j : ℕ, s j) := by
      rw [hsplit_s, map_add]
    rw [← hlin]
    abel
  have hproj_id :
      (∑ k ∈ Ks, P k (n + 1) (f n (φ n n x))) +
        (∑ k ∈ Ku, P k (n + 1) (f n (φ n n x))) +
        (∑ k ∈ Kc, P k (n + 1) (f n (φ n n x))) = f n (φ n n x) := by
    have hid := DFunLike.congr_fun (hmulti.2.2.2.1 (n + 1)) (f n (φ n n x))
    simpa only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.id_apply] using hid
  have hf_sub : f n (φ n n x) - ∑ k ∈ Kc, P k (n + 1) (f n (φ n n x)) =
      (∑ k ∈ Ks, P k (n + 1) (f n (φ n n x))) +
        (∑ k ∈ Ku, P k (n + 1) (f n (φ n n x))) :=
    (eq_sub_iff_add_eq.mpr hproj_id).symm
  have hA_total : A n (∑ k ∈ Ks, greenStable A P f φ k n x) +
      A n (∑ k ∈ Ku, greenUnstable A P f φ k n x) =
      A n (greenTotal A Ks Ku P f φ n x) := by
    rw [← map_add]
    rfl
  rw [add_sub_assoc, hf_sub, ← hA_total]
  rw [greenTotal, Finset.sum_congr rfl hstab, Finset.sum_congr rfl hunstab,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← map_sum (A n), ← map_sum (A n)]
  abel

private lemma exists_fixed_greenTotal {ι : Type*}
    {A : ℕ → X ≃L[ℝ] X} {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X} (hf_cont : ∀ n : ℕ, Continuous (f n))
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖P k n (f (n - 1) x) - P k n (f (n - 1) y)‖ ≤ μ k n * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1) :
    ∃ (h_fp : ℕ → X → X) (C₀ : ℝ),
      (∀ n : ℕ, Continuous (h_fp n)) ∧
      (∀ (φ : ℕ → ℕ → X → X) (n : ℕ) (x : X), ‖greenTotal A Ks Ku P f φ n x‖ ≤ C₀) ∧
      (∀ (n : ℕ) (x : X),
        h_fp n x = greenTotal A Ks Ku P f
          (fun m k y ↦ Dynamics.discreteEvolEquiv A m k y +
            h_fp m (Dynamics.discreteEvolEquiv A m k y)) n x) := by
  obtain ⟨C₀, hC₀_nonneg, hC₀⟩ := exists_greenTotal_bound hmulti hstand hf_bound
  let Y := BoundedContinuousFunction ℕ (BoundedContinuousFunction X X)
  let φ_of : Y → ℕ → ℕ → X → X := fun h m n x ↦
    Dynamics.discreteEvolEquiv A m n x + h m (Dynamics.discreteEvolEquiv A m n x)
  have hφ_of_cont : ∀ (h : Y) (m n : ℕ), Continuous (φ_of h m n) := fun h m n ↦
    (Dynamics.discreteEvolEquiv A m n).continuous.add
      ((h m).continuous.comp (Dynamics.discreteEvolEquiv A m n).continuous)
  let T : Y → Y := fun h ↦
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun n ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (greenTotal A Ks Ku P f (φ_of h) n)
        (continuous_greenTotal hmulti hstand hf_cont hf_bound (hφ_of_cont h) n)
        C₀ (hC₀ (φ_of h) n))
      C₀ (fun n ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC₀_nonneg _)
  have hT_apply : ∀ (h : Y) (n : ℕ) (x : X), T h n x = greenTotal A Ks Ku P f (φ_of h) n x :=
    fun _ _ _ ↦ rfl
  let Ksum : ℝ := (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)
  have hKsum_nonneg : 0 ≤ Ksum :=
    add_nonneg
      (Finset.sum_nonneg fun k hk ↦ le_of_lt (hstand.1 k (Or.inl hk)).1)
      (Finset.sum_nonneg fun k hk ↦ le_of_lt (hstand.1 k (Or.inr hk)).1)
  let Knn : NNReal := ⟨Ksum, hKsum_nonneg⟩
  have hT_lip : LipschitzWith Knn T := by
    refine LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ ?_
    have hbound : 0 ≤ (Knn : ℝ) * dist h₁ h₂ := mul_nonneg hKsum_nonneg dist_nonneg
    rw [BoundedContinuousFunction.dist_le hbound]
    intro n
    rw [BoundedContinuousFunction.dist_le hbound]
    intro x
    rw [dist_eq_norm, hT_apply, hT_apply]
    refine greenTotal_sub_norm_le hmulti hstand hf_bound hf_lip dist_nonneg ?_ n x
    intro m k y
    dsimp only [φ_of]
    rw [add_sub_add_left_eq_sub, ← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans
      (BoundedContinuousFunction.dist_coe_le_dist m)
  have hT_contr : ContractingWith Knn T := ⟨by exact_mod_cast hcontr, hT_lip⟩
  let h_fp : Y := hT_contr.fixedPoint T
  have hh_fixed : T h_fp = h_fp := hT_contr.fixedPoint_isFixedPt
  refine ⟨fun n x ↦ h_fp n x, C₀, fun n ↦ (h_fp n).continuous, hC₀, fun n x ↦ ?_⟩
  calc
    h_fp n x = T h_fp n x := by rw [hh_fixed]
    _ = greenTotal A Ks Ku P f (φ_of h_fp) n x := hT_apply h_fp n x

private lemma right_inv_of_greenTotal_fixed {ι : Type*}
    {A : ℕ → X ≃L[ℝ] X} {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X}
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖P k n (f (n - 1) x) - P k n (f (n - 1) y)‖ ≤ μ k n * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1)
    {h_fp : ℕ → X → X} {C₀ : ℝ}
    (hC₀ : ∀ (φ : ℕ → ℕ → X → X) (n : ℕ) (x : X), ‖greenTotal A Ks Ku P f φ n x‖ ≤ C₀)
    (hh_eq : ∀ (n : ℕ) (x : X),
      h_fp n x = greenTotal A Ks Ku P f
        (fun m k y ↦ Dynamics.discreteEvolEquiv A m k y +
          h_fp m (Dynamics.discreteEvolEquiv A m k y)) n x)
    {φF : ℕ → ℕ → X → X}
    (hbarH_evol : ∀ m n : ℕ, ∀ x : X,
      (φF m n x - greenTotal A Ks Ku P f φF m (φF m n x)) =
        Dynamics.discreteEvolEquiv A m n (x - greenTotal A Ks Ku P f φF n x))
    (n : ℕ) (x : X) :
    (x - greenTotal A Ks Ku P f φF n x) +
      h_fp n (x - greenTotal A Ks Ku P f φF n x) = x := by
  let H : ℕ → X → X := fun m y ↦ y + h_fp m y
  let barH : ℕ → X → X := fun m y ↦ y - greenTotal A Ks Ku P f φF m y
  let S : Set ℝ := Set.range (fun p : ℕ × X ↦ ‖H p.1 (barH p.1 p.2) - p.2‖)
  have hSne : S.Nonempty := ⟨‖H 0 (barH 0 0) - 0‖, ⟨(0, 0), rfl⟩⟩
  have hSbdd : BddAbove S := by
    refine ⟨C₀ + C₀, ?_⟩
    rintro _ ⟨⟨m, y⟩, rfl⟩
    dsimp only
    have hdiff : H m (barH m y) - y = h_fp m (barH m y) + (-greenTotal A Ks Ku P f φF m y) := by
      dsimp only [H, barH]
      abel
    rw [hdiff]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hh_eq]
      exact hC₀ _ m (barH m y)
    · rw [norm_neg]
      exact hC₀ _ m y
  let M : ℝ := sSup S
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (le_csSup hSbdd ⟨(0, 0), rfl⟩)
  have hle_M : ∀ m : ℕ, ∀ y : X, ‖H m (barH m y) - y‖ ≤ M :=
    fun m y ↦ le_csSup hSbdd ⟨(m, y), rfl⟩
  let Ksum : ℝ := (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k)
  have hpoint : ∀ m : ℕ, ∀ y : X, ‖H m (barH m y) - y‖ ≤ Ksum * M := by
    intro m y
    let ψ₁ : ℕ → ℕ → X → X := fun l k z ↦
      Dynamics.discreteEvolEquiv A l k (barH k z) +
        h_fp l (Dynamics.discreteEvolEquiv A l k (barH k z))
    have hψ₁_eq : ∀ l k : ℕ, ∀ z : X, ψ₁ l k z = H l (barH l (φF l k z)) := by
      intro l k z
      dsimp only [ψ₁, H, barH]
      rw [← hbarH_evol l k z]
    have hdiff : H m (barH m y) - y =
        greenTotal A Ks Ku P f ψ₁ m y - greenTotal A Ks Ku P f φF m y := by
      dsimp only [H, barH]
      rw [hh_eq m (y - greenTotal A Ks Ku P f φF m y)]
      change (y - greenTotal A Ks Ku P f φF m y +
          greenTotal A Ks Ku P f ψ₁ m y) - y =
        greenTotal A Ks Ku P f ψ₁ m y - greenTotal A Ks Ku P f φF m y
      abel
    rw [hdiff]
    refine greenTotal_sub_norm_le hmulti hstand hf_bound hf_lip hM_nonneg ?_ m y
    intro l k z
    rw [hψ₁_eq]
    exact hle_M l (φF l k z)
  have hM_le : M ≤ Ksum * M := by
    refine csSup_le hSne ?_
    rintro _ ⟨⟨m, y⟩, rfl⟩
    exact hpoint m y
  have hM_zero : M ≤ 0 := by
    have hcontr' : Ksum < 1 := hcontr
    nlinarith
  have hnorm0 : ‖H n (barH n x) - x‖ ≤ 0 := (hle_M n x).trans hM_zero
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)

/-- Discrete-time multiscale linearization on a real Banach space `X`: under a multiscale
splitting `IsDiscreteMultiscale Ks Ku Kc P`, standing Green-sum assumptions
`HasDiscreteStandingAssumptions A Ks Ku P lam μ ν`, homeomorphism condition
`IsHomeomorph (A n + f n)`, projected supremum and Lipschitz bounds `ν k n` and `μ k n` along
`Ks ∪ Ku`, and contraction bound `(∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1`, there exist
continuous boundedly-deviating quasi-conjugacies `H, barH` and center defect maps `τ, barτ` into
`⨆ k ∈ Kc, range (P k (n + 1))`. When `Kc = ∅` or `P k n (f (n - 1) x) = 0` on `Kc`, `H n` and
`barH n` are mutually inverse homeomorphisms conjugating the one-step maps and two-sided evolution
cocycles of the linear and nonlinear nonautonomous systems. -/
theorem discrete_multiscale_linearization {ι : Type*}
    {A : ℕ → X ≃L[ℝ] X} {Ks Ku Kc : Finset ι} {P : ι → ℕ → X →L[ℝ] X}
    (hmulti : IsDiscreteMultiscale Ks Ku Kc P)
    {lam : ι → ℝ} {μ ν : ι → ℕ → ℝ}
    (hstand : HasDiscreteStandingAssumptions A Ks Ku P lam μ ν)
    {f : ℕ → X → X}
    (hf_homeo : ∀ n : ℕ, IsHomeomorph (fun x ↦ A n x + f n x))
    (hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P k n (f (n - 1) x)‖ ≤ ν k n)
    (hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖P k n (f (n - 1) x) - P k n (f (n - 1) y)‖ ≤ μ k n * ‖x - y‖)
    (hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1) :
    ∃ (H barH τ barτ : ℕ → X → X),
      (∀ n : ℕ, Continuous (H n)) ∧
      (∀ n : ℕ, Continuous (τ n)) ∧
      (∀ n : ℕ, ∀ x : X, τ n x ∈ ⨆ k ∈ Kc, LinearMap.range (P k (n + 1) : X →ₗ[ℝ] X)) ∧
      (∀ n : ℕ, ∀ x : X, H (n + 1) (A n x) = A n (H n x) + f n (H n x) + τ n (H n x)) ∧
      (∃ C : ℝ, ∀ n : ℕ, ∀ x : X, ‖H n x - x‖ ≤ C) ∧
      (∀ n : ℕ, ∀ x : X, τ n x = -∑ k ∈ Kc, P k (n + 1) (f n x)) ∧
      (∀ n : ℕ, Continuous (barH n)) ∧
      (∀ n : ℕ, Continuous (barτ n)) ∧
      (∀ n : ℕ, ∀ x : X, barτ n x ∈ ⨆ k ∈ Kc, LinearMap.range (P k (n + 1) : X →ₗ[ℝ] X)) ∧
      (∀ n : ℕ, ∀ x : X, barH (n + 1) (A n x + f n x) = A n (barH n x) + barτ n x) ∧
      (∃ C : ℝ, ∀ n : ℕ, ∀ x : X, ‖barH n x - x‖ ≤ C) ∧
      (∀ n : ℕ, ∀ x : X, barτ n x = -τ n x) ∧
      ((Kc = ∅ ∨ ∀ k ∈ Kc, ∀ n : ℕ, 1 ≤ n → ∀ x : X, P k n (f (n - 1) x) = 0) →
        (∀ n : ℕ, IsHomeomorph (H n)) ∧
        (∀ n : ℕ, IsHomeomorph (barH n)) ∧
        (∀ n : ℕ, ∀ x : X, H n (barH n x) = x) ∧
        (∀ n : ℕ, ∀ x : X, barH n (H n x) = x) ∧
        (∀ n : ℕ, ∀ x : X, H (n + 1) (A n x) = A n (H n x) + f n (H n x)) ∧
        (∀ n : ℕ, ∀ x : X, barH (n + 1) (A n x + f n x) = A n (barH n x)) ∧
        (∀ m n : ℕ, ∀ x : X,
          H m (Dynamics.discreteEvolEquiv A m n x) =
            homeomorphCocycle (fun k y ↦ A k y + f k y) hf_homeo m n (H n x)) ∧
        (∀ m n : ℕ, ∀ x : X,
          barH m (homeomorphCocycle (fun k y ↦ A k y + f k y) hf_homeo m n x) =
            Dynamics.discreteEvolEquiv A m n (barH n x))) := by
  have hf_cont : ∀ n : ℕ, Continuous (f n) := by
    intro n
    have hEq : f n = fun x ↦ (A n x + f n x) - A n x := by ext x; abel
    rw [hEq]
    exact (hf_homeo n).continuous.sub (A n).continuous
  obtain ⟨h_fp, C₀, hh_cont, hC₀, hh_eq⟩ :=
    exists_fixed_greenTotal hmulti hstand hf_cont hf_bound hf_lip hcontr
  let φ_fp : ℕ → ℕ → X → X := fun m n x ↦
    Dynamics.discreteEvolEquiv A m n x + h_fp m (Dynamics.discreteEvolEquiv A m n x)
  let F : ℕ → X → X := fun n x ↦ A n x + f n x
  let φF : ℕ → ℕ → X → X := fun m n x ↦ homeomorphCocycle F hf_homeo m n x
  have hφF_cont : ∀ m n : ℕ, Continuous (φF m n) := fun m n ↦
    (homeomorphCocycle F hf_homeo m n).continuous
  let H : ℕ → X → X := fun n x ↦ x + h_fp n x
  let barH : ℕ → X → X := fun n x ↦ x - greenTotal A Ks Ku P f φF n x
  let τ : ℕ → X → X := fun n x ↦ -∑ k ∈ Kc, P k (n + 1) (f n x)
  let barτ : ℕ → X → X := fun n x ↦ ∑ k ∈ Kc, P k (n + 1) (f n x)
  have hH_cont : ∀ n : ℕ, Continuous (H n) := fun n ↦ continuous_id.add (hh_cont n)
  have hbarH_cont : ∀ n : ℕ, Continuous (barH n) := fun n ↦
    continuous_id.sub (continuous_greenTotal hmulti hstand hf_cont hf_bound hφF_cont n)
  have hbarτ_cont : ∀ n : ℕ, Continuous (barτ n) := fun n ↦
    continuous_finsetSum _ fun k _ ↦ (P k (n + 1)).continuous.comp (hf_cont n)
  have hτ_cont : ∀ n : ℕ, Continuous (τ n) := fun n ↦ (hbarτ_cont n).neg
  have hbarτ_mem : ∀ n : ℕ, ∀ x : X,
      barτ n x ∈ ⨆ k ∈ Kc, LinearMap.range (P k (n + 1) : X →ₗ[ℝ] X) := fun n x ↦
    Submodule.sum_mem _ fun k hk ↦ (le_iSup₂ (f := fun k (_ : k ∈ Kc) ↦
      LinearMap.range (P k (n + 1) : X →ₗ[ℝ] X)) k hk) ⟨f n x, rfl⟩
  have hτ_mem : ∀ n : ℕ, ∀ x : X,
      τ n x ∈ ⨆ k ∈ Kc, LinearMap.range (P k (n + 1) : X →ₗ[ℝ] X) := fun n x ↦
    Submodule.neg_mem _ (hbarτ_mem n x)
  have hH_conj : ∀ n : ℕ, ∀ x : X,
      H (n + 1) (A n x) = A n (H n x) + f n (H n x) + τ n (H n x) := by
    intro n x
    have hstep : ∀ m k : ℕ, ∀ y : X, φ_fp m (k + 1) (A k y) = φ_fp m k y := by
      intro m k y
      dsimp only [φ_fp]
      rw [discreteEvolEquiv_succ_right_apply]
    have hdiag : φ_fp n n x = H n x := by simp [φ_fp, H]
    have hrec := greenTotal_succ_apply hmulti hstand hf_bound hstep n x
    dsimp only [H, τ]
    rw [hh_eq (n + 1) (A n x), hrec, hdiag, ← hh_eq n x, map_add]
    abel
  have hbarH_conj : ∀ n : ℕ, ∀ x : X,
      barH (n + 1) (A n x + f n x) = A n (barH n x) + barτ n x := by
    intro n x
    have hstep : ∀ m k : ℕ, ∀ y : X, φF m (k + 1) (F k y) = φF m k y :=
      fun m k y ↦ homeomorphCocycle_succ_right_apply F hf_homeo m k y
    have hdiag : φF n n x = x := by simp [φF]
    have hrec := greenTotal_succ_apply hmulti hstand hf_bound hstep n x
    dsimp only [barH, barτ, F] at hrec ⊢
    rw [hrec, hdiag, map_sub]
    abel
  refine ⟨H, barH, τ, barτ, hH_cont, hτ_cont, hτ_mem, hH_conj, ?_, fun _ _ ↦ rfl,
    hbarH_cont, hbarτ_cont, hbarτ_mem, hbarH_conj, ?_, fun _ _ ↦ by dsimp [barτ, τ]; rw [neg_neg],
    ?_⟩
  · refine ⟨C₀, fun n x ↦ ?_⟩
    dsimp only [H]
    rw [add_sub_cancel_left, hh_eq]
    exact hC₀ φ_fp n x
  · refine ⟨C₀, fun n x ↦ ?_⟩
    dsimp only [barH]
    rw [sub_sub_cancel_left, norm_neg]
    exact hC₀ φF n x
  · intro hKc
    have hτ_zero : ∀ n : ℕ, ∀ x : X, τ n x = 0 := by
      intro n x
      dsimp only [τ]
      rcases hKc with rfl | hzero
      · simp
      · rw [Finset.sum_eq_zero fun k hk ↦ by simpa using hzero k hk (n + 1) (by omega) x, neg_zero]
    have hbarτ_zero : ∀ n : ℕ, ∀ x : X, barτ n x = 0 := by
      intro n x
      have := hτ_zero n x
      dsimp only [barτ, τ] at this ⊢
      rwa [neg_eq_zero] at this
    have hH_exact : ∀ n : ℕ, ∀ x : X, H (n + 1) (A n x) = F n (H n x) := fun n x ↦ by
      rw [hH_conj, hτ_zero, add_zero]
    have hbarH_exact : ∀ n : ℕ, ∀ x : X, barH (n + 1) (F n x) = A n (barH n x) := fun n x ↦ by
      dsimp only [F]; rw [hbarH_conj, hbarτ_zero, add_zero]
    have hH_evol : ∀ m n : ℕ, ∀ x : X,
        H m (Dynamics.discreteEvolEquiv A m n x) = φF m n (H n x) :=
      cocycle_intertwine (fun _ _ ↦ by simp) (fun _ _ ↦ by simp [φF])
        (discreteEvolEquiv_succ_left_apply A) (homeomorphCocycle_succ_left_apply F hf_homeo)
        (discreteEvolEquiv_comp_apply A) (homeomorphCocycle_comp_apply F hf_homeo) hH_exact
    have hbarH_evol : ∀ m n : ℕ, ∀ x : X,
        barH m (φF m n x) = Dynamics.discreteEvolEquiv A m n (barH n x) :=
      cocycle_intertwine (fun _ _ ↦ by simp [φF]) (fun _ _ ↦ by simp)
        (homeomorphCocycle_succ_left_apply F hf_homeo) (discreteEvolEquiv_succ_left_apply A)
        (homeomorphCocycle_comp_apply F hf_homeo) (discreteEvolEquiv_comp_apply A) hbarH_exact
    have hbarH_H : ∀ n : ℕ, ∀ x : X, barH n (H n x) = x := by
      intro n x
      have hφ_eq : (fun m k y ↦ φF m k (H k y)) = φ_fp := by
        ext m k y
        exact (hH_evol m k y).symm
      dsimp only [barH]
      change H n x - greenTotal A Ks Ku P f (fun m k y ↦ φF m k (H k y)) n x = x
      rw [hφ_eq, ← hh_eq]
      dsimp only [H]
      abel
    have hH_barH : ∀ n : ℕ, ∀ x : X, H n (barH n x) = x :=
      right_inv_of_greenTotal_fixed hmulti hstand hf_bound hf_lip hcontr hC₀ hh_eq hbarH_evol
    let hequiv : ∀ n : ℕ, X ≃ₜ X := fun n ↦
      { toFun := H n
        invFun := barH n
        left_inv := hbarH_H n
        right_inv := hH_barH n
        continuous_toFun := hH_cont n
        continuous_invFun := hbarH_cont n }
    exact ⟨fun n ↦ (hequiv n).isHomeomorph, fun n ↦ (hequiv n).symm.isHomeomorph,
      hH_barH, hbarH_H, hH_exact, hbarH_exact, hH_evol, hbarH_evol⟩

/-- Palmer's discrete-time linearization theorem on a real Banach space `X`, derived as the
two-direction (`Ks = {true}`, `Ku = {false}`, `Kc = ∅`) exponential-dichotomy specialization of
`discrete_multiscale_linearization`: complementary projections `P n + Q n = id` with exponential
decay rate `α > 0` and constant `D > 0`, homeomorphic `A n + f n`, uniform bounds `ν₀ > 0` and
Lipschitz constant `μ₀ > 0` along `P` and `Q`, and `μ₀ * (D * (1 + exp (-α)) / (1 - exp (-α))) < 1`
yield mutually inverse boundedly-deviating homeomorphisms `H n` and `barH n` conjugating the
one-step maps and two-sided evolution cocycles of the linear and nonlinear systems. -/
theorem palmer_discrete_linearization
    {A : ℕ → X ≃L[ℝ] X} {P Q : ℕ → X →L[ℝ] X}
    (hPQ_sum : ∀ n : ℕ, P n + Q n = ContinuousLinearMap.id ℝ X)
    (hPQ : ∀ n : ℕ, (P n).comp (Q n) = 0)
    (hQP : ∀ n : ℕ, (Q n).comp (P n) = 0)
    {D α : ℝ} (hD : 0 < D) (hα : 0 < α)
    (hdich_s : ∀ m n : ℕ, n ≤ m →
      ‖(Dynamics.discreteEvolEquiv A m n : X →L[ℝ] X).comp (P n)‖ ≤
        D * Real.exp (-α * ((m : ℝ) - n)))
    (hdich_u : ∀ m n : ℕ, m ≤ n →
      ‖(Dynamics.discreteEvolEquiv A m n : X →L[ℝ] X).comp (Q n)‖ ≤
        D * Real.exp (-α * ((n : ℝ) - m)))
    {f : ℕ → X → X}
    (hf_homeo : ∀ n : ℕ, IsHomeomorph (fun x ↦ A n x + f n x))
    {ν₀ μ₀ : ℝ} (hν₀ : 0 < ν₀) (hμ₀ : 0 < μ₀)
    (hf_bound_P : ∀ n : ℕ, 1 ≤ n → ∀ x : X, ‖P n (f (n - 1) x)‖ ≤ ν₀)
    (hf_bound_Q : ∀ n : ℕ, 1 ≤ n → ∀ x : X, ‖Q n (f (n - 1) x)‖ ≤ ν₀)
    (hf_lip_P : ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖P n (f (n - 1) x) - P n (f (n - 1) y)‖ ≤ μ₀ * ‖x - y‖)
    (hf_lip_Q : ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖Q n (f (n - 1) x) - Q n (f (n - 1) y)‖ ≤ μ₀ * ‖x - y‖)
    (hsmall : μ₀ * (D * (1 + Real.exp (-α)) / (1 - Real.exp (-α))) < 1) :
    ∃ H barH : ℕ → X → X,
      (∀ n : ℕ, IsHomeomorph (H n)) ∧
      (∀ n : ℕ, IsHomeomorph (barH n)) ∧
      (∃ C : ℝ, ∀ n : ℕ, ∀ x : X, ‖H n x - x‖ ≤ C) ∧
      (∃ C : ℝ, ∀ n : ℕ, ∀ x : X, ‖barH n x - x‖ ≤ C) ∧
      (∀ n : ℕ, ∀ x : X, H n (barH n x) = x) ∧
      (∀ n : ℕ, ∀ x : X, barH n (H n x) = x) ∧
      (∀ n : ℕ, ∀ x : X, H (n + 1) (A n x) = A n (H n x) + f n (H n x)) ∧
      (∀ n : ℕ, ∀ x : X, barH (n + 1) (A n x + f n x) = A n (barH n x)) ∧
      (∀ m n : ℕ, ∀ x : X,
        H m (Dynamics.discreteEvolEquiv A m n x) =
          homeomorphCocycle (fun k y ↦ A k y + f k y) hf_homeo m n (H n x)) ∧
      (∀ m n : ℕ, ∀ x : X,
        barH m (homeomorphCocycle (fun k y ↦ A k y + f k y) hf_homeo m n x) =
          Dynamics.discreteEvolEquiv A m n (barH n x)) := by
  let Ks : Finset Bool := {true}
  let Ku : Finset Bool := {false}
  let Kc : Finset Bool := ∅
  let P_fam : Bool → ℕ → X →L[ℝ] X := fun b n ↦ if b then P n else Q n
  let r : ℝ := Real.exp (-α)
  let lam : Bool → ℝ := fun b ↦
    if b then μ₀ * (D / (1 - r)) else μ₀ * (D * r / (1 - r))
  have hmulti : IsDiscreteMultiscale Ks Ku Kc P_fam := by
    refine ⟨by simp [Ks, Ku], by simp [Kc], by simp [Kc], fun n ↦ ?_, ?_⟩
    · simpa [Ks, Ku, Kc, P_fam] using hPQ_sum n
    · intro n k _ l _ hkl
      cases k <;> cases l
      · exact absurd rfl hkl
      · simpa [P_fam] using hQP n
      · simpa [P_fam] using hPQ n
      · exact absurd rfl hkl
  have hstand := palmer_standing_assumptions hD hα hdich_s hdich_u hν₀ hμ₀
  have hf_bound : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x : X,
      ‖P_fam k n (f (n - 1) x)‖ ≤ ν₀ := by
    intro k _ n hn x
    cases k
    · exact hf_bound_Q n hn x
    · exact hf_bound_P n hn x
  have hf_lip : ∀ k, k ∈ Ks ∨ k ∈ Ku → ∀ n : ℕ, 1 ≤ n → ∀ x y : X,
      ‖P_fam k n (f (n - 1) x) - P_fam k n (f (n - 1) y)‖ ≤ μ₀ * ‖x - y‖ := by
    intro k _ n hn x y
    cases k
    · exact hf_lip_Q n hn x y
    · exact hf_lip_P n hn x y
  have hcontr : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) < 1 := by
    have hEq : (∑ k ∈ Ks, lam k) + (∑ k ∈ Ku, lam k) =
        μ₀ * (D * (1 + r) / (1 - r)) := by
      simp only [Ks, Ku, Finset.sum_singleton, lam, ↓reduceIte, Bool.false_eq_true]
      ring
    rwa [hEq]
  obtain ⟨H, barH, -, -, -, -, -, -, hH_bdd, -, -, -, -, -, hbarH_bdd, -, hfull⟩ :=
    discrete_multiscale_linearization hmulti hstand hf_homeo hf_bound hf_lip hcontr
  obtain ⟨hH_homeo, hbarH_homeo, hH_barH, hbarH_H, hH_conj, hbarH_conj, hH_evol, hbarH_evol⟩ :=
    hfull (Or.inl rfl)
  exact ⟨H, barH, hH_homeo, hbarH_homeo, hH_bdd, hbarH_bdd, hH_barH, hbarH_H,
    hH_conj, hbarH_conj, hH_evol, hbarH_evol⟩

end Linearization

end Papers.arxiv_2203_03694
