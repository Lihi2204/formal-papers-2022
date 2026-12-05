module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Algebra of Linear Partial Differential Operators with Holomorphic Coefficients

This module constructs, under standard Lean axioms, multi-index iterated complex partial
derivatives `iterPartialDeriv` on `Fin n → ℂ` and the non-commutative `ℂ`-algebra
`HolomorphicPDO n U` of linear partial differential operators with coefficients holomorphic on an
open domain in `ℂⁿ`, together with operator order in `WithBot ℕ`, faithful action on holomorphic
functions, the constant-coefficient polynomial symbol embedding `constCoeffPDO`, and the algebraic
Laplacian `laplacianPDO`.

## Main declarations

* `partialDeriv_congr_of_isOpen`, `analyticOnNhd_partialDeriv`, `partialDeriv_comm_of_isOpen`,
  `partialDeriv_mul_of_isOpen`: local calculus of `TauCeti.partialDeriv` on open subsets of
  `Fin n → ℂ`.
* `iterPartialDeriv`, `analyticOnNhd_iterPartialDeriv`, `partialDeriv_iterPartialDeriv_of_isOpen`,
  `iterPartialDeriv_iterPartialDeriv_of_isOpen`, `iterPartialDeriv_exp_bilinPair`,
  `iterPartialDeriv_centeredMonomial`: multi-index partial derivatives $\partial_x^\alpha$,
  commutativity, action on exponential plane waves $e^{\langle z, x \rangle}$, and diagonal
  evaluation on centered monomials $\prod_i (x_i - x_{0,i})^{\beta_i}$.
* `HolomorphicPDO`, `HolomorphicPDO.apply`, `HolomorphicPDO.ext_of_apply_eq`,
  `HolomorphicPDO.order`: `ℂ`-algebra of holomorphic partial differential operators on `U`,
  faithfulness of operator evaluation, and operator order in `WithBot ℕ`.
* `potentialPDO`, `partialDerivPDO`, `constCoeffPDO`, `laplacianPDO`, `constCoeffPDO_normSq`:
  zeroth-order multiplication operators, coordinate derivations $\partial_{x_i}$, constant-symbol
  embedding $p \mapsto p(\partial_x)$, and identity $\mathbf{z}^2(\partial_x) = \Delta$.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Section 2 differential operators and generalised Calogero–Moser–Sutherland operator
  (lines 369–378, 512–523): `HolomorphicPDO`, `HolomorphicPDO.order`, `constCoeffPDO`,
  `laplacianPDO`, `constCoeffPDO_normSq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 1. Local Calculus of Complex Partial Derivatives on Open Sets -/

section LocalPartialDeriv

/-- `TauCeti.partialDeriv` depends only on the germ of `f` at `x`. -/
theorem partialDeriv_congr_nhds {n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : f =ᶠ[𝓝 x] g) : TauCeti.partialDeriv i f x = TauCeti.partialDeriv i g x := by
  simp only [TauCeti.partialDeriv_apply, h.fderiv_eq]

/-- `TauCeti.partialDeriv` agrees on an open set `U` whenever `f` and `g` agree on `U`. -/
theorem partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) (i : Fin n)
    {f g : (Fin n → ℂ) → ℂ} (hfg : EqOn f g U) {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv i f x = TauCeti.partialDeriv i g x :=
  partialDeriv_congr_nhds i (Filter.eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦ hfg hy)

private lemma differentiableOn_fderiv_of_analyticOnNhd {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    DifferentiableOn ℂ (fderiv ℂ f) U :=
  (((hf.contDiffOn_of_completeSpace (n := 2)).fderiv_of_isOpen hU (m := 1)
    (by norm_num)).differentiableOn one_ne_zero)

/-- A partial derivative of a complex-analytic function on an open set `U` is complex-analytic on
`U`. -/
theorem analyticOnNhd_partialDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (i : Fin n) :
    AnalyticOnNhd ℂ (TauCeti.partialDeriv i f) U := by
  rw [TauCeti.partialDeriv_def i f]
  exact ((differentiableOn_fderiv_of_analyticOnNhd hU hf).clm_apply
    (differentiableOn_const (Pi.single i 1))).analyticOnNhd_of_finiteDimensional hU

/-- Complex partial derivatives commute on any open domain of analyticity. -/
theorem partialDeriv_comm_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (i j : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv i (TauCeti.partialDeriv j f) x =
      TauCeti.partialDeriv j (TauCeti.partialDeriv i f) x := by
  have hfd := (differentiableOn_fderiv_of_analyticOnNhd hU hf).differentiableAt (hU.mem_nhds hx)
  have key (k l : Fin n) : TauCeti.partialDeriv k (TauCeti.partialDeriv l f) x =
      fderiv ℂ (fderiv ℂ f) x (Pi.single k 1) (Pi.single l 1) := by
    rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_def l f,
      fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact ((hf.contDiffOn_of_completeSpace (n := 2)).contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt
    (by simp) _ _

/-- Additivity of `TauCeti.partialDeriv` on an open set of analyticity. -/
theorem partialDeriv_add_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)}
    {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv i (fun y ↦ f y + g y) x =
      TauCeti.partialDeriv i f x + TauCeti.partialDeriv i g x := by
  rw [TauCeti.partialDeriv_apply, show (fun y ↦ f y + g y) = f + g from rfl,
    fderiv_add (hf x hx).differentiableAt (hg x hx).differentiableAt]
  simp [TauCeti.partialDeriv_apply]

/-- Finite-sum linearity of `TauCeti.partialDeriv` on an open set of analyticity. -/
theorem partialDeriv_sum_of_isOpen {n : ℕ} {ι : Type*} (s : Finset ι) {U : Set (Fin n → ℂ)}
    {f : ι → (Fin n → ℂ) → ℂ} (hf : ∀ a ∈ s, AnalyticOnNhd ℂ (f a) U)
    (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv i (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, TauCeti.partialDeriv i (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Fin n → ℂ ↦ (0 : ℂ)) = 0 from rfl]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hsum : AnalyticOnNhd ℂ (fun y ↦ ∑ b ∈ s, f b y) U := fun y hy ↦
      Finset.analyticAt_fun_sum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb) y hy
    rw [partialDeriv_add_of_isOpen (hf a (Finset.mem_insert_self a s)) hsum i hx,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

/-- Product rule for `TauCeti.partialDeriv` on an open set of analyticity. -/
theorem partialDeriv_mul_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)}
    {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (i : Fin n) {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv i (fun y ↦ f y * g y) x =
      TauCeti.partialDeriv i f x * g x + f x * TauCeti.partialDeriv i g x := by
  have hm := ((hf x hx).differentiableAt.hasFDerivAt.mul
    (hg x hx).differentiableAt.hasFDerivAt).fderiv
  rw [TauCeti.partialDeriv_apply, show (fun y ↦ f y * g y) = f * g from rfl, hm]
  simp only [add_apply, smul_apply, smul_eq_mul, TauCeti.partialDeriv_apply]; ring

end LocalPartialDeriv

/-! ### 2. Multi-Index Iterated Partial Derivatives -/

section IterPartialDeriv

/-- Coordinate-list iterated partial derivative helper used to define `iterPartialDeriv`. -/
noncomputable def foldPartialDeriv {n : ℕ} (α : Fin n → ℕ) :
    List (Fin n) → ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ
  | [], f => f
  | i :: l, f => (TauCeti.partialDeriv i)^[α i] (foldPartialDeriv α l f)

/-- Multi-index partial derivative $\partial_x^\alpha f = \partial_{x_0}^{\alpha_0} \cdots
\partial_{x_{n-1}}^{\alpha_{n-1}} f$ on `Fin n → ℂ`. -/
noncomputable def iterPartialDeriv {n : ℕ} (α : Fin n →₀ ℕ) (f : (Fin n → ℂ) → ℂ) :
    (Fin n → ℂ) → ℂ :=
  foldPartialDeriv α (List.finRange n) f

/-- Definitional expansion of `iterPartialDeriv` in terms of coordinate iterates. -/
theorem iterPartialDeriv_def {n : ℕ} (α : Fin n →₀ ℕ) (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv α f =
      (List.finRange n).foldr (fun i g ↦ (TauCeti.partialDeriv i)^[α i] g) f := by
  have h : ∀ l : List (Fin n),
      foldPartialDeriv α l f = l.foldr (fun i g ↦ (TauCeti.partialDeriv i)^[α i] g) f := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih => simp [foldPartialDeriv, ih]
  exact h (List.finRange n)

@[simp]
theorem iterPartialDeriv_zero {n : ℕ} (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv 0 f = f := by
  have h : ∀ l : List (Fin n), foldPartialDeriv 0 l f = f := fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ l ih => simp [foldPartialDeriv, ih]
  rw [iterPartialDeriv, show (⇑(0 : Fin n →₀ ℕ) : Fin n → ℕ) = 0 from rfl, h]

@[simp]
theorem iterPartialDeriv_single_one {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv (Finsupp.single i 1) f = TauCeti.partialDeriv i f := by
  have h : ∀ l : List (Fin n), l.Nodup →
      foldPartialDeriv (Finsupp.single i 1) l f =
        if i ∈ l then TauCeti.partialDeriv i f else f := by
    intro l hl; induction l with
    | nil => simp [foldPartialDeriv]
    | cons j l ih =>
      obtain ⟨hj_not, hl_nd⟩ := List.nodup_cons.mp hl
      simp only [foldPartialDeriv, List.mem_cons, ih hl_nd]
      by_cases hij : i = j
      · subst hij; simp [hj_not]
      · simp [hij]
  rw [iterPartialDeriv]
  simpa [List.mem_finRange] using h (List.finRange n) (List.nodup_finRange n)

private lemma iterate_partialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (i : Fin n) (k : ℕ) {f g : (Fin n → ℂ) → ℂ} (hfg : EqOn f g U) :
    EqOn ((TauCeti.partialDeriv i)^[k] f) ((TauCeti.partialDeriv i)^[k] g) U := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro x hx; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact partialDeriv_congr_of_isOpen hU i ih hx

private lemma analyticOnNhd_iterate_partialDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (i : Fin n) (k : ℕ) {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((TauCeti.partialDeriv i)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact analyticOnNhd_partialDeriv hU ih i

private lemma iterate_partialDeriv_comm_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (i j : Fin n) (k : ℕ) :
    EqOn (TauCeti.partialDeriv j ((TauCeti.partialDeriv i)^[k] f))
      ((TauCeti.partialDeriv i)^[k] (TauCeti.partialDeriv j f)) U := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      partialDeriv_comm_of_isOpen hU (analyticOnNhd_iterate_partialDeriv hU i k hf) j i hx]
    exact partialDeriv_congr_of_isOpen hU i ih hx

/-- `iterPartialDeriv α` depends only on values on an open set `U`. -/
theorem iterPartialDeriv_congr_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (α : Fin n →₀ ℕ) {f g : (Fin n → ℂ) → ℂ} (hfg : EqOn f g U) {x : Fin n → ℂ} (hx : x ∈ U) :
    iterPartialDeriv α f x = iterPartialDeriv α g x := by
  have h : ∀ l : List (Fin n), EqOn (foldPartialDeriv α l f) (foldPartialDeriv α l g) U := by
    intro l; induction l with
    | nil => exact hfg
    | cons i l ih => exact iterate_partialDeriv_congr_of_isOpen hU i (α i) ih
  exact h (List.finRange n) hx

/-- `iterPartialDeriv α` preserves complex-analyticity on open sets. -/
theorem analyticOnNhd_iterPartialDeriv {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (α : Fin n →₀ ℕ) {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (iterPartialDeriv α f) U := by
  have h : ∀ l : List (Fin n), AnalyticOnNhd ℂ (foldPartialDeriv α l f) U := by
    intro l; induction l with
    | nil => exact hf
    | cons i l ih => exact analyticOnNhd_iterate_partialDeriv hU i (α i) ih
  exact h (List.finRange n)

@[simp]
theorem iterPartialDeriv_zero_fun {n : ℕ} (α : Fin n →₀ ℕ) :
    iterPartialDeriv α (0 : (Fin n → ℂ) → ℂ) = 0 := by
  have h : ∀ l : List (Fin n), foldPartialDeriv α l (0 : (Fin n → ℂ) → ℂ) = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [foldPartialDeriv, ih]
      have hk : ∀ k : ℕ, (TauCeti.partialDeriv i)^[k] (0 : (Fin n → ℂ) → ℂ) = 0 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, TauCeti.partialDeriv_zero_fun]
      exact hk (α i)
  exact h (List.finRange n)

@[simp]
theorem iterPartialDeriv_const_smul {n : ℕ} (α : Fin n →₀ ℕ) (c : ℂ) (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv α (c • f) = c • iterPartialDeriv α f := by
  have h : ∀ l : List (Fin n), foldPartialDeriv α l (c • f) = c • foldPartialDeriv α l f := by
    intro l; induction l with
    | nil => rfl
    | cons i l ih => simp [foldPartialDeriv, ih, TauCeti.iterate_partialDeriv_const_smul]
  exact h (List.finRange n)

@[simp]
theorem iterPartialDeriv_const_mul {n : ℕ} (α : Fin n →₀ ℕ) (c : ℂ) (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv α (fun y ↦ c * f y) = fun y ↦ c * iterPartialDeriv α f y := by
  simpa [Pi.smul_def] using iterPartialDeriv_const_smul α c f

/-- Additivity of `iterPartialDeriv α` on open domains of analyticity. -/
theorem iterPartialDeriv_add_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (α : Fin n →₀ ℕ) {f g : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U) {x : Fin n → ℂ} (hx : x ∈ U) :
    iterPartialDeriv α (fun y ↦ f y + g y) x =
      iterPartialDeriv α f x + iterPartialDeriv α g x := by
  have hit : ∀ (i : Fin n) (k : ℕ) {u v : (Fin n → ℂ) → ℂ},
      AnalyticOnNhd ℂ u U → AnalyticOnNhd ℂ v U →
        EqOn ((TauCeti.partialDeriv i)^[k] (fun y ↦ u y + v y))
          (fun y ↦ (TauCeti.partialDeriv i)^[k] u y + (TauCeti.partialDeriv i)^[k] v y) U := by
    intro i k u v hu hv; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro y hy; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', partialDeriv_congr_of_isOpen hU i ih hy,
        partialDeriv_add_of_isOpen (analyticOnNhd_iterate_partialDeriv hU i k hu)
          (analyticOnNhd_iterate_partialDeriv hU i k hv) i hy]
  have h : ∀ l : List (Fin n), EqOn (foldPartialDeriv α l (fun y ↦ f y + g y))
      (fun y ↦ foldPartialDeriv α l f y + foldPartialDeriv α l g y) U := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i l ih =>
      have hal : ∀ h : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ h U →
          AnalyticOnNhd ℂ (foldPartialDeriv α l h) U := fun h hh ↦ by
        clear ih; induction l with
        | nil => exact hh
        | cons j l ihl => exact analyticOnNhd_iterate_partialDeriv hU j (α j) ihl
      intro y hy
      rw [foldPartialDeriv, iterate_partialDeriv_congr_of_isOpen hU i (α i) ih hy,
        hit i (α i) (hal f hf) (hal g hg) hy]; rfl
  exact h (List.finRange n) hx

/-- Finite-sum linearity of `iterPartialDeriv α` on open domains of analyticity. -/
theorem iterPartialDeriv_sum_of_isOpen {n : ℕ} {ι : Type*} (s : Finset ι) {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (α : Fin n →₀ ℕ) {f : ι → (Fin n → ℂ) → ℂ}
    (hf : ∀ a ∈ s, AnalyticOnNhd ℂ (f a) U) {x : Fin n → ℂ} (hx : x ∈ U) :
    iterPartialDeriv α (fun y ↦ ∑ a ∈ s, f a y) x =
      ∑ a ∈ s, iterPartialDeriv α (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Fin n → ℂ ↦ (0 : ℂ)) = 0 from rfl]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hsum : AnalyticOnNhd ℂ (fun y ↦ ∑ b ∈ s, f b y) U := fun y hy ↦
      Finset.analyticAt_fun_sum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb) y hy
    rw [iterPartialDeriv_add_of_isOpen hU α (hf a (Finset.mem_insert_self a s)) hsum hx,
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

private lemma foldPartialDeriv_congr_coeff {n : ℕ} {α β : Fin n → ℕ} {l : List (Fin n)}
    (h : ∀ i ∈ l, α i = β i) (f : (Fin n → ℂ) → ℂ) :
    foldPartialDeriv α l f = foldPartialDeriv β l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [foldPartialDeriv, h i List.mem_cons_self,
      ih fun j hj ↦ h j (List.mem_cons_of_mem i hj)]

/-- Applying `TauCeti.partialDeriv j` to `iterPartialDeriv α f` on an open domain `U` increments
the `j`-th multi-index entry by `1`. -/
theorem partialDeriv_iterPartialDeriv_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (j : Fin n) (α : Fin n →₀ ℕ)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    TauCeti.partialDeriv j (iterPartialDeriv α f) x =
      iterPartialDeriv (α + Finsupp.single j 1) f x := by
  let α' : Fin n →₀ ℕ := α + Finsupp.single j 1
  have hal : ∀ l : List (Fin n), AnalyticOnNhd ℂ (foldPartialDeriv α l f) U := fun l ↦ by
    induction l with
    | nil => exact hf
    | cons i l ih => exact analyticOnNhd_iterate_partialDeriv hU i (α i) ih
  have h : ∀ l : List (Fin n), l.Nodup → j ∈ l →
      EqOn (TauCeti.partialDeriv j (foldPartialDeriv α l f))
        (foldPartialDeriv α' l f) U := by
    intro l hl hjl; induction l with
    | nil => cases hjl
    | cons i l ih =>
      obtain ⟨hi_not, hl_nd⟩ := List.nodup_cons.mp hl
      rcases List.mem_cons.mp hjl with rfl | hmem
      · intro y _
        have heq := foldPartialDeriv_congr_coeff (α := α) (β := ⇑α')
          (l := l) (fun k hk ↦ by
            have hkj : k ≠ j := fun h0 ↦ hi_not (h0 ▸ hk)
            simp [α', Finsupp.add_apply, Ne.symm hkj]) f
        have hidx : α' j = α j + 1 := by simp [α', Finsupp.add_apply]
        rw [foldPartialDeriv, foldPartialDeriv, hidx, ← heq, Function.iterate_succ_apply']
      · intro y hy
        have hij : j ≠ i := fun h0 ↦ hi_not (h0 ▸ hmem)
        have hidx : α' i = α i := by simp [α', Finsupp.add_apply, hij]
        rw [foldPartialDeriv, foldPartialDeriv, hidx,
          iterate_partialDeriv_comm_of_isOpen hU (hal l) i j (α i) hy]
        exact iterate_partialDeriv_congr_of_isOpen hU i (α i) (ih hl_nd hmem) hy
  exact h (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j) hx

private noncomputable def listMultiIndex {n : ℕ} (α : Fin n →₀ ℕ) : List (Fin n) → (Fin n →₀ ℕ)
  | [] => 0
  | i :: l => listMultiIndex α l + Finsupp.single i (α i)

private lemma listMultiIndex_apply {n : ℕ} (α : Fin n →₀ ℕ) {l : List (Fin n)} (hl : l.Nodup)
    (r : Fin n) : listMultiIndex α l r = if r ∈ l then α r else 0 := by
  induction l with
  | nil => simp [listMultiIndex]
  | cons i l ih =>
    obtain ⟨hi_not, hl_nd⟩ := List.nodup_cons.mp hl
    simp only [listMultiIndex, Finsupp.add_apply, ih hl_nd, List.mem_cons]
    by_cases hri : r = i
    · subst hri; simp [hi_not]
    · simp [hri]

/-- Composing `iterPartialDeriv α` and `iterPartialDeriv β` on an open domain `U` adds the
multi-indices: `∂^α (∂^β f) = ∂^{α + β} f` on `U`. -/
theorem iterPartialDeriv_iterPartialDeriv_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f U) (α β : Fin n →₀ ℕ)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    iterPartialDeriv α (iterPartialDeriv β f) x = iterPartialDeriv (α + β) f x := by
  have hstep : ∀ (i : Fin n) (m : ℕ) (γ : Fin n →₀ ℕ),
      EqOn ((TauCeti.partialDeriv i)^[m] (iterPartialDeriv γ f))
        (iterPartialDeriv (γ + Finsupp.single i m) f) U := by
    intro i m; induction m with
    | zero => intro γ _ _; simp
    | succ m ihm =>
      intro γ y hy
      rw [Function.iterate_succ_apply', partialDeriv_congr_of_isOpen hU i (ihm γ) hy,
        partialDeriv_iterPartialDeriv_of_isOpen hU hf i (γ + Finsupp.single i m) hy,
        add_assoc, Finsupp.single_add]
  have hfold : ∀ l : List (Fin n),
      EqOn (foldPartialDeriv α l (iterPartialDeriv β f))
        (iterPartialDeriv (β + listMultiIndex α l) f) U := by
    intro l; induction l with
    | nil => intro _ _; simp [foldPartialDeriv, listMultiIndex]
    | cons i l ih =>
      intro y hy
      rw [foldPartialDeriv, iterate_partialDeriv_congr_of_isOpen hU i (α i) ih hy,
        hstep i (α i) (β + listMultiIndex α l) hy, listMultiIndex, add_assoc]
  have hfin : listMultiIndex α (List.finRange n) = α := by
    ext r; simp [listMultiIndex_apply α (List.nodup_finRange n) r, List.mem_finRange]
  rw [iterPartialDeriv, hfold (List.finRange n) hx, hfin, add_comm]

/-- Action of `iterPartialDeriv α` on an exponential plane wave `y ↦ exp⟨z, y⟩`. -/
theorem iterPartialDeriv_exp_bilinPair {n : ℕ} (z : Fin n → ℂ) (α : Fin n →₀ ℕ)
    (x : Fin n → ℂ) :
    iterPartialDeriv α (fun y ↦ Complex.exp (bilinPair z y)) x =
      MvPolynomial.eval z (MvPolynomial.monomial α 1) * Complex.exp (bilinPair z x) := by
  have hit : ∀ (i : Fin n) (k : ℕ),
      (TauCeti.partialDeriv i)^[k] (fun y ↦ Complex.exp (bilinPair z y)) =
        fun y ↦ z i ^ k * Complex.exp (bilinPair z y) := by
    intro i k; induction k with
    | zero => ext y; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, TauCeti.partialDeriv_const_mul,
        partialDeriv_exp_bilinPair]
      ext y; rw [pow_succ]; ring
  have hfold : ∀ l : List (Fin n),
      foldPartialDeriv α l (fun y ↦ Complex.exp (bilinPair z y)) =
        fun y ↦ (l.map fun i ↦ z i ^ α i).prod * Complex.exp (bilinPair z y) := by
    intro l; induction l with
    | nil => ext y; simp [foldPartialDeriv]
    | cons i l ih =>
      rw [foldPartialDeriv, ih, TauCeti.iterate_partialDeriv_const_mul, hit i (α i)]
      ext y; simp [List.prod_cons]; ring
  rw [iterPartialDeriv, hfold (List.finRange n)]
  simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_of_support_subset _
    (Finset.subset_univ _) _ (fun i _ ↦ pow_zero (z i)), Fin.prod_univ_def]

/-- Diagonal evaluation of `iterPartialDeriv α` on a centered monomial
`y ↦ ∏ i, (y i - x₀ i) ^ β i` at `x₀`. -/
theorem iterPartialDeriv_centeredMonomial {n : ℕ} (x₀ : Fin n → ℂ) (α β : Fin n →₀ ℕ) :
    iterPartialDeriv α (fun y ↦ ∏ i : Fin n, (y i - x₀ i) ^ β i) x₀ =
      if α = β then ∏ i : Fin n, ((β i).factorial : ℂ) else 0 := by
  let g₀ : Fin n → ℂ → ℂ := fun i t ↦ (t - x₀ i) ^ β i
  have hg₀ : ∀ i : Fin n, Differentiable ℂ (g₀ i) := fun i ↦
    ((differentiable_id.sub (differentiable_const (x₀ i))).pow (β i))
  have hg₀_iter : ∀ (i : Fin n) (k : ℕ), Differentiable ℂ (iteratedDeriv k (g₀ i)) := fun i k ↦ by
    have heq : iteratedDeriv k (g₀ i) =
        fun t ↦ ((β i).descFactorial k : ℂ) * (t - x₀ i) ^ (β i - k) := by
      ext t; dsimp only [g₀]
      rw [iteratedDeriv_comp_sub_const k (· ^ β i) (x₀ i)]
      dsimp only; rw [iteratedDeriv_pow]
    rw [heq]
    exact (differentiable_const _).mul
      ((differentiable_id.sub (differentiable_const (x₀ i))).pow (β i - k))
  have hfold : ∀ l : List (Fin n), l.Nodup →
      foldPartialDeriv α l (fun y ↦ ∏ i : Fin n, g₀ i (y i)) =
        fun y ↦ ∏ i : Fin n,
          (if i ∈ l then iteratedDeriv (α i) (g₀ i) else g₀ i) (y i) := by
    intro l hl; induction l with
    | nil => simp [foldPartialDeriv]
    | cons j l ih =>
      obtain ⟨hj_not, hl_nd⟩ := List.nodup_cons.mp hl
      let gl : Fin n → ℂ → ℂ :=
        fun i ↦ if i ∈ l then iteratedDeriv (α i) (g₀ i) else g₀ i
      have hgl : ∀ i : Fin n, Differentiable ℂ (gl i) := fun i ↦ by
        dsimp only [gl]
        split_ifs with hmem
        · exact hg₀_iter i (α i)
        · exact hg₀ i
      rw [foldPartialDeriv, ih hl_nd, TauCeti.iterate_partialDeriv_prod hgl j (α j)]
      ext y; refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [gl, hj_not]
      · simp [gl, hij]
  have heval : iterPartialDeriv α (fun y ↦ ∏ i : Fin n, g₀ i (y i)) x₀ =
      ∏ i : Fin n, iteratedDeriv (α i) (g₀ i) (x₀ i) := by
    rw [iterPartialDeriv, hfold (List.finRange n) (List.nodup_finRange n)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [List.mem_finRange]
  have h1D : ∀ i : Fin n, iteratedDeriv (α i) (g₀ i) (x₀ i) =
      if α i = β i then ((β i).factorial : ℂ) else 0 := fun i ↦ by
    dsimp only [g₀]
    rw [iteratedDeriv_comp_sub_const (α i) (· ^ β i) (x₀ i)]
    dsimp only
    rw [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp
  rw [heval]
  by_cases hαβ : α = β
  · subst hαβ; simp [h1D]
  · simp only [hαβ, ↓reduceIte]
    have hex : ∃ i : Fin n, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hαβ (Finsupp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h1D i₀, hi₀])

end IterPartialDeriv

/-! ### 3. The `ℂ`-Algebra of Holomorphic Partial Differential Operators -/

section HolomorphicPDOAlgebra

/-- Linear partial differential operator $\sum_\alpha c_\alpha(x) \partial_x^\alpha$ with
coefficients complex-analytic on `interior U` and normalized to `0` outside `interior U`. For any
open domain `U` (such as `cfg.regularLocus`), `interior U = U`. -/
@[ext]
structure HolomorphicPDO (n : ℕ) (U : Set (Fin n → ℂ)) where
  /-- Finitely supported family of multi-index coefficient functions. -/
  toFinsupp : (Fin n →₀ ℕ) →₀ ((Fin n → ℂ) → ℂ)
  /-- Every coefficient function is complex-analytic on `interior U`. -/
  analytic_coeff' : ∀ α : Fin n →₀ ℕ, AnalyticOnNhd ℂ (toFinsupp α) (interior U)
  /-- Outside `interior U`, every coefficient function is normalized to `0`. -/
  zero_outside' : ∀ α : Fin n →₀ ℕ, ∀ x ∉ interior U, toFinsupp α x = 0

namespace HolomorphicPDO

variable {n : ℕ} {U : Set (Fin n → ℂ)}

/-- Coefficient function $c_\alpha : \mathbb{C}^n \to \mathbb{C}$ of `L` at multi-index `α`. -/
def coeff (L : HolomorphicPDO n U) (α : Fin n →₀ ℕ) : (Fin n → ℂ) → ℂ :=
  L.toFinsupp α

/-- Definitional expansion of `HolomorphicPDO.coeff`. -/
theorem coeff_def (L : HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    L.coeff α = L.toFinsupp α := by rfl

/-- Analyticity of `L.coeff α` on `interior U`. -/
theorem analytic_coeff_interior (L : HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (L.coeff α) (interior U) :=
  L.analytic_coeff' α

/-- Analyticity of `L.coeff α` on `U` when `U` is open. -/
theorem analytic_coeff {L : HolomorphicPDO n U} (hU : IsOpen U) (α : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (L.coeff α) U := by
  simpa [coeff_def, hU.interior_eq] using L.analytic_coeff' α

/-- Vanishing of `L.coeff α` outside `interior U`. -/
theorem zero_outside_interior (L : HolomorphicPDO n U) (α : Fin n →₀ ℕ)
    {x : Fin n → ℂ} (hx : x ∉ interior U) : L.coeff α x = 0 :=
  L.zero_outside' α x hx

/-- Vanishing of `L.coeff α` outside `U` when `U` is open. -/
theorem zero_outside {L : HolomorphicPDO n U} (hU : IsOpen U) (α : Fin n →₀ ℕ)
    {x : Fin n → ℂ} (hx : x ∉ U) : L.coeff α x = 0 :=
  L.zero_outside' α x (by rwa [hU.interior_eq])

/-- Two holomorphic PDOs are equal if and only if their coefficients agree on `interior U`. -/
theorem ext_coeff {L₁ L₂ : HolomorphicPDO n U}
    (h : ∀ α : Fin n →₀ ℕ, ∀ x ∈ interior U, L₁.coeff α x = L₂.coeff α x) : L₁ = L₂ := by
  ext α x
  by_cases hx : x ∈ interior U
  · exact h α x hx
  · rw [L₁.zero_outside' α x hx, L₂.zero_outside' α x hx]

/-- Two holomorphic PDOs on `U` are equal if their coefficients agree on `U`. -/
theorem ext_coeff_of_subset {L₁ L₂ : HolomorphicPDO n U}
    (h : ∀ α : Fin n →₀ ℕ, ∀ x ∈ U, L₁.coeff α x = L₂.coeff α x) : L₁ = L₂ :=
  ext_coeff fun α x hx ↦ h α x (interior_subset hx)

/-- Action $(L f)(x) = \sum_\alpha c_\alpha(x) (\partial_x^\alpha f)(x)$ of a holomorphic partial
differential operator on a function `f : (Fin n → ℂ) → ℂ`. -/
noncomputable def apply (L : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  L.toFinsupp.sum fun α c ↦ c x * iterPartialDeriv α f x

/-- Definitional expansion of `HolomorphicPDO.apply`. -/
theorem apply_def (L : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    L.apply f x = ∑ α ∈ L.toFinsupp.support, L.coeff α x * iterPartialDeriv α f x := rfl

/-- Outside `interior U`, `L.apply f x = 0`. -/
theorem apply_eq_zero_of_notMem_interior (L : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ)
    {x : Fin n → ℂ} (hx : x ∉ interior U) : L.apply f x = 0 := by
  rw [apply_def]
  exact Finset.sum_eq_zero fun α _ ↦ by rw [L.zero_outside_interior α hx, zero_mul]

/-- Local congruence of `L.apply`: if `f` and `g` agree on `interior U`, so do `L.apply f` and
`L.apply g` everywhere. -/
theorem apply_congr_interior (L : HolomorphicPDO n U) {f g : (Fin n → ℂ) → ℂ}
    (hfg : EqOn f g (interior U)) : L.apply f = L.apply g := by
  ext x
  by_cases hx : x ∈ interior U
  · rw [apply_def, apply_def]
    exact Finset.sum_congr rfl fun α _ ↦
      congrArg (L.coeff α x * ·) (iterPartialDeriv_congr_of_isOpen isOpen_interior α hfg hx)
  · rw [L.apply_eq_zero_of_notMem_interior f hx, L.apply_eq_zero_of_notMem_interior g hx]

/-- Local congruence of `L.apply` on an open set `U`. -/
theorem apply_congr_of_isOpen (hU : IsOpen U) (L : HolomorphicPDO n U) {f g : (Fin n → ℂ) → ℂ}
    (hfg : EqOn f g U) : L.apply f = L.apply g :=
  L.apply_congr_interior (by rwa [hU.interior_eq])

/-- `L.apply` preserves complex-analyticity on `interior U`. -/
theorem analyticOnNhd_apply_interior (L : HolomorphicPDO n U) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (interior U)) : AnalyticOnNhd ℂ (L.apply f) (interior U) := by
  intro x hx
  have hsum : AnalyticAt ℂ
      (fun y ↦ ∑ α ∈ L.toFinsupp.support, L.coeff α y * iterPartialDeriv α f y) x :=
    Finset.analyticAt_fun_sum L.toFinsupp.support fun α _ ↦
      (L.analytic_coeff_interior α x hx).mul
        (analyticOnNhd_iterPartialDeriv isOpen_interior α hf x hx)
  exact hsum.congr (Eventually.of_forall fun y ↦ (L.apply_def f y).symm)

/-- `L.apply` preserves complex-analyticity on an open set `U`. -/
theorem analyticOnNhd_apply (hU : IsOpen U) (L : HolomorphicPDO n U) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (L.apply f) U :=
  fun x hx ↦ L.analyticOnNhd_apply_interior (by rwa [hU.interior_eq]) x (by rwa [hU.interior_eq])

noncomputable instance : Zero (HolomorphicPDO n U) :=
  ⟨⟨0, fun _ _ _ ↦ analyticAt_const, fun _ _ _ ↦ rfl⟩⟩

noncomputable instance : Add (HolomorphicPDO n U) :=
  ⟨fun L₁ L₂ ↦ ⟨L₁.toFinsupp + L₂.toFinsupp,
    fun α ↦ (L₁.analytic_coeff' α).add (L₂.analytic_coeff' α),
    fun α x hx ↦ by simp [L₁.zero_outside' α x hx, L₂.zero_outside' α x hx]⟩⟩

noncomputable instance : Neg (HolomorphicPDO n U) :=
  ⟨fun L ↦ ⟨-L.toFinsupp, fun α ↦ (L.analytic_coeff' α).neg,
    fun α x hx ↦ by simp [L.zero_outside' α x hx]⟩⟩

noncomputable instance : SMul ℂ (HolomorphicPDO n U) :=
  ⟨fun c L ↦ ⟨c • L.toFinsupp,
    fun α x hx ↦ analyticAt_const.smul (L.analytic_coeff' α x hx),
    fun α x hx ↦ by simp [L.zero_outside' α x hx]⟩⟩

@[simp] theorem coeff_zero (α : Fin n →₀ ℕ) : (0 : HolomorphicPDO n U).coeff α = 0 := rfl
@[simp] theorem coeff_add (L₁ L₂ : HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    (L₁ + L₂).coeff α = L₁.coeff α + L₂.coeff α := rfl
@[simp] theorem coeff_neg (L : HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    (-L).coeff α = -L.coeff α := rfl
@[simp] theorem coeff_smul (c : ℂ) (L : HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    (c • L).coeff α = c • L.coeff α := rfl

noncomputable instance : AddCommGroup (HolomorphicPDO n U) where
  add_assoc _ _ _ := ext_coeff fun _ _ _ ↦ add_assoc _ _ _
  zero_add _ := ext_coeff fun _ _ _ ↦ zero_add _
  add_zero _ := ext_coeff fun _ _ _ ↦ add_zero _
  nsmul k L := (k : ℂ) • L
  nsmul_zero L := ext_coeff fun α x _ ↦ by
    change ((0 : ℕ) : ℂ) * L.coeff α x = 0; simp
  nsmul_succ k L := ext_coeff fun α x _ ↦ by
    change ((k + 1 : ℕ) : ℂ) * L.coeff α x = (k : ℂ) * L.coeff α x + L.coeff α x
    push_cast; ring
  zsmul k L := (k : ℂ) • L
  zsmul_zero' L := ext_coeff fun α x _ ↦ by
    change ((0 : ℤ) : ℂ) * L.coeff α x = 0; simp
  zsmul_succ' k L := ext_coeff fun α x _ ↦ by
    change (((k + 1 : ℕ) : ℤ) : ℂ) * L.coeff α x =
      (((k : ℕ) : ℤ) : ℂ) * L.coeff α x + L.coeff α x
    push_cast; ring
  zsmul_neg' k L := ext_coeff fun α x _ ↦ by
    change (((Int.negSucc k : ℤ) : ℂ) * L.coeff α x) = -((((k + 1 : ℕ) : ℤ) : ℂ) * L.coeff α x)
    push_cast; ring
  neg_add_cancel _ := ext_coeff fun _ _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext_coeff fun _ _ _ ↦ add_comm _ _

@[simp] theorem coeff_sub (L₁ L₂ : HolomorphicPDO n U) (α : Fin n →₀ ℕ) :
    (L₁ - L₂).coeff α = L₁.coeff α - L₂.coeff α := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

noncomputable instance : Module ℂ (HolomorphicPDO n U) where
  one_smul _ := ext_coeff fun _ _ _ ↦ one_mul _
  mul_smul _ _ _ := ext_coeff fun _ _ _ ↦ mul_assoc _ _ _
  smul_zero _ := ext_coeff fun _ _ _ ↦ mul_zero _
  smul_add _ _ _ := ext_coeff fun _ _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext_coeff fun _ _ _ ↦ add_mul _ _ _
  zero_smul _ := ext_coeff fun _ _ _ ↦ zero_mul _

@[simp]
theorem zero_apply (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    (0 : HolomorphicPDO n U).apply f x = 0 := by
  change (0 : (Fin n →₀ ℕ) →₀ ((Fin n → ℂ) → ℂ)).sum _ = 0; simp

@[simp]
theorem add_apply (L₁ L₂ : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    (L₁ + L₂).apply f x = L₁.apply f x + L₂.apply f x := by
  classical
  change (L₁.toFinsupp + L₂.toFinsupp).sum (fun α c ↦ c x * iterPartialDeriv α f x) = _
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])]; rfl

@[simp]
theorem neg_apply (L : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    (-L).apply f x = -L.apply f x := by
  have h := add_apply (-L) L f x
  rw [neg_add_cancel, zero_apply] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp]
theorem sub_apply (L₁ L₂ : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    (L₁ - L₂).apply f x = L₁.apply f x - L₂.apply f x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

@[simp]
theorem smul_apply (c : ℂ) (L : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    (c • L).apply f x = c * L.apply f x := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [apply_def, apply_def, Finset.mul_sum]
    have hsup : (c • L).toFinsupp.support = L.toFinsupp.support :=
      Finsupp.support_smul_eq hc
    rw [hsup]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [coeff_smul, mul_assoc]

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (L : ι → HolomorphicPDO n U)
    (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    (∑ a ∈ s, L a).apply f x = ∑ a ∈ s, (L a).apply f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Faithfulness of operator evaluation: two holomorphic PDOs on `U` coincide if and only if they
agree on all functions analytic on `interior U` at every point of `interior U`. -/
theorem ext_of_apply_eq {L₁ L₂ : HolomorphicPDO n U}
    (h : ∀ f : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ f (interior U) →
      ∀ x ∈ interior U, L₁.apply f x = L₂.apply f x) : L₁ = L₂ := by
  suffices h0 : ∀ D : HolomorphicPDO n U,
      (∀ f : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ f (interior U) →
        ∀ x ∈ interior U, D.apply f x = 0) → D = 0 from
    sub_eq_zero.mp (h0 (L₁ - L₂) fun f hf x hx ↦ by simp [h f hf x hx])
  intro D hD
  refine ext_coeff fun β x₀ hx₀ ↦ ?_
  let fβ : (Fin n → ℂ) → ℂ := fun y ↦ ∏ i : Fin n, (y i - x₀ i) ^ β i
  have hfβ : AnalyticOnNhd ℂ fβ (interior U) := fun y _ ↦
    Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i).analyticAt y).sub
        analyticAt_const).pow (β i)
  have hval := hD fβ hfβ x₀ hx₀
  rw [apply_def] at hval
  simp only [fβ, iterPartialDeriv_centeredMonomial, mul_ite, mul_zero, coeff_zero,
    Pi.zero_apply] at hval ⊢
  by_cases hmem : β ∈ D.toFinsupp.support
  · rw [Finset.sum_eq_single β (fun α _ hne ↦ by simp [hne])
      (fun hnot ↦ (hnot hmem).elim)] at hval
    simp only [↓reduceIte] at hval
    have hfac_ne : (∏ i : Fin n, ((β i).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (β i))
    exact (mul_eq_zero.mp hval).resolve_right hfac_ne
  · rw [coeff_def, Finsupp.notMem_support_iff.mp hmem]; rfl

/-- Faithfulness of operator evaluation on an open domain `U`. -/
theorem ext_of_apply_eq_of_isOpen (hU : IsOpen U) {L₁ L₂ : HolomorphicPDO n U}
    (h : ∀ f : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ f U → ∀ x ∈ U, L₁.apply f x = L₂.apply f x) :
    L₁ = L₂ :=
  ext_of_apply_eq fun f hf x hx ↦ h f (by rwa [← hU.interior_eq]) x (interior_subset hx)

end HolomorphicPDO

/-- Single-term holomorphic partial differential operator $a(x) \partial_x^\alpha$ on `U`
(normalized to `0` outside `interior U`). -/
noncomputable def monomialPDO {n : ℕ} (U : Set (Fin n → ℂ)) (a : (Fin n → ℂ) → ℂ)
    (ha : AnalyticOnNhd ℂ a (interior U)) (α : Fin n →₀ ℕ) : HolomorphicPDO n U where
  toFinsupp := by
    classical
    exact Finsupp.single α (fun x ↦ if x ∈ interior U then a x else 0)
  analytic_coeff' β x hx := by
    classical
    by_cases hβα : β = α
    · subst hβα; simp only [Finsupp.single_eq_same]
      refine (ha x hx).congr ?_
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      simp [hy]
    · simp only [Finsupp.single_apply, Ne.symm hβα, ↓reduceIte]; exact analyticAt_const
  zero_outside' β x hx := by
    classical
    by_cases hβα : β = α
    · subst hβα; simp [hx]
    · simp [Ne.symm hβα]

@[simp]
theorem coeff_monomialPDO {n : ℕ} (U : Set (Fin n → ℂ)) (a : (Fin n → ℂ) → ℂ)
    (ha : AnalyticOnNhd ℂ a (interior U)) (α β : Fin n →₀ ℕ) (x : Fin n → ℂ) :
    (monomialPDO U a ha α).coeff β x =
      if β = α then @ite ℂ (x ∈ interior U) (Classical.propDecidable _) (a x) 0 else 0 := by
  classical
  by_cases hβα : β = α
  · subst hβα; simp [HolomorphicPDO.coeff, monomialPDO]
  · simp [HolomorphicPDO.coeff, monomialPDO, hβα]

@[simp]
theorem monomialPDO_apply_interior {n : ℕ} (U : Set (Fin n → ℂ)) (a : (Fin n → ℂ) → ℂ)
    (ha : AnalyticOnNhd ℂ a (interior U)) (α : Fin n →₀ ℕ) (f : (Fin n → ℂ) → ℂ)
    {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (monomialPDO U a ha α).apply f x = a x * iterPartialDeriv α f x := by
  classical
  change (Finsupp.single α (fun y ↦ if y ∈ interior U then a y else 0)).sum
    (fun β c ↦ c x * iterPartialDeriv β f x) = _
  rw [Finsupp.sum_single_index (by simp)]
  simp [hx]

namespace HolomorphicPDO

variable {n : ℕ} {U : Set (Fin n → ℂ)}

/-- Left multiplication of a holomorphic PDO by an analytic scalar function on `interior U`. -/
noncomputable def smulLeft (a : (Fin n → ℂ) → ℂ) (ha : AnalyticOnNhd ℂ a (interior U))
    (P : HolomorphicPDO n U) : HolomorphicPDO n U :=
  ∑ β ∈ P.toFinsupp.support,
    monomialPDO U (fun x ↦ a x * P.coeff β x) (ha.mul (P.analytic_coeff_interior β)) β

theorem smulLeft_apply_interior (a : (Fin n → ℂ) → ℂ) (ha : AnalyticOnNhd ℂ a (interior U))
    (P : HolomorphicPDO n U) (f : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (smulLeft a ha P).apply f x = a x * P.apply f x := by
  unfold smulLeft
  rw [sum_apply, apply_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ ↦ by
    rw [monomialPDO_apply_interior _ _ _ _ _ hx, mul_assoc]

/-- Left composition of a holomorphic PDO with `TauCeti.partialDeriv i`. -/
noncomputable def derivLeft (i : Fin n) (P : HolomorphicPDO n U) : HolomorphicPDO n U :=
  ∑ β ∈ P.toFinsupp.support,
    (monomialPDO U (TauCeti.partialDeriv i (P.coeff β))
      (analyticOnNhd_partialDeriv isOpen_interior (P.analytic_coeff_interior β) i) β +
     monomialPDO U (P.coeff β) (P.analytic_coeff_interior β) (β + Finsupp.single i 1))

theorem derivLeft_apply_interior (i : Fin n) (P : HolomorphicPDO n U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (interior U))
    {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (derivLeft i P).apply f x = TauCeti.partialDeriv i (P.apply f) x := by
  unfold derivLeft
  rw [sum_apply]
  have heq : EqOn (P.apply f)
      (fun y ↦ ∑ β ∈ P.toFinsupp.support, P.coeff β y * iterPartialDeriv β f y) (interior U) :=
    fun y _ ↦ P.apply_def f y
  rw [partialDeriv_congr_of_isOpen isOpen_interior i heq hx,
    partialDeriv_sum_of_isOpen P.toFinsupp.support
      (fun β _ ↦ (P.analytic_coeff_interior β).mul
        (analyticOnNhd_iterPartialDeriv isOpen_interior β hf))
      i hx]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [add_apply, monomialPDO_apply_interior _ _ _ _ _ hx,
    monomialPDO_apply_interior _ _ _ _ _ hx,
    partialDeriv_mul_of_isOpen (P.analytic_coeff_interior β)
      (analyticOnNhd_iterPartialDeriv isOpen_interior β hf) i hx,
    partialDeriv_iterPartialDeriv_of_isOpen isOpen_interior hf i β hx]

/-- Left composition of a holomorphic PDO with `iterPartialDeriv α`. -/
noncomputable def iterDerivLeft (α : Fin n →₀ ℕ) (P : HolomorphicPDO n U) :
    HolomorphicPDO n U :=
  (List.finRange n).foldr (fun i Q ↦ (derivLeft i)^[α i] Q) P

theorem iterDerivLeft_apply_interior (α : Fin n →₀ ℕ) (P : HolomorphicPDO n U)
    {f : (Fin n → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (interior U)) :
    EqOn ((iterDerivLeft α P).apply f) (iterPartialDeriv α (P.apply f)) (interior U) := by
  have hit : ∀ (i : Fin n) (k : ℕ) (Q : HolomorphicPDO n U),
      EqOn (((derivLeft i)^[k] Q).apply f) ((TauCeti.partialDeriv i)^[k] (Q.apply f))
        (interior U) := by
    intro i k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro Q x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        derivLeft_apply_interior i _ hf hx]
      exact partialDeriv_congr_of_isOpen isOpen_interior i (ih Q) hx
  have hfold : ∀ l : List (Fin n),
      EqOn ((l.foldr (fun i Q ↦ (derivLeft i)^[α i] Q) P).apply f)
        (foldPartialDeriv α l (P.apply f)) (interior U) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons i l ih =>
      intro x hx; simp only [List.foldr_cons, foldPartialDeriv]; rw [hit i (α i) _ hx]
      exact iterate_partialDeriv_congr_of_isOpen isOpen_interior i (α i) ih hx
  exact hfold (List.finRange n)

noncomputable instance : One (HolomorphicPDO n U) :=
  ⟨monomialPDO U (fun _ ↦ 1) analyticOnNhd_const 0⟩

theorem one_def :
    (1 : HolomorphicPDO n U) = monomialPDO U (fun _ ↦ 1) analyticOnNhd_const 0 := rfl

noncomputable instance : Mul (HolomorphicPDO n U) :=
  ⟨fun L₁ L₂ ↦ ∑ α ∈ L₁.toFinsupp.support,
    smulLeft (L₁.coeff α) (L₁.analytic_coeff_interior α) (iterDerivLeft α L₂)⟩

theorem mul_def (L₁ L₂ : HolomorphicPDO n U) :
    L₁ * L₂ = ∑ α ∈ L₁.toFinsupp.support,
      smulLeft (L₁.coeff α) (L₁.analytic_coeff_interior α) (iterDerivLeft α L₂) := rfl

@[simp]
theorem one_apply_interior (f : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (1 : HolomorphicPDO n U).apply f x = f x := by
  rw [one_def, monomialPDO_apply_interior _ _ _ _ _ hx, iterPartialDeriv_zero, one_mul]

@[simp]
theorem one_apply_of_isOpen (hU : IsOpen U) (f : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hx : x ∈ U) :
    (1 : HolomorphicPDO n U).apply f x = f x :=
  one_apply_interior f (by rwa [hU.interior_eq])

/-- Operator product acts by composition on functions analytic on `interior U`. -/
theorem mul_apply_interior (L₁ L₂ : HolomorphicPDO n U) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (interior U)) {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (L₁ * L₂).apply f x = L₁.apply (L₂.apply f) x := by
  rw [mul_def, sum_apply, apply_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smulLeft_apply_interior _ _ _ _ hx, iterDerivLeft_apply_interior α L₂ hf hx]

/-- Operator product acts by composition on functions analytic on an open set `U`. -/
theorem mul_apply_of_isOpen (hU : IsOpen U) (L₁ L₂ : HolomorphicPDO n U) {f : (Fin n → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f U) {x : Fin n → ℂ} (hx : x ∈ U) :
    (L₁ * L₂).apply f x = L₁.apply (L₂.apply f) x :=
  mul_apply_interior L₁ L₂ (by rwa [hU.interior_eq]) (by rwa [hU.interior_eq])

noncomputable instance : Ring (HolomorphicPDO n U) where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  nsmul := (· • ·)
  nsmul_zero := zero_nsmul
  nsmul_succ n x := succ_nsmul x n
  zsmul := (· • ·)
  zsmul_zero' := zero_zsmul
  zsmul_succ' := SubNegMonoid.zsmul_succ'
  zsmul_neg' := SubNegMonoid.zsmul_neg'
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  mul_assoc A B C := ext_of_apply_eq fun f hf x hx ↦ by
    rw [mul_apply_interior _ C hf hx,
      mul_apply_interior A B (C.analyticOnNhd_apply_interior hf) hx,
      mul_apply_interior A (B * C) hf hx]
    exact congrFun (A.apply_congr_interior fun _ hy ↦ (mul_apply_interior B C hf hy).symm) x
  one_mul A := ext_of_apply_eq fun f hf x hx ↦ by
    rw [mul_apply_interior 1 A hf hx, one_apply_interior _ hx]
  mul_one A := ext_of_apply_eq fun f hf x hx ↦ by
    rw [mul_apply_interior A 1 hf hx]
    exact congrFun (A.apply_congr_interior fun _ hy ↦ one_apply_interior f hy) x
  left_distrib A B C := ext_of_apply_eq fun f hf x hx ↦ by
    rw [add_apply, mul_apply_interior A (B + C) hf hx, mul_apply_interior A B hf hx,
      mul_apply_interior A C hf hx]
    have hadd : (B + C).apply f = fun y ↦ B.apply f y + C.apply f y :=
      funext fun y ↦ add_apply B C f y
    rw [hadd, apply_def, apply_def, apply_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [iterPartialDeriv_add_of_isOpen isOpen_interior α
      (B.analyticOnNhd_apply_interior hf) (C.analyticOnNhd_apply_interior hf) hx, mul_add]
  right_distrib A B C := ext_of_apply_eq fun f hf x hx ↦ by
    rw [add_apply, mul_apply_interior (A + B) C hf hx, add_apply,
      mul_apply_interior A C hf hx, mul_apply_interior B C hf hx]
  zero_mul A := ext_of_apply_eq fun f hf x hx ↦ by
    rw [mul_apply_interior 0 A hf hx, zero_apply, zero_apply]
  mul_zero A := ext_of_apply_eq fun f hf x hx ↦ by
    rw [mul_apply_interior A 0 hf hx, zero_apply]
    have h0 : (0 : HolomorphicPDO n U).apply f = 0 := funext fun y ↦ zero_apply f y
    simp [h0, apply_def]
  natCast k := (k : ℂ) • (1 : HolomorphicPDO n U)
  natCast_zero := by simp
  natCast_succ k := by push_cast; rw [add_smul, one_smul]
  intCast k := (k : ℂ) • (1 : HolomorphicPDO n U)
  intCast_ofNat k := by
    change (((k : ℕ) : ℤ) : ℂ) • (1 : HolomorphicPDO n U) = (k : ℂ) • 1; simp
  intCast_negSucc k := by
    change ((Int.negSucc k : ℤ) : ℂ) • (1 : HolomorphicPDO n U) = -(((k + 1 : ℕ) : ℂ) • 1)
    rw [Int.cast_negSucc, neg_smul]

noncomputable instance : Algebra ℂ (HolomorphicPDO n U) :=
  Algebra.ofModule
    (fun c A B ↦ ext_of_apply_eq fun f hf x hx ↦ by
      rw [mul_apply_interior (c • A) B hf hx, smul_apply, smul_apply,
        mul_apply_interior A B hf hx])
    (fun c A B ↦ ext_of_apply_eq fun f hf x hx ↦ by
      rw [mul_apply_interior A (c • B) hf hx, smul_apply, mul_apply_interior A B hf hx]
      have hcB : (c • B).apply f = c • B.apply f := funext fun y ↦ smul_apply c B f y
      rw [hcB, apply_def, apply_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [iterPartialDeriv_const_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- Order of a holomorphic PDO in `WithBot ℕ` (`⊥` for the zero operator). -/
noncomputable def order (L : HolomorphicPDO n U) : WithBot ℕ :=
  L.toFinsupp.support.sup fun α ↦ (α.degree : WithBot ℕ)

/-- Definitional expansion of `HolomorphicPDO.order`. -/
theorem order_def (L : HolomorphicPDO n U) :
    L.order = L.toFinsupp.support.sup fun α ↦ (α.degree : WithBot ℕ) := rfl

@[simp]
theorem order_zero : (0 : HolomorphicPDO n U).order = ⊥ := by
  simp [order_def, show (0 : HolomorphicPDO n U).toFinsupp = 0 from rfl]

/-- `L.order ≤ d` if and only if `L.coeff α = 0` for all `α` with `d < α.degree`. -/
theorem order_le_coe_iff (L : HolomorphicPDO n U) (d : ℕ) :
    L.order ≤ (d : WithBot ℕ) ↔ ∀ α : Fin n →₀ ℕ, d < α.degree → L.coeff α = 0 := by
  rw [order_def, Finset.sup_le_iff]
  constructor
  · intro h α hdeg; by_contra hne
    exact not_le.mpr (WithBot.coe_lt_coe.mpr hdeg) (h α (Finsupp.mem_support_iff.mpr hne))
  · intro h α hmem
    refine WithBot.coe_le_coe.mpr (le_of_not_gt fun hgt ↦ ?_)
    exact Finsupp.mem_support_iff.mp hmem (h α hgt)

/-- `L.order < d` if and only if `L.coeff α = 0` for all `α` with `d ≤ α.degree`. -/
theorem order_lt_coe_iff (L : HolomorphicPDO n U) (d : ℕ) :
    L.order < (d : WithBot ℕ) ↔ ∀ α : Fin n →₀ ℕ, d ≤ α.degree → L.coeff α = 0 := by
  cases d with
  | zero =>
    have hlt : L.order < ((0 : ℕ) : WithBot ℕ) ↔ L.order ≤ ⊥ := by
      cases h : L.order with
      | bot => simp
      | coe m => simp
    rw [hlt, order_def, Finset.sup_le_iff]
    constructor
    · intro h α _
      by_contra hne
      exact WithBot.coe_ne_bot (le_bot_iff.mp (h α (Finsupp.mem_support_iff.mpr hne)))
    · intro h α hmem
      exact (Finsupp.mem_support_iff.mp hmem (h α (Nat.zero_le _))).elim
  | succ k =>
    have hlt : L.order < ((k + 1 : ℕ) : WithBot ℕ) ↔ L.order ≤ (k : WithBot ℕ) := by
      cases h : L.order with
      | bot => simp
      | coe m =>
        exact ⟨fun h1 ↦ WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h1)),
          fun h1 ↦ WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (WithBot.coe_le_coe.mp h1))⟩
    rw [hlt, order_le_coe_iff]
    exact ⟨fun h α hdeg ↦ h α (by omega), fun h α hdeg ↦ h α (by omega)⟩

end HolomorphicPDO

/-! ### 4. Multiplication Operators, Constant-Symbol Embedding, and the Laplacian -/

/-- Zeroth-order multiplication operator $(V f)(x) = v(x) f(x)$ on `U` associated to a potential
`v` analytic on `interior U`. -/
noncomputable def potentialPDO {n : ℕ} (U : Set (Fin n → ℂ)) (v : (Fin n → ℂ) → ℂ)
    (hv : AnalyticOnNhd ℂ v (interior U)) : HolomorphicPDO n U :=
  monomialPDO U v hv 0

theorem potentialPDO_def {n : ℕ} (U : Set (Fin n → ℂ)) (v : (Fin n → ℂ) → ℂ)
    (hv : AnalyticOnNhd ℂ v (interior U)) :
    potentialPDO U v hv = monomialPDO U v hv 0 := rfl

@[simp]
theorem potentialPDO_apply_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (v : (Fin n → ℂ) → ℂ) (hv : AnalyticOnNhd ℂ v U) (f : (Fin n → ℂ) → ℂ)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    (potentialPDO U v (by rwa [hU.interior_eq])).apply f x = v x * f x := by
  have hx' : x ∈ interior U := by rwa [hU.interior_eq]
  rw [potentialPDO_def, monomialPDO_apply_interior _ _ _ _ _ hx', iterPartialDeriv_zero]

/-- First-order coordinate partial derivative operator $\partial_{x_i}$ in
`HolomorphicPDO n U`. -/
noncomputable def partialDerivPDO {n : ℕ} (U : Set (Fin n → ℂ)) (i : Fin n) :
    HolomorphicPDO n U :=
  monomialPDO U (fun _ ↦ 1) analyticOnNhd_const (Finsupp.single i 1)

/-- Definitional expansion of `partialDerivPDO`. -/
theorem partialDerivPDO_def {n : ℕ} (U : Set (Fin n → ℂ)) (i : Fin n) :
    partialDerivPDO U i =
      monomialPDO U (fun _ ↦ 1) analyticOnNhd_const (Finsupp.single i 1) := rfl

@[simp]
theorem partialDerivPDO_apply_interior {n : ℕ} (U : Set (Fin n → ℂ)) (i : Fin n)
    (f : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (partialDerivPDO U i).apply f x = TauCeti.partialDeriv i f x := by
  rw [partialDerivPDO_def, monomialPDO_apply_interior _ _ _ _ _ hx, iterPartialDeriv_single_one,
    one_mul]

@[simp]
theorem partialDerivPDO_apply_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (i : Fin n) (f : (Fin n → ℂ) → ℂ) {x : Fin n → ℂ} (hx : x ∈ U) :
    (partialDerivPDO U i).apply f x = TauCeti.partialDeriv i f x :=
  partialDerivPDO_apply_interior U i f (by rwa [hU.interior_eq])

/-- `ℂ`-linear map sending a multivariate polynomial `p` to the constant-coefficient differential
operator `p(∂_x)`. -/
noncomputable def constCoeffPDOLinear {n : ℕ} (U : Set (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] HolomorphicPDO n U where
  toFun p := ∑ α ∈ p.support, p.coeff α • monomialPDO U (fun _ ↦ 1) analyticOnNhd_const α
  map_add' p q := by
    classical
    let s := p.support ∪ q.support
    have hsub : ∀ r : MvPolynomial (Fin n) ℂ, r.support ⊆ s →
        (∑ α ∈ r.support, r.coeff α • monomialPDO U (fun _ ↦ 1) analyticOnNhd_const α) =
          ∑ α ∈ s, r.coeff α • monomialPDO U (fun _ ↦ 1) analyticOnNhd_const α :=
      fun r hr ↦ Finset.sum_subset hr fun α _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]
    rw [hsub (p + q) MvPolynomial.support_add, hsub p Finset.subset_union_left,
      hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
  map_smul' c p := by
    rw [Finset.sum_subset MvPolynomial.support_smul (fun α _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]),
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma constCoeffPDOLinear_monomial {n : ℕ} (U : Set (Fin n → ℂ)) (α : Fin n →₀ ℕ)
    (c : ℂ) : constCoeffPDOLinear U (MvPolynomial.monomial α c) =
      c • monomialPDO U (fun _ ↦ 1) analyticOnNhd_const α := by
  classical
  change (∑ β ∈ (MvPolynomial.monomial α c).support,
    (MvPolynomial.monomial α c).coeff β • monomialPDO U (fun _ ↦ 1) analyticOnNhd_const β) = _
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset (fun β _ hnot ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul])]
  simp

/-- Constant-coefficient differential operator `p(∂_x) : HolomorphicPDO n U` as a `ℂ`-algebra
homomorphism `MvPolynomial (Fin n) ℂ →ₐ[ℂ] HolomorphicPDO n U`. -/
noncomputable def constCoeffPDO {n : ℕ} (U : Set (Fin n → ℂ)) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] HolomorphicPDO n U :=
  AlgHom.ofLinearMap (constCoeffPDOLinear U)
    (by
      rw [show (1 : MvPolynomial (Fin n) ℂ) = MvPolynomial.monomial 0 1 by simp,
        constCoeffPDOLinear_monomial, one_smul, HolomorphicPDO.one_def])
    (fun p q ↦ by
      induction p using MvPolynomial.induction_on' with
      | monomial α a =>
        induction q using MvPolynomial.induction_on' with
        | monomial β b =>
          rw [MvPolynomial.monomial_mul_monomial, constCoeffPDOLinear_monomial,
            constCoeffPDOLinear_monomial, constCoeffPDOLinear_monomial]
          refine HolomorphicPDO.ext_of_apply_eq fun f hf x hx ↦ ?_
          rw [HolomorphicPDO.smul_apply, monomialPDO_apply_interior _ _ _ _ _ hx, one_mul,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, HolomorphicPDO.smul_apply,
            HolomorphicPDO.mul_apply_interior _ _ hf hx,
            HolomorphicPDO.apply_congr_interior _
              (fun _ hy ↦ monomialPDO_apply_interior U _ _ β f hy),
            monomialPDO_apply_interior _ _ _ _ _ hx, one_mul,
            iterPartialDeriv_congr_of_isOpen isOpen_interior α (fun _ _ ↦ one_mul _) hx,
            iterPartialDeriv_iterPartialDeriv_of_isOpen isOpen_interior hf α β hx]
        | add q₁ q₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
      | add p₁ p₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂])

/-- Coefficient of `constCoeffPDO U p` at multi-index `α` on `interior U`. -/
@[simp]
theorem coeff_constCoeffPDO_interior {n : ℕ} (U : Set (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ)
    (α : Fin n →₀ ℕ) {x : Fin n → ℂ} (hx : x ∈ interior U) :
    (constCoeffPDO U p).coeff α x = p.coeff α := by
  change (constCoeffPDOLinear U p).coeff α x = p.coeff α
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [constCoeffPDOLinear_monomial, HolomorphicPDO.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_monomialPDO, MvPolynomial.coeff_monomial]
    by_cases hαβ : α = β <;> simp [hαβ, hx, eq_comm]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, HolomorphicPDO.coeff_add,
      Pi.add_apply, ih₁, ih₂]

/-- Coefficient of `constCoeffPDO U p` at multi-index `α` on an open set `U`. -/
theorem coeff_constCoeffPDO_of_isOpen {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (p : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ) {x : Fin n → ℂ} (hx : x ∈ U) :
    (constCoeffPDO U p).coeff α x = p.coeff α :=
  coeff_constCoeffPDO_interior U p α (by rwa [hU.interior_eq])

/-- Outside `p.totalDegree`, all higher multi-index coefficients of `constCoeffPDO U p` vanish. -/
theorem coeff_constCoeffPDO_eq_zero_of_lt {n : ℕ} (U : Set (Fin n → ℂ))
    (p : MvPolynomial (Fin n) ℂ) {α : Fin n →₀ ℕ} (hdeg : p.totalDegree < α.degree) :
    (constCoeffPDO U p).coeff α = 0 := by
  ext x
  by_cases hx : x ∈ interior U
  · rw [coeff_constCoeffPDO_interior U p α hx, Pi.zero_apply]
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by rwa [← Finsupp.degree_apply])
  · exact (constCoeffPDO U p).zero_outside_interior α hx

/-- `constCoeffPDO U` sends `MvPolynomial.X i` to `partialDerivPDO U i`. -/
@[simp]
theorem constCoeffPDO_X {n : ℕ} (U : Set (Fin n → ℂ)) (i : Fin n) :
    constCoeffPDO U (MvPolynomial.X i) = partialDerivPDO U i := by
  change constCoeffPDOLinear U (MvPolynomial.monomial (Finsupp.single i 1) 1) = _
  rw [constCoeffPDOLinear_monomial, one_smul, partialDerivPDO_def]

/-- Action of `constCoeffPDO U p` on an exponential plane wave `y ↦ exp⟨z, y⟩` on an open set `U`.
-/
theorem constCoeffPDO_apply_exp_bilinPair {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (p : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) {x : Fin n → ℂ} (hx : x ∈ U) :
    (constCoeffPDO U p).apply (fun y ↦ Complex.exp (bilinPair z y)) x =
      MvPolynomial.eval z p * Complex.exp (bilinPair z x) := by
  have hx' : x ∈ interior U := by rwa [hU.interior_eq]
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    change (constCoeffPDOLinear U (MvPolynomial.monomial α c)).apply _ x = _
    rw [constCoeffPDOLinear_monomial, HolomorphicPDO.smul_apply,
      monomialPDO_apply_interior _ _ _ _ _ hx', one_mul, iterPartialDeriv_exp_bilinPair,
      MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, mul_assoc]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, map_add, HolomorphicPDO.add_apply, ih₁, ih₂, add_mul]

/-- Algebraic complex Laplacian $\Delta = \sum_{i=1}^n \partial_{x_i}^2$ in
`HolomorphicPDO n U`. -/
noncomputable def laplacianPDO {n : ℕ} (U : Set (Fin n → ℂ)) : HolomorphicPDO n U :=
  ∑ i : Fin n, partialDerivPDO U i ^ 2

/-- Definitional expansion of `laplacianPDO`. -/
theorem laplacianPDO_def {n : ℕ} (U : Set (Fin n → ℂ)) :
    laplacianPDO U = ∑ i : Fin n, partialDerivPDO U i ^ 2 := rfl

/-- The constant-coefficient differential operator attached to `MvPolynomial.normSq (Fin n) ℂ` is
the algebraic Laplacian `laplacianPDO U`. -/
theorem constCoeffPDO_normSq {n : ℕ} (U : Set (Fin n → ℂ)) :
    constCoeffPDO U (MvPolynomial.normSq (Fin n) ℂ) = laplacianPDO U := by
  rw [MvPolynomial.normSq_def, map_sum, laplacianPDO_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_pow, constCoeffPDO_X]

end HolomorphicPDOAlgebra

end Papers.arxiv_2204_03677
