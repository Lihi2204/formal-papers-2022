module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11013.VeroneseDeformation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fiber-Möbius Bäcklund Transformations for Veronese Webs and Deformed Hirota

This module formalizes the fiber-Möbius Bäcklund equivalence for Veronese parameter 1-forms
$\omega_\mu$ and higher-dimensional Veronese Lax systems, its specialization to transformations
fixing $0$, the explicit repaired Bäcklund solution pair for the dispersionless and deformed
Hirota equations, the non-existence counterexample for the printed swapped Bäcklund formula, and
the Lax-distribution equality bridge to `IsBacklundTransformOn` from Wojciech Kryński,
*Deformations of dispersionless Lax systems* (`arXiv:2212.11013v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.veronese_backlund_ker_iff`: general fiber-Möbius Bäcklund
  equivalence $\ker(\omega_\mu) = \ker(\tilde\omega_{\tilde\mu})$ iff
  $(r\Lambda_i + s)\tilde u_i u_j = (r\Lambda_j + s)\tilde u_j u_i$.
* `Papers.arxiv_2212_11013.veronese_backlund_zero_fixed_iff`: specialization to fiber-Möbius
  maps fixing $0$, yielding $\Lambda_j \tilde\Lambda_i u_i \tilde u_j =
  \Lambda_i \tilde\Lambda_j u_j \tilde u_i$.
* `Papers.arxiv_2212_11013.isBacklundTransformOn_veroneseBundleLaxOperator`: bundle-level
  `IsBacklundTransformOn` bridge for a fiber-Möbius pullback relating `veroneseBundleLaxOperator Λ`
  and the pulled-back `veroneseBundleLaxOperator Λ̃`.
* `Papers.arxiv_2212_11013.backlund_repaired_solution_pair`: explicit smooth repaired Bäcklund
  solution pair for `IsHirotaSolutionOn` and `IsDeformedHirotaSolutionOn`.
* `Papers.arxiv_2212_11013.printed_backlund_no_c2_solution`: counterexample proving non-existence
  of any $C^2$ solution to the printed swapped Bäcklund equation near $(0, 1, 1)$.

## Source correspondence

* `deformations.tex`, lines 192–195 (§2.4, Bäcklund
  transformations `\eqref{eq_backlund}`), lines 239–243 (§3.1, Hirota Bäcklund relation), and
  lines 277–281 (§3.2, higher-dimensional Veronese web Bäcklund relation).

## Formalization notes

* Transcription note #3 (`deformations.tex`, lines 241 and 279):
  the printed Bäcklund equations pair $\lambda_i \tilde\lambda_j u_i \tilde u_j =
  \lambda_j \tilde\lambda_i u_j \tilde u_i$ with $\lambda_i$ and $\tilde\lambda_i$ swapped
  compared to the Möbius kernel equivalence $\ker \omega_\mu = \ker \tilde\omega_{\tilde\mu}$
  when $\tilde\mu(0) = 0$. Formalized by `veronese_backlund_zero_fixed_iff`,
  `backlund_repaired_solution_pair`, and `printed_backlund_no_c2_solution`; see
  `Papers/arxiv_2212_11013/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

/-! ### Section 3.1 & 3.2: Fiber-Möbius Bäcklund transformations -/

section Backlund

/-- General fiber-Möbius Bäcklund equivalence for Veronese 1-forms: under
`μ̃ = (p μ + q) / (r μ + s)` (`p s - q r ≠ 0`) with
`Λ̃_i(x^i) = (p Λ_i(x^i) + q) / (r Λ_i(x^i) + s)` and `u_i(x), ũ_i(x) ≠ 0`, the kernel
hyperplanes `ker(ω_μ(x))` and `ker(ω̃_{μ̃}(x))` coincide for all `μ` with `r μ + s ≠ 0` iff
`(r Λ_i + s) ũ_i u_j = (r Λ_j + s) ũ_j u_i` for all `i, j`. -/
theorem veronese_backlund_ker_iff {n : ℕ} {p q r s : ℝ} (hdet : p * s - q * r ≠ 0)
    {Λ Λ' : Fin n → ℝ → ℝ} {u u' : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hden : ∀ i : Fin n, r * Λ i (x i) + s ≠ 0)
    (hΛ' : ∀ i : Fin n, Λ' i (x i) = (p * Λ i (x i) + q) / (r * Λ i (x i) + s))
    (hu : ∀ i : Fin n, coordDeriv i u x ≠ 0) (hu' : ∀ i : Fin n, coordDeriv i u' x ≠ 0) :
    (∀ μ : ℝ, r * μ + s ≠ 0 → ∀ v : Fin n → ℝ,
        veroneseOneForm Λ u μ x ![v] = 0 ↔
          veroneseOneForm Λ' u' ((p * μ + q) / (r * μ + s)) x ![v] = 0) ↔
      ∀ i j : Fin n,
        (r * Λ i (x i) + s) * coordDeriv i u' x * coordDeriv j u x =
          (r * Λ j (x j) + s) * coordDeriv j u' x * coordDeriv i u x := by
  have hdiff : ∀ (μ : ℝ), r * μ + s ≠ 0 → ∀ j : Fin n,
      (p * μ + q) / (r * μ + s) - Λ' j (x j) =
        ((p * s - q * r) / (r * μ + s)) * (μ - Λ j (x j)) / (r * Λ j (x j) + s) := by
    intro μ hμ j
    rw [hΛ' j]
    have hμ' : μ * r + s ≠ 0 := by simpa [mul_comm] using hμ
    have hj : Λ j (x j) * r + s ≠ 0 := by simpa [mul_comm] using hden j
    have hj' : r * Λ j (x j) + s ≠ 0 := hden j
    field_simp [hμ, hμ', hj, hj']
    ring
  have hprod_rel : ∀ (μ : ℝ), r * μ + s ≠ 0 → ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, ((p * μ + q) / (r * μ + s) - Λ' j (x j))) =
        (((p * s - q * r) / (r * μ + s)) ^ (n - 1) / ∏ j : Fin n, (r * Λ j (x j) + s)) *
          ((r * Λ i (x i) + s) * ∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) := by
    intro μ hμ i
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (r * Λ j (x j) + s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden j
    have hfull : ∏ j : Fin n, (r * Λ j (x j) + s) =
        (r * Λ i (x i) + s) * ∏ j ∈ Finset.univ.erase i, (r * Λ j (x j) + s) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ r * Λ j (x j) + s) (Finset.mem_univ i)).symm
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    calc
      ∏ j ∈ Finset.univ.erase i, ((p * μ + q) / (r * μ + s) - Λ' j (x j))
          = ∏ j ∈ Finset.univ.erase i,
              (((p * s - q * r) / (r * μ + s)) * (μ - Λ j (x j)) / (r * Λ j (x j) + s)) :=
            Finset.prod_congr rfl fun j _ ↦ hdiff μ hμ j
      _ = (∏ j ∈ Finset.univ.erase i, ((p * s - q * r) / (r * μ + s)) * (μ - Λ j (x j))) /
            ∏ j ∈ Finset.univ.erase i, (r * Λ j (x j) + s) :=
            Finset.prod_div_distrib _ (fun j ↦ r * Λ j (x j) + s)
      _ = (((p * s - q * r) / (r * μ + s)) ^ (n - 1) *
            ∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) /
            ∏ j ∈ Finset.univ.erase i, (r * Λ j (x j) + s) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
      _ = (((p * s - q * r) / (r * μ + s)) ^ (n - 1) / ∏ j : Fin n, (r * Λ j (x j) + s)) *
            ((r * Λ i (x i) + s) * ∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) := by
            rw [hfull]; have hi := hden i; field_simp [hprod_ne, hi]
  constructor
  · intro hker i j
    by_cases hij : i = j
    · subst hij; rfl
    let μ : ℝ := |s / r| + (∑ m : Fin n, |Λ m (x m)|) + 1
    have hμ_sub : ∀ m : Fin n, μ - Λ m (x m) ≠ 0 := fun m ↦ by
      have hle : Λ m (x m) ≤ ∑ k : Fin n, |Λ k (x k)| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun k ↦ |Λ k (x k)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ m))
      have h1 : 0 ≤ |s / r| := abs_nonneg _
      linarith
    have hμ_den : r * μ + s ≠ 0 := by
      by_cases hr0 : r = 0
      · subst hr0; simpa using hden i
      · intro hzero
        have hμ_eq : μ = -(s / r) := by
          have : r * μ = -s := by linarith
          field_simp [hr0]
          linarith
        have hsum_nn : 0 ≤ ∑ m : Fin n, |Λ m (x m)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith [neg_abs_le (s / r)]
    let Pi : ℝ := ∏ m ∈ Finset.univ.erase i, (μ - Λ m (x m))
    let Pj : ℝ := ∏ m ∈ Finset.univ.erase j, (μ - Λ m (x m))
    have hPi : Pi ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hμ_sub m
    have hPj : Pj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hμ_sub m
    let v : Fin n → ℝ := (Pj * coordDeriv j u x) • stdBasisVec i -
      (Pi * coordDeriv i u x) • stdBasisVec j
    have hv_apply : ∀ m : Fin n, v m =
        (if m = i then Pj * coordDeriv j u x else 0) -
          (if m = j then Pi * coordDeriv i u x else 0) := fun m ↦ by
      simp only [v, _root_.Pi.sub_apply, _root_.Pi.smul_apply, smul_eq_mul, stdBasisVec_def,
        _root_.Pi.single_apply]
      split_ifs <;> ring
    have hv_zero : veroneseOneForm Λ u μ x ![v] = 0 := by
      rw [veroneseOneForm_apply]
      simp only [hv_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [Pi, Pj]; ring
    have hv_tilde := (hker μ hμ_den v).mp hv_zero
    rw [veroneseOneForm_apply] at hv_tilde
    simp only [hv_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hprod_rel μ hμ_den i,
      hprod_rel μ hμ_den j] at hv_tilde
    set C : ℝ := ((p * s - q * r) / (r * μ + s)) ^ (n - 1) / ∏ m : Fin n, (r * Λ m (x m) + s)
    have hC : C ≠ 0 := div_ne_zero (pow_ne_zero _ (div_ne_zero hdet hμ_den))
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hden m)
    have hfac : C * Pi * Pj *
        ((r * Λ i (x i) + s) * coordDeriv i u' x * coordDeriv j u x -
          (r * Λ j (x j) + s) * coordDeriv j u' x * coordDeriv i u x) = 0 := by
      dsimp only [Pi, Pj] at hv_tilde ⊢; linarith
    have hdiff0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hC hPi) hPj)
    linarith
  · intro hrel μ hμ v
    cases n with
    | zero => simp [veroneseOneForm_apply]
    | succ m =>
      set C : ℝ := ((p * s - q * r) / (r * μ + s)) ^ m / ∏ k : Fin (m + 1), (r * Λ k (x k) + s)
      set κ : ℝ := C * ((r * Λ 0 (x 0) + s) * coordDeriv 0 u' x / coordDeriv 0 u x)
      have hκ : κ ≠ 0 := mul_ne_zero
        (div_ne_zero (pow_ne_zero _ (div_ne_zero hdet hμ))
          (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hden k))
        (div_ne_zero (mul_ne_zero (hden 0) (hu' 0)) (hu 0))
      have hscale : veroneseOneForm Λ' u' ((p * μ + q) / (r * μ + s)) x ![v] =
          κ * veroneseOneForm Λ u μ x ![v] := by
        rw [veroneseOneForm_apply, veroneseOneForm_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hprod_rel μ hμ i]
        have hri := hrel i 0
        have hu0 := hu 0
        have hC_eq :
            ((p * s - q * r) / (r * μ + s)) ^ (m + 1 - 1) /
                ∏ k : Fin (m + 1), (r * Λ k (x k) + s) = C := by
          simp only [Nat.add_sub_cancel]; rfl
        rw [hC_eq]
        dsimp only [κ]
        have h_term :
            C * ((r * Λ i (x i) + s) * ∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) *
                coordDeriv i u' x * v i =
              C * ((r * Λ 0 (x 0) + s) * coordDeriv 0 u' x / coordDeriv 0 u x) *
                ((∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) * coordDeriv i u x * v i) := by
          field_simp [hu0]
          linear_combination
            (∏ j ∈ Finset.univ.erase i, (μ - Λ j (x j))) * C * v i * hri
        exact h_term
      rw [hscale, mul_eq_zero, or_iff_right hκ]

/-- Specialization of `veronese_backlund_ker_iff` to fiber Möbius maps fixing `0`
(`μ̃ = p μ / (r μ + s)` with `p s ≠ 0`, `Λ_i(x^i) ≠ 0`): coincidence of `ker(ω_μ)` and
`ker(ω̃_{μ̃})` is equivalent to `Λ_j Λ̃_i u_i ũ_j = Λ_i Λ̃_j u_j ũ_i` for all `i, j`. -/
theorem veronese_backlund_zero_fixed_iff {n : ℕ} {p r s : ℝ} (hp : p ≠ 0) (hs : s ≠ 0)
    {Λ Λ' : Fin n → ℝ → ℝ} {u u' : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hΛ0 : ∀ i : Fin n, Λ i (x i) ≠ 0) (hden : ∀ i : Fin n, r * Λ i (x i) + s ≠ 0)
    (hΛ' : ∀ i : Fin n, Λ' i (x i) = p * Λ i (x i) / (r * Λ i (x i) + s))
    (hu : ∀ i : Fin n, coordDeriv i u x ≠ 0) (hu' : ∀ i : Fin n, coordDeriv i u' x ≠ 0) :
    (∀ μ : ℝ, r * μ + s ≠ 0 → ∀ v : Fin n → ℝ,
        veroneseOneForm Λ u μ x ![v] = 0 ↔
          veroneseOneForm Λ' u' (p * μ / (r * μ + s)) x ![v] = 0) ↔
      ∀ i j : Fin n,
        Λ j (x j) * Λ' i (x i) * coordDeriv i u x * coordDeriv j u' x =
          Λ i (x i) * Λ' j (x j) * coordDeriv j u x * coordDeriv i u' x := by
  have hker := veronese_backlund_ker_iff (p := p) (q := 0) (r := r) (s := s)
    (by simp [mul_ne_zero hp hs]) hden (by simpa using hΛ') hu hu'
  simp only [add_zero] at hker
  rw [hker]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · rw [hΛ' i, hΛ' j]
    have hdi : r * Λ i (x i) + s ≠ 0 := hden i
    have hdj : r * Λ j (x j) + s ≠ 0 := hden j
    have hij := h i j
    have hlhs : Λ j (x j) * (p * Λ i (x i) / (r * Λ i (x i) + s)) * coordDeriv i u x *
        coordDeriv j u' x =
        (p * Λ i (x i) * Λ j (x j) * (coordDeriv i u x * coordDeriv j u' x)) /
          (r * Λ i (x i) + s) := by ring
    have hrhs : Λ i (x i) * (p * Λ j (x j) / (r * Λ j (x j) + s)) * coordDeriv j u x *
        coordDeriv i u' x =
        (p * Λ i (x i) * Λ j (x j) * (coordDeriv j u x * coordDeriv i u' x)) /
          (r * Λ j (x j) + s) := by ring
    rw [hlhs, hrhs, div_eq_div_iff hdi hdj]
    linear_combination -p * Λ i (x i) * Λ j (x j) * hij
  · have hij := h i j
    rw [hΛ' i, hΛ' j] at hij
    have hdi : r * Λ i (x i) + s ≠ 0 := hden i
    have hdj : r * Λ j (x j) + s ≠ 0 := hden j
    have hli := hΛ0 i; have hlj := hΛ0 j
    have hlhs : Λ j (x j) * (p * Λ i (x i) / (r * Λ i (x i) + s)) * coordDeriv i u x *
        coordDeriv j u' x =
        (p * Λ i (x i) * Λ j (x j) * (coordDeriv i u x * coordDeriv j u' x)) /
          (r * Λ i (x i) + s) := by ring
    have hrhs : Λ i (x i) * (p * Λ j (x j) / (r * Λ j (x j) + s)) * coordDeriv j u x *
        coordDeriv i u' x =
        (p * Λ i (x i) * Λ j (x j) * (coordDeriv j u x * coordDeriv i u' x)) /
          (r * Λ j (x j) + s) := by ring
    rw [hlhs, hrhs, div_eq_div_iff hdi hdj] at hij
    have hprod : p * Λ i (x i) * Λ j (x j) *
        ((r * Λ i (x i) + s) * coordDeriv i u' x * coordDeriv j u x -
          (r * Λ j (x j) + s) * coordDeriv j u' x * coordDeriv i u x) = 0 := by
      linear_combination -hij
    have h0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hp hli) hlj)
    linarith

/-- Bundle-level `IsBacklundTransformOn` bridge for Veronese web Lax systems under a fiber-Möbius
gauge `μ̃ = (p μ + q) / (r μ + s)`: if `u` solves the cyclic Veronese web PDE for `Λ` on `U` with
`Λ̃_i(x^i) = (p Λ_i(x^i) + q) / (r Λ_i(x^i) + s)` and `u, ũ` satisfy the repaired Bäcklund
relation `(r Λ_i + s) ũ_i u_j = (r Λ_j + s) ũ_j u_i` with non-vanishing partials, then on the
open non-degenerate domain `S ⊆ (Fin (n + 1) → ℝ) × ℝ` where denominators and spectral poles are
avoided, `u` and `ũ` satisfy `IsBacklundTransformOn` between `veroneseBundleLaxOperator Λ` and the
pulled-back operator `s ↦ veroneseBundleLaxOperator Λ̃ i (s ∘ σ⁻¹) (σ b)` along the fiber-Möbius
gauge `σ` (automatically yielding involutivity of the transformed Lax distribution). -/
theorem isBacklundTransformOn_veroneseBundleLaxOperator {n : ℕ} {p q r s : ℝ}
    (hdet : p * s - q * r ≠ 0) {Λ Λ' : Fin (n + 1) → ℝ → ℝ}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) {u u' : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u U)
    (hΛ : ∀ i, Differentiable ℝ (Λ i)) (hΛ' : ∀ i, Differentiable ℝ (Λ' i))
    (hΛ_inj : ∀ x ∈ U, Function.Injective (fun k : Fin (n + 1) ↦ Λ k (x k)))
    (hΛ'_inj : ∀ x ∈ U, Function.Injective (fun k : Fin (n + 1) ↦ Λ' k (x k)))
    (hu_ne : ∀ x ∈ U, ∀ i, coordDeriv i u x ≠ 0)
    (hu'_ne : ∀ x ∈ U, ∀ i, coordDeriv i u' x ≠ 0)
    (hden : ∀ x ∈ U, ∀ i, r * Λ i (x i) + s ≠ 0)
    (hΛ'_eq : ∀ x ∈ U, ∀ i, Λ' i (x i) = (p * Λ i (x i) + q) / (r * Λ i (x i) + s))
    (hsol : ∀ x ∈ U, ∀ i j k : Fin (n + 1), veroneseWebResidual Λ u i j k x = 0)
    (hrel : ∀ x ∈ U, ∀ i j : Fin (n + 1),
      (r * Λ i (x i) + s) * coordDeriv i u' x * coordDeriv j u x =
        (r * Λ j (x j) + s) * coordDeriv j u' x * coordDeriv i u x) :
    let σ : ((Fin (n + 1) → ℝ) × ℝ) → ((Fin (n + 1) → ℝ) × ℝ) :=
      fun b ↦ (b.1, (p * b.2 + q) / (r * b.2 + s))
    let S : Set ((Fin (n + 1) → ℝ) × ℝ) :=
      {b | b.1 ∈ U ∧ r * b.2 + s ≠ 0 ∧
        (∀ m : Fin n, b.2 - Λ m.succ (b.1 m.succ) ≠ 0) ∧
        (∀ m : Fin n, (σ b).2 - Λ' m.succ (b.1 m.succ) ≠ 0)}
    let Ltilde : Fin (n + 1) → (((Fin (n + 1) → ℝ) × ℝ) → ℝ) →
        ∀ b : (Fin (n + 1) → ℝ) × ℝ,
          TangentSpace 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) b :=
      fun i sec b ↦
        veroneseBundleLaxOperator Λ' i (fun q' ↦ sec (q'.1, b.2)) (b.1, (σ b).2)
    IsBacklundTransformOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst
      (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) Ltilde S u u' := by
  intro σ S Ltilde
  let S₁ : Set ((Fin (n + 1) → ℝ) × ℝ) :=
    {b | b.1 ∈ U ∧ ∀ m : Fin n, b.2 - Λ m.succ (b.1 m.succ) ≠ 0}
  have hS_open : IsOpen S := by
    have hS_eq : S = (Prod.fst ⁻¹' U) ∩ {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0} ∩
        (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | b.2 - Λ m.succ (b.1 m.succ) ≠ 0}) ∩
        (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | (σ b).2 - Λ' m.succ (b.1 m.succ) ≠ 0}) := by
      ext b
      simp [S, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    rw [hS_eq]
    have hcontσ2 : ContinuousOn (fun b : (Fin (n + 1) → ℝ) × ℝ ↦ (σ b).2)
        {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0} := by
      intro b hb
      exact ((continuous_const.mul continuous_snd |>.add continuous_const).continuousAt.div
        (continuous_const.mul continuous_snd |>.add continuous_const).continuousAt
        hb).continuousWithinAt
    have hOpen1 : IsOpen ((Prod.fst ⁻¹' U) ∩ {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0}) :=
      (hU.preimage continuous_fst).inter
        (isOpen_ne_fun (continuous_const.mul continuous_snd |>.add continuous_const)
          continuous_const)
    have hOpen2 : IsOpen (((Prod.fst ⁻¹' U) ∩ {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0}) ∩
        (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | b.2 - Λ m.succ (b.1 m.succ) ≠ 0})) :=
      hOpen1.inter <| isOpen_iInter_of_finite fun m ↦ isOpen_ne_fun
        (continuous_snd.sub ((hΛ m.succ).continuous.comp
          ((continuous_apply m.succ).comp continuous_fst))) continuous_const
    have hOpen3 : IsOpen (({b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0}) ∩
        (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | (σ b).2 - Λ' m.succ (b.1 m.succ) ≠ 0})) := by
      have hOden : IsOpen {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0} :=
        isOpen_ne_fun (continuous_const.mul continuous_snd |>.add continuous_const) continuous_const
      rw [isOpen_iff_mem_nhds]
      intro b ⟨hb0, hbm⟩
      have hcont : ContinuousAt
          (fun q : (Fin (n + 1) → ℝ) × ℝ ↦ fun m : Fin n ↦ (σ q).2 - Λ' m.succ (q.1 m.succ)) b :=
        continuousAt_pi.mpr fun m ↦
          ((hcontσ2 b hb0).continuousAt (hOden.mem_nhds hb0)).sub
            (((hΛ' m.succ).continuous.continuousAt).comp
              ((continuous_apply m.succ).comp continuous_fst).continuousAt)
      have hev1 := hOden.mem_nhds hb0
      have hev2 : ∀ᶠ q in 𝓝 b, ∀ m : Fin n, (σ q).2 - Λ' m.succ (q.1 m.succ) ≠ 0 := by
        have : ∀ m : Fin n, ∀ᶠ q in 𝓝 b, (σ q).2 - Λ' m.succ (q.1 m.succ) ≠ 0 := fun m ↦
          ((continuous_apply m).continuousAt.comp hcont).eventually_ne
            (by simpa using Set.mem_iInter.mp hbm m)
        exact Filter.eventually_all.mpr this
      filter_upwards [hev1, hev2] with q hq1 hq2
      exact ⟨hq1, Set.mem_iInter.mpr hq2⟩
    have hInter_eq : ((Prod.fst ⁻¹' U) ∩ {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0} ∩
          (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | b.2 - Λ m.succ (b.1 m.succ) ≠ 0})) ∩
          (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | (σ b).2 - Λ' m.succ (b.1 m.succ) ≠ 0}) =
        (((Prod.fst ⁻¹' U) ∩ {b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0}) ∩
          (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | b.2 - Λ m.succ (b.1 m.succ) ≠ 0})) ∩
        ({b : (Fin (n + 1) → ℝ) × ℝ | r * b.2 + s ≠ 0} ∩
          (⋂ m : Fin n, {b : (Fin (n + 1) → ℝ) × ℝ | (σ b).2 - Λ' m.succ (b.1 m.succ) ≠ 0})) := by
      ext b; simp only [Set.mem_inter_iff]; tauto
    rw [hInter_eq]
    exact hOpen2.inter hOpen3
  have hS_sub₁ : S ⊆ S₁ := fun b hb ↦ ⟨hb.1, hb.2.2.1⟩
  have hLax₁ : IsLaxSolutionOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) u S := by
    have hS₁_lax :=
      (isLaxSolutionOn_veroneseBundleLaxOperator_iff hU hu (fun x hx ↦ hu_ne x hx 0) hΛ).mpr hsol
    rw [isLaxSolutionOn_def] at hS₁_lax ⊢
    exact hS₁_lax.mono hS_sub₁
  have hdist_eq : ∀ b ∈ S,
      laxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ) Ltilde u' b =
        laxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
          (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) u b := by
    intro b hb
    rcases b with ⟨x, μ⟩
    have hxU : x ∈ U := hb.1
    have hμ : r * μ + s ≠ 0 := hb.2.1
    ext v
    rw [laxDistribution_def 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ) Ltilde u'
        (x, μ),
      laxDistribution_def 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
        (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) u (x, μ)]
    have hLtilde_eq : ∀ i : Fin (n + 1),
        (Ltilde i (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u') (x, μ) :
          (Fin (n + 1) → ℝ) × ℝ) =
          veroneseLaxOperator Λ' u' i (x, (σ (x, μ)).2) := fun i ↦ by
      simp only [Ltilde, veroneseBundleLaxOperator_apply, pullbackBundleSection_apply]
      rfl
    have hL_eq : ∀ i : Fin (n + 1),
        (veroneseBundleLaxOperator Λ i
          (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u) (x, μ) :
          (Fin (n + 1) → ℝ) × ℝ) =
          veroneseLaxOperator Λ u i (x, μ) := fun i ↦
      congrFun (veroneseBundleLaxOperator_pullback Λ i u) (x, μ)
    have hsp₁ : (Set.range fun i : Fin (n + 1) ↦
          (Ltilde i (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u') (x, μ) :
            (Fin (n + 1) → ℝ) × ℝ)) =
        Set.range fun i : Fin (n + 1) ↦ veroneseLaxOperator Λ' u' i (x, (σ (x, μ)).2) :=
      congrArg Set.range (funext hLtilde_eq)
    have hsp₂ : (Set.range fun i : Fin (n + 1) ↦
          (veroneseBundleLaxOperator Λ i
            (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u) (x, μ) :
            (Fin (n + 1) → ℝ) × ℝ)) =
        Set.range fun i : Fin (n + 1) ↦ veroneseLaxOperator Λ u i (x, μ) :=
      congrArg Set.range (funext hL_eq)
    have hker := (veronese_backlund_ker_iff hdet (hden x hxU) (hΛ'_eq x hxU)
      (hu_ne x hxU) (hu'_ne x hxU)).mpr (hrel x hxU) μ hμ
    have hv_snd : ∀ (Λ₁ : Fin (n + 1) → ℝ → ℝ) (u₁ : (Fin (n + 1) → ℝ) → ℝ) (μ₁ : ℝ)
        (w : (Fin (n + 1) → ℝ) × ℝ),
        w ∈ Submodule.span ℝ
          (Set.range fun i : Fin (n + 1) ↦ veroneseLaxOperator Λ₁ u₁ i (x, μ₁)) ↔
          w.2 = 0 ∧ w.1 ∈ Submodule.span ℝ
            (Set.range fun i : Fin (n + 1) ↦ (veroneseLaxOperator Λ₁ u₁ i (x, μ₁)).1) := by
      intro Λ₁ u₁ μ₁ w
      rw [Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, hc⟩
        have hw2 : w.2 = 0 := by
          have := congrArg Prod.snd hc
          simpa [Prod.snd_sum, veroneseLaxOperator_snd] using this.symm
        refine ⟨hw2, ?_⟩
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨c, ?_⟩
        have := congrArg Prod.fst hc
        simpa [Prod.fst_sum, _root_.Pi.smul_apply] using this
      · rintro ⟨hw2, hw1⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hw1
        rcases hw1 with ⟨c, hc⟩
        refine ⟨c, Prod.ext ?_ ?_⟩
        · simpa [Prod.fst_sum, _root_.Pi.smul_apply] using hc
        · simpa [Prod.snd_sum, veroneseLaxOperator_snd] using hw2.symm
    let v₀ : (Fin (n + 1) → ℝ) × ℝ := v
    have h_iff :
        v₀ ∈ Submodule.span ℝ
          (Set.range fun i : Fin (n + 1) ↦
            veroneseLaxOperator Λ' u' i (x, (σ (x, μ)).2)) ↔
        v₀ ∈ Submodule.span ℝ
          (Set.range fun i : Fin (n + 1) ↦ veroneseLaxOperator Λ u i (x, μ)) := by
      rw [hv_snd Λ' u' (σ (x, μ)).2 v₀, hv_snd Λ u μ v₀,
        mem_span_veroneseLaxOperator_iff_veroneseOneForm (hu'_ne x hxU) (hΛ'_inj x hxU),
        mem_span_veroneseLaxOperator_iff_veroneseOneForm (hu_ne x hxU) (hΛ_inj x hxU)]
      exact and_congr_right fun _ ↦ (hker v₀.1).symm
    have h1 : (v ∈ Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦
          Ltilde i (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u') (x, μ))) ↔
        v₀ ∈ Submodule.span ℝ
          (Set.range fun i : Fin (n + 1) ↦
            veroneseLaxOperator Λ' u' i (x, (σ (x, μ)).2)) :=
      Eq.to_iff <| congrArg
        (fun S : Set ((Fin (n + 1) → ℝ) × ℝ) ↦ v₀ ∈ Submodule.span ℝ S) hsp₁
    have h2 : (v ∈ Submodule.span ℝ (Set.range fun i : Fin (n + 1) ↦
          veroneseBundleLaxOperator Λ i
            (pullbackBundleSection Prod.fst (U := fun _ ↦ ℝ) u) (x, μ))) ↔
        v₀ ∈ Submodule.span ℝ
          (Set.range fun i : Fin (n + 1) ↦ veroneseLaxOperator Λ u i (x, μ)) :=
      Eq.to_iff <| congrArg
        (fun S : Set ((Fin (n + 1) → ℝ) × ℝ) ↦ v₀ ∈ Submodule.span ℝ S) hsp₂
    exact h1.trans (h_iff.trans h2.symm)
  have hLax₂ : IsLaxSolutionOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      Ltilde u' S := by
    have hD₁ := (isLaxSolutionOn_def 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
      (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) u S).mp hLax₁
    have hD₂ : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ)
        (laxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ) Ltilde u') S := by
      rw [TauCeti.isInvolutiveDistributionOn_iff] at hD₁ ⊢
      intro U' hU' hU'S X Y hX hY hXD hYD b hb
      have hXD' : ∀ b' ∈ U', X b' ∈
          laxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
            (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) u b' := by
        intro b' hb'
        rw [← hdist_eq b' (hU'S hb')]
        exact hXD b' hb'
      have hYD' : ∀ b' ∈ U', Y b' ∈
          laxDistribution 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ)
            (fun i sec ↦ veroneseBundleLaxOperator Λ i sec) u b' := by
        intro b' hb'
        rw [← hdist_eq b' (hU'S hb')]
        exact hYD b' hb'
      rw [hdist_eq b (hU'S hb)]
      exact hD₁ hU' hU'S hX hY hXD' hYD' b hb
    rw [isLaxSolutionOn_def 𝓘(ℝ, (Fin (n + 1) → ℝ) × ℝ) Prod.fst (U := fun _ ↦ ℝ) Ltilde u' S]
    exact hD₂
  exact ⟨hLax₁, hLax₂, fun b hb ↦ (hdist_eq b hb).symm⟩

private theorem backlund_ex_u_derivs (x : Fin 3 → ℝ) :
    let u : (Fin 3 → ℝ) → ℝ := fun y ↦ y 1 * Real.exp (2 * y 0) + y 2 * Real.exp (y 0)
    coordDeriv 0 u x = 2 * x 1 * Real.exp (2 * x 0) + x 2 * Real.exp (x 0) ∧
      coordDeriv 1 u x = Real.exp (2 * x 0) ∧
      coordDeriv 2 u x = Real.exp (x 0) := by
  intro u
  have he2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (2 * y 0))
      ((2 * Real.exp (2 * x 0)) • coordProj (0 : Fin 3)) x := by
    have h := (Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x
      ((coordProj (0 : Fin 3)).hasFDerivAt.const_mul 2)
    have h_eq : (2 * Real.exp (2 * x 0)) • coordProj (0 : Fin 3) =
        Real.exp (2 * x 0) • ((2 : ℝ) • coordProj (0 : Fin 3)) := by
      ext v; simp [smul_eq_mul]; ring
    rw [h_eq]; exact h
  have he1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (y 0))
      (Real.exp (x 0) • coordProj (0 : Fin 3)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (coordProj (0 : Fin 3)).hasFDerivAt
  have hu_fd : HasFDerivAt u
      (((coordProj (1 : Fin 3)) x • (2 * Real.exp (2 * x 0)) • coordProj (0 : Fin 3) +
          Real.exp (2 * x 0) • coordProj (1 : Fin 3)) +
        ((coordProj (2 : Fin 3)) x • Real.exp (x 0) • coordProj (0 : Fin 3) +
          Real.exp (x 0) • coordProj (2 : Fin 3))) x :=
    ((coordProj (1 : Fin 3)).hasFDerivAt (x := x) |>.fun_mul he2).add
      ((coordProj (2 : Fin 3)).hasFDerivAt (x := x) |>.fun_mul he1)
  refine ⟨?_, ?_, ?_⟩
  · rw [coordDeriv_of_hasFDerivAt (0 : Fin 3) hu_fd]; simp [stdBasisVec_def]; ring
  · rw [coordDeriv_of_hasFDerivAt (1 : Fin 3) hu_fd]; simp [stdBasisVec_def]
  · rw [coordDeriv_of_hasFDerivAt (2 : Fin 3) hu_fd]; simp [stdBasisVec_def]

/-- Explicit repaired Bäcklund pair for `Λ = (1, 2, 3)`, `Λ̃ = (3, 4, 9/2)` (`μ̃ = 6 μ / (μ + 1)`):
`u(x) = x^2 e^{2 x^1} + x^3 e^{x^1}` solves the Hirota equation `(a, b, c) = (-1, 2, -1)` and
`ũ(x) = (1/3) x^2 e^{3 x^1} + (1/4) x^3 e^{2 x^1}` solves the deformed Hirota equation for `Λ̃`,
with `u_i, ũ_i > 0` on `{x^2 > 0, x^3 > 0}` and satisfying the repaired Bäcklund relation
`Λ_j Λ̃_i u_i ũ_j = Λ_i Λ̃_j u_j ũ_i` for all `i, j`. -/
theorem backlund_repaired_solution_pair :
    let Λ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3]
    let Λ' : Fin 3 → ℝ → ℝ := ![fun _ ↦ 3, fun _ ↦ 4, fun _ ↦ 9 / 2]
    let U : Set (Fin 3 → ℝ) := {x | 0 < x 1 ∧ 0 < x 2}
    let u : (Fin 3 → ℝ) → ℝ := fun x ↦ x 1 * Real.exp (2 * x 0) + x 2 * Real.exp (x 0)
    let u' : (Fin 3 → ℝ) → ℝ :=
      fun x ↦ (1 / 3) * x 1 * Real.exp (3 * x 0) + (1 / 4) * x 2 * Real.exp (2 * x 0)
    IsHirotaSolutionOn (-1) 2 (-1) U u ∧
      IsDeformedHirotaSolutionOn Λ' U u' ∧
      (∀ x ∈ U, ∀ i : Fin 3, 0 < coordDeriv i u x ∧ 0 < coordDeriv i u' x) ∧
      ∀ x ∈ U, ∀ i j : Fin 3,
        Λ j (x j) * Λ' i (x i) * coordDeriv i u x * coordDeriv j u' x =
          Λ i (x i) * Λ' j (x j) * coordDeriv j u x * coordDeriv i u' x := by
  intro Λ Λ' U u u'
  have hu1 : ∀ x : Fin 3 → ℝ,
      coordDeriv 0 u x = 2 * x 1 * Real.exp (2 * x 0) + x 2 * Real.exp (x 0) ∧
        coordDeriv 1 u x = Real.exp (2 * x 0) ∧
        coordDeriv 2 u x = Real.exp (x 0) :=
    backlund_ex_u_derivs
  have hu'1 : ∀ x : Fin 3 → ℝ,
      coordDeriv 0 u' x = x 1 * Real.exp (3 * x 0) + (1 / 2) * x 2 * Real.exp (2 * x 0) ∧
        coordDeriv 1 u' x = (1 / 3) * Real.exp (3 * x 0) ∧
        coordDeriv 2 u' x = (1 / 4) * Real.exp (2 * x 0) := fun x ↦ by
    have he3 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (3 * y 0))
        ((3 * Real.exp (3 * x 0)) • coordProj (0 : Fin 3)) x := by
      have h := (Real.hasDerivAt_exp (3 * x 0)).comp_hasFDerivAt x
        ((coordProj (0 : Fin 3)).hasFDerivAt.const_mul 3)
      have h_eq : (3 * Real.exp (3 * x 0)) • coordProj (0 : Fin 3) =
          Real.exp (3 * x 0) • ((3 : ℝ) • coordProj (0 : Fin 3)) := by
        ext v; simp [smul_eq_mul]; ring
      rw [h_eq]; exact h
    have he2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (2 * y 0))
        ((2 * Real.exp (2 * x 0)) • coordProj (0 : Fin 3)) x := by
      have h := (Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x
        ((coordProj (0 : Fin 3)).hasFDerivAt.const_mul 2)
      have h_eq : (2 * Real.exp (2 * x 0)) • coordProj (0 : Fin 3) =
          Real.exp (2 * x 0) • ((2 : ℝ) • coordProj (0 : Fin 3)) := by
        ext v; simp [smul_eq_mul]; ring
      rw [h_eq]; exact h
    have hc1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (1 / 3 : ℝ) * y 1)
        ((1 / 3 : ℝ) • coordProj (1 : Fin 3)) x :=
      (coordProj (1 : Fin 3)).hasFDerivAt.const_mul (1 / 3 : ℝ)
    have hc2 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (1 / 4 : ℝ) * y 2)
        ((1 / 4 : ℝ) • coordProj (2 : Fin 3)) x :=
      (coordProj (2 : Fin 3)).hasFDerivAt.const_mul (1 / 4 : ℝ)
    have hfd : HasFDerivAt u'
        ((((1 / 3 : ℝ) * x 1) • (3 * Real.exp (3 * x 0)) • coordProj (0 : Fin 3) +
            Real.exp (3 * x 0) • (1 / 3 : ℝ) • coordProj (1 : Fin 3)) +
          (((1 / 4 : ℝ) * x 2) • (2 * Real.exp (2 * x 0)) • coordProj (0 : Fin 3) +
            Real.exp (2 * x 0) • (1 / 4 : ℝ) • coordProj (2 : Fin 3))) x :=
      (hc1.fun_mul he3).add (hc2.fun_mul he2)
    refine ⟨?_, ?_, ?_⟩
    · rw [coordDeriv_of_hasFDerivAt (0 : Fin 3) hfd]; simp [stdBasisVec_def]; ring
    · rw [coordDeriv_of_hasFDerivAt (1 : Fin 3) hfd]; simp [stdBasisVec_def]; ring
    · rw [coordDeriv_of_hasFDerivAt (2 : Fin 3) hfd]; simp [stdBasisVec_def]; ring
  have he_cd : ∀ (c : ℝ) (j : Fin 3) (x : Fin 3 → ℝ),
      coordDeriv j (fun y : Fin 3 → ℝ ↦ Real.exp (c * y 0)) x =
        if j = 0 then c * Real.exp (c * x 0) else 0 := fun c j x ↦ by
    have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ Real.exp (c * y 0))
        ((c * Real.exp (c * x 0)) • coordProj (0 : Fin 3)) x := by
      have h := (Real.hasDerivAt_exp (c * x 0)).comp_hasFDerivAt x
        ((coordProj (0 : Fin 3)).hasFDerivAt.const_mul c)
      have h_eq : (c * Real.exp (c * x 0)) • coordProj (0 : Fin 3) =
          Real.exp (c * x 0) • (c • coordProj (0 : Fin 3)) := by
        ext v; simp [smul_eq_mul]; ring
      rw [h_eq]; exact h
    rw [coordDeriv_of_hasFDerivAt j hfd]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [stdBasisVec_apply_ne (Ne.symm hj), hj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isHirotaSolutionOn_iff]
    intro x _
    have h12 : coordDeriv2 1 2 u x = 0 := by
      rw [coordDeriv2_def, show coordDeriv 1 u = fun y ↦ Real.exp (2 * y 0) from
        funext fun y ↦ (hu1 y).2.1, he_cd 2 2 x]; simp
    have h02 : coordDeriv2 0 2 u x = Real.exp (x 0) := by
      rw [coordDeriv2_comm 0 2 (by fun_prop : ContDiffAt ℝ 2 u x) (le_refl 2), coordDeriv2_def,
        show coordDeriv 2 u = fun y ↦ Real.exp (1 * y 0) from funext fun y ↦ by
          simpa using (hu1 y).2.2, he_cd 1 0 x]; simp
    have h01 : coordDeriv2 0 1 u x = 2 * Real.exp (2 * x 0) := by
      rw [coordDeriv2_comm 0 1 (by fun_prop : ContDiffAt ℝ 2 u x) (le_refl 2), coordDeriv2_def,
        show coordDeriv 1 u = fun y ↦ Real.exp (2 * y 0) from funext fun y ↦ (hu1 y).2.1,
        he_cd 2 0 x]; simp
    rw [hirotaResidual_apply, (hu1 x).1, (hu1 x).2.1, (hu1 x).2.2, h12, h02, h01]; ring
  · rw [isDeformedHirotaSolutionOn_iff]
    intro x _
    have h12 : coordDeriv2 1 2 u' x = 0 := by
      rw [coordDeriv2_def, show coordDeriv 1 u' = fun y ↦ (1 / 3) * Real.exp (3 * y 0) from
          funext fun y ↦ (hu'1 y).2.1,
        coordDeriv_mul 2 (differentiableAt_const _) (by fun_prop), coordDeriv_const, he_cd 3 2 x]
      simp
    have h02 : coordDeriv2 0 2 u' x = (1 / 2) * Real.exp (2 * x 0) := by
      rw [coordDeriv2_comm 0 2 (by fun_prop : ContDiffAt ℝ 2 u' x) (le_refl 2), coordDeriv2_def,
        show coordDeriv 2 u' = fun y ↦ (1 / 4) * Real.exp (2 * y 0) from
          funext fun y ↦ (hu'1 y).2.2,
        coordDeriv_mul 0 (differentiableAt_const _) (by fun_prop), coordDeriv_const, he_cd 2 0 x]
      simp; ring
    have h01 : coordDeriv2 0 1 u' x = Real.exp (3 * x 0) := by
      rw [coordDeriv2_comm 0 1 (by fun_prop : ContDiffAt ℝ 2 u' x) (le_refl 2), coordDeriv2_def,
        show coordDeriv 1 u' = fun y ↦ (1 / 3) * Real.exp (3 * y 0) from
          funext fun y ↦ (hu'1 y).2.1,
        coordDeriv_mul 0 (differentiableAt_const _) (by fun_prop), coordDeriv_const, he_cd 3 0 x]
      simp
    rw [deformedHirotaResidual_apply, (hu'1 x).1, (hu'1 x).2.1, (hu'1 x).2.2, h12, h02, h01]
    simp only [Λ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; ring
  · intro x hx i
    rcases hx with ⟨hx1, hx2⟩
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [(hu1 x).1, (hu'1 x).1]; exact ⟨by positivity, by positivity⟩
    · rw [(hu1 x).2.1, (hu'1 x).2.1]; exact ⟨by positivity, by positivity⟩
    · rw [(hu1 x).2.2, (hu'1 x).2.2]; exact ⟨by positivity, by positivity⟩
  · intro x _ i j
    have h3e : Real.exp (3 * x 0) = Real.exp (2 * x 0) * Real.exp (x 0) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : Real.exp (2 * x 0) = Real.exp (x 0) * Real.exp (x 0) := by
      rw [← Real.exp_add]; congr 1; ring
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Λ, Λ',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, (hu1 x).1, (hu1 x).2.1, (hu1 x).2.2,
        (hu'1 x).1, (hu'1 x).2.1, (hu'1 x).2.2, h3e, h2e] <;> ring

/-- Non-existence counterexample to the printed swapped Bäcklund relation
`Λ_i Λ̃_j u_i v_j = Λ_j Λ̃_i u_j v_i`: for `Λ = (1, 2, 3)`, `Λ̃ = (3, 4, 9/2)`, and
`u(x) = x^2 e^{2 x^1} + x^3 e^{x^1}`, no `C^2` function `v` on any open neighborhood `V` of
`x₀ = (0, 1, 1)` with `v_1(x₀) ≠ 0` satisfies the printed relation on `V` (contradicting
`v_{12}(x₀) = v_{21}(x₀)`). -/
theorem printed_backlund_no_c2_solution :
    let Λ : Fin 3 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 3]
    let Λ' : Fin 3 → ℝ → ℝ := ![fun _ ↦ 3, fun _ ↦ 4, fun _ ↦ 9 / 2]
    let u : (Fin 3 → ℝ) → ℝ := fun x ↦ x 1 * Real.exp (2 * x 0) + x 2 * Real.exp (x 0)
    let x₀ : Fin 3 → ℝ := ![0, 1, 1]
    ∀ (V : Set (Fin 3 → ℝ)), IsOpen V → x₀ ∈ V →
      ∀ (v : (Fin 3 → ℝ) → ℝ), ContDiffOn ℝ 2 v V → coordDeriv 0 v x₀ ≠ 0 →
        ¬ (∀ x ∈ V, ∀ i j : Fin 3,
          Λ i (x i) * Λ' j (x j) * coordDeriv i u x * coordDeriv j v x =
            Λ j (x j) * Λ' i (x i) * coordDeriv j u x * coordDeriv i v x) := by
  intro Λ Λ' u x₀ V hV hx₀ v hv hv0 hrel
  have hv_at : ContDiffAt ℝ 2 v x₀ := hv.contDiffAt (hV.mem_nhds hx₀)
  have hdv : ∀ k : Fin 3, DifferentiableAt ℝ (coordDeriv k v) x₀ :=
    fun k ↦ differentiableAt_coordDeriv k hv_at
  have hv1_eq : ∀ x ∈ V, coordDeriv 1 v x = (3 / 4) * Real.exp (x 0) * coordDeriv 2 v x := by
    intro x hx
    have h21 := hrel x hx 2 1
    have hu1 : coordDeriv 0 u x = 2 * x 1 * Real.exp (2 * x 0) + x 2 * Real.exp (x 0) ∧
        coordDeriv 1 u x = Real.exp (2 * x 0) ∧
        coordDeriv 2 u x = Real.exp (x 0) :=
      backlund_ex_u_derivs x
    have h2e : Real.exp (2 * x 0) = Real.exp (x 0) * Real.exp (x 0) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Λ, Λ', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h21
    rw [hu1.2.1, hu1.2.2, h2e] at h21
    have hexp : Real.exp (x 0) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (x 0) *
        (coordDeriv 1 v x - (3 / 4) * Real.exp (x 0) * coordDeriv 2 v x) = 0 := by
      linear_combination (1 / 12 : ℝ) * h21
    linarith [(mul_eq_zero.mp hmul).resolve_left hexp]
  have hv0_eq : ∀ x ∈ V, coordDeriv 0 v x =
      (x 1 * Real.exp (x 0) + (1 / 2) * x 2) * coordDeriv 2 v x := by
    intro x hx
    have h20 := hrel x hx 2 0
    have hu1 : coordDeriv 0 u x = 2 * x 1 * Real.exp (2 * x 0) + x 2 * Real.exp (x 0) ∧
        coordDeriv 1 u x = Real.exp (2 * x 0) ∧
        coordDeriv 2 u x = Real.exp (x 0) :=
      backlund_ex_u_derivs x
    have h2e : Real.exp (2 * x 0) = Real.exp (x 0) * Real.exp (x 0) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [Λ, Λ', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h20
    rw [hu1.1, hu1.2.2, h2e] at h20
    have hexp : Real.exp (x 0) ≠ 0 := (Real.exp_pos _).ne'
    have hmul : Real.exp (x 0) *
        (coordDeriv 0 v x - (x 1 * Real.exp (x 0) + (1 / 2) * x 2) * coordDeriv 2 v x) = 0 := by
      linear_combination (1 / 9 : ℝ) * h20
    linarith [(mul_eq_zero.mp hmul).resolve_left hexp]
  have hv1_ev : coordDeriv 1 v =ᶠ[𝓝 x₀] fun y ↦ ((3 / 4) * Real.exp (y 0)) * coordDeriv 2 v y :=
    Filter.eventually_of_mem (hV.mem_nhds hx₀) fun y hy ↦ hv1_eq y hy
  have hv0_ev : coordDeriv 0 v =ᶠ[𝓝 x₀]
      fun y ↦ (y 1 * Real.exp (y 0) + (1 / 2) * y 2) * coordDeriv 2 v y :=
    Filter.eventually_of_mem (hV.mem_nhds hx₀) fun y hy ↦ hv0_eq y hy
  have hf1 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ (3 / 4) * Real.exp (y 0))
      (((3 / 4) * Real.exp (x₀ 0)) • coordProj (0 : Fin 3)) x₀ := by
    have h := ((Real.hasDerivAt_exp (x₀ 0)).comp_hasFDerivAt x₀
      (coordProj (0 : Fin 3)).hasFDerivAt).const_mul (3 / 4 : ℝ)
    have h_eq : ((3 / 4) * Real.exp (x₀ 0)) • coordProj (0 : Fin 3) =
        (3 / 4 : ℝ) • (Real.exp (x₀ 0) • coordProj (0 : Fin 3)) := by
      ext w; simp [smul_eq_mul]; ring
    rw [h_eq]; exact h
  have hf0 : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1 * Real.exp (y 0) + (1 / 2) * y 2)
      ((x₀ 1 * Real.exp (x₀ 0)) • coordProj (0 : Fin 3) +
          Real.exp (x₀ 0) • coordProj (1 : Fin 3) +
        (1 / 2 : ℝ) • coordProj (2 : Fin 3)) x₀ := by
    have h1 := (coordProj (1 : Fin 3)).hasFDerivAt (x := x₀) |>.fun_mul
      ((Real.hasDerivAt_exp (x₀ 0)).comp_hasFDerivAt x₀ (coordProj (0 : Fin 3)).hasFDerivAt)
    have h2 := (coordProj (2 : Fin 3)).hasFDerivAt (x := x₀) |>.const_mul (1 / 2 : ℝ)
    have hadd := h1.add h2
    have heq_f : (fun y : Fin 3 → ℝ ↦ y 1 * Real.exp (y 0) + (1 / 2) * y 2) =
        fun y ↦ (coordProj (1 : Fin 3)) y * Real.exp ((coordProj (0 : Fin 3)) y) +
          (1 / 2 : ℝ) * (coordProj (2 : Fin 3)) y := by
      rfl
    have heq_d :
        (x₀ 1 * Real.exp (x₀ 0)) • coordProj (0 : Fin 3) +
            Real.exp (x₀ 0) • coordProj (1 : Fin 3) +
            (1 / 2 : ℝ) • coordProj (2 : Fin 3) =
          ((coordProj (1 : Fin 3)) x₀ • (Real.exp (x₀ 0) • coordProj (0 : Fin 3)) +
            Real.exp ((coordProj (0 : Fin 3)) x₀) • coordProj (1 : Fin 3)) +
              (1 / 2 : ℝ) • coordProj (2 : Fin 3) := by
      ext w
      simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    rw [heq_f, heq_d]
    exact hadd
  have hx₀_vals : x₀ 0 = 0 ∧ x₀ 1 = 1 ∧ x₀ 2 = 1 := ⟨rfl, rfl, rfl⟩
  have hv12 : coordDeriv2 1 2 v x₀ = (3 / 4) * coordDeriv2 2 2 v x₀ := by
    rw [coordDeriv2_def, coordDeriv_congr_nhds 2 hv1_ev,
      coordDeriv_mul 2 hf1.differentiableAt (hdv 2), coordDeriv_of_hasFDerivAt 2 hf1,
      ← coordDeriv2_def]
    simp [hx₀_vals, stdBasisVec_def]
  have hv02 : coordDeriv2 0 2 v x₀ =
      (1 / 2) * coordDeriv 2 v x₀ + (3 / 2) * coordDeriv2 2 2 v x₀ := by
    rw [coordDeriv2_def, coordDeriv_congr_nhds 2 hv0_ev,
      coordDeriv_mul 2 hf0.differentiableAt (hdv 2), coordDeriv_of_hasFDerivAt 2 hf0,
      ← coordDeriv2_def]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      stdBasisVec_def, _root_.Pi.single_apply, hx₀_vals, Real.exp_zero]
    norm_num
  have hv10 : coordDeriv2 1 0 v x₀ =
      (3 / 4) * coordDeriv 2 v x₀ + (3 / 4) * coordDeriv2 2 0 v x₀ := by
    rw [coordDeriv2_def, coordDeriv_congr_nhds 0 hv1_ev,
      coordDeriv_mul 0 hf1.differentiableAt (hdv 2), coordDeriv_of_hasFDerivAt 0 hf1,
      ← coordDeriv2_def]
    simp [hx₀_vals, stdBasisVec_def]
  have hv01 : coordDeriv2 0 1 v x₀ =
      coordDeriv 2 v x₀ + (3 / 2) * coordDeriv2 2 1 v x₀ := by
    rw [coordDeriv2_def, coordDeriv_congr_nhds 1 hv0_ev,
      coordDeriv_mul 1 hf0.differentiableAt (hdv 2), coordDeriv_of_hasFDerivAt 1 hf0,
      ← coordDeriv2_def]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      stdBasisVec_def, _root_.Pi.single_apply, hx₀_vals, Real.exp_zero]
    norm_num
  have hcomm10 := coordDeriv2_comm 1 0 hv_at (le_refl 2)
  have hcomm20 := coordDeriv2_comm 2 0 hv_at (le_refl 2)
  have hcomm21 := coordDeriv2_comm 2 1 hv_at (le_refl 2)
  have hv2_zero : coordDeriv 2 v x₀ = 0 := by linarith
  have hv0_at := hv0_eq x₀ hx₀
  rw [hv2_zero, mul_zero] at hv0_at
  exact hv0 hv0_at

end Backlund

end Papers.arxiv_2212_11013
