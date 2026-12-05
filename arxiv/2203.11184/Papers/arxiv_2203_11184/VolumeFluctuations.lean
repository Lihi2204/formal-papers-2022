module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Abgrall, Pratik Rai, Florent Renac, "A
   discontinuous Galerkin spectral element method for a nonconservative compressible
   multicomponent flow model", arXiv:2203.11184, https://arxiv.org/abs/2203.11184, DOI:
   https://doi.org/10.1016/j.jcp.2022.111693. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Papers.arxiv_2203_11184.Entropy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Volume Fluctuations and Contact-Preserving Fluxes

Formalization of Section 4 (intro and Section 4.1) of Abgrall, Rai, Renac (`arXiv:2203.11184`,
eqs. (27)–(28), (30a)–(30d), (33), (36), (38)–(41), Proposition 4.1) under standard Lean axioms
(Section 4.2 entropy-conservative fluctuations are formalized in `ECFluctuations.lean`):
- Leibniz rules for arithmetic means and jumps (`eq. (36)`), together with vector/dot-product
  identities (`arithMean`, `jump`, `jump_mul`, `jump_mul_three`, `jump_dotProduct`).
- General two-point fluctuations (`fluctMinus`, `fluctPlus`, `fluctTilde`, eqs. (27)–(28)) and
  nonconservative matrix splittings (`eqs. (30a)–(30d)`).
- Contact-preserving (CP) fluctuations (`hCP`, `dCPMinus`, `dCPPlus`, eq. (41)): consistency,
  symmetry, nonconservative splitting properties, sufficient conditions (`eqs. (39)–(40)`), and
  discrete material-interface preservation (`prop_material_interface_preserving`) for uniform
  velocity `v₀` and pressure `p₀` in `eqs. (38a)–(38b)` via `gllDiffMatrix` row sums and
  averaged-normal metric identities (`eq. (33)`).
-/

public section

namespace Papers.arxiv_2203_11184

noncomputable section

open scoped Matrix
open NumericalAnalysis.SummationByParts

@[simp]
lemma density_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ) :
    density (∑ i ∈ s, f i) = ∑ i ∈ s, density (f i) := by
  simp only [density_def, Finset.sum_apply]

@[simp]
lemma momentum_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ) (m : Fin d) :
    momentum (∑ i ∈ s, f i) m = ∑ i ∈ s, momentum (f i) m := by
  simp only [momentum_def, Finset.sum_apply]

@[simp]
lemma totalEnergy_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ) :
    totalEnergy (∑ i ∈ s, f i) = ∑ i ∈ s, totalEnergy (f i) := by
  simp only [totalEnergy_def, Finset.sum_apply]

@[simp]
lemma gammaParam_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ) :
    gammaParam (∑ i ∈ s, f i) = ∑ i ∈ s, gammaParam (f i) := by
  simp only [gammaParam_def, Finset.sum_apply]

@[simp]
lemma piParam_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (d + 4) → ℝ) :
    piParam (∑ i ∈ s, f i) = ∑ i ∈ s, piParam (f i) := by
  simp only [piParam_def, Finset.sum_apply]

lemma physFluxDot_add {d : ℕ} (u : Fin (d + 4) → ℝ) (n₁ n₂ : Fin d → ℝ) :
    physFluxDot u (n₁ + n₂) = physFluxDot u n₁ + physFluxDot u n₂ := by
  simp only [physFluxDot_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma physFluxDot_smul {d : ℕ} (u : Fin (d + 4) → ℝ) (c : ℝ) (n : Fin d → ℝ) :
    physFluxDot u (c • n) = c • physFluxDot u n := by
  simp only [physFluxDot_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma physFluxDot_zero {d : ℕ} (u : Fin (d + 4) → ℝ) :
    physFluxDot u 0 = 0 := by
  simp only [physFluxDot_def, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

lemma physFluxDot_sum {d : ℕ} {ι : Type*} (u : Fin (d + 4) → ℝ)
    (s : Finset ι) (n : ι → Fin d → ℝ) :
    physFluxDot u (∑ i ∈ s, n i) = ∑ i ∈ s, physFluxDot u (n i) := by
  induction s using Finset.cons_induction with
  | empty => simp [physFluxDot_zero]
  | cons a s ha ih => simp [Finset.sum_cons, physFluxDot_add, ih]

/-! ### Arithmetic Means, Jumps, and Leibniz Identities (eq. (36)) -/

/-- Arithmetic mean `(a + b) / 2`. -/
def arithMean (a b : ℝ) : ℝ :=
  (a + b) / 2

/-- Jump `b - a` from left state `a` to right state `b`. -/
def jump (a b : ℝ) : ℝ :=
  b - a

/-- Componentwise arithmetic mean of two vectors in `ℝ^m`. -/
def vecArithMean {m : ℕ} (a b : Fin m → ℝ) : Fin m → ℝ :=
  fun i => arithMean (a i) (b i)

/-- Componentwise jump `b - a` of two vectors in `ℝ^m`. -/
def vecJump {m : ℕ} (a b : Fin m → ℝ) : Fin m → ℝ :=
  b - a

lemma arithMean_def (a b : ℝ) : arithMean a b = (a + b) / 2 := by rfl

lemma jump_def (a b : ℝ) : jump a b = b - a := by rfl

lemma vecArithMean_def {m : ℕ} (a b : Fin m → ℝ) :
    vecArithMean a b = fun i => arithMean (a i) (b i) := by rfl

lemma vecJump_def {m : ℕ} (a b : Fin m → ℝ) : vecJump a b = b - a := by rfl

lemma vecArithMean_apply {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :
    vecArithMean a b i = arithMean (a i) (b i) := by rfl

lemma vecJump_apply {m : ℕ} (a b : Fin m → ℝ) (i : Fin m) :
    vecJump a b i = b i - a i := by rfl

@[simp]
lemma arithMean_self (a : ℝ) : arithMean a a = a := by
  rw [arithMean_def]; ring

@[simp]
lemma jump_self (a : ℝ) : jump a a = 0 := by
  rw [jump_def]; ring

@[simp]
lemma vecArithMean_self {m : ℕ} (a : Fin m → ℝ) : vecArithMean a a = a := by
  ext i; simp [vecArithMean_apply]

@[simp]
lemma vecJump_self {m : ℕ} (a : Fin m → ℝ) : vecJump a a = 0 := by
  rw [vecJump_def, sub_self]

lemma arithMean_comm (a b : ℝ) : arithMean a b = arithMean b a := by
  rw [arithMean_def, arithMean_def, add_comm]

lemma vecArithMean_comm {m : ℕ} (a b : Fin m → ℝ) :
    vecArithMean a b = vecArithMean b a := by
  ext i; exact arithMean_comm (a i) (b i)

lemma jump_skew (a b : ℝ) : jump a b = -jump b a := by
  rw [jump_def, jump_def]; ring

lemma vecJump_skew {m : ℕ} (a b : Fin m → ℝ) : vecJump a b = -vecJump b a := by
  rw [vecJump_def, vecJump_def, neg_sub]

lemma arithMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < arithMean a b := by
  rw [arithMean_def]; positivity

/-- Binary Leibniz identity `⟦a b⟧ = \bar{a} ⟦b⟧ + \bar{b} ⟦a⟧` (eq. (36)). -/
theorem jump_mul (aL aR bL bR : ℝ) :
    jump (aL * bL) (aR * bR) =
      arithMean aL aR * jump bL bR + arithMean bL bR * jump aL aR := by
  rw [jump_def, jump_def, jump_def, arithMean_def, arithMean_def]
  ring

/-- Ternary Leibniz identity
`⟦a b c⟧ = \bar{a} (\bar{b} ⟦c⟧ + \bar{c} ⟦b⟧) + \overline{bc} ⟦a⟧` (eq. (36)). -/
theorem jump_mul_three (aL aR bL bR cL cR : ℝ) :
    jump (aL * bL * cL) (aR * bR * cR) =
      arithMean aL aR * (arithMean bL bR * jump cL cR + arithMean cL cR * jump bL bR) +
        arithMean (bL * cL) (bR * cR) * jump aL aR := by
  rw [← jump_mul bL bR cL cR]
  simpa [mul_assoc] using jump_mul aL aR (bL * cL) (bR * cR)

/-- Vector scaling Leibniz identity `⟦a v⟧ = \bar{a} ⟦v⟧ + ⟦a⟧ \bar{v}`. -/
theorem vecJump_smul {m : ℕ} (aL aR : ℝ) (vL vR : Fin m → ℝ) :
    vecJump (aL • vL) (aR • vR) =
      arithMean aL aR • vecJump vL vR + jump aL aR • vecArithMean vL vR := by
  ext i
  simp only [vecJump_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecArithMean_apply,
    jump_def, arithMean_def]
  ring

/-- Dot-product Leibniz identity `⟦a · b⟧ = \bar{a} · ⟦b⟧ + \bar{b} · ⟦a⟧`. -/
theorem jump_dotProduct {m : ℕ} (aL aR bL bR : Fin m → ℝ) :
    jump (aL ⬝ᵥ bL) (aR ⬝ᵥ bR) =
      vecArithMean aL aR ⬝ᵥ vecJump bL bR + vecArithMean bL bR ⬝ᵥ vecJump aL aR := by
  simp only [jump_def, dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := jump_mul (aL i) (aR i) (bL i) (bR i)
  simpa [jump_def, vecArithMean_apply, vecJump_apply] using h

/-- Scalar-dot Leibniz identity `⟦a (b · n)⟧ = \bar{a} (⟦b⟧ · n) + (\bar{b} · n) ⟦a⟧`. -/
theorem jump_mul_dotProduct {m : ℕ} (aL aR : ℝ) (bL bR n : Fin m → ℝ) :
    jump (aL * (bL ⬝ᵥ n)) (aR * (bR ⬝ᵥ n)) =
      arithMean aL aR * (vecJump bL bR ⬝ᵥ n) + (vecArithMean bL bR ⬝ᵥ n) * jump aL aR := by
  have hb : bR ⬝ᵥ n - bL ⬝ᵥ n = vecJump bL bR ⬝ᵥ n := by
    rw [vecJump_def, sub_dotProduct]
  have hmean : arithMean (bL ⬝ᵥ n) (bR ⬝ᵥ n) = vecArithMean bL bR ⬝ᵥ n := by
    rw [arithMean_def, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecArithMean_apply, arithMean_def]; ring
  rw [jump_mul aL aR (bL ⬝ᵥ n) (bR ⬝ᵥ n), jump_def (bL ⬝ᵥ n) (bR ⬝ᵥ n), hb, hmean]

/-- Scaled-vector dot Leibniz identity
`⟦(a v) · n⟧ = \bar{a} (⟦v⟧ · n) + ⟦a⟧ (\bar{v} · n)`. -/
theorem jump_smul_dotProduct {m : ℕ} (aL aR : ℝ) (vL vR n : Fin m → ℝ) :
    jump ((aL • vL) ⬝ᵥ n) ((aR • vR) ⬝ᵥ n) =
      arithMean aL aR * (vecJump vL vR ⬝ᵥ n) + jump aL aR * (vecArithMean vL vR ⬝ᵥ n) := by
  simpa [smul_dotProduct, mul_comm] using jump_mul_dotProduct aL aR vL vR n

lemma kinetic_energy_cancellation {d : ℕ} (ζL ζR : ℝ) (vL vR : Fin d → ℝ) :
    -(jump (ζL * (vL ⬝ᵥ vL) / 2) (ζR * (vR ⬝ᵥ vR) / 2)) +
        vecArithMean vL vR ⬝ᵥ vecJump (ζL • vL) (ζR • vR) -
        jump ζL ζR * (vL ⬝ᵥ vR) / 2 = 0 := by
  simp only [jump_def, vecJump_def, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    vecArithMean_apply, arithMean_def, Finset.sum_div, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

/-! ### Fluctuation Framework (eqs. (27)–(28)) and Nonconservative Splittings (eqs. (30a)–(30d)) -/

/-- Left-side numerical fluctuation `D⁻_X(u⁻, u⁺, n) = h_X(u⁻, u⁺, n) - f(u⁻)·n + d⁻_X`
(eq. (27a)). -/
def fluctMinus {d : ℕ}
    (hFlux dMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  hFlux uL uR n - physFluxDot uL n + dMinus uL uR n

/-- Right-side numerical fluctuation `D⁺_X(u⁻, u⁺, n) = f(u⁺)·n - h_X(u⁻, u⁺, n) + d⁺_X`
(eq. (27b)). -/
def fluctPlus {d : ℕ}
    (hFlux dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  physFluxDot uR n - hFlux uL uR n + dPlus uL uR n

/-- Symmetrized volume fluctuation `\tilde{D}_X(u⁻, u⁺, n) = D⁻_X(u⁻, u⁺, n) - D⁺_X(u⁺, u⁻, n)`
(eq. (28a)). -/
def fluctTilde {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  fluctMinus hFlux dMinus uL uR n - fluctPlus hFlux dPlus uR uL n

/-- Reduced volume fluctuation `h_X(u⁻, u⁺, n) + h_X(u⁺, u⁻, n) + d⁻_X(u⁻, u⁺, n) -
d⁺_X(u⁺, u⁻, n)` appearing in eq. (28b); coincides with `fluctTilde` inside the DGSEM volume
sum whenever the averaged-normal metric identity (eq. (33)) holds. -/
def fluctTildeRed {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  hFlux uL uR n + hFlux uR uL n + dMinus uL uR n - dPlus uR uL n

lemma fluctMinus_def {d : ℕ}
    (hFlux dMinus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    fluctMinus hFlux dMinus uL uR n = hFlux uL uR n - physFluxDot uL n + dMinus uL uR n := by
  rfl

lemma fluctPlus_def {d : ℕ}
    (hFlux dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    fluctPlus hFlux dPlus uL uR n = physFluxDot uR n - hFlux uL uR n + dPlus uL uR n := by
  rfl

lemma fluctTilde_def {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    fluctTilde hFlux dMinus dPlus uL uR n =
      fluctMinus hFlux dMinus uL uR n - fluctPlus hFlux dPlus uR uL n := by
  rfl

lemma fluctTildeRed_def {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    fluctTildeRed hFlux dMinus dPlus uL uR n =
      hFlux uL uR n + hFlux uR uL n + dMinus uL uR n - dPlus uR uL n := by
  rfl

/-- Exact pointwise expansion of `fluctTilde` (eq. (28a) expanded via eq. (27)). Note that
compared with the reduced form eq. (28b) (`fluctTildeRed`), `-2 f(u⁻)·n` cancels only after summing
both `ξ` and `η` volume terms using the metric identity eq. (33). -/
theorem fluctTilde_eq {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    fluctTilde hFlux dMinus dPlus uL uR n =
      hFlux uL uR n + hFlux uR uL n - (2 : ℝ) • physFluxDot uL n +
        dMinus uL uR n - dPlus uR uL n := by
  rw [fluctTilde_def, fluctMinus_def, fluctPlus_def, two_smul]
  abel

lemma fluctTilde_eq_fluctTildeRed_sub {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    fluctTilde hFlux dMinus dPlus uL uR n =
      fluctTildeRed hFlux dMinus dPlus uL uR n - (2 : ℝ) • physFluxDot uL n := by
  rw [fluctTilde_eq, fluctTildeRed_def]
  abel

/-- For symmetric conservative flux `h_X`, `fluctTildeRed` simplifies to
`2 h_X(u⁻, u⁺, n) + d⁻_X(u⁻, u⁺, n) - d⁺_X(u⁺, u⁻, n)` (yielding eqs. (38a)–(38b)). -/
theorem fluctTildeRed_eq_of_symmetric {d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    {uL uR : Fin (d + 4) → ℝ} {n : Fin d → ℝ}
    (hsym : hFlux uR uL n = hFlux uL uR n) :
    fluctTildeRed hFlux dMinus dPlus uL uR n =
      (2 : ℝ) • hFlux uL uR n + dMinus uL uR n - dPlus uR uL n := by
  rw [fluctTildeRed_def, hsym, ← two_smul ℝ (hFlux uL uR n)]

/-- Left nonconservative splitting matrix `\mathcal{C}⁻(u⁻, u⁺, n) = (1/2) c(u⁻) n`
(eq. (30a)). -/
def nonconsSplitMinus {d : ℕ} (uL _uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  (1 / 2 : ℝ) • nonconsMatrix uL n

/-- Right nonconservative splitting matrix `\mathcal{C}⁺(u⁻, u⁺, n) = (1/2) c(u⁺) n`
(eq. (30a)). -/
def nonconsSplitPlus {d : ℕ} (_uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  (1 / 2 : ℝ) • nonconsMatrix uR n

/-- Combined splitting matrix `\mathcal{C} = \mathcal{C}⁺ + \mathcal{C}⁻` (eq. (30b)). -/
def nonconsSplitSum {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    Matrix (Fin (d + 4)) (Fin (d + 4)) ℝ :=
  nonconsSplitPlus uL uR n + nonconsSplitMinus uL uR n

lemma nonconsSplitMinus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    nonconsSplitMinus uL uR n = (1 / 2 : ℝ) • nonconsMatrix uL n := by rfl

lemma nonconsSplitPlus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    nonconsSplitPlus uL uR n = (1 / 2 : ℝ) • nonconsMatrix uR n := by rfl

lemma nonconsSplitSum_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    nonconsSplitSum uL uR n = nonconsSplitPlus uL uR n + nonconsSplitMinus uL uR n := by rfl

/-- Symmetrized splitting identity `\mathcal{C}(u⁻, u⁺, n) + \mathcal{C}(u⁺, u⁻, n) =
c(u⁻) n + c(u⁺) n` (eq. (30c)). -/
theorem nonconsSplitSum_add_swap {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    nonconsSplitSum uL uR n + nonconsSplitSum uR uL n =
      nonconsMatrix uL n + nonconsMatrix uR n := by
  rw [nonconsSplitSum_def, nonconsSplitSum_def, nonconsSplitPlus_def, nonconsSplitMinus_def,
    nonconsSplitPlus_def, nonconsSplitMinus_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Consistency of the combined splitting matrix `\mathcal{C}(u, u, n) = c(u) n` (eq. (30d)). -/
theorem nonconsSplitSum_self {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    nonconsSplitSum u u n = nonconsMatrix u n := by
  rw [nonconsSplitSum_def, nonconsSplitPlus_def, nonconsSplitMinus_def, ← add_smul]
  norm_num

/-! ### Section 4.1: Contact-Preserving (CP) Numerical Fluctuations -/

/-- Contact-preserving conservative numerical flux `h_{cp}(u⁻, u⁺, n)` (eq. (41)). -/
def hCP {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  let ρBar := arithMean (density uL) (density uR)
  let vBar := vecArithMean (velocity uL) (velocity uR)
  let pBar := arithMean (pressure uL) (pressure uR)
  let ρEBar := arithMean (totalEnergy uL) (totalEnergy uR)
  mkState
    (ρBar * (vBar ⬝ᵥ n))
    ((ρBar * (vBar ⬝ᵥ n)) • vBar + pBar • n)
    ((ρEBar + pBar) * (vBar ⬝ᵥ n))
    0
    0

/-- Left contact-preserving nonconservative fluctuation `d⁻_{cp}(u⁻, u⁺, n)` (eq. (41)). -/
def dCPMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  mkState 0 0 0
    ((1 / 2 : ℝ) * (velocity uL ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR))
    ((1 / 2 : ℝ) * (velocity uL ⬝ᵥ n) * jump (piParam uL) (piParam uR))

/-- Right contact-preserving nonconservative fluctuation `d⁺_{cp}(u⁻, u⁺, n)` (eq. (41)). -/
def dCPPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) : Fin (d + 4) → ℝ :=
  mkState 0 0 0
    ((1 / 2 : ℝ) * (velocity uR ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR))
    ((1 / 2 : ℝ) * (velocity uR ⬝ᵥ n) * jump (piParam uL) (piParam uR))

lemma hCP_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    hCP uL uR n =
      mkState
        (arithMean (density uL) (density uR) * (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n))
        ((arithMean (density uL) (density uR) *
            (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n)) •
            vecArithMean (velocity uL) (velocity uR) +
          arithMean (pressure uL) (pressure uR) • n)
        ((arithMean (totalEnergy uL) (totalEnergy uR) + arithMean (pressure uL) (pressure uR)) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n))
        0 0 := by
  rfl

lemma dCPMinus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPMinus uL uR n =
      mkState 0 0 0
        ((1 / 2 : ℝ) * (velocity uL ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR))
        ((1 / 2 : ℝ) * (velocity uL ⬝ᵥ n) * jump (piParam uL) (piParam uR)) := by
  rfl

lemma dCPPlus_def {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPPlus uL uR n =
      mkState 0 0 0
        ((1 / 2 : ℝ) * (velocity uR ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR))
        ((1 / 2 : ℝ) * (velocity uR ⬝ᵥ n) * jump (piParam uL) (piParam uR)) := by
  rfl

@[simp]
lemma density_hCP {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    density (hCP uL uR n) =
      arithMean (density uL) (density uR) *
        (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) := by
  rw [hCP_def, density_mkState]

@[simp]
lemma momentum_hCP {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (i : Fin d) :
    momentum (hCP uL uR n) i =
      arithMean (density uL) (density uR) *
          (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) *
          vecArithMean (velocity uL) (velocity uR) i +
        arithMean (pressure uL) (pressure uR) * n i := by
  rw [hCP_def, momentum_mkState, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]

@[simp]
lemma totalEnergy_hCP {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    totalEnergy (hCP uL uR n) =
      (arithMean (totalEnergy uL) (totalEnergy uR) + arithMean (pressure uL) (pressure uR)) *
        (vecArithMean (velocity uL) (velocity uR) ⬝ᵥ n) := by
  rw [hCP_def, totalEnergy_mkState]

@[simp]
lemma gammaParam_hCP {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (hCP uL uR n) = 0 := by
  rw [hCP_def, gammaParam_mkState]

@[simp]
lemma piParam_hCP {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (hCP uL uR n) = 0 := by
  rw [hCP_def, piParam_mkState]

@[simp]
lemma density_dCPMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    density (dCPMinus uL uR n) = 0 := by
  rw [dCPMinus_def, density_mkState]

@[simp]
lemma momentum_dCPMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (i : Fin d) :
    momentum (dCPMinus uL uR n) i = 0 := by
  rw [dCPMinus_def, momentum_mkState, Pi.zero_apply]

@[simp]
lemma totalEnergy_dCPMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    totalEnergy (dCPMinus uL uR n) = 0 := by
  rw [dCPMinus_def, totalEnergy_mkState]

@[simp]
lemma gammaParam_dCPMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (dCPMinus uL uR n) =
      (1 / 2 : ℝ) * (velocity uL ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR) := by
  rw [dCPMinus_def, gammaParam_mkState]

@[simp]
lemma piParam_dCPMinus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (dCPMinus uL uR n) =
      (1 / 2 : ℝ) * (velocity uL ⬝ᵥ n) * jump (piParam uL) (piParam uR) := by
  rw [dCPMinus_def, piParam_mkState]

@[simp]
lemma density_dCPPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    density (dCPPlus uL uR n) = 0 := by
  rw [dCPPlus_def, density_mkState]

@[simp]
lemma momentum_dCPPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (i : Fin d) :
    momentum (dCPPlus uL uR n) i = 0 := by
  rw [dCPPlus_def, momentum_mkState, Pi.zero_apply]

@[simp]
lemma totalEnergy_dCPPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    totalEnergy (dCPPlus uL uR n) = 0 := by
  rw [dCPPlus_def, totalEnergy_mkState]

@[simp]
lemma gammaParam_dCPPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    gammaParam (dCPPlus uL uR n) =
      (1 / 2 : ℝ) * (velocity uR ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR) := by
  rw [dCPPlus_def, gammaParam_mkState]

@[simp]
lemma piParam_dCPPlus {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    piParam (dCPPlus uL uR n) =
      (1 / 2 : ℝ) * (velocity uR ⬝ᵥ n) * jump (piParam uL) (piParam uR) := by
  rw [dCPPlus_def, piParam_mkState]

/-- Symmetry of `hCP` on all pairs of states. -/
theorem isSymmetricFlux_hCP (d : ℕ) (n : Fin d → ℝ) :
    IsSymmetricFlux Set.univ (fun uL uR => hCP uL uR n) := by
  intro uL _ uR _
  apply state_ext
  · simp [arithMean_comm, vecArithMean_comm]
  · ext i; simp [arithMean_comm, vecArithMean_comm]
  · simp [arithMean_comm, vecArithMean_comm]
  · simp
  · simp

/-- Consistency of `hCP` with the physical flux `physFluxDot u n` on `Ω_GM`. -/
theorem isConsistentFlux_hCP (d : ℕ) (n : Fin d → ℝ) :
    IsConsistentFlux (admissibleSet d) (fun u => physFluxDot u n) (fun uL uR => hCP uL uR n) := by
  intro u hu
  dsimp only
  rw [mem_admissibleSet_iff] at hu
  rw [physFluxDot_apply hu.density_ne_zero]
  apply state_ext
  · simp
  · ext i
    simp [momentum_eq_density_mul_velocity hu.density_ne_zero i]
    ring
  · simp
  · simp
  · simp

/-- Consistency of `dCPMinus` on the diagonal `u⁻ = u⁺`. -/
@[simp]
theorem dCPMinus_self {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPMinus u u n = 0 := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

/-- Consistency of `dCPPlus` on the diagonal `u⁻ = u⁺`. -/
@[simp]
theorem dCPPlus_self {d : ℕ} (u : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPPlus u u n = 0 := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp
  · simp

theorem isConsistentFlux_dCPMinus (d : ℕ) (n : Fin d → ℝ) :
    IsConsistentFlux (admissibleSet d) (fun _ => 0) (fun uL uR => dCPMinus uL uR n) :=
  fun u _ => dCPMinus_self u n

theorem isConsistentFlux_dCPPlus (d : ℕ) (n : Fin d → ℝ) :
    IsConsistentFlux (admissibleSet d) (fun _ => 0) (fun uL uR => dCPPlus uL uR n) :=
  fun u _ => dCPPlus_self u n

/-- Nonconservative splitting relation `d⁻_{cp}(u⁻, u⁺, n) = \mathcal{C}⁻ ⟦u⟧` (eq. (30a)). -/
theorem dCPMinus_eq_split {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPMinus uL uR n = nonconsSplitMinus uL uR n *ᵥ (uR - uL) := by
  rw [nonconsSplitMinus_def, Matrix.smul_mulVec, nonconsMatrix_mulVec]
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp [jump_def]; ring
  · simp [jump_def]; ring

/-- Nonconservative splitting relation `d⁺_{cp}(u⁻, u⁺, n) = \mathcal{C}⁺ ⟦u⟧` (eq. (30a)). -/
theorem dCPPlus_eq_split {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPPlus uL uR n = nonconsSplitPlus uL uR n *ᵥ (uR - uL) := by
  rw [nonconsSplitPlus_def, Matrix.smul_mulVec, nonconsMatrix_mulVec]
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp [jump_def]; ring
  · simp [jump_def]; ring

lemma dCPMinus_sub_dCPPlus_swap {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    dCPMinus uL uR n - dCPPlus uR uL n =
      mkState 0 0 0
        ((velocity uL ⬝ᵥ n) * jump (gammaParam uL) (gammaParam uR))
        ((velocity uL ⬝ᵥ n) * jump (piParam uL) (piParam uR)) := by
  apply state_ext
  · simp
  · ext i; simp
  · simp
  · simp [jump_def]; ring
  · simp [jump_def]; ring

/-- Sufficient velocity condition (eq. (39)) for `hCP`, in general and for uniform `(v₀, p₀)`. -/
theorem hCP_sufficient_velocity {d : ℕ} (uL uR : Fin (d + 4) → ℝ) (n : Fin d → ℝ) :
    momentum (hCP uL uR n) =
        density (hCP uL uR n) • vecArithMean (velocity uL) (velocity uR) +
          arithMean (pressure uL) (pressure uR) • n ∧
      (∀ v₀ p₀, velocity uL = v₀ → velocity uR = v₀ → pressure uL = p₀ → pressure uR = p₀ →
        momentum (hCP uL uR n) = density (hCP uL uR n) • v₀ + p₀ • n) := by
  refine ⟨?_, ?_⟩
  · ext i
    simp [mul_comm]
  · intro v₀ p₀ hvL hvR hpL hpR
    ext i
    simp [hvL, hvR, hpL, hpR, mul_comm]

/-- Sufficient pressure condition (eq. (40)) for `hCP`, `dCPMinus`, and `dCPPlus` under uniform
velocity `v₀` and pressure `p₀`. -/
theorem hCP_sufficient_pressure {d : ℕ} {uL uR : Fin (d + 4) → ℝ}
    (huL : Admissible uL) (huR : Admissible uR) {v₀ : Fin d → ℝ} {p₀ : ℝ}
    (hvL : velocity uL = v₀) (hvR : velocity uR = v₀)
    (hpL : pressure uL = p₀) (hpR : pressure uR = p₀) (n : Fin d → ℝ) :
    totalEnergy (hCP uL uR n) - (totalEnergy uL + p₀) * (v₀ ⬝ᵥ n) =
      ((v₀ ⬝ᵥ v₀) / 2) * (density (hCP uL uR n) - density uL * (v₀ ⬝ᵥ n)) +
        (p₀ / 2) *
          (gammaParam (dCPMinus uL uR n) - gammaParam (dCPPlus uR uL n)) +
        (1 / 2 : ℝ) *
          (piParam (dCPMinus uL uR n) - piParam (dCPPlus uR uL n)) := by
  have hEL : totalEnergy uL =
      p₀ * gammaParam uL + piParam uL + (1 / 2 : ℝ) * density uL * (v₀ ⬝ᵥ v₀) := by
    rw [totalEnergy_eq_internal_add_kinetic huL.density_ne_zero,
      internalEnergyDensity_eq_pressure_mul_gammaParam huL.gammaParam_ne_zero, hvL, hpL]
  have hER : totalEnergy uR =
      p₀ * gammaParam uR + piParam uR + (1 / 2 : ℝ) * density uR * (v₀ ⬝ᵥ v₀) := by
    rw [totalEnergy_eq_internal_add_kinetic huR.density_ne_zero,
      internalEnergyDensity_eq_pressure_mul_gammaParam huR.gammaParam_ne_zero, hvR, hpR]
  simp only [totalEnergy_hCP, density_hCP, gammaParam_dCPMinus, gammaParam_dCPPlus,
    piParam_dCPMinus, piParam_dCPPlus, hvL, hvR, hpL, hpR, vecArithMean_self, arithMean_self,
    arithMean_def, jump_def]
  rw [hEL, hER]
  ring

/-- Metric identity for averaged contravariant normals (eq. (33)) derived from eq. (20) using
`sum_gllDiffMatrix_row`. -/
theorem metricIdentity_avgNormals {P d : ℕ}
    (metricXi metricEta : Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hMet20 : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • metricXi k j + gllDiffMatrix P j k • metricEta i k) = 0)
    (i j : Fin (P + 1)) :
    let nXi : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ) :=
      fun a b c => (1 / 2 : ℝ) • (metricXi a c + metricXi b c)
    let nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ) :=
      fun a b c => (1 / 2 : ℝ) • (metricEta a b + metricEta a c)
    ∑ k : Fin (P + 1),
      (gllDiffMatrix P i k • nXi i k j + gllDiffMatrix P j k • nEta i j k) = 0 := by
  dsimp only
  have hi := sum_gllDiffMatrix_row P i
  have hj := sum_gllDiffMatrix_row P j
  have h20 := hMet20 i j
  ext m
  have hi' : (∑ k : Fin (P + 1), gllDiffMatrix P i k * metricXi i j m) = 0 := by
    rw [← Finset.sum_mul, hi, zero_mul]
  have hj' : (∑ k : Fin (P + 1), gllDiffMatrix P j k * metricEta i j m) = 0 := by
    rw [← Finset.sum_mul, hj, zero_mul]
  have h20m : (∑ k : Fin (P + 1),
      (gllDiffMatrix P i k * metricXi k j m + gllDiffMatrix P j k * metricEta i k m)) = 0 := by
    simpa [Finset.sum_apply] using congrFun h20 m
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hrew : (∑ k : Fin (P + 1),
      (gllDiffMatrix P i k * ((1 / 2 : ℝ) * (metricXi i j m + metricXi k j m)) +
        gllDiffMatrix P j k * ((1 / 2 : ℝ) * (metricEta i j m + metricEta i k m)))) =
      (1 / 2 : ℝ) * (∑ k : Fin (P + 1), gllDiffMatrix P i k * metricXi i j m) +
        (1 / 2 : ℝ) * (∑ k : Fin (P + 1), gllDiffMatrix P j k * metricEta i j m) +
        (1 / 2 : ℝ) * (∑ k : Fin (P + 1),
          (gllDiffMatrix P i k * metricXi k j m + gllDiffMatrix P j k * metricEta i k m)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrew, hi', hj', h20m]
  ring

/-- Tensor-product DGSEM volume fluctuation sum at node `(i, j)` for any `(h_X, d⁻_X, d⁺_X)`
(eq. (26) / eq. (28a) without surface terms). -/
def dgsemVolumeFluctSum {P d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  ∑ k : Fin (P + 1),
    (gllDiffMatrix P i k • fluctTilde hFlux dMinus dPlus (U i j) (U k j) (nXi i k j) +
      gllDiffMatrix P j k • fluctTilde hFlux dMinus dPlus (U i j) (U i k) (nEta i j k))

lemma dgsemVolumeFluctSum_def {P d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (i j : Fin (P + 1)) :
    dgsemVolumeFluctSum hFlux dMinus dPlus U nXi nEta i j =
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • fluctTilde hFlux dMinus dPlus (U i j) (U k j) (nXi i k j) +
          gllDiffMatrix P j k • fluctTilde hFlux dMinus dPlus (U i j) (U i k) (nEta i j k)) := by
  rfl

/-- Reduced tensor-product DGSEM volume fluctuation sum using `fluctTildeRed` (eq. (28b)). -/
def dgsemVolumeFluctSumRed {P d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (i j : Fin (P + 1)) : Fin (d + 4) → ℝ :=
  ∑ k : Fin (P + 1),
    (gllDiffMatrix P i k • fluctTildeRed hFlux dMinus dPlus (U i j) (U k j) (nXi i k j) +
      gllDiffMatrix P j k • fluctTildeRed hFlux dMinus dPlus (U i j) (U i k) (nEta i j k))

lemma dgsemVolumeFluctSumRed_def {P d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (i j : Fin (P + 1)) :
    dgsemVolumeFluctSumRed hFlux dMinus dPlus U nXi nEta i j =
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • fluctTildeRed hFlux dMinus dPlus (U i j) (U k j) (nXi i k j) +
          gllDiffMatrix P j k •
            fluctTildeRed hFlux dMinus dPlus (U i j) (U i k) (nEta i j k)) := by
  rfl

/-- Equivalence of the raw (`fluctTilde`, eq. (28a)) and reduced (`fluctTildeRed`, eq. (28b))
DGSEM volume sums under the averaged-normal metric identity (eq. (33)). -/
theorem dgsemVolumeFluctSum_eq_reduced {P d : ℕ}
    (hFlux dMinus dPlus :
      (Fin (d + 4) → ℝ) → (Fin (d + 4) → ℝ) → (Fin d → ℝ) → (Fin (d + 4) → ℝ))
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    (hMet : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • nXi i k j + gllDiffMatrix P j k • nEta i j k) = 0)
    (i j : Fin (P + 1)) :
    dgsemVolumeFluctSum hFlux dMinus dPlus U nXi nEta i j =
      dgsemVolumeFluctSumRed hFlux dMinus dPlus U nXi nEta i j := by
  have hfluxZero :
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • physFluxDot (U i j) (nXi i k j) +
          gllDiffMatrix P j k • physFluxDot (U i j) (nEta i j k)) = 0 := by
    calc ∑ k : Fin (P + 1),
          (gllDiffMatrix P i k • physFluxDot (U i j) (nXi i k j) +
            gllDiffMatrix P j k • physFluxDot (U i j) (nEta i j k))
        = ∑ k : Fin (P + 1),
            physFluxDot (U i j)
              (gllDiffMatrix P i k • nXi i k j + gllDiffMatrix P j k • nEta i j k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [physFluxDot_add, physFluxDot_smul, physFluxDot_smul]
      _ = physFluxDot (U i j)
            (∑ k : Fin (P + 1),
              (gllDiffMatrix P i k • nXi i k j + gllDiffMatrix P j k • nEta i j k)) := by
          rw [physFluxDot_sum]
      _ = 0 := by
          rw [hMet i j, physFluxDot_zero]
  calc dgsemVolumeFluctSum hFlux dMinus dPlus U nXi nEta i j
      = ∑ k : Fin (P + 1),
          ((gllDiffMatrix P i k • fluctTildeRed hFlux dMinus dPlus (U i j) (U k j) (nXi i k j) +
            gllDiffMatrix P j k • fluctTildeRed hFlux dMinus dPlus (U i j) (U i k) (nEta i j k)) -
            (2 : ℝ) • (gllDiffMatrix P i k • physFluxDot (U i j) (nXi i k j) +
              gllDiffMatrix P j k • physFluxDot (U i j) (nEta i j k))) := by
        rw [dgsemVolumeFluctSum_def]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fluctTilde_eq_fluctTildeRed_sub, fluctTilde_eq_fluctTildeRed_sub]
        ext m
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ = dgsemVolumeFluctSumRed hFlux dMinus dPlus U nXi nEta i j -
          (2 : ℝ) • ∑ k : Fin (P + 1),
            (gllDiffMatrix P i k • physFluxDot (U i j) (nXi i k j) +
              gllDiffMatrix P j k • physFluxDot (U i j) (nEta i j k)) := by
        rw [Finset.sum_sub_distrib, dgsemVolumeFluctSumRed_def, Finset.smul_sum]
    _ = dgsemVolumeFluctSumRed hFlux dMinus dPlus U nXi nEta i j := by
        rw [hfluxZero, smul_zero, sub_zero]

/-- Proposition 4.1 (`prop: chap 5 material-interface preserving fluctuation flux`):
under uniform velocity `v₀` and uniform pressure `p₀` across all GLL nodes in an element `κ`
(discontinuities in `ρ, Γ, Π` need not align with element faces), the CP volume fluctuations
(`hCP`, `dCPMinus`, `dCPPlus`) vanish in both the velocity-preservation sum (`ρ d_t v = 0`) and
the pressure-preservation sum (`Γ d_t p = 0`), and preserve uniform `(v₀, p₀)` in eqs. (38a)–(38b).
-/
theorem prop_material_interface_preserving {P d : ℕ}
    (U : Fin (P + 1) → Fin (P + 1) → (Fin (d + 4) → ℝ))
    (nXi nEta : Fin (P + 1) → Fin (P + 1) → Fin (P + 1) → (Fin d → ℝ))
    {v₀ : Fin d → ℝ} {p₀ : ℝ}
    (hAdm : ∀ a b : Fin (P + 1), Admissible (U a b))
    (hv : ∀ a b : Fin (P + 1), velocity (U a b) = v₀)
    (hp : ∀ a b : Fin (P + 1), pressure (U a b) = p₀)
    (hMet : ∀ i j : Fin (P + 1),
      ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • nXi i k j + gllDiffMatrix P j k • nEta i j k) = 0)
    (i j : Fin (P + 1)) :
    let res := dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j
    (momentum res - density res • v₀ = 0) ∧
    (totalEnergy res - ((v₀ ⬝ᵥ v₀) / 2) * density res - p₀ * gammaParam res -
        piParam res = 0) ∧
    (∀ (c : ℝ) (dU : Fin (d + 4) → ℝ), c ≠ 0 → c • dU + res = 0 →
      momentum dU - density dU • v₀ = 0 ∧
      totalEnergy dU - ((v₀ ⬝ᵥ v₀) / 2) * density dU - p₀ * gammaParam dU -
        piParam dU = 0) := by
  dsimp only
  have hsymXi : ∀ k, hCP (U k j) (U i j) (nXi i k j) = hCP (U i j) (U k j) (nXi i k j) :=
    fun k => isSymmetricFlux_hCP d (nXi i k j) (U k j) (Set.mem_univ _) (U i j) (Set.mem_univ _)
  have hsymEta : ∀ k, hCP (U i k) (U i j) (nEta i j k) = hCP (U i j) (U i k) (nEta i j k) :=
    fun k => isSymmetricFlux_hCP d (nEta i j k) (U i k) (Set.mem_univ _) (U i j) (Set.mem_univ _)
  have hMetCoord : ∀ m : Fin d,
      (∑ k : Fin (P + 1),
        (gllDiffMatrix P i k * nXi i k j m + gllDiffMatrix P j k * nEta i j k m)) = 0 := by
    intro m
    simpa [Finset.sum_apply] using congrFun (hMet i j) m
  have hMetDot :
      (∑ k : Fin (P + 1),
        (gllDiffMatrix P i k * (v₀ ⬝ᵥ nXi i k j) +
          gllDiffMatrix P j k * (v₀ ⬝ᵥ nEta i j k))) = 0 := by
    have hdot : (v₀ ⬝ᵥ ∑ k : Fin (P + 1),
        (gllDiffMatrix P i k • nXi i k j + gllDiffMatrix P j k • nEta i j k)) = 0 := by
      rw [hMet i j, dotProduct_zero]
    rw [← hdot]
    simp only [dotProduct, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring
  have hVelTerm : ∀ (a b : Fin (d + 4) → ℝ) (n : Fin d → ℝ) (m : Fin d),
      hCP b a n = hCP a b n → velocity a = v₀ → velocity b = v₀ →
      pressure a = p₀ → pressure b = p₀ →
      momentum (fluctTildeRed hCP dCPMinus dCPPlus a b n) m -
        density (fluctTildeRed hCP dCPMinus dCPPlus a b n) * v₀ m = 2 * p₀ * n m := by
    intro a b n m hsym hva hvb hpa hpb
    rw [fluctTildeRed_eq_of_symmetric hCP dCPMinus dCPPlus hsym]
    simp only [momentum_add, momentum_sub, momentum_smul, density_add, density_sub, density_smul,
      momentum_dCPMinus, momentum_dCPPlus, density_dCPMinus, density_dCPPlus, add_zero, sub_zero]
    have hmom := congrFun ((hCP_sufficient_velocity a b n).2 v₀ p₀ hva hvb hpa hpb) m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmom
    rw [hmom]
    ring
  have hVel :
      momentum (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j) -
        density (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j) • v₀ = 0 := by
    rw [dgsemVolumeFluctSum_eq_reduced hCP dCPMinus dCPPlus U nXi nEta hMet i j,
      dgsemVolumeFluctSumRed_def]
    ext m
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, momentum_sum, density_sum,
      momentum_add, momentum_smul, density_add, density_smul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    have hsum :
        (∑ k : Fin (P + 1),
          (gllDiffMatrix P i k * momentum (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U k j)
              (nXi i k j)) m +
            gllDiffMatrix P j k * momentum (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U i k)
              (nEta i j k)) m -
          (gllDiffMatrix P i k * density (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U k j)
              (nXi i k j)) +
            gllDiffMatrix P j k * density (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U i k)
              (nEta i j k))) * v₀ m)) =
        (2 * p₀) * (∑ k : Fin (P + 1),
          (gllDiffMatrix P i k * nXi i k j m + gllDiffMatrix P j k * nEta i j k m)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := hVelTerm (U i j) (U k j) (nXi i k j) m (hsymXi k) (hv i j) (hv k j)
        (hp i j) (hp k j)
      have h2 := hVelTerm (U i j) (U i k) (nEta i j k) m (hsymEta k) (hv i j) (hv i k)
        (hp i j) (hp i k)
      linear_combination gllDiffMatrix P i k * h1 + gllDiffMatrix P j k * h2
    rw [hsum, hMetCoord m, mul_zero]
  have hPresTerm : ∀ (a b : Fin (d + 4) → ℝ) (n : Fin d → ℝ),
      hCP b a n = hCP a b n → Admissible a → Admissible b →
      velocity a = v₀ → velocity b = v₀ → pressure a = p₀ → pressure b = p₀ →
      totalEnergy (fluctTildeRed hCP dCPMinus dCPPlus a b n) -
        ((v₀ ⬝ᵥ v₀) / 2) * density (fluctTildeRed hCP dCPMinus dCPPlus a b n) -
        p₀ * gammaParam (fluctTildeRed hCP dCPMinus dCPPlus a b n) -
        piParam (fluctTildeRed hCP dCPMinus dCPPlus a b n) =
        2 * (totalEnergy a + p₀ - ((v₀ ⬝ᵥ v₀) / 2) * density a) * (v₀ ⬝ᵥ n) := by
    intro a b n hsym ha hb hva hvb hpa hpb
    rw [fluctTildeRed_eq_of_symmetric hCP dCPMinus dCPPlus hsym]
    simp only [totalEnergy_add, totalEnergy_sub, totalEnergy_smul, density_add, density_sub,
      density_smul, gammaParam_add, gammaParam_sub, gammaParam_smul, piParam_add, piParam_sub,
      piParam_smul, totalEnergy_dCPMinus, totalEnergy_dCPPlus, density_dCPMinus,
      density_dCPPlus, gammaParam_hCP, piParam_hCP, add_zero, sub_zero, mul_zero, zero_add]
    have hpSuff := hCP_sufficient_pressure ha hb hva hvb hpa hpb n
    linear_combination 2 * hpSuff
  have hPres :
      totalEnergy (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j) -
        ((v₀ ⬝ᵥ v₀) / 2) * density (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j) -
        p₀ * gammaParam (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j) -
        piParam (dgsemVolumeFluctSum hCP dCPMinus dCPPlus U nXi nEta i j) = 0 := by
    rw [dgsemVolumeFluctSum_eq_reduced hCP dCPMinus dCPPlus U nXi nEta hMet i j,
      dgsemVolumeFluctSumRed_def]
    simp only [totalEnergy_sum, density_sum, gammaParam_sum, piParam_sum, totalEnergy_add,
      totalEnergy_smul, density_add, density_smul, gammaParam_add, gammaParam_smul, piParam_add,
      piParam_smul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum :
        (∑ k : Fin (P + 1),
          (gllDiffMatrix P i k * totalEnergy (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U k j)
              (nXi i k j)) +
            gllDiffMatrix P j k * totalEnergy (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U i k)
              (nEta i j k)) -
            (v₀ ⬝ᵥ v₀) / 2 * (gllDiffMatrix P i k * density (fluctTildeRed hCP dCPMinus dCPPlus
              (U i j) (U k j) (nXi i k j)) +
              gllDiffMatrix P j k * density (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U i k)
              (nEta i j k))) -
            p₀ * (gllDiffMatrix P i k * gammaParam (fluctTildeRed hCP dCPMinus dCPPlus (U i j)
              (U k j) (nXi i k j)) +
              gllDiffMatrix P j k * gammaParam (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U i k)
              (nEta i j k))) -
            (gllDiffMatrix P i k * piParam (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U k j)
              (nXi i k j)) +
              gllDiffMatrix P j k * piParam (fluctTildeRed hCP dCPMinus dCPPlus (U i j) (U i k)
              (nEta i j k))))) =
        (2 * (totalEnergy (U i j) + p₀ - ((v₀ ⬝ᵥ v₀) / 2) * density (U i j))) *
          (∑ k : Fin (P + 1),
            (gllDiffMatrix P i k * (v₀ ⬝ᵥ nXi i k j) +
              gllDiffMatrix P j k * (v₀ ⬝ᵥ nEta i j k))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := hPresTerm (U i j) (U k j) (nXi i k j) (hsymXi k) (hAdm i j) (hAdm k j)
        (hv i j) (hv k j) (hp i j) (hp k j)
      have h2 := hPresTerm (U i j) (U i k) (nEta i j k) (hsymEta k) (hAdm i j) (hAdm i k)
        (hv i j) (hv i k) (hp i j) (hp i k)
      linear_combination gllDiffMatrix P i k * h1 + gllDiffMatrix P j k * h2
    rw [hsum, hMetDot, mul_zero]
  refine ⟨hVel, hPres, ?_⟩
  intro c dU hc hcdU
  refine ⟨?_, ?_⟩
  · have hscale : c • (momentum dU - density dU • v₀) = 0 := by
      ext m
      have hm := congrFun (congrArg momentum hcdU) m
      have hd := congrArg density hcdU
      have hv0 := congrFun hVel m
      simp only [momentum_add, momentum_smul, momentum_zero, density_add, density_smul,
        density_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm hd hv0 ⊢
      linear_combination hm - v₀ m * hd - hv0
    exact (smul_eq_zero.mp hscale).resolve_left hc
  · have hscale : c * (totalEnergy dU - ((v₀ ⬝ᵥ v₀) / 2) * density dU -
        p₀ * gammaParam dU - piParam dU) = 0 := by
      have hE := congrArg totalEnergy hcdU
      have hD := congrArg density hcdU
      have hG := congrArg gammaParam hcdU
      have hP := congrArg piParam hcdU
      simp only [totalEnergy_add, totalEnergy_smul, totalEnergy_zero, density_add, density_smul,
        density_zero, gammaParam_add, gammaParam_smul, gammaParam_zero, piParam_add,
        piParam_smul, piParam_zero] at hE hD hG hP
      linear_combination hE - ((v₀ ⬝ᵥ v₀) / 2) * hD - p₀ * hG - hP - hPres
    exact (mul_eq_zero.mp hscale).resolve_left hc

end

end Papers.arxiv_2203_11184
