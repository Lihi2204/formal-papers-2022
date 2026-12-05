module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine Toda Field Theories: Preliminaries and Zero-Curvature Lax Representation

This module formalizes Section 1 (`\label{eq: ATFT-Lagr}`, `\label{eq:ATFT}`) and Section 2
(`\label{sec:prelim}`) of Gerdjikov, Grahovski, and Stefanov (`arXiv:2205.03844v1`):

1. **Admissible roots and Kac--Moody marks (`AdmissibleRootDatum`)**: simple roots
   `α₁, …, αᵣ` and minimal root `α₀` in `EuclideanSpace ℝ (Fin r)` satisfying
   `-α₀ = ∑_{k=1}^r n_k α_k` with `n_k > 0`.
2. **Lagrangian, Hamiltonian, and symplectic structure (`todaLagrangianDensity`,
   `todaHamiltonianDensity`, `todaSymplecticForm`)**: the affine Toda Lagrangian density
   `\label{eq: ATFT-Lagr}`, Hamiltonian density `ℋ_g`, and canonical `TauCeti.SymplecticForm`
   `ω_g` built from `-TauCeti.stdSymplecticForm`.
3. **Zero-curvature Lax representation (`ExtendedChevalleyGenerators`, `todaLaxJ₀`,
   `todaLaxPotentialI`, `todaLaxU`, `todaLaxV`, `todaZeroCurvature_iff`,
   `todaZeroCurvature_eq_todaForce`)**: genuine `(x, t)`-differentiation via `HasDerivAt` and
   `HasEntryDerivAt`, `O(λ⁻¹)` cancellation `[i ∂_x - i Q_x, -λ⁻¹ I(q)] = 0`, equivalence of
   the zero-curvature equation `[i ∂_x + U, i ∂_t + V] = 0` with the affine Toda PDE, and a
   smooth `(x, t)` witness on `A₁⁽¹⁾` (`sl₂(ℂ)`).

## Source correspondence

In `main.tex` (`\label{sec:intro}` and `\label{sec:prelim}`):

* `\label{eq: ATFT-Lagr}`, `\label{eq:ATFT}`, `\label{eq:n_k}`: `AdmissibleRootDatum`,
  `AdmissibleRootDatum.sum_extMark_smul_extRoot`, `todaLagrangianDensity`, `todaForce`.
* `\label{eq:H-g}`, `\label{eq:ome-g}`, `\label{eq:ATFT-PB}`: `todaHamiltonianDensity`,
  `todaHamiltonianDensity_zero`, `todaSymplecticForm`, `todaSymplecticForm_skew`,
  `todaSymplecticForm_nondegenerate`.
* `\label{eq:0.1}`, `\label{eq:2.1}`, `\label{eq:2.2}`, `\label{eq:2.3}`:
  `ExtendedChevalleyGenerators`, `todaLaxJ₀`, `todaLaxPotentialI`, `todaLaxU`, `todaLaxV`,
  `hasEntryDerivAt_todaLaxPotentialI`, `todaSpatialCompatibility`, `todaZeroCurvature_iff`,
  `todaZeroCurvature_eq_todaForce`, `sl2AdmissibleRootDatum`, `sl2ChevalleyGenerators`,
  `sl2_nonzero_zeroCurvature_witness`.
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix BigOperators

/-! ### Admissible roots and Kac--Moody marks -/

/-- The admissible root datum of a rank-`r` simple Lie algebra in Euclidean space
`EuclideanSpace ℝ (Fin r)`: simple roots `α₁, …, αᵣ`, minimal root `α₀`, and positive integer
Kac--Moody marks `n₁, …, nᵣ` satisfying `-α₀ = ∑ k, nₖ • αₖ`. -/
structure AdmissibleRootDatum (r : ℕ) where
  /-- The simple roots `α₁, …, αᵣ`. -/
  simpleRoots : Fin r → EuclideanSpace ℝ (Fin r)
  /-- The minimal root `α₀` (the negative of the highest root). -/
  minimalRoot : EuclideanSpace ℝ (Fin r)
  /-- The positive integer Kac--Moody marks `n₁, …, nᵣ`. -/
  marks : Fin r → ℕ
  /-- Positivity of the Kac--Moody marks `nₖ > 0`. -/
  marks_pos : ∀ k : Fin r, 0 < marks k
  /-- Decomposition of `-α₀` over the simple roots with coefficients `nₖ`. -/
  minimalRoot_eq : -minimalRoot = ∑ k : Fin r, (marks k : ℝ) • simpleRoots k

namespace AdmissibleRootDatum

variable {r : ℕ} (d : AdmissibleRootDatum r)

/-- The extended set of admissible roots `π = {α₀, α₁, …, αᵣ}` indexed by `Fin (r + 1)`. -/
def extRoot : Fin (r + 1) → EuclideanSpace ℝ (Fin r) :=
  Fin.cases d.minimalRoot d.simpleRoots

theorem extRoot_def : d.extRoot = Fin.cases d.minimalRoot d.simpleRoots := by rfl

@[simp]
theorem extRoot_zero : d.extRoot 0 = d.minimalRoot := by rfl

@[simp]
theorem extRoot_succ (k : Fin r) : d.extRoot k.succ = d.simpleRoots k := by rfl

/-- The extended Kac--Moody marks `n₀ = 1` and `n₁, …, nᵣ` indexed by `Fin (r + 1)`. -/
def extMark : Fin (r + 1) → ℕ :=
  Fin.cases 1 d.marks

theorem extMark_def : d.extMark = Fin.cases 1 d.marks := by rfl

@[simp]
theorem extMark_zero : d.extMark 0 = 1 := by rfl

@[simp]
theorem extMark_succ (k : Fin r) : d.extMark k.succ = d.marks k := by rfl

theorem extMark_pos (j : Fin (r + 1)) : 0 < d.extMark j := by
  refine Fin.cases ?_ ?_ j
  · simp
  · intro k
    simpa using d.marks_pos k

/-- The null-root relation `∑ j = 0..r, nⱼ • αⱼ = 0`. -/
theorem sum_extMark_smul_extRoot :
    ∑ j : Fin (r + 1), (d.extMark j : ℝ) • d.extRoot j = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [extMark_zero, Nat.cast_one, one_smul, extRoot_zero, extMark_succ, extRoot_succ]
  rw [← d.minimalRoot_eq]
  exact add_neg_cancel d.minimalRoot

end AdmissibleRootDatum

/-! ### Lagrangian, Hamiltonian, Symplectic Form, and Toda Force -/

section Hamiltonian

variable {r : ℕ} (d : AdmissibleRootDatum r)

/-- The affine Toda field theory Lagrangian density (`\label{eq: ATFT-Lagr}`):
`ℒ[q] = 1/2 ((q_t, q_t) - (q_x, q_x)) - (m² / β²) ∑_{k=0}^r n_k (exp(β (α_k, q)) - 1)`. -/
noncomputable def todaLagrangianDensity (m β : ℝ)
    (q qt qx : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * (inner ℝ qt qt - inner ℝ qx qx) -
    (m ^ 2 / β ^ 2) *
      ∑ j : Fin (r + 1), (d.extMark j : ℝ) * (Real.exp (β * inner ℝ (d.extRoot j) q) - 1)

theorem todaLagrangianDensity_def (m β : ℝ) (q qt qx : EuclideanSpace ℝ (Fin r)) :
    todaLagrangianDensity d m β q qt qx =
      (1 / 2 : ℝ) * (inner ℝ qt qt - inner ℝ qx qx) -
        (m ^ 2 / β ^ 2) *
          ∑ j : Fin (r + 1),
            (d.extMark j : ℝ) * (Real.exp (β * inner ℝ (d.extRoot j) q) - 1) := by
  rfl

/-- At the vacuum `(q, q_t, q_x) = (0, 0, 0)`, the affine Toda Lagrangian density vanishes. -/
@[simp]
theorem todaLagrangianDensity_zero (m β : ℝ) :
    todaLagrangianDensity d m β 0 0 0 = 0 := by
  simp [todaLagrangianDensity_def]

/-- The canonical affine Toda field theory Hamiltonian density (`\label{eq:H-g}`):
`H_g(q, p) = 1/2 (p, p) + ∑_{k=0}^r n_k (exp(-(q, α_k)) - 1)`. -/
noncomputable def todaHamiltonianDensity (q p : EuclideanSpace ℝ (Fin r)) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ p p +
    ∑ j : Fin (r + 1), (d.extMark j : ℝ) * (Real.exp (-inner ℝ q (d.extRoot j)) - 1)

theorem todaHamiltonianDensity_def (q p : EuclideanSpace ℝ (Fin r)) :
    todaHamiltonianDensity d q p =
      (1 / 2 : ℝ) * inner ℝ p p +
        ∑ j : Fin (r + 1), (d.extMark j : ℝ) * (Real.exp (-inner ℝ q (d.extRoot j)) - 1) := by
  rfl

/-- At the vacuum `(q, p) = (0, 0)`, the canonical ATFT Hamiltonian density vanishes. -/
@[simp]
theorem todaHamiltonianDensity_zero :
    todaHamiltonianDensity d 0 0 = 0 := by
  simp [todaHamiltonianDensity_def]

/-- The nonlinear exponential Toda force field (`\label{eq:ATFT}`, `\label{eq:2.3}`):
`F(q) = ∑_{j=0}^r n_j exp(-(α_j, q)) α_j`. -/
noncomputable def todaForce (q : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin r) :=
  ∑ j : Fin (r + 1),
    ((d.extMark j : ℝ) * Real.exp (-inner ℝ (d.extRoot j) q)) • d.extRoot j

theorem todaForce_def (q : EuclideanSpace ℝ (Fin r)) :
    todaForce d q =
      ∑ j : Fin (r + 1),
        ((d.extMark j : ℝ) * Real.exp (-inner ℝ (d.extRoot j) q)) • d.extRoot j := by
  rfl

/-- Expansion of `todaForce d q` over the simple root basis `α₁, …, αᵣ` via
`α₀ = -∑_{k=1}^r n_k α_k`. -/
theorem todaForce_eq_sum_simpleRoots (q : EuclideanSpace ℝ (Fin r)) :
    todaForce d q =
      ∑ i : Fin r,
        ((d.marks i : ℝ) *
          (Real.exp (-inner ℝ (d.simpleRoots i) q) - Real.exp (-inner ℝ d.minimalRoot q))) •
          d.simpleRoots i := by
  rw [todaForce_def, Fin.sum_univ_succ]
  simp only [AdmissibleRootDatum.extMark_zero, Nat.cast_one, one_mul,
    AdmissibleRootDatum.extRoot_zero, AdmissibleRootDatum.extMark_succ,
    AdmissibleRootDatum.extRoot_succ]
  have hneg : d.minimalRoot = -∑ i : Fin r, (d.marks i : ℝ) • d.simpleRoots i :=
    neg_eq_iff_eq_neg.mp d.minimalRoot_eq
  rw [hneg, smul_neg, Finset.smul_sum]
  simp only [smul_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul, ← add_smul]
  congr 1
  ring

/-- At `q = 0`, the Toda force vanishes by the null-root relation `∑ n_j α_j = 0`. -/
@[simp]
theorem todaForce_zero : todaForce d 0 = 0 := by
  simp [todaForce_def, d.sum_extMark_smul_extRoot]

/-- The canonical symplectic 2-form `ω_g((δq₁, δp₁), (δq₂, δp₂)) = (δp₁, δq₂) - (δp₂, δq₁)`
on `EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)` (`\label{eq:ome-g}`), packaged as a
`TauCeti.SymplecticForm` equal to `-TauCeti.stdSymplecticForm`. -/
noncomputable def todaSymplecticForm (r : ℕ) :
    TauCeti.SymplecticForm (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) where
  toBilinForm := -(TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin r))).toBilinForm
  isAlt u := by
    simp [TauCeti.SymplecticForm.self_eq_zero]
  nondegenerate :=
    (LinearMap.IsAlt.isRefl (B := -(TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin r))).toBilinForm)
      (fun u ↦ by simp [TauCeti.SymplecticForm.self_eq_zero])).nondegenerate_iff_separatingLeft.mpr
      fun u hu ↦
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin r))).separatingLeft u fun v ↦
          neg_eq_zero.mp (hu v)

@[simp]
theorem todaSymplecticForm_apply (r : ℕ)
    (u v : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    todaSymplecticForm r u v = inner ℝ u.2 v.1 - inner ℝ v.2 u.1 := by
  change -(TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin r)) u v) = _
  rw [TauCeti.stdSymplecticForm_apply, real_inner_comm u.1 v.2]
  ring

theorem todaSymplecticForm_eq_neg_std (r : ℕ)
    (u v : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    todaSymplecticForm r u v =
      -(TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin r)) u v) := by
  rfl

/-- Skew-symmetry of the canonical ATFT symplectic form. -/
theorem todaSymplecticForm_skew (r : ℕ)
    (u v : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) :
    todaSymplecticForm r u v = -todaSymplecticForm r v u :=
  ((todaSymplecticForm r).neg_eq v u).symm

/-- Non-degeneracy of the canonical ATFT symplectic form. -/
theorem todaSymplecticForm_nondegenerate (r : ℕ)
    (u : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r))
    (hu : ∀ v, todaSymplecticForm r u v = 0) : u = 0 :=
  (todaSymplecticForm r).separatingLeft u hu

end Hamiltonian

/-! ### Zero-curvature Lax representation `[L, M] = 0` -/

/-- Chevalley--Weyl generators for the extended admissible roots `π = {α₀, α₁, …, αᵣ}` in
`Matrix (Fin N) (Fin N) ℂ`: simple Cartan generators `H₁, …, Hᵣ`, raising vectors
`E_{α₀}, …, E_{αᵣ}`, and lowering vectors `E_{-α₀}, …, E_{-αᵣ}` satisfying
`[H_i, E_{±α_j}] = ±(α_j, α_i) E_{±α_j}`, `[E_{α₀}, E_{-α₀}] = -∑_i n_i H_i`,
`[E_{α_k}, E_{-α_k}] = n_k H_k` (`k ≥ 1`), and `[E_{α_j}, E_{-α_l}] = 0` for `j ≠ l`. -/
structure ExtendedChevalleyGenerators {r : ℕ} (d : AdmissibleRootDatum r) (N : ℕ) where
  /-- Cartan subalgebra generators `H₁, …, Hᵣ`. -/
  H : Fin r → Matrix (Fin N) (Fin N) ℂ
  /-- Positive admissible root vectors `E_{α₀}, …, E_{αᵣ}`. -/
  E : Fin (r + 1) → Matrix (Fin N) (Fin N) ℂ
  /-- Negative admissible root vectors `E_{-α₀}, …, E_{-αᵣ}`. -/
  F : Fin (r + 1) → Matrix (Fin N) (Fin N) ℂ
  /-- Linear independence of the Cartan generators `H₁, …, Hᵣ`. -/
  H_linearIndependent : LinearIndependent ℂ H
  /-- Commutation `[H_i, E_{α_j}] = (α_j, α_i) E_{α_j}`. -/
  bracket_H_E : ∀ (i : Fin r) (j : Fin (r + 1)),
    adCommutator (H i) (E j) = (inner ℝ (d.extRoot j) (d.simpleRoots i) : ℂ) • E j
  /-- Commutation `[H_i, E_{-α_j}] = -(α_j, α_i) E_{-α_j}`. -/
  bracket_H_F : ∀ (i : Fin r) (j : Fin (r + 1)),
    adCommutator (H i) (F j) = -(inner ℝ (d.extRoot j) (d.simpleRoots i) : ℂ) • F j
  /-- Commutation `[E_{α_j}, E_{-α_l}]` vanishing off-diagonal and evaluating to `n_k H_k` on
  simple roots (`-∑_i n_i H_i` on the minimal root `α₀`). -/
  bracket_E_F : ∀ (j l : Fin (r + 1)),
    adCommutator (E j) (F l) =
      if j = l then
        Fin.cases (-∑ i : Fin r, (d.marks i : ℂ) • H i)
          (fun k ↦ (d.marks k : ℂ) • H k) j
      else 0

section Lax

variable {r N : ℕ} {d : AdmissibleRootDatum r} (G : ExtendedChevalleyGenerators d N)

/-- The spectral-parameter-independent raising potential `J₀ = ∑_{α ∈ π} E_α`. -/
def todaLaxJ₀ : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin (r + 1), G.E j

theorem todaLaxJ₀_def :
    todaLaxJ₀ G = ∑ j : Fin (r + 1), G.E j := by rfl

/-- The field-dependent lowering potential `I(q) = ∑_{α ∈ π} e^{-(α, q)} E_{-α}`. -/
noncomputable def todaLaxPotentialI (q : EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ j : Fin (r + 1), (Real.exp (-inner ℝ (d.extRoot j) q) : ℂ) • G.F j

theorem todaLaxPotentialI_def (q : EuclideanSpace ℝ (Fin r)) :
    todaLaxPotentialI G q =
      ∑ j : Fin (r + 1), (Real.exp (-inner ℝ (d.extRoot j) q) : ℂ) • G.F j := by
  rfl

/-- Cartan-valued field derivative `Q_w = ∑_{i=1}^r w_i H_i`. -/
def todaCartanElement (w : Fin r → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ i : Fin r, w i • G.H i

theorem todaCartanElement_def (w : Fin r → ℂ) :
    todaCartanElement G w = ∑ i : Fin r, w i • G.H i := by rfl

private lemma adCommutator_smul_left (c : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    adCommutator (c • A) B = c • adCommutator A B := by
  simp [smul_sub]

private lemma adCommutator_smul_right (c : ℂ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    adCommutator A (c • B) = c • adCommutator A B := by
  simp [smul_sub]

private lemma adCommutator_sum_left {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    adCommutator (∑ i ∈ s, A i) B = ∑ i ∈ s, adCommutator (A i) B := by
  simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma adCommutator_sum_right {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    adCommutator A (∑ i ∈ s, B i) = ∑ i ∈ s, adCommutator A (B i) := by
  simp [Finset.sum_sub_distrib]

/-- Spatial connection potential `U(x, t, λ) = -i Q_x(x, t) - λ J₀` of `L = i ∂_x + U`
(`\label{eq:2.1}`). -/
def todaLaxU (lam : ℂ) (qx : Fin r → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  -(Complex.I • todaCartanElement G fun i ↦ (qx i : ℂ)) - lam • todaLaxJ₀ G

theorem todaLaxU_def (lam : ℂ) (qx : Fin r → ℝ) :
    todaLaxU G lam qx =
      -(Complex.I • todaCartanElement G fun i ↦ (qx i : ℂ)) - lam • todaLaxJ₀ G := by rfl

/-- Temporal connection potential `V(x, t, λ) = -λ⁻¹ I(q(x, t))` of `M = i ∂_t + V`
(`\label{eq:2.1}`). -/
noncomputable def todaLaxV (lam : ℂ) (q : EuclideanSpace ℝ (Fin r)) : Matrix (Fin N) (Fin N) ℂ :=
  -(lam⁻¹ • todaLaxPotentialI G q)

theorem todaLaxV_def (lam : ℂ) (q : EuclideanSpace ℝ (Fin r)) :
    todaLaxV G lam q = -(lam⁻¹ • todaLaxPotentialI G q) := by rfl

private lemma adCommutator_todaCartan_todaLaxPotentialI
    (q : EuclideanSpace ℝ (Fin r)) (qx : Fin r → ℝ) :
    adCommutator (todaCartanElement G fun i ↦ (qx i : ℂ)) (todaLaxPotentialI G q) =
      ∑ j : Fin (r + 1),
        (-((∑ i : Fin r, qx i * inner ℝ (d.extRoot j) (d.simpleRoots i)) *
          Real.exp (-inner ℝ (d.extRoot j) q)) : ℂ) • G.F j := by
  simp only [todaCartanElement, todaLaxPotentialI]
  rw [adCommutator_sum_left]
  simp_rw [adCommutator_sum_right, adCommutator_smul_left, adCommutator_smul_right, G.bracket_H_F]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [← Finset.sum_smul, smul_smul, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1
  simp only [Finset.sum_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr (M := ℂ) rfl fun i _ ↦ ?_
  ring

/-- **Spatial derivative of `I(q(x))`:** if `q` has spatial derivative `∑ i, qx i • α_i` at `x`,
then `y ↦ todaLaxPotentialI G (q y)` has entrywise derivative `[Q_x, I(q(x))]` at `x`. -/
theorem hasEntryDerivAt_todaLaxPotentialI (q : ℝ → EuclideanSpace ℝ (Fin r))
    (qx : Fin r → ℝ) (x : ℝ)
    (hqx : HasDerivAt q (∑ i : Fin r, qx i • d.simpleRoots i) x) :
    HasEntryDerivAt (fun y ↦ todaLaxPotentialI G (q y))
      (adCommutator (todaCartanElement G fun i ↦ (qx i : ℂ)) (todaLaxPotentialI G (q x))) x := by
  rw [adCommutator_todaCartan_todaLaxPotentialI, hasEntryDerivAt_iff]
  intro a b
  have hsum : (fun y ↦ todaLaxPotentialI G (q y) a b) =
      fun y ↦ ∑ j : Fin (r + 1), (Real.exp (-inner ℝ (d.extRoot j) (q y)) : ℂ) * G.F j a b := by
    ext y
    simp [todaLaxPotentialI_def, Matrix.sum_apply, Matrix.smul_apply]
  rw [hsum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have h_in := (hasDerivAt_const x (d.extRoot j)).inner ℝ hqx
  have h_cexp := (HasDerivAt.ofReal_comp h_in.neg.exp).mul_const (G.F j a b)
  refine h_cexp.congr_deriv ?_
  simp only [Pi.neg_apply, inner_zero_left, add_zero, inner_sum, inner_smul_right,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

/-- **Derivative of a Cartan field `Q_w(s) = ∑ i, w s i • H_i`.** -/
theorem hasEntryDerivAt_todaCartanElement (w : ℝ → Fin r → ℝ) (w' : Fin r → ℝ) (t : ℝ)
    (hw : ∀ i : Fin r, HasDerivAt (fun s ↦ w s i) (w' i) t) :
    HasEntryDerivAt (fun s ↦ todaCartanElement G fun i ↦ (w s i : ℂ))
      (todaCartanElement G fun i ↦ (w' i : ℂ)) t := by
  rw [hasEntryDerivAt_iff]
  intro a b
  have hsum : (fun s ↦ todaCartanElement G (fun i ↦ (w s i : ℂ)) a b) =
      fun s ↦ ∑ i : Fin r, (w s i : ℂ) * G.H i a b := by
    ext s
    simp [todaCartanElement_def, Matrix.sum_apply, Matrix.smul_apply]
  rw [hsum]
  simp only [todaCartanElement_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  simpa [Complex.ofRealCLM_apply] using
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hw i)).mul_const (G.H i a b)

/-- **Spatial compatibility (`O(λ⁻¹)` zero-curvature identity):** for any spatial path
`q : ℝ → EuclideanSpace ℝ (Fin r)` with `HasDerivAt q (∑ i, qx i • α_i) x`, the true matrix
derivative `dIdx = ∂_x I(q)` satisfies `[i Q_x, I(q(x))] - i dIdx = 0`. -/
theorem todaSpatialCompatibility (q : ℝ → EuclideanSpace ℝ (Fin r)) (qx : Fin r → ℝ) (x : ℝ)
    (hqx : HasDerivAt q (∑ i : Fin r, qx i • d.simpleRoots i) x) :
    let dIdx := adCommutator (todaCartanElement G fun i ↦ (qx i : ℂ)) (todaLaxPotentialI G (q x))
    let Qx := todaCartanElement G fun i ↦ (qx i : ℂ)
    HasEntryDerivAt (fun y ↦ todaLaxPotentialI G (q y)) dIdx x ∧
      adCommutator (Complex.I • Qx) (todaLaxPotentialI G (q x)) - Complex.I • dIdx = 0 := by
  refine ⟨hasEntryDerivAt_todaLaxPotentialI G q qx x hqx, ?_⟩
  rw [adCommutator_smul_left, sub_self]

/-- **Commutator `[J₀, I(q)]`:** evaluates to the Cartan-valued Toda force term
`∑_i n_i (e^{-(α_i, q)} - e^{-(α₀, q)}) H_i`. -/
theorem adCommutator_todaLaxJ₀_todaLaxPotentialI (q : EuclideanSpace ℝ (Fin r)) :
    adCommutator (todaLaxJ₀ G) (todaLaxPotentialI G q) =
      todaCartanElement G fun i ↦
        (d.marks i : ℂ) *
          ((Real.exp (-inner ℝ (d.simpleRoots i) q) : ℂ) -
            (Real.exp (-inner ℝ d.minimalRoot q) : ℂ)) := by
  simp only [todaLaxJ₀, todaLaxPotentialI, todaCartanElement]
  rw [adCommutator_sum_left]
  simp_rw [adCommutator_sum_right, adCommutator_smul_right, G.bracket_E_F]
  rw [Finset.sum_comm]
  simp_rw [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ]
  simp only [AdmissibleRootDatum.extRoot_zero, AdmissibleRootDatum.extRoot_succ, Fin.cases_zero,
    Fin.cases_succ, smul_neg, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul, ← add_smul]
  congr 1
  ring

private lemma hasEntryDerivAt_complex_smul {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {A' : Matrix (Fin N) (Fin N) ℂ} {t : ℝ} (c : ℂ) (hA : HasEntryDerivAt A A' t) :
    HasEntryDerivAt (fun s ↦ c • A s) (c • A') t := by
  rw [hasEntryDerivAt_iff]
  intro a b
  simpa using (hA.apply a b).const_mul c

private lemma hasEntryDerivAt_todaLaxV (q : ℝ → ℝ → EuclideanSpace ℝ (Fin r))
    (qx : Fin r → ℝ) (x t : ℝ) (lam : ℂ)
    (hqx : HasDerivAt (fun y ↦ q y t) (∑ i : Fin r, qx i • d.simpleRoots i) x) :
    HasEntryDerivAt (fun y ↦ todaLaxV G lam (q y t))
      (-(lam⁻¹ • adCommutator (todaCartanElement G fun i ↦ (qx i : ℂ))
        (todaLaxPotentialI G (q x t)))) x := by
  simpa only [todaLaxV_def] using
    (hasEntryDerivAt_complex_smul lam⁻¹
      (hasEntryDerivAt_todaLaxPotentialI G (fun y ↦ q y t) qx x hqx)).neg

private lemma hasEntryDerivAt_todaLaxU (qx : ℝ → ℝ → Fin r → ℝ) (qxt : Fin r → ℝ)
    (x t : ℝ) (lam : ℂ) (hqxt : ∀ i : Fin r, HasDerivAt (fun s ↦ qx x s i) (qxt i) t) :
    HasEntryDerivAt (fun s ↦ todaLaxU G lam (qx x s))
      (-(Complex.I • todaCartanElement G fun i ↦ (qxt i : ℂ))) t := by
  have h1 := (hasEntryDerivAt_complex_smul Complex.I
    (hasEntryDerivAt_todaCartanElement G (fun s ↦ qx x s) qxt t hqxt)).neg.sub
    (HasEntryDerivAt.const (lam • todaLaxJ₀ G) t)
  simpa only [todaLaxU_def, sub_zero] using h1

/-- **Zero-curvature theorem (`[L, M] = 0` iff the affine Toda PDE holds, `\label{eq:0.1}`,
`\label{eq:2.1}`, `\label{eq:2.3}`):** for `L = i ∂_x + U` and `M = i ∂_t + V` with
`U = -i Q_x - λ J₀`, `V = -λ⁻¹ I(q)`, `λ ≠ 0`, `∂_x q = ∑_i q_{i,x} α_i`, and
`∂_t q_{i,x} = q_{i,xt}`, the Lax zero-curvature condition `i (∂_x V - ∂_t U) + [U, V] = 0`
holds iff `q_{i,xt} = n_i (e^{-(α_i, q)} - e^{-(α₀, q)})` for all `i : Fin r`. -/
theorem todaZeroCurvature_iff (q : ℝ → ℝ → EuclideanSpace ℝ (Fin r))
    (qx : ℝ → ℝ → Fin r → ℝ) (qxt : Fin r → ℝ) (x t : ℝ) (lam : ℂ) (hlam : lam ≠ 0)
    (hqx : HasDerivAt (fun y ↦ q y t) (∑ i : Fin r, qx x t i • d.simpleRoots i) x)
    (hqxt : ∀ i : Fin r, HasDerivAt (fun s ↦ qx x s i) (qxt i) t) :
    (∃ V_x U_t : Matrix (Fin N) (Fin N) ℂ,
      HasEntryDerivAt (fun y ↦ todaLaxV G lam (q y t)) V_x x ∧
      HasEntryDerivAt (fun s ↦ todaLaxU G lam (qx x s)) U_t t ∧
      Complex.I • (V_x - U_t) +
        adCommutator (todaLaxU G lam (qx x t)) (todaLaxV G lam (q x t)) = 0) ↔
      ∀ i : Fin r, qxt i =
        (d.marks i : ℝ) *
          (Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) -
            Real.exp (-inner ℝ d.minimalRoot (q x t))) := by
  let V_x0 := -(lam⁻¹ • adCommutator (todaCartanElement G fun i ↦ (qx x t i : ℂ))
    (todaLaxPotentialI G (q x t)))
  let U_t0 := -(Complex.I • todaCartanElement G fun i ↦ (qxt i : ℂ))
  have hVx0 : HasEntryDerivAt (fun y ↦ todaLaxV G lam (q y t)) V_x0 x :=
    hasEntryDerivAt_todaLaxV G q (qx x t) x t lam hqx
  have hUt0 : HasEntryDerivAt (fun s ↦ todaLaxU G lam (qx x s)) U_t0 t :=
    hasEntryDerivAt_todaLaxU G qx qxt x t lam hqxt
  have hred : Complex.I • (V_x0 - U_t0) +
      adCommutator (todaLaxU G lam (qx x t)) (todaLaxV G lam (q x t)) =
      -todaCartanElement G (fun i ↦ (qxt i : ℂ)) +
        adCommutator (todaLaxJ₀ G) (todaLaxPotentialI G (q x t)) := by
    have hmul : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam
    have hmul' : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam
    ext a b
    simp only [V_x0, U_t0, todaLaxU_def, todaLaxV_def, adCommutator_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]
    linear_combination
      (todaLaxJ₀ G * todaLaxPotentialI G (q x t)) a b * hmul +
      (-((todaLaxPotentialI G (q x t) * todaLaxJ₀ G) a b)) * hmul' +
      ((todaCartanElement G fun i ↦ (qxt i : ℂ)) a b) * Complex.I_sq
  have hcore : -todaCartanElement G (fun i ↦ (qxt i : ℂ)) +
      adCommutator (todaLaxJ₀ G) (todaLaxPotentialI G (q x t)) = 0 ↔
      ∀ i : Fin r, qxt i = (d.marks i : ℝ) *
        (Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) -
          Real.exp (-inner ℝ d.minimalRoot (q x t))) := by
    rw [adCommutator_todaLaxJ₀_todaLaxPotentialI]
    have hsum : -todaCartanElement G (fun i ↦ (qxt i : ℂ)) +
        todaCartanElement G (fun i ↦ (d.marks i : ℂ) *
          ((Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) : ℂ) -
            (Real.exp (-inner ℝ d.minimalRoot (q x t)) : ℂ))) =
        todaCartanElement G (fun i ↦ -(qxt i : ℂ) + (d.marks i : ℂ) *
          ((Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) : ℂ) -
            (Real.exp (-inner ℝ d.minimalRoot (q x t)) : ℂ))) := by
      simp [todaCartanElement, add_smul, neg_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hlin : (todaCartanElement G fun i ↦ -(qxt i : ℂ) + (d.marks i : ℂ) *
        ((Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) : ℂ) -
          (Real.exp (-inner ℝ d.minimalRoot (q x t)) : ℂ))) = 0 ↔
        ∀ i : Fin r, -(qxt i : ℂ) + (d.marks i : ℂ) *
          ((Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) : ℂ) -
            (Real.exp (-inner ℝ d.minimalRoot (q x t)) : ℂ)) = 0 := by
      refine ⟨fun h i ↦ Fintype.linearIndependent_iff.mp G.H_linearIndependent _ h i, fun h ↦ ?_⟩
      unfold todaCartanElement
      simp only [h, zero_smul, Finset.sum_const_zero]
    rw [hsum, hlin]
    refine forall_congr' fun i ↦ ?_
    have hcast : -(qxt i : ℂ) + (d.marks i : ℂ) *
        ((Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) : ℂ) -
          (Real.exp (-inner ℝ d.minimalRoot (q x t)) : ℂ)) =
        ((-(qxt i) + (d.marks i : ℝ) *
          (Real.exp (-inner ℝ (d.simpleRoots i) (q x t)) -
            Real.exp (-inner ℝ d.minimalRoot (q x t))) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_eq_zero]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨V_x, U_t, hVx, hUt, hzc⟩
    have hVeq : V_x = V_x0 := by
      ext a b
      exact (hVx.apply a b).unique (hVx0.apply a b)
    have hUeq : U_t = U_t0 := by
      ext a b
      exact (hUt.apply a b).unique (hUt0.apply a b)
    rw [hVeq, hUeq, hred] at hzc
    exact hcore.mp hzc
  · intro hpde
    refine ⟨V_x0, U_t0, hVx0, hUt0, ?_⟩
    rw [hred]
    exact hcore.mpr hpde

/-- **Equivalence with vector Toda PDE (`\label{eq:2.3}`):** whenever `(q, q_x, q_xt)` solves
the `(x, t)` Lax zero-curvature equation at `(x, t)` for some `λ ≠ 0`, `∑_i q_{i,xt} α_i` equals
`todaForce d (q x t) = ∑_{j=0}^r n_j e^{-(α_j, q(x,t))} α_j`. -/
theorem todaZeroCurvature_eq_todaForce {q : ℝ → ℝ → EuclideanSpace ℝ (Fin r)}
    {qx : ℝ → ℝ → Fin r → ℝ} {qxt : Fin r → ℝ} {x t : ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    (hqx : HasDerivAt (fun y ↦ q y t) (∑ i : Fin r, qx x t i • d.simpleRoots i) x)
    (hqxt : ∀ i : Fin r, HasDerivAt (fun s ↦ qx x s i) (qxt i) t)
    (hzc : ∃ V_x U_t : Matrix (Fin N) (Fin N) ℂ,
      HasEntryDerivAt (fun y ↦ todaLaxV G lam (q y t)) V_x x ∧
      HasEntryDerivAt (fun s ↦ todaLaxU G lam (qx x s)) U_t t ∧
      Complex.I • (V_x - U_t) +
        adCommutator (todaLaxU G lam (qx x t)) (todaLaxV G lam (q x t)) = 0) :
    ∑ i : Fin r, qxt i • d.simpleRoots i = todaForce d (q x t) := by
  have hcomp := (todaZeroCurvature_iff G q qx qxt x t lam hlam hqx hqxt).mp hzc
  rw [todaForce_eq_sum_simpleRoots]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcomp i]

end Lax

/-! ### Non-vacuity witness: `A₁⁽¹⁾` (`sl₂(ℂ)` affine Toda / sinh-Gordon model) -/

/-- The rank-1 admissible root datum of `A₁⁽¹⁾` with `α₁ = √2 e₁`, `α₀ = -√2 e₁`, and
Kac--Moody mark `n₁ = 1`. -/
noncomputable def sl2AdmissibleRootDatum : AdmissibleRootDatum 1 where
  simpleRoots _ := EuclideanSpace.single 0 (Real.sqrt 2)
  minimalRoot := EuclideanSpace.single 0 (-Real.sqrt 2)
  marks _ := 1
  marks_pos _ := zero_lt_one
  minimalRoot_eq := by
    ext i
    fin_cases i
    simp

private lemma inner_single_zero_neg_sqrt2_self :
    inner ℝ (EuclideanSpace.single (0 : Fin 1) (-Real.sqrt 2))
      (EuclideanSpace.single (0 : Fin 1) (Real.sqrt 2)) = -2 := by
  rw [EuclideanSpace.inner_single_left]
  simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sl2_extRoot (j : Fin 2) :
    sl2AdmissibleRootDatum.extRoot j =
      if j = 0 then EuclideanSpace.single 0 (-Real.sqrt 2)
      else EuclideanSpace.single 0 (Real.sqrt 2) := by
  fin_cases j <;> rfl

/-- Concrete `2 × 2` Chevalley--Weyl realization of `A₁⁽¹⁾` in `sl₂(ℂ)`, with
`H₁ = diag(1, -1)`, `E_{α₁} = E_{-α₀} = E₁₂`, and `E_{α₀} = E_{-α₁} = E₂₁`. -/
noncomputable def sl2ChevalleyGenerators :
    ExtendedChevalleyGenerators sl2AdmissibleRootDatum 2 where
  H _ := !![1, 0; 0, -1]
  E j := if j = 0 then !![0, 0; 1, 0] else !![0, 1; 0, 0]
  F j := if j = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0]
  H_linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h00 := congrFun (congrFun hg 0) 0
    simpa using h00
  bracket_H_E i j := by
    rw [sl2_extRoot]
    fin_cases i
    fin_cases j <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl2AdmissibleRootDatum, inner_single_zero_neg_sqrt2_self] <;> norm_num
  bracket_H_F i j := by
    rw [sl2_extRoot]
    fin_cases i
    fin_cases j <;>
      ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [sl2AdmissibleRootDatum, inner_single_zero_neg_sqrt2_self] <;> norm_num
  bracket_E_F j l := by
    have hk0 : ∀ x : Fin 1, x = 0 := fun x ↦ Subsingleton.elim x 0
    cases j using Fin.cases with
    | zero =>
      cases l using Fin.cases with
      | zero =>
        ext a b
        fin_cases a <;> fin_cases b <;> simp [sl2AdmissibleRootDatum, adCommutator_apply]
      | succ k =>
        obtain rfl := hk0 k
        ext a b
        fin_cases a <;> fin_cases b <;> simp [adCommutator_apply]
    | succ k =>
      obtain rfl := hk0 k
      cases l using Fin.cases with
      | zero =>
        ext a b
        fin_cases a <;> fin_cases b <;> simp [adCommutator_apply]
      | succ k' =>
        obtain rfl := hk0 k'
        rw [Fin.cases_succ]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [sl2AdmissibleRootDatum, adCommutator_apply]

@[simp]
theorem sl2ChevalleyGenerators_H (i : Fin 1) :
    sl2ChevalleyGenerators.H i = !![1, 0; 0, -1] := by rfl

@[simp]
theorem sl2ChevalleyGenerators_E (j : Fin 2) :
    sl2ChevalleyGenerators.E j =
      if j = 0 then !![0, 0; 1, 0] else !![0, 1; 0, 0] := by rfl

@[simp]
theorem sl2ChevalleyGenerators_F (j : Fin 2) :
    sl2ChevalleyGenerators.F j =
      if j = 0 then !![0, 1; 0, 0] else !![0, 0; 1, 0] := by rfl

/-- Smooth `(x, t)` non-vacuity witness on `A₁⁽¹⁾`: along
`q(x, t) = (1 + x t (exp(-√2) - exp(√2)) √2) e₁` at `(x, t) = (0, 0)` and `λ = 1`, `q 0 0 ≠ 0`,
`q_{1,xt} = exp(-√2) - exp(√2) ≠ 0`, and both the Lax zero-curvature PDE and the Toda vector
equation hold with genuine `HasDerivAt` / `HasEntryDerivAt` derivatives. -/
theorem sl2_nonzero_zeroCurvature_witness :
    let c : ℝ := Real.exp (-Real.sqrt 2) - Real.exp (Real.sqrt 2)
    let q : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x t ↦ EuclideanSpace.single 0 (1 + x * t * (c * Real.sqrt 2))
    let qx : ℝ → ℝ → Fin 1 → ℝ := fun _ t _ ↦ t * c
    let qxt : Fin 1 → ℝ := fun _ ↦ c
    q 0 0 ≠ 0 ∧ qxt 0 ≠ 0 ∧
      HasDerivAt (fun y ↦ q y 0) (∑ i : Fin 1, qx 0 0 i • sl2AdmissibleRootDatum.simpleRoots i) 0 ∧
      (∀ i : Fin 1, HasDerivAt (fun s ↦ qx 0 s i) (qxt i) 0) ∧
      (∃ V_x U_t : Matrix (Fin 2) (Fin 2) ℂ,
        HasEntryDerivAt (fun y ↦ todaLaxV sl2ChevalleyGenerators 1 (q y 0)) V_x 0 ∧
        HasEntryDerivAt (fun s ↦ todaLaxU sl2ChevalleyGenerators 1 (qx 0 s)) U_t 0 ∧
        Complex.I • (V_x - U_t) +
          adCommutator (todaLaxU sl2ChevalleyGenerators 1 (qx 0 0))
            (todaLaxV sl2ChevalleyGenerators 1 (q 0 0)) = 0) ∧
      (∑ i : Fin 1, qxt i • sl2AdmissibleRootDatum.simpleRoots i =
        todaForce sl2AdmissibleRootDatum (q 0 0)) := by
  intro c q qx qxt
  have hq : q 0 0 ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simp [q] at this
  have hqxt : qxt 0 ≠ 0 := by
    dsimp only [qxt, c]
    have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : Real.exp (-Real.sqrt 2) < Real.exp (Real.sqrt 2) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact sub_ne_zero.mpr hlt.ne
  have hqx_deriv : HasDerivAt (fun y ↦ q y 0)
      (∑ i : Fin 1, qx 0 0 i • sl2AdmissibleRootDatum.simpleRoots i) 0 := by
    simpa [q, qx] using hasDerivAt_const (0 : ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hqt_deriv : ∀ i : Fin 1, HasDerivAt (fun s ↦ qx 0 s i) (qxt i) 0 := fun i ↦ by
    fin_cases i
    simpa [qx, qxt] using (hasDerivAt_id (0 : ℝ)).mul_const c
  have hzc : ∃ V_x U_t : Matrix (Fin 2) (Fin 2) ℂ,
      HasEntryDerivAt (fun y ↦ todaLaxV sl2ChevalleyGenerators 1 (q y 0)) V_x 0 ∧
      HasEntryDerivAt (fun s ↦ todaLaxU sl2ChevalleyGenerators 1 (qx 0 s)) U_t 0 ∧
      Complex.I • (V_x - U_t) +
        adCommutator (todaLaxU sl2ChevalleyGenerators 1 (qx 0 0))
          (todaLaxV sl2ChevalleyGenerators 1 (q 0 0)) = 0 := by
    rw [todaZeroCurvature_iff sl2ChevalleyGenerators q qx qxt 0 0 1 one_ne_zero hqx_deriv
      hqt_deriv]
    intro i
    fin_cases i
    simp [qxt, c, q, sl2AdmissibleRootDatum, EuclideanSpace.inner_single_right]
  exact ⟨hq, hqxt, hqx_deriv, hqt_deriv, hzc,
    todaZeroCurvature_eq_todaForce sl2ChevalleyGenerators one_ne_zero hqx_deriv hqt_deriv hzc⟩

end Papers.arxiv_2205_03844
