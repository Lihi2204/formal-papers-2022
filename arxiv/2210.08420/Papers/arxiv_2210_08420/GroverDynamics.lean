module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2210_08420.QuantumTotalVar
public import Papers.arxiv_2210_08420.TailedGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Grover Walk Dynamics on Tailed Graphs

This module formalizes Sections 2.2 and 2.3 (`\label{eq:initial}` and `\label{eq:TE}`) of
Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`):
1. The `d`-dimensional Grover matrix `\mathrm{Gr}(d) = \frac{2}{d} J_d - I_d` and its
   Hermitian and unitary properties.
2. The total time evolution operator `U` on `\mathbb{C}^{\tilde{A}}`, its local scattering
   representation via `\mathrm{Gr}(\tilde{d}(u))`, and the incoming-tail initial state `\Psi_0`.
3. Free propagation along the tails (`\Psi_t(u, n, \mathrm{false}) = 1`), the restriction
   operator `\chi : \mathbb{C}^{\tilde{A}} \to \mathbb{C}^A`, its adjoint `\chi^*`, and the
   constant inflow `\rho_t = \chi U (I_{\tilde{A}} - \chi^*\chi)\Psi_{t-1} = \frac{2}{\kappa+1}`.
4. The truncated time evolution operator `E_{PON} = \chi U \chi^*`, the internal state recurrence
   `\psi_{t+1} = E_{PON}\psi_t + \rho`, `\psi_0 = 0`, and the relative
   probability measures `\mu_t(u) = \sum_{t(a)=u} |\psi_t(a)|^2`.

## Main declarations

- `Papers.arxiv_2210_08420.groverMatrix`: the `d`-dimensional Grover coin matrix
  `\mathrm{Gr}(d)`.
- `Papers.arxiv_2210_08420.timeEvol`: time evolution operator `U` on `\tilde{A} → ℂ`.
- `Papers.arxiv_2210_08420.initialState`: initial state `\Psi_0`.
- `Papers.arxiv_2210_08420.tailedState`: `t`-th iteration `\Psi_t = U^t \Psi_0`.
- `Papers.arxiv_2210_08420.restrictInternal`,
  `Papers.arxiv_2210_08420.extendInternal`: restriction `\chi` and adjoint `\chi^*`.
- `Papers.arxiv_2210_08420.inflowStep`,
  `Papers.arxiv_2210_08420.constInflow`: inflow `\rho_t` and constant inflow `\rho`.
- `Papers.arxiv_2210_08420.eponOp`, `Papers.arxiv_2210_08420.internalState`:
  truncated operator `E_{PON}` and internal state `\psi_t`.
- `Papers.arxiv_2210_08420.relMeasure`: relative probability measure `\mu_t`.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

section GroverMatrix

/-- The `d`-dimensional Grover matrix `\mathrm{Gr}(d) = \frac{2}{d} J_d - I_d`. -/
noncomputable def groverMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ (2 : ℂ) / (d : ℂ) - if i = j then 1 else 0

@[simp]
theorem groverMatrix_apply (d : ℕ) (i j : Fin d) :
    groverMatrix d i j = (2 : ℂ) / (d : ℂ) - if i = j then 1 else 0 :=
  rfl

/-- The Grover matrix `\mathrm{Gr}(d)` is Hermitian (and real-symmetric). -/
theorem groverMatrix_isHermitian (d : ℕ) : (groverMatrix d).IsHermitian := by
  ext i j
  simp [groverMatrix_apply, eq_comm]

/-- For `d ≠ 0`, `\mathrm{Gr}(d)^2 = I_d`. -/
theorem groverMatrix_mul_self (d : ℕ) (hd : d ≠ 0) :
    groverMatrix d * groverMatrix d = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin d, groverMatrix d i k * groverMatrix d k j =
      ((4 : ℂ) / (d : ℂ) ^ 2 - (if i = k then (2 : ℂ) / d else 0) -
        (if k = j then (2 : ℂ) / d else 0)) +
        (if i = k ∧ k = j then (1 : ℂ) else 0) := by
    intro k
    simp only [groverMatrix_apply]
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k <;> simp [hik, eq_comm] <;> ring
    · by_cases hik : i = k <;> by_cases hkj : k = j <;> simp [hij, hik, hkj] <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (∑ k : Fin d, if i = k then (2 : ℂ) / d else 0) = (2 : ℂ) / d := by
    simp
  have h2 : (∑ k : Fin d, if k = j then (2 : ℂ) / d else 0) = (2 : ℂ) / d := by
    simp
  have h3 : (∑ k : Fin d, if i = k ∧ k = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      have hdiag : ∀ k : Fin d,
          (if i = k ∧ k = i then (1 : ℂ) else 0) = if k = i then 1 else 0 :=
        fun k ↦ by by_cases hki : k = i <;> simp [hki]
      simp [hdiag]
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hij (h1.trans h2))
  rw [h1, h2, h3]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    field_simp
    ring
  · simp only [hij, ↓reduceIte]
    field_simp
    ring

/-- For `d ≠ 0`, `\mathrm{Gr}(d)` is unitary: `\mathrm{Gr}(d)^* \mathrm{Gr}(d) = I_d`. -/
theorem groverMatrix_conjTranspose_mul_self (d : ℕ) (hd : d ≠ 0) :
    Matrix.conjTranspose (groverMatrix d) * groverMatrix d = 1 := by
  rw [(groverMatrix_isHermitian d).eq, groverMatrix_mul_self d hd]

end GroverMatrix

section Restriction

variable {V A : Type*}

/-- Restriction `\chi : \mathbb{C}^{\tilde{A}} \to \mathbb{C}^A` to the internal arcs `A`. -/
def restrictInternal (Ψ : TailedArc V A → ℂ) (a : A) : ℂ :=
  Ψ (Sum.inl a)

@[simp]
theorem restrictInternal_apply (Ψ : TailedArc V A → ℂ) (a : A) :
    restrictInternal Ψ a = Ψ (Sum.inl a) :=
  rfl

theorem restrictInternal_add (Ψ₁ Ψ₂ : TailedArc V A → ℂ) :
    restrictInternal (Ψ₁ + Ψ₂) = restrictInternal Ψ₁ + restrictInternal Ψ₂ :=
  rfl

theorem restrictInternal_sub (Ψ₁ Ψ₂ : TailedArc V A → ℂ) :
    restrictInternal (Ψ₁ - Ψ₂) = restrictInternal Ψ₁ - restrictInternal Ψ₂ :=
  rfl

theorem restrictInternal_smul (c : ℂ) (Ψ : TailedArc V A → ℂ) :
    restrictInternal (c • Ψ) = c • restrictInternal Ψ :=
  rfl

@[simp]
theorem restrictInternal_zero : restrictInternal (0 : TailedArc V A → ℂ) = 0 :=
  rfl

/-- Zero-extension adjoint `\chi^* : \mathbb{C}^A \to \mathbb{C}^{\tilde{A}}` vanishing on
all tail arcs. -/
def extendInternal (ψ : A → ℂ) : TailedArc V A → ℂ
  | Sum.inl a => ψ a
  | Sum.inr _ => 0

@[simp]
theorem extendInternal_inl (ψ : A → ℂ) (a : A) :
    extendInternal (V := V) ψ (Sum.inl a) = ψ a :=
  rfl

@[simp]
theorem extendInternal_inr (ψ : A → ℂ) (p : V × ℕ × Bool) :
    extendInternal (V := V) ψ (Sum.inr p) = 0 :=
  rfl

/-- `\chi \chi^* = I_A`. -/
@[simp]
theorem restrictInternal_extendInternal (ψ : A → ℂ) :
    restrictInternal (extendInternal (V := V) ψ) = ψ :=
  rfl

/-- Idempotence of the internal projection `\chi^* \chi`. -/
theorem extendInternal_restrictInternal_idempotent (Ψ : TailedArc V A → ℂ) :
    extendInternal (V := V) (restrictInternal (extendInternal (V := V) (restrictInternal Ψ))) =
      extendInternal (V := V) (restrictInternal Ψ) :=
  rfl

theorem extendInternal_add (ψ₁ ψ₂ : A → ℂ) :
    extendInternal (V := V) (ψ₁ + ψ₂) = extendInternal ψ₁ + extendInternal ψ₂ := by
  ext e
  rcases e with a | p
  · rfl
  · simp

theorem extendInternal_sub (ψ₁ ψ₂ : A → ℂ) :
    extendInternal (V := V) (ψ₁ - ψ₂) = extendInternal ψ₁ - extendInternal ψ₂ := by
  ext e
  rcases e with a | p
  · rfl
  · simp

theorem extendInternal_smul (c : ℂ) (ψ : A → ℂ) :
    extendInternal (V := V) (c • ψ) = c • extendInternal ψ := by
  ext e
  rcases e with a | p
  · rfl
  · simp

@[simp]
theorem extendInternal_zero : extendInternal (V := V) (0 : A → ℂ) = 0 := by
  ext e
  rcases e with a | p <;> rfl

/-- Constant uniform inflow `\rho(a) = \frac{2}{\kappa + 1}` for a `\kappa`-regular graph. -/
noncomputable def constInflow {A : Type*} (κ : ℕ) : A → ℂ :=
  fun _ ↦ (2 : ℂ) / ((κ : ℂ) + 1)

theorem constInflow_apply {A : Type*} (κ : ℕ) (a : A) :
    constInflow κ a = (2 : ℂ) / ((κ : ℂ) + 1) :=
  rfl

end Restriction

section InitialState

/-- Initial state `\Psi_0`, equal to `1` on inward tail arcs
`dist(t(a); G) < dist(o(a); G)` and `0` everywhere else. -/
def initialState (Γ : TauCeti.SerreGraph) : TailedArc Γ.V Γ.E → ℂ
  | Sum.inl _ => 0
  | e@(Sum.inr _) =>
    if coreDist ((tailedGraph Γ).tgt e) < coreDist ((tailedGraph Γ).src e) then 1 else 0

@[simp]
theorem initialState_inl (Γ : TauCeti.SerreGraph) (a : Γ.E) :
    initialState Γ (Sum.inl a) = 0 :=
  rfl

@[simp]
theorem initialState_tail_out (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    initialState Γ (Sum.inr (u, n, true)) = 0 := by
  simp [initialState]

@[simp]
theorem initialState_tail_in (Γ : TauCeti.SerreGraph) (u : Γ.V) (n : ℕ) :
    initialState Γ (Sum.inr (u, n, false)) = 1 := by
  simp [initialState]

end InitialState

section TimeEvolution

/-- Time evolution operator `U` on `\mathbb{C}^{\tilde{A}}` defined by
`(U Ψ)(a) = (2 / \tilde{d}(o(a))) ∑_{t(b)=o(a)} Ψ(b) - Ψ(\bar{a})`. -/
noncomputable def timeEvol (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ : TailedArc Γ.V Γ.E → ℂ) (e : TailedArc Γ.V Γ.E) : ℂ :=
  (2 / (tailedDegree Γ ((tailedGraph Γ).src e) : ℂ)) *
    (∑ b ∈ tailedInArcs Γ ((tailedGraph Γ).src e), Ψ b) -
    Ψ ((tailedGraph Γ).rev e)

theorem timeEvol_add (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ₁ Ψ₂ : TailedArc Γ.V Γ.E → ℂ) :
    timeEvol Γ (Ψ₁ + Ψ₂) = timeEvol Γ Ψ₁ + timeEvol Γ Ψ₂ := by
  ext e
  have hrev : (Ψ₁ + Ψ₂) ((tailedGraph Γ).rev e) =
      Ψ₁ ((tailedGraph Γ).rev e) + Ψ₂ ((tailedGraph Γ).rev e) := rfl
  simp only [timeEvol, Pi.add_apply, Finset.sum_add_distrib]
  rw [hrev]
  ring

theorem timeEvol_sub (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ₁ Ψ₂ : TailedArc Γ.V Γ.E → ℂ) :
    timeEvol Γ (Ψ₁ - Ψ₂) = timeEvol Γ Ψ₁ - timeEvol Γ Ψ₂ := by
  ext e
  have hrev : (Ψ₁ - Ψ₂) ((tailedGraph Γ).rev e) =
      Ψ₁ ((tailedGraph Γ).rev e) - Ψ₂ ((tailedGraph Γ).rev e) := rfl
  simp only [timeEvol, Pi.sub_apply, Finset.sum_sub_distrib]
  rw [hrev]
  ring

theorem timeEvol_smul (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (c : ℂ) (Ψ : TailedArc Γ.V Γ.E → ℂ) :
    timeEvol Γ (c • Ψ) = c • timeEvol Γ Ψ := by
  ext e
  have hrev : (c • Ψ) ((tailedGraph Γ).rev e) =
      c * Ψ ((tailedGraph Γ).rev e) := rfl
  simp only [timeEvol, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hrev]
  ring

@[simp]
theorem timeEvol_zero (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] :
    timeEvol Γ (0 : TailedArc Γ.V Γ.E → ℂ) = 0 := by
  ext e
  have hrev : (0 : TailedArc Γ.V Γ.E → ℂ) ((tailedGraph Γ).rev e) = 0 := rfl
  simp only [timeEvol, Pi.zero_apply, Finset.sum_const_zero, mul_zero]
  rw [hrev, sub_zero]

/-- Local Grover matrix scattering at any vertex `u ∈ \tilde{V}`: for any enumeration
`{a_1, ..., a_{\tilde{d}(u)}} = {a ∈ \tilde{A} | t(a) = u}`, the outgoing amplitudes
`(U Ψ)(\bar{a}_i)` are given by `\mathrm{Gr}(\tilde{d}(u))` acting on `(Ψ(a_j))`. -/
theorem timeEvol_eq_groverMatrix_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (u : TailedVertex Γ.V) (enum : Fin (tailedDegree Γ u) ≃ tailedInArcs Γ u)
    (Ψ : TailedArc Γ.V Γ.E → ℂ) (i : Fin (tailedDegree Γ u)) :
    timeEvol Γ Ψ ((tailedGraph Γ).rev (enum i).1) =
      ((groverMatrix (tailedDegree Γ u)).mulVec (fun j ↦ Ψ (enum j).1)) i := by
  let ei : (tailedGraph Γ).E := (enum i).1
  have horig : (tailedGraph Γ).src ((tailedGraph Γ).rev ei) = u := by
    rw [(tailedGraph Γ).src_rev]
    exact (mem_tailedInArcs Γ u (enum i).1).mp (enum i).2
  have hsum : (∑ b ∈ tailedInArcs Γ u, Ψ b) =
      ∑ j : Fin (tailedDegree Γ u), Ψ (enum j).1 := by
    rw [← Finset.sum_coe_sort (tailedInArcs Γ u)]
    exact Fintype.sum_equiv enum.symm (fun b : tailedInArcs Γ u ↦ Ψ b.1)
      (fun j : Fin (tailedDegree Γ u) ↦ Ψ (enum j).1) fun b ↦ by simp
  change timeEvol Γ Ψ ((tailedGraph Γ).rev ei) = _
  simp only [timeEvol, horig, Matrix.mulVec, dotProduct, groverMatrix_apply]
  have hrev : ((tailedGraph Γ).rev ((tailedGraph Γ).rev ei) : TailedArc Γ.V Γ.E) =
      (enum i).1 :=
    (tailedGraph Γ).rev_rev ei
  rw [hrev]
  have hsub : (∑ x : Fin (tailedDegree Γ u), ((2 : ℂ) / (tailedDegree Γ u : ℂ) -
      if i = x then 1 else 0) * Ψ (enum x).1) =
      ∑ x : Fin (tailedDegree Γ u), ((2 : ℂ) / (tailedDegree Γ u : ℂ) * Ψ (enum x).1 -
        (if i = x then 1 else 0) * Ψ (enum x).1) :=
    Finset.sum_congr rfl fun x _ ↦ sub_mul _ _ _
  rw [hsum, hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdiag : (∑ j : Fin (tailedDegree Γ u), (if i = j then (1 : ℂ) else 0) * Ψ (enum j).1) =
      Ψ (enum i).1 := by
    have hcongr :
        (∑ j : Fin (tailedDegree Γ u), (if i = j then (1 : ℂ) else 0) * Ψ (enum j).1) =
          ∑ j : Fin (tailedDegree Γ u), if j = i then Ψ (enum j).1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, eq_comm]
    rw [hcongr, Finset.sum_ite_eq']
    simp
  rw [hdiag]

/-- The `t`-th iteration `\Psi_t = U^t \Psi_0` of the Grover walk on `\tilde{G}`. -/
noncomputable def tailedState (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (t : ℕ) :
    TailedArc Γ.V Γ.E → ℂ :=
  (timeEvol Γ)^[t] (initialState Γ)

@[simp]
theorem tailedState_zero (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] :
    tailedState Γ 0 = initialState Γ :=
  rfl

theorem tailedState_succ (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (t : ℕ) :
    tailedState Γ (t + 1) = timeEvol Γ (tailedState Γ t) :=
  Function.iterate_succ_apply' (timeEvol Γ) t (initialState Γ)

/-- Free inward shift on tails: `(U Ψ)(u, n, false) = Ψ(u, n + 1, false)`. -/
theorem timeEvol_tail_in (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ : TailedArc Γ.V Γ.E → ℂ) (u : Γ.V) (n : ℕ) :
    timeEvol Γ Ψ (Sum.inr (u, n, false)) = Ψ (Sum.inr (u, n + 1, false)) := by
  have hne : Sum.inr (u, n, true) ≠ (Sum.inr (u, n + 1, false) : TailedArc Γ.V Γ.E) := by simp
  simp only [timeEvol, tailedGraph_src_tail_in, tailedDegree_tail Γ u n, tailedInArcs_tail,
    Finset.sum_pair hne, tailedGraph_rev_inr, Bool.not_false]
  ring

/-- Free outward shift along tail interior: `(U Ψ)(u, n + 1, true) = Ψ(u, n, true)`. -/
theorem timeEvol_tail_out (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ : TailedArc Γ.V Γ.E → ℂ) (u : Γ.V) (n : ℕ) :
    timeEvol Γ Ψ (Sum.inr (u, n + 1, true)) = Ψ (Sum.inr (u, n, true)) := by
  have hne : Sum.inr (u, n, true) ≠ (Sum.inr (u, n + 1, false) : TailedArc Γ.V Γ.E) := by simp
  simp only [timeEvol, tailedGraph_src_tail_out, tailedDegree_tail Γ u n, tailedInArcs_tail,
    Finset.sum_pair hne, tailedGraph_rev_inr, Bool.not_true]
  ring

/-- Every inward tail arc carries constant amplitude `1` at every time step `t`:
`\Psi_t(u, n, \mathrm{false}) = 1`. -/
@[simp]
theorem tailedState_tail_in (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (t : ℕ) (u : Γ.V) (n : ℕ) :
    tailedState Γ t (Sum.inr (u, n, false)) = 1 := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    rw [tailedState_succ, timeEvol_tail_in]
    exact ih (n + 1)

/-- Per-step inflow `\chi U (I_{\tilde{A}} - \chi^* \chi) \Psi` penetrating from the tails into
the internal graph `Γ`. -/
noncomputable def inflowStep (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ : TailedArc Γ.V Γ.E → ℂ) : Γ.E → ℂ :=
  restrictInternal (timeEvol Γ (Ψ - extendInternal (restrictInternal Ψ)))

/-- Explicit inflow formula: if `Ψ` has amplitude `1` on the root inward tail arcs `(u, 0, false)`,
then `(\chi U (I_{\tilde{A}} - \chi^*\chi) Ψ)(a) = 2 / (d(o(a)) + 1)`. -/
theorem inflowStep_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ : TailedArc Γ.V Γ.E → ℂ)
    (htail : ∀ u : Γ.V, Ψ (Sum.inr (u, 0, false)) = 1) (a : Γ.E) :
    inflowStep Γ Ψ a = (2 : ℂ) / ((degree Γ (Γ.src a) : ℂ) + 1) := by
  have hsum : (∑ b ∈ tailedInArcs Γ (Γ.src a, 0),
      (Ψ - extendInternal (V := Γ.V) (restrictInternal Ψ)) b) = 1 := by
    rw [tailedInArcs_core, Finset.sum_insert (by simp)]
    have hzero : (∑ b ∈ (inArcs Γ (Γ.src a)).image Sum.inl,
        (Ψ - extendInternal (V := Γ.V) (restrictInternal Ψ)) b) = 0 := by
      rw [Finset.sum_image (fun x _ y _ h ↦ Sum.inl.inj h)]
      simp
    rw [hzero, add_zero]
    simp [htail (Γ.src a)]
  simp only [inflowStep, restrictInternal_apply, timeEvol, tailedGraph_src_inl,
    tailedDegree_core Γ (Γ.src a), tailedGraph_rev_inl, Nat.cast_add, Nat.cast_one]
  rw [hsum]
  simp

/-- Time-independence of inflow: on a `\kappa`-regular graph, `\rho_t = \rho` equals the constant
vector `a ↦ 2 / (\kappa + 1)` at every step `t`. -/
theorem inflowStep_tailedState (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) (hreg : IsRegular Γ κ) (t : ℕ) :
    inflowStep Γ (tailedState Γ t) = constInflow κ := by
  ext a
  rw [inflowStep_eq Γ (tailedState Γ t) (fun u ↦ tailedState_tail_in Γ t u 0) a,
    hreg (Γ.src a), constInflow_apply]

/-- For every `t \ge 1`, `\rho_t = \chi U (I_{\tilde{A}} - \chi^* \chi)\Psi_{t-1} = \rho`. -/
theorem inflowStep_tailedState_pred (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) (hreg : IsRegular Γ κ) (t : ℕ) :
    inflowStep Γ (tailedState Γ (t - 1)) = constInflow κ :=
  inflowStep_tailedState Γ κ hreg (t - 1)

/-- Truncated internal time evolution operator `E_{PON} = \chi U \chi^*` on `\mathbb{C}^A`. -/
noncomputable def eponOp (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (ψ : Γ.E → ℂ) : Γ.E → ℂ :=
  restrictInternal (timeEvol Γ (extendInternal (V := Γ.V) ψ))

theorem eponOp_apply (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (ψ : Γ.E → ℂ) (a : Γ.E) :
    eponOp Γ ψ a =
      (2 / ((degree Γ (Γ.src a) : ℂ) + 1)) * (∑ b ∈ inArcs Γ (Γ.src a), ψ b) -
        ψ (Γ.rev a) := by
  have hsum : (∑ b ∈ tailedInArcs Γ (Γ.src a, 0), extendInternal (V := Γ.V) ψ b) =
      ∑ b ∈ inArcs Γ (Γ.src a), ψ b := by
    rw [tailedInArcs_core, Finset.sum_insert (by simp), extendInternal_inr, zero_add,
      Finset.sum_image (fun x _ y _ h ↦ Sum.inl.inj h)]
    simp
  simp only [eponOp, restrictInternal_apply, timeEvol, tailedGraph_src_inl,
    tailedDegree_core Γ (Γ.src a), tailedGraph_rev_inl, extendInternal_inl,
    Nat.cast_add, Nat.cast_one]
  rw [hsum]

theorem eponOp_apply_of_isRegular (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) (hreg : IsRegular Γ κ) (ψ : Γ.E → ℂ) (a : Γ.E) :
    eponOp Γ ψ a =
      (2 / ((κ : ℂ) + 1)) * (∑ b ∈ inArcs Γ (Γ.src a), ψ b) - ψ (Γ.rev a) := by
  rw [eponOp_apply, hreg (Γ.src a)]

theorem eponOp_add (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (ψ₁ ψ₂ : Γ.E → ℂ) :
    eponOp Γ (ψ₁ + ψ₂) = eponOp Γ ψ₁ + eponOp Γ ψ₂ := by
  rw [eponOp, extendInternal_add, timeEvol_add, restrictInternal_add]
  rfl

theorem eponOp_smul (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (c : ℂ) (ψ : Γ.E → ℂ) :
    eponOp Γ (c • ψ) = c • eponOp Γ ψ := by
  rw [eponOp, extendInternal_smul, timeEvol_smul, restrictInternal_smul]
  rfl

@[simp]
theorem eponOp_zero (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] :
    eponOp Γ (0 : Γ.E → ℂ) = 0 := by
  simp [eponOp]

/-- Exact internal decomposition
`\chi U Ψ = E_{PON} (\chi Ψ) + \chi U (I_{\tilde{A}} - \chi^*\chi) Ψ`. -/
theorem restrictInternal_timeEvol (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (Ψ : TailedArc Γ.V Γ.E → ℂ) :
    restrictInternal (timeEvol Γ Ψ) =
      eponOp Γ (restrictInternal Ψ) + inflowStep Γ Ψ := by
  have hsplit : Ψ =
      extendInternal (V := Γ.V) (restrictInternal Ψ) +
        (Ψ - extendInternal (V := Γ.V) (restrictInternal Ψ)) := by
    ext e
    simp
  conv_lhs => rw [hsplit, timeEvol_add, restrictInternal_add]
  rfl

/-- Internal state `\psi_t = \chi \Psi_t \in \mathbb{C}^A` at time step `t`. -/
noncomputable def internalState (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (t : ℕ) : Γ.E → ℂ :=
  restrictInternal (tailedState Γ t)

/-- Initial internal state vanishes: `\psi_0 = 0`. -/
@[simp]
theorem internalState_zero (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] :
    internalState Γ 0 = 0 := by
  ext a
  simp [internalState]

/-- Affine internal recurrence: `\psi_{t+1} = E_{PON} \psi_t + \rho`. -/
theorem internalState_succ (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) (hreg : IsRegular Γ κ) (t : ℕ) :
    internalState Γ (t + 1) = eponOp Γ (internalState Γ t) + constInflow κ := by
  rw [internalState, tailedState_succ, restrictInternal_timeEvol, ← internalState,
    inflowStep_tailedState Γ κ hreg t]

/-- Explicit Neumann-sum expansion `\psi_t = \sum_{k=0}^{t-1} E_{PON}^k \rho`. -/
theorem internalState_eq_geomSum (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) (hreg : IsRegular Γ κ) (t : ℕ) :
    internalState Γ t = ∑ k ∈ Finset.range t, (eponOp Γ)^[k] (constInflow κ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [internalState_succ Γ κ hreg t, ih, Finset.sum_range_succ']
    have hcomm : eponOp Γ (∑ k ∈ Finset.range t, (eponOp Γ)^[k] (constInflow κ)) =
        ∑ k ∈ Finset.range t, (eponOp Γ)^[k + 1] (constInflow κ) := by
      have hlin : ∀ s : Finset ℕ, eponOp Γ (∑ k ∈ s, (eponOp Γ)^[k] (constInflow κ)) =
          ∑ k ∈ s, eponOp Γ ((eponOp Γ)^[k] (constInflow κ)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ihs =>
          rw [Finset.sum_insert has, eponOp_add, ihs, Finset.sum_insert has]
      rw [hlin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (Function.iterate_succ_apply' (eponOp Γ) k (constInflow κ)).symm
    rw [hcomm, Function.iterate_zero_apply, add_comm]

end TimeEvolution

section RelativeMeasure

/-- Relative probability measure `\mu(u) = \sum_{t(a)=u} |\psi(a)|^2` induced by an
internal arc state `\psi : E → ℂ`. -/
noncomputable def relMeasure (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (ψ : Γ.E → ℂ) (u : Γ.V) : ℝ :=
  ∑ a ∈ inArcs Γ u, ‖ψ a‖ ^ 2

theorem relMeasure_def (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (ψ : Γ.E → ℂ) (u : Γ.V) :
    relMeasure Γ ψ u = ∑ a ∈ inArcs Γ u, ‖ψ a‖ ^ 2 :=
  rfl

theorem relMeasure_nonneg (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (ψ : Γ.E → ℂ) (u : Γ.V) :
    0 ≤ relMeasure Γ ψ u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem relMeasure_const (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (κ : ℕ) (hreg : IsRegular Γ κ) (c : ℂ) (u : Γ.V) :
    relMeasure Γ (fun _ : Γ.E ↦ c) u = (κ : ℝ) * ‖c‖ ^ 2 := by
  simp [relMeasure_def, IsRegular.card_inArcs_eq Γ hreg u]

theorem comfortability_relMeasure (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (ψ : Γ.E → ℂ) :
    comfortability (relMeasure Γ ψ) = ∑ a : Γ.E, ‖ψ a‖ ^ 2 := by
  classical
  rw [comfortability_def]
  simp only [relMeasure_def]
  rw [← Finset.sum_biUnion]
  · have hpart : (Finset.univ.biUnion (inArcs Γ) : Finset Γ.E) = Finset.univ := by
      ext a
      simp
    rw [hpart]
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a hau hav
    rw [mem_inArcs] at hau hav
    exact huv (hau.symm.trans hav)

end RelativeMeasure

end Papers.arxiv_2210_08420
