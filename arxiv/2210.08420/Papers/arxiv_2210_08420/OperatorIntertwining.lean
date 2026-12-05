module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2210_08420.GroverDynamics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matrix Operators and Intertwining Relation (`E_{PON} L = L E_{GON}`)

This module formalizes the first part of Section 4 (`\label{eq:Epon}`–`\label{eq:PONGON}`) of
Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`) on canonical `TauCeti.SerreGraph` carriers:
1. The adjacency matrix `M` (`adjMatrix`), weighted terminal-incidence matrix `K`
   (`incidenceMatrix`), arc-reversal shift matrix `S` (`shiftMatrix`), and truncated internal
   time-evolution matrix `E_{PON}` (`eponMatrix`), together with the bridge
   `adjMatrix H.toSerreGraph = H.adjMatrix ℂ` to Mathlib's `SimpleGraph.adjMatrix`.
2. The four operator identities on a finite `\kappa`-regular symmetric digraph:
   - `E_{PON} = S (2 K^* K - I_A)`,
   - `K K^* = \frac{\kappa}{\kappa + 1} I_V`,
   - `K S K^* = \frac{1}{\kappa + 1} M`, and
   - `\rho = \frac{2}{\sqrt{\kappa + 1}} S K^* \mathbf{1}_V`.
3. The block intertwiner `L = [K^* \mid S K^*]` (`intertwinerL`) and reduced `2|V| \times 2|V|`
   operator `E_{GON}` (`egonMatrix`) satisfying `E_{PON} L = L E_{GON}`.

## Main declarations

- `Papers.arxiv_2210_08420.adjMatrix`, `Papers.arxiv_2210_08420.adjMatrix_toSerreGraph`,
  `Papers.arxiv_2210_08420.adjMatrix_isHermitian`: adjacency matrix `M` of a finite
  `TauCeti.SerreGraph`.
- `Papers.arxiv_2210_08420.incidenceMatrix`, `Papers.arxiv_2210_08420.shiftMatrix`,
  `Papers.arxiv_2210_08420.eponMatrix`: matrices `K`, `S`, and `E_{PON}`.
- `Papers.arxiv_2210_08420.eponMatrix_eq`,
  `Papers.arxiv_2210_08420.incidenceMatrix_mul_conjTranspose`,
  `Papers.arxiv_2210_08420.incidenceMatrix_mul_shiftMatrix_mul_conjTranspose`,
  `Papers.arxiv_2210_08420.constInflow_eq_shift_mul_conjTranspose`: equations
  `\label{eq:Epon}`–`\label{eq:rho}`.
- `Papers.arxiv_2210_08420.intertwinerL`, `Papers.arxiv_2210_08420.egonMatrix`,
  `Papers.arxiv_2210_08420.eponMatrix_mul_intertwinerL`: intertwining relation
  `E_{PON} L = L E_{GON}`.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

open scoped Matrix

section MatrixOperators

/-- Adjacency matrix `M : Matrix Γ.V Γ.V ℂ` of a finite `TauCeti.SerreGraph`, where
`(M)_{u, v}` counts arcs `a ∈ Γ.E` with `t(a) = u` and `o(a) = v`. -/
def adjMatrix (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] :
    Matrix Γ.V Γ.V ℂ :=
  Matrix.of fun u v ↦ (((inArcs Γ u).filter (fun a ↦ Γ.src a = v)).card : ℂ)

@[simp]
theorem adjMatrix_apply (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (u v : Γ.V) :
    adjMatrix Γ u v = (((inArcs Γ u).filter (fun a ↦ Γ.src a = v)).card : ℂ) :=
  rfl

/-- Operator action `(M f)(u) = \sum_{t(a) = u} f(o(a))`. -/
theorem adjMatrix_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (f : Γ.V → ℂ) (u : Γ.V) :
    (adjMatrix Γ *ᵥ f) u = ∑ a ∈ inArcs Γ u, f (Γ.src a) := by
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

/-- The adjacency matrix `M` of a finite `TauCeti.SerreGraph` is Hermitian. -/
theorem adjMatrix_isHermitian (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V] :
    (adjMatrix Γ).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, adjMatrix_apply, star_natCast]
  congr 1
  refine Finset.card_bij (fun a _ ↦ Γ.rev a) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, mem_inArcs] at ha ⊢
    exact ⟨by simp [ha.2], by simp [ha.1]⟩
  · intro a₁ _ a₂ _ h
    exact Γ.rev_injective h
  · intro b hb
    rw [Finset.mem_filter, mem_inArcs] at hb
    refine ⟨Γ.rev b, ?_, Γ.rev_rev b⟩
    rw [Finset.mem_filter, mem_inArcs]
    exact ⟨by simp [hb.2], by simp [hb.1]⟩

/-- For any finite `SimpleGraph H`, `adjMatrix H.toSerreGraph` agrees with `H.adjMatrix ℂ`. -/
theorem adjMatrix_toSerreGraph {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.Dart] :
    (adjMatrix H.toSerreGraph : Matrix W W ℂ) = H.adjMatrix ℂ := by
  classical
  ext (u : W) (v : W)
  let u' : H.toSerreGraph.V := u
  let v' : H.toSerreGraph.V := v
  change adjMatrix H.toSerreGraph u' v' = H.adjMatrix ℂ u v
  rw [adjMatrix_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : H.Adj u v
  · have hcard : ((inArcs H.toSerreGraph u').filter
        (fun d ↦ H.toSerreGraph.src d = v')).card = 1 := by
      rw [Finset.card_eq_one]
      let d₀ : H.toSerreGraph.E := ⟨(v, u), hadj.symm⟩
      refine ⟨d₀, ?_⟩
      ext d
      rw [Finset.mem_filter, mem_inArcs, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, ho⟩
        have ht' : d.snd = u := ht
        have ho' : d.fst = v := ho
        exact SimpleGraph.Dart.ext _ _ (Prod.ext ho' ht')
      · rintro rfl
        exact ⟨rfl, rfl⟩
    simp only [hadj, ↓reduceIte, hcard, Nat.cast_one]
  · have hempty : ((inArcs H.toSerreGraph u').filter
        (fun d ↦ H.toSerreGraph.src d = v')) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      rw [Finset.mem_filter, mem_inArcs] at hd
      have ht' : d.snd = u := hd.1
      have ho' : d.fst = v := hd.2
      have hd_adj : H.Adj d.fst d.snd := d.adj
      rw [ho', ht'] at hd_adj
      exact hadj hd_adj.symm
    simpa [hadj] using congrArg (fun s : Finset H.toSerreGraph.E ↦ (s.card : ℂ)) hempty

/-- Constant vectors are eigenvectors of `M` with eigenvalue `\kappa`:
`M \mathbf{1}_V = \kappa \mathbf{1}_V`. -/
theorem adjMatrix_mulVec_const (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) :
    adjMatrix Γ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ)) = (κ : ℂ) • (fun _ : Γ.V ↦ (1 : ℂ)) := by
  ext u
  rw [adjMatrix_mulVec]
  simp [← degree_def, hreg u]

/-- Weighted terminal-incidence matrix `K : Matrix Γ.V Γ.E ℂ` with entries
`K_{u, a} = 1 / \sqrt{\kappa + 1}` if `t(a) = u`, and `0` otherwise. -/
noncomputable def incidenceMatrix (Γ : TauCeti.SerreGraph) [DecidableEq Γ.V] (κ : ℕ) :
    Matrix Γ.V Γ.E ℂ :=
  Matrix.of fun u a ↦ if Γ.tgt a = u then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0

@[simp]
theorem incidenceMatrix_apply (Γ : TauCeti.SerreGraph) [DecidableEq Γ.V]
    (κ : ℕ) (u : Γ.V) (a : Γ.E) :
    incidenceMatrix Γ κ u a =
      if Γ.tgt a = u then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0 :=
  rfl

theorem incidenceMatrix_conjTranspose_apply (Γ : TauCeti.SerreGraph) [DecidableEq Γ.V]
    (κ : ℕ) (a : Γ.E) (u : Γ.V) :
    (incidenceMatrix Γ κ)ᴴ a u =
      if Γ.tgt a = u then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0 := by
  simp only [Matrix.conjTranspose_apply, incidenceMatrix_apply]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- Square of the normalization factor `(1 / \sqrt{\kappa + 1})^2 = (\kappa + 1)^{-1}`. -/
theorem inv_sqrt_add_one_mul_self (κ : ℕ) :
    ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ =
      ((κ : ℂ) + 1)⁻¹ := by
  have hpos : (0 : ℝ) ≤ (κ : ℝ) + 1 := by positivity
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
  push_cast
  rfl

/-- Action of `K` on an internal arc state `\psi : Γ.E \to \mathbb{C}`. -/
theorem incidenceMatrix_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (κ : ℕ) (ψ : Γ.E → ℂ) (u : Γ.V) :
    (incidenceMatrix Γ κ *ᵥ ψ) u =
      ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ * ∑ a ∈ inArcs Γ u, ψ a := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_apply, ite_mul, zero_mul]
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a
  simp

/-- Action of `K^*` on a vertex function `f : Γ.V \to \mathbb{C}`:
`(K^* f)(a) = f(t(a)) / \sqrt{\kappa + 1}`. -/
theorem incidenceMatrix_conjTranspose_mulVec (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] (κ : ℕ) (f : Γ.V → ℂ) (a : Γ.E) :
    ((incidenceMatrix Γ κ)ᴴ *ᵥ f) a =
      ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ * f (Γ.tgt a) := by
  simp only [Matrix.mulVec, dotProduct, incidenceMatrix_conjTranspose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Action of `K^*` on the constant vector `\mathbf{1}_V`. -/
theorem incidenceMatrix_conjTranspose_mulVec_const (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [DecidableEq Γ.V] (κ : ℕ) :
    (incidenceMatrix Γ κ)ᴴ *ᵥ (fun _ : Γ.V ↦ (1 : ℂ)) =
      fun _ : Γ.E ↦ ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ := by
  ext a
  simp [incidenceMatrix_conjTranspose_mulVec]

/-- Arc-reversal shift matrix `S : Matrix Γ.E Γ.E ℂ` representing `(S \psi)(a) = \psi(\bar{a})`. -/
def shiftMatrix (Γ : TauCeti.SerreGraph) [DecidableEq Γ.E] : Matrix Γ.E Γ.E ℂ :=
  Matrix.of fun a b ↦ if Γ.rev a = b then 1 else 0

@[simp]
theorem shiftMatrix_apply (Γ : TauCeti.SerreGraph) [DecidableEq Γ.E] (a b : Γ.E) :
    shiftMatrix Γ a b = if Γ.rev a = b then 1 else 0 :=
  rfl

theorem shiftMatrix_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    (ψ : Γ.E → ℂ) (a : Γ.E) :
    (shiftMatrix Γ *ᵥ ψ) a = ψ (Γ.rev a) := by
  simp [Matrix.mulVec, dotProduct]

@[simp]
theorem shiftMatrix_mul_self (Γ : TauCeti.SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E] :
    shiftMatrix Γ * shiftMatrix Γ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Γ.rev a)]
  · simp [shiftMatrix_apply, Matrix.one_apply]
  · intro j _ hj
    simp [shiftMatrix_apply, hj.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Matrix representation of the truncated operator `E_{PON}` on a `\kappa`-regular graph. -/
noncomputable def eponMatrix (Γ : TauCeti.SerreGraph) [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) : Matrix Γ.E Γ.E ℂ :=
  Matrix.of fun a b ↦
    (if Γ.tgt b = Γ.src a then (2 : ℂ) / ((κ : ℂ) + 1) else 0) -
      if Γ.rev a = b then 1 else 0

@[simp]
theorem eponMatrix_apply (Γ : TauCeti.SerreGraph) [DecidableEq Γ.V] [DecidableEq Γ.E]
    (κ : ℕ) (a b : Γ.E) :
    eponMatrix Γ κ a b =
      (if Γ.tgt b = Γ.src a then (2 : ℂ) / ((κ : ℂ) + 1) else 0) -
        if Γ.rev a = b then 1 else 0 :=
  rfl

theorem eponMatrix_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] {κ : ℕ} (hreg : IsRegular Γ κ) (ψ : Γ.E → ℂ) :
    eponMatrix Γ κ *ᵥ ψ = eponOp Γ ψ := by
  ext a
  rw [eponOp_apply_of_isRegular Γ κ hreg]
  simp only [Matrix.mulVec, dotProduct, eponMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b
  simp

/-- Equation: `E_{PON} = S (2 K^* K - I_A)`. -/
theorem eponMatrix_eq (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) :
    eponMatrix Γ κ =
      shiftMatrix Γ * ((2 : ℂ) • ((incidenceMatrix Γ κ)ᴴ * incidenceMatrix Γ κ) - 1) := by
  ext a b
  rw [eponMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (Γ.rev a)]
  · simp only [shiftMatrix_apply, ↓reduceIte, one_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.mul_apply, incidenceMatrix_conjTranspose_apply,
      incidenceMatrix_apply, Γ.tgt_rev]
    have hsum : (∑ x : Γ.V,
        (if Γ.src a = x then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0) *
        (if Γ.tgt b = x then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0)) =
        if Γ.tgt b = Γ.src a then ((κ : ℂ) + 1)⁻¹ else 0 := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases h : Γ.tgt b = Γ.src a
      · simp [h, inv_sqrt_add_one_mul_self]
      · simp [h]
    rw [hsum]
    split_ifs <;> ring
  · intro j _ hj
    simp [shiftMatrix_apply, hj.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Equation: `K K^* = \frac{\kappa}{\kappa + 1} I_V`. -/
theorem incidenceMatrix_mul_conjTranspose (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] {κ : ℕ} (hreg : IsRegular Γ κ) :
    incidenceMatrix Γ κ * (incidenceMatrix Γ κ)ᴴ =
      ((κ : ℂ) / ((κ : ℂ) + 1)) • (1 : Matrix Γ.V Γ.V ℂ) := by
  ext u v
  simp only [Matrix.mul_apply, incidenceMatrix_apply, incidenceMatrix_conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, mul_one]
    have hterm : ∀ x : Γ.E,
        (if Γ.tgt x = u then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0) *
        (if Γ.tgt x = u then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0) =
        if Γ.tgt x = u then ((κ : ℂ) + 1)⁻¹ else 0 := fun x ↦ by
      by_cases hx : Γ.tgt x = u
      · simp [hx, inv_sqrt_add_one_mul_self]
      · simp [hx]
    simp_rw [hterm]
    have hsum : (∑ x : Γ.E, if Γ.tgt x = u then ((κ : ℂ) + 1)⁻¹ else 0) =
        ∑ _x ∈ inArcs Γ u, ((κ : ℂ) + 1)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    rw [hsum, Finset.sum_const, ← degree_def, hreg u, nsmul_eq_mul]
    ring
  · simp only [huv, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2
    · exact False.elim (huv (h1.symm.trans h2))
    · simp
    · simp
    · simp

/-- Equation: `K S K^* = \frac{1}{\kappa + 1} M`. -/
theorem incidenceMatrix_mul_shiftMatrix_mul_conjTranspose (Γ : TauCeti.SerreGraph)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) :
    incidenceMatrix Γ κ * shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ =
      ((1 : ℂ) / ((κ : ℂ) + 1)) • adjMatrix Γ := by
  ext u v
  rw [Matrix.mul_assoc]
  have hinner : ∀ a : Γ.E,
      (∑ x : Γ.E, (if Γ.rev a = x then (1 : ℂ) else 0) *
        (if Γ.tgt x = v then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0)) =
      if Γ.src a = v then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0 := by
    intro a
    rw [Finset.sum_eq_single (Γ.rev a)]
    · simp
    · intro x _ hxa
      simp [hxa.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp only [Matrix.mul_apply, incidenceMatrix_apply, shiftMatrix_apply,
    incidenceMatrix_conjTranspose_apply, Matrix.smul_apply, adjMatrix_apply, smul_eq_mul, hinner]
  have hterm : ∀ a : Γ.E,
      (if Γ.tgt a = u then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0) *
      (if Γ.src a = v then ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ else 0) =
      if Γ.tgt a = u ∧ Γ.src a = v then ((κ : ℂ) + 1)⁻¹ else 0 := fun a ↦ by
    by_cases h1 : Γ.tgt a = u <;> by_cases h2 : Γ.src a = v <;>
      simp [h1, h2, inv_sqrt_add_one_mul_self]
  simp_rw [hterm]
  have hsum : (∑ a : Γ.E, if Γ.tgt a = u ∧ Γ.src a = v then ((κ : ℂ) + 1)⁻¹ else 0) =
      ∑ _a ∈ (inArcs Γ u).filter (fun a ↦ Γ.src a = v), ((κ : ℂ) + 1)⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Equation: `\rho = \frac{2}{\sqrt{\kappa + 1}} S K^* \mathbf{1}_V`. -/
theorem constInflow_eq_shift_mul_conjTranspose (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) :
    constInflow κ =
      ((2 : ℂ) / (Real.sqrt ((κ : ℝ) + 1) : ℂ)) •
        ((shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) *ᵥ (fun _ : Γ.V ↦ (1 : ℂ))) := by
  ext a
  rw [constInflow_apply, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, shiftMatrix_mulVec,
    incidenceMatrix_conjTranspose_mulVec_const]
  have hsq : ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ =
      ((κ : ℂ) + 1)⁻¹ :=
    inv_sqrt_add_one_mul_self κ
  calc (2 : ℂ) / ((κ : ℂ) + 1)
      = 2 * ((κ : ℂ) + 1)⁻¹ := by ring
    _ = 2 * (((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹) := by
        rw [hsq]
    _ = (2 / (Real.sqrt ((κ : ℝ) + 1) : ℂ)) * ((Real.sqrt ((κ : ℝ) + 1) : ℂ))⁻¹ := by ring

/-- Block intertwiner `L = [K^* \mid S K^*] : Matrix Γ.E (Γ.V ⊕ Γ.V) ℂ`. -/
noncomputable def intertwinerL (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) : Matrix Γ.E (Γ.V ⊕ Γ.V) ℂ :=
  Matrix.of fun a x ↦
    Sum.elim ((incidenceMatrix Γ κ)ᴴ a) ((shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) a) x

@[simp]
theorem intertwinerL_apply_inl (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) (a : Γ.E) (u : Γ.V) :
    intertwinerL Γ κ a (Sum.inl u) = (incidenceMatrix Γ κ)ᴴ a u :=
  rfl

@[simp]
theorem intertwinerL_apply_inr (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) (a : Γ.E) (u : Γ.V) :
    intertwinerL Γ κ a (Sum.inr u) = (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) a u :=
  rfl

theorem intertwinerL_mulVec (Γ : TauCeti.SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] [DecidableEq Γ.E] (κ : ℕ) (f g : Γ.V → ℂ) :
    intertwinerL Γ κ *ᵥ Sum.elim f g =
      (incidenceMatrix Γ κ)ᴴ *ᵥ f + (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) *ᵥ g := by
  ext a
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Reduced `2|V| \times 2|V|` operator `E_{GON}` acting on `Γ.V ⊕ Γ.V`. -/
noncomputable def egonMatrix (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) :
    Matrix (Γ.V ⊕ Γ.V) (Γ.V ⊕ Γ.V) ℂ :=
  Matrix.fromBlocks 0 (-1) ((((κ : ℂ) - 1) / ((κ : ℂ) + 1)) • 1)
    (((2 : ℂ) / ((κ : ℂ) + 1)) • adjMatrix Γ)

@[simp]
theorem egonMatrix_apply_inl_inl (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) (u v : Γ.V) :
    egonMatrix Γ κ (Sum.inl u) (Sum.inl v) = 0 :=
  rfl

@[simp]
theorem egonMatrix_apply_inl_inr (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) (u v : Γ.V) :
    egonMatrix Γ κ (Sum.inl u) (Sum.inr v) = -((1 : Matrix Γ.V Γ.V ℂ) u v) :=
  rfl

@[simp]
theorem egonMatrix_apply_inr_inl (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) (u v : Γ.V) :
    egonMatrix Γ κ (Sum.inr u) (Sum.inl v) =
      (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) * (1 : Matrix Γ.V Γ.V ℂ) u v :=
  rfl

@[simp]
theorem egonMatrix_apply_inr_inr (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) (u v : Γ.V) :
    egonMatrix Γ κ (Sum.inr u) (Sum.inr v) =
      ((2 : ℂ) / ((κ : ℂ) + 1)) * adjMatrix Γ u v :=
  rfl

theorem egonMatrix_eq_fromBlocks (Γ : TauCeti.SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.V] (κ : ℕ) :
    egonMatrix Γ κ =
      Matrix.fromBlocks 0 (-1) ((((κ : ℂ) - 1) / ((κ : ℂ) + 1)) • 1)
        (((2 : ℂ) / ((κ : ℂ) + 1)) • adjMatrix Γ) :=
  rfl

/-- Equation: `E_{PON} L = L E_{GON}`. -/
theorem eponMatrix_mul_intertwinerL (Γ : TauCeti.SerreGraph)
    [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    {κ : ℕ} (hreg : IsRegular Γ κ) :
    eponMatrix Γ κ * intertwinerL Γ κ = intertwinerL Γ κ * egonMatrix Γ κ := by
  have hne : (κ : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero κ
  have hcol1 : eponMatrix Γ κ * (incidenceMatrix Γ κ)ᴴ =
      (((κ : ℂ) - 1) / ((κ : ℂ) + 1)) • (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) := by
    rw [eponMatrix_eq Γ κ, Matrix.mul_assoc (shiftMatrix Γ), Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_assoc (incidenceMatrix Γ κ)ᴴ,
      incidenceMatrix_mul_conjTranspose Γ hreg, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    ext a u
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hcol2 : eponMatrix Γ κ * (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) =
      -(incidenceMatrix Γ κ)ᴴ +
        (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) * (((2 : ℂ) / ((κ : ℂ) + 1)) • adjMatrix Γ) := by
    rw [eponMatrix_eq Γ κ, Matrix.mul_assoc (shiftMatrix Γ), Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_assoc (incidenceMatrix Γ κ)ᴴ,
      ← Matrix.mul_assoc (incidenceMatrix Γ κ) (shiftMatrix Γ) (incidenceMatrix Γ κ)ᴴ,
      incidenceMatrix_mul_shiftMatrix_mul_conjTranspose Γ κ, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc (shiftMatrix Γ) (shiftMatrix Γ) (incidenceMatrix Γ κ)ᴴ,
      shiftMatrix_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (shiftMatrix Γ) (incidenceMatrix Γ κ)ᴴ]
    ext a u
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul]
    ring
  ext a (u | u)
  · have h1 := congrArg (fun M : Matrix Γ.E Γ.V ℂ ↦ M a u) hcol1
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [Matrix.mul_apply (M := eponMatrix Γ κ) (N := intertwinerL Γ κ),
      Matrix.mul_apply (M := intertwinerL Γ κ) (N := egonMatrix Γ κ)]
    simp only [Fintype.sum_sum_type, intertwinerL_apply_inl,
      intertwinerL_apply_inr, egonMatrix_apply_inl_inl, egonMatrix_apply_inr_inl,
      mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Matrix.mul_apply (M := eponMatrix Γ κ) (N := (incidenceMatrix Γ κ)ᴴ), h1, mul_comm]
  · have h2 := congrArg (fun M : Matrix Γ.E Γ.V ℂ ↦ M a u) hcol2
    simp only [Matrix.add_apply, Matrix.neg_apply] at h2
    rw [Matrix.mul_apply (M := eponMatrix Γ κ) (N := intertwinerL Γ κ),
      Matrix.mul_apply (M := intertwinerL Γ κ) (N := egonMatrix Γ κ)]
    simp only [Fintype.sum_sum_type, intertwinerL_apply_inl,
      intertwinerL_apply_inr, egonMatrix_apply_inl_inr, egonMatrix_apply_inr_inr,
      Matrix.one_apply, mul_neg, mul_ite, mul_one, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Matrix.mul_apply (M := eponMatrix Γ κ)
        (N := shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ)]
    have hmul_entry : (∑ x : Γ.V,
        (shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) a x *
          (((2 : ℂ) / ((κ : ℂ) + 1)) * adjMatrix Γ x u)) =
        ((shiftMatrix Γ * (incidenceMatrix Γ κ)ᴴ) *
          (((2 : ℂ) / ((κ : ℂ) + 1)) • adjMatrix Γ)) a u := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [smul_eq_mul]
    rw [hmul_entry, h2, add_comm]

end MatrixOperators

end Papers.arxiv_2210_08420
