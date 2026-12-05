module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.Defs

/-!
# Oracle Quantum Circuit Model over 1- and 2-Qubit Gates

This module defines the oracle quantum circuit model `OracleCircuit` over elementary 1- and
2-qubit gates (`Cslib.Quantum.PlacedGate` with `arity ≤ 2`) and black-box oracle unitaries,
with computable `queryCount`, `gateCount`, wire-embedding `mapWires`, oracle lifting
`liftOracles`, circuit inversion `inv`, and the permitted oracle sets `sparseOracles` and
`statePrepOracles` (Section 2, `main.tex:122-133`).

## Main definitions

* `Papers.arxiv_2212_13969.CircuitStep`, `Papers.arxiv_2212_13969.OracleCircuit`:
  elementary/oracle quantum circuit steps and circuits on `n` qubits.
* `Papers.arxiv_2212_13969.OracleCircuit.queryCount`,
  `Papers.arxiv_2212_13969.OracleCircuit.gateCount`: exact oracle query and elementary
  1- and 2-qubit gate counts.
* `Papers.arxiv_2212_13969.OracleCircuit.sparseOracles`,
  `Papers.arxiv_2212_13969.OracleCircuit.statePrepOracles`: permitted oracle sets for
  sparse Hamiltonian simulation and quantum state preparation.

## Main results

* `Papers.arxiv_2212_13969.OracleCircuit.matrix_inv`: exact unitary inversion for inverse-closed
  oracle sets.
* `Papers.arxiv_2212_13969.OracleCircuit.sparseOracles_inv_closed`,
  `Papers.arxiv_2212_13969.OracleCircuit.statePrepOracles_inv_closed`: closure under unitary
  inversion.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Cslib.Quantum

/-- A single step in an oracle quantum circuit on `n` qubits: either an elementary gate acting on
at most `2` qubits (`arity ≤ 2`), or a black-box query to one of the permitted oracle unitaries. -/
inductive CircuitStep (oracles : Set (Σ k, Cslib.Quantum.Gate k)) (n : ℕ) where
  | elem (g : Cslib.Quantum.PlacedGate n) (h : g.arity ≤ 2)
  | oracle (g : Cslib.Quantum.PlacedGate n) (h : ⟨g.arity, g.gate⟩ ∈ oracles)

/-- An oracle quantum circuit on `n` qubits with explicit separation between elementary
1- and 2-qubit gates and oracle calls. -/
abbrev OracleCircuit (oracles : Set (Σ k, Cslib.Quantum.Gate k)) (n : ℕ) :=
  List (CircuitStep oracles n)

namespace OracleCircuit

variable {oracles : Set (Σ k, Cslib.Quantum.Gate k)} {n : ℕ}

/-- Underlying `Cslib.Quantum.PlacedGate` of a circuit step. -/
def stepGate : CircuitStep oracles n → Cslib.Quantum.PlacedGate n
  | .elem g _ => g
  | .oracle g _ => g

/-- Underlying `Cslib.Quantum.Circuit` obtained by erasing the elementary/oracle tags. -/
def toCircuit (C : OracleCircuit oracles n) : Cslib.Quantum.Circuit n :=
  C.map stepGate

/-- Unitary matrix realized by an oracle quantum circuit. -/
noncomputable def matrix (C : OracleCircuit oracles n) : unitaryGroup (Fin n → Bool) ℂ :=
  Cslib.Quantum.Circuit.matrix (toCircuit C)

/-- Linear isometric action of an oracle quantum circuit on `Qubits n`. -/
noncomputable def eval (C : OracleCircuit oracles n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Cslib.Quantum.Circuit.eval (toCircuit C)

/-- Number of black-box oracle queries made by `C`. -/
def queryCount (C : OracleCircuit oracles n) : ℕ :=
  C.countP fun s ↦ match s with | .elem _ _ => false | .oracle _ _ => true

/-- Number of elementary 1- and 2-qubit gates in `C`. -/
def gateCount (C : OracleCircuit oracles n) : ℕ :=
  C.countP fun s ↦ match s with | .elem _ _ => true | .oracle _ _ => false

@[simp]
theorem toCircuit_nil : toCircuit ([] : OracleCircuit oracles n) = [] := by rfl

@[simp]
theorem toCircuit_append (C D : OracleCircuit oracles n) :
    toCircuit (C ++ D) = toCircuit C ++ toCircuit D := by
  simp [toCircuit]

@[simp]
theorem matrix_nil : matrix ([] : OracleCircuit oracles n) = 1 := by rfl

@[simp]
theorem matrix_append (C D : OracleCircuit oracles n) :
    matrix (C ++ D) = matrix D * matrix C := by
  simp [matrix]

@[simp]
theorem eval_nil (ψ : Qubits n) : eval ([] : OracleCircuit oracles n) ψ = ψ := by
  simp [eval]

theorem eval_append (C D : OracleCircuit oracles n) (ψ : Qubits n) :
    eval (C ++ D) ψ = eval D (eval C ψ) := by
  simp [eval, Cslib.Quantum.Circuit.eval_append]

@[simp]
theorem queryCount_nil : queryCount ([] : OracleCircuit oracles n) = 0 := by rfl

@[simp]
theorem gateCount_nil : gateCount ([] : OracleCircuit oracles n) = 0 := by rfl

@[simp]
theorem queryCount_append (C D : OracleCircuit oracles n) :
    queryCount (C ++ D) = queryCount C + queryCount D := by
  simp [queryCount]

@[simp]
theorem gateCount_append (C D : OracleCircuit oracles n) :
    gateCount (C ++ D) = gateCount C + gateCount D := by
  simp [gateCount]

@[simp]
theorem queryCount_cons_elem (g : Cslib.Quantum.PlacedGate n) (h : g.arity ≤ 2)
    (C : OracleCircuit oracles n) :
    queryCount (.elem g h :: C) = queryCount C := by simp [queryCount]

@[simp]
theorem queryCount_cons_oracle (g : Cslib.Quantum.PlacedGate n) (h : ⟨g.arity, g.gate⟩ ∈ oracles)
    (C : OracleCircuit oracles n) :
    queryCount (.oracle g h :: C) = queryCount C + 1 := by simp [queryCount]

@[simp]
theorem gateCount_cons_elem (g : Cslib.Quantum.PlacedGate n) (h : g.arity ≤ 2)
    (C : OracleCircuit oracles n) :
    gateCount (.elem g h :: C) = gateCount C + 1 := by simp [gateCount]

@[simp]
theorem gateCount_cons_oracle (g : Cslib.Quantum.PlacedGate n) (h : ⟨g.arity, g.gate⟩ ∈ oracles)
    (C : OracleCircuit oracles n) :
    gateCount (.oracle g h :: C) = gateCount C := by simp [gateCount]

theorem eval_eq_unitaryEquiv_matrix (C : OracleCircuit oracles n) :
    eval C = Cslib.Quantum.unitaryEquiv (matrix C) := by rfl

theorem matrix_singleton_elem (g : Cslib.Quantum.PlacedGate n) (h : g.arity ≤ 2) :
    matrix ([.elem g h] : OracleCircuit oracles n) = g.matrix := by
  simp [matrix, toCircuit, stepGate]

theorem matrix_singleton_oracle (g : Cslib.Quantum.PlacedGate n)
    (h : ⟨g.arity, g.gate⟩ ∈ oracles) :
    matrix ([.oracle g h] : OracleCircuit oracles n) = g.matrix := by
  simp [matrix, toCircuit, stepGate]

theorem eval_singleton_elem (g : Cslib.Quantum.PlacedGate n) (h : g.arity ≤ 2) (ψ : Qubits n) :
    eval ([.elem g h] : OracleCircuit oracles n) ψ = g.eval ψ := by
  simp [eval, toCircuit, stepGate]

theorem eval_singleton_oracle (g : Cslib.Quantum.PlacedGate n)
    (h : ⟨g.arity, g.gate⟩ ∈ oracles) (ψ : Qubits n) :
    eval ([.oracle g h] : OracleCircuit oracles n) ψ = g.eval ψ := by
  simp [eval, toCircuit, stepGate]

theorem queryCount_add_gateCount (C : OracleCircuit oracles n) :
    queryCount C + gateCount C = C.length := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s <;> simp [queryCount, gateCount] at ih ⊢ <;> omega

/-- Lift a circuit on `m` qubits into `N` qubits along an injective wire embedding `e`. -/
def mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : OracleCircuit oracles m) :
    OracleCircuit oracles N :=
  C.map fun
    | .elem g h => .elem ⟨g.arity, g.gate, g.wires.trans e⟩ h
    | .oracle g h => .oracle ⟨g.arity, g.gate, g.wires.trans e⟩ h

@[simp]
theorem mapWires_nil {m N : ℕ} (e : Fin m ↪ Fin N) :
    mapWires e ([] : OracleCircuit oracles m) = [] := by rfl

@[simp]
theorem mapWires_append {m N : ℕ} (e : Fin m ↪ Fin N) (C D : OracleCircuit oracles m) :
    mapWires e (C ++ D) = mapWires e C ++ mapWires e D := by
  exact List.map_append

@[simp]
theorem mapWires_singleton_elem {m N : ℕ} (e : Fin m ↪ Fin N) (g : Cslib.Quantum.PlacedGate m)
    (h : g.arity ≤ 2) :
    mapWires e ([.elem g h] : OracleCircuit oracles m) =
      [.elem ⟨g.arity, g.gate, g.wires.trans e⟩ h] := by rfl

@[simp]
theorem mapWires_singleton_oracle {m N : ℕ} (e : Fin m ↪ Fin N) (g : Cslib.Quantum.PlacedGate m)
    (h : ⟨g.arity, g.gate⟩ ∈ oracles) :
    mapWires e ([.oracle g h] : OracleCircuit oracles m) =
      [.oracle ⟨g.arity, g.gate, g.wires.trans e⟩ h] := by rfl

theorem mapWires_comp {m N K : ℕ} (e₁ : Fin m ↪ Fin N) (e₂ : Fin N ↪ Fin K)
    (C : OracleCircuit oracles m) :
    mapWires e₂ (mapWires e₁ C) = mapWires (e₁.trans e₂) C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | elem g h =>
      change CircuitStep.elem ⟨g.arity, g.gate, (g.wires.trans e₁).trans e₂⟩ h ::
        mapWires e₂ (mapWires e₁ C) =
        CircuitStep.elem ⟨g.arity, g.gate, g.wires.trans (e₁.trans e₂)⟩ h ::
          mapWires (e₁.trans e₂) C
      rw [ih]; rfl
    | oracle g h =>
      change CircuitStep.oracle ⟨g.arity, g.gate, (g.wires.trans e₁).trans e₂⟩ h ::
        mapWires e₂ (mapWires e₁ C) =
        CircuitStep.oracle ⟨g.arity, g.gate, g.wires.trans (e₁.trans e₂)⟩ h ::
          mapWires (e₁.trans e₂) C
      rw [ih]; rfl

@[simp]
theorem queryCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : OracleCircuit oracles m) :
    queryCount (mapWires e C) = queryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s <;> simp [mapWires, queryCount] at ih ⊢ <;> omega

@[simp]
theorem gateCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : OracleCircuit oracles m) :
    gateCount (mapWires e C) = gateCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s <;> simp [mapWires, gateCount] at ih ⊢ <;> omega

/-- Monotonicity of oracle circuits under enlarging the permitted oracle set. -/
def liftOracles {O₁ O₂ : Set (Σ k, Cslib.Quantum.Gate k)} (hO : O₁ ⊆ O₂)
    (C : OracleCircuit O₁ n) : OracleCircuit O₂ n :=
  C.map fun
    | .elem g h => .elem g h
    | .oracle g h => .oracle g (hO h)

@[simp]
theorem toCircuit_liftOracles {O₁ O₂ : Set (Σ k, Cslib.Quantum.Gate k)} (hO : O₁ ⊆ O₂)
    (C : OracleCircuit O₁ n) : toCircuit (liftOracles hO C) = toCircuit C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | elem g h =>
      change g :: toCircuit (liftOracles hO C) = g :: toCircuit C
      rw [ih]
    | oracle g h =>
      change g :: toCircuit (liftOracles hO C) = g :: toCircuit C
      rw [ih]

@[simp]
theorem matrix_liftOracles {O₁ O₂ : Set (Σ k, Cslib.Quantum.Gate k)} (hO : O₁ ⊆ O₂)
    (C : OracleCircuit O₁ n) : matrix (liftOracles hO C) = matrix C := by
  simp [matrix]

@[simp]
theorem eval_liftOracles {O₁ O₂ : Set (Σ k, Cslib.Quantum.Gate k)} (hO : O₁ ⊆ O₂)
    (C : OracleCircuit O₁ n) : eval (liftOracles hO C) = eval C := by
  simp [eval]

@[simp]
theorem queryCount_liftOracles {O₁ O₂ : Set (Σ k, Cslib.Quantum.Gate k)} (hO : O₁ ⊆ O₂)
    (C : OracleCircuit O₁ n) : queryCount (liftOracles hO C) = queryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [liftOracles, queryCount] at ih ⊢ <;> omega

@[simp]
theorem gateCount_liftOracles {O₁ O₂ : Set (Σ k, Cslib.Quantum.Gate k)} (hO : O₁ ⊆ O₂)
    (C : OracleCircuit O₁ n) : gateCount (liftOracles hO C) = gateCount C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [liftOracles, gateCount] at ih ⊢ <;> omega

/-- The inverse of an oracle circuit, assuming the oracle set is closed under inverses. -/
noncomputable def inv (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ oracles)
    (C : OracleCircuit oracles n) : OracleCircuit oracles n :=
  C.reverse.map fun
    | .elem g h => .elem ⟨g.arity, g.gate⁻¹, g.wires⟩ h
    | .oracle g h => .oracle ⟨g.arity, g.gate⁻¹, g.wires⟩ (hInv ⟨g.arity, g.gate⟩ h)

theorem matrix_inv (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ oracles)
    (C : OracleCircuit oracles n) : matrix (inv hInv C) = (matrix C)⁻¹ := by
  induction C with
  | nil => simp [inv]
  | cons s C ih =>
    have hstep : ∀ st : CircuitStep oracles n,
        matrix [match st with
          | .elem g h => .elem ⟨g.arity, g.gate⁻¹, g.wires⟩ h
          | .oracle g h => .oracle ⟨g.arity, g.gate⁻¹, g.wires⟩ (hInv ⟨g.arity, g.gate⟩ h)] =
          (Cslib.Quantum.PlacedGate.matrix (stepGate st))⁻¹ := by
      intro st
      cases st with
      | elem g h =>
        simp only [matrix, toCircuit, List.map_cons, List.map_nil, stepGate,
          Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
          Cslib.Quantum.PlacedGate.matrix, map_inv]
        rfl
      | oracle g h =>
        simp only [matrix, toCircuit, List.map_cons, List.map_nil, stepGate,
          Cslib.Quantum.Circuit.matrix_cons, Cslib.Quantum.Circuit.matrix_nil, one_mul,
          Cslib.Quantum.PlacedGate.matrix, map_inv]
        rfl
    have hcons : inv hInv (s :: C) = inv hInv C ++ [match s with
        | .elem g h => .elem ⟨g.arity, g.gate⁻¹, g.wires⟩ h
        | .oracle g h => .oracle ⟨g.arity, g.gate⁻¹, g.wires⟩ (hInv ⟨g.arity, g.gate⟩ h)] := by
      simp [inv, List.reverse_cons]
    rw [hcons, matrix_append, ih, hstep s]
    have hm : matrix (s :: C) = matrix C * Cslib.Quantum.PlacedGate.matrix (stepGate s) := rfl
    rw [hm, _root_.mul_inv_rev]

@[simp]
theorem queryCount_inv
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ oracles)
    (C : OracleCircuit oracles n) : queryCount (inv hInv C) = queryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    have hcons : inv hInv (s :: C) = inv hInv C ++ [match s with
        | .elem g h => .elem ⟨g.arity, g.gate⁻¹, g.wires⟩ h
        | .oracle g h => .oracle ⟨g.arity, g.gate⁻¹, g.wires⟩ (hInv ⟨g.arity, g.gate⟩ h)] := by
      simp [inv, List.reverse_cons]
    rw [hcons, queryCount_append, ih]
    cases s <;> simp [queryCount]

@[simp]
theorem gateCount_inv
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ oracles)
    (C : OracleCircuit oracles n) : gateCount (inv hInv C) = gateCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    have hcons : inv hInv (s :: C) = inv hInv C ++ [match s with
        | .elem g h => .elem ⟨g.arity, g.gate⁻¹, g.wires⟩ h
        | .oracle g h => .oracle ⟨g.arity, g.gate⁻¹, g.wires⟩ (hInv ⟨g.arity, g.gate⟩ h)] := by
      simp [inv, List.reverse_cons]
    rw [hcons, gateCount_append, ih]
    cases s <;> simp [gateCount]

/-- The permitted oracle set associated with sparse access to `H`: `{O_F, O_F⁻¹, O_M}`. -/
noncomputable def sparseOracles {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    Set (Σ k, Cslib.Quantum.Gate k) :=
  {⟨2 * m, sa.oracleF⟩, ⟨2 * m, sa.oracleF⁻¹⟩, ⟨2 * m + 2 * (b + 2), sa.oracleM⟩}

theorem sparseOracles_inv_closed {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    ∀ x ∈ sparseOracles sa, (⟨x.1, x.2⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ sparseOracles sa := by
  intro x hx
  simp only [sparseOracles, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · simp
  · have hM : sa.oracleM⁻¹ = sa.oracleM := inv_eq_of_mul_eq_one_right sa.oracleM_mul_self
    exact Or.inr (Or.inr (by rw [hM]))

theorem mem_sparseOracles_oracleF {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    (⟨2 * m, sa.oracleF⟩ : Σ k, Cslib.Quantum.Gate k) ∈ sparseOracles sa := by
  simp [sparseOracles]

theorem mem_sparseOracles_oracleF_inv {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    (⟨2 * m, sa.oracleF⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ sparseOracles sa := by
  simp [sparseOracles]

theorem mem_sparseOracles_oracleM {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale) :
    (⟨2 * m + 2 * (b + 2), sa.oracleM⟩ : Σ k, Cslib.Quantum.Gate k) ∈ sparseOracles sa := by
  simp [sparseOracles]

/-- The permitted oracle set for state preparation: sparse access to `H` plus `U_init, U_init⁻¹`. -/
noncomputable def statePrepOracles {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (U_init : Cslib.Quantum.Gate m) :
    Set (Σ k, Cslib.Quantum.Gate k) :=
  sparseOracles sa ∪ {⟨m, U_init⟩, ⟨m, U_init⁻¹⟩}

theorem statePrepOracles_inv_closed {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (U_init : Cslib.Quantum.Gate m) :
    ∀ x ∈ statePrepOracles sa U_init,
      (⟨x.1, x.2⁻¹⟩ : Σ k, Cslib.Quantum.Gate k) ∈ statePrepOracles sa U_init := by
  intro x hx
  rcases hx with h | h
  · exact Or.inl (sparseOracles_inv_closed sa x h)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by simp))

theorem sparseOracles_subset_statePrepOracles {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (U_init : Cslib.Quantum.Gate m) :
    sparseOracles sa ⊆ statePrepOracles sa U_init := by
  exact Set.subset_union_left

theorem mem_statePrepOracles_init {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (U_init : Cslib.Quantum.Gate m) :
    (⟨m, U_init⟩ : Σ k, Cslib.Quantum.Gate k) ∈ statePrepOracles sa U_init := by
  exact Or.inr (Set.mem_insert _ _)

end OracleCircuit

end Papers.arxiv_2212_13969
