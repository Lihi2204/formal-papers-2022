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

public import Papers.arxiv_2212_13969.SparseOraclePrep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bitstring Splitting, Tensor-Product Qubit States, and `mapWires` Semantics

This module provides compositional register-splitting and tensor-product primitives for `Qubits`
and `OracleCircuit`:

## Main definitions

* `Papers.arxiv_2212_13969.splitBitsEquiv`: equivalence splitting `Fin (n₁ + n₂) → Bool` into
  `(Fin n₁ → Bool) × (Fin n₂ → Bool)`.
* `Papers.arxiv_2212_13969.tensorQubits`: tensor product of `Qubits n₁` and `Qubits n₂` inside
  `Qubits (n₁ + n₂)`.
* `Papers.arxiv_2212_13969.zeroBits`: all-false `k`-bit string.

## Main results

* `Papers.arxiv_2212_13969.inner_ket_eval_mapWires`, `Papers.arxiv_2212_13969.ket_inner_ket_eq`:
  exact matrix-element and computational-basis inner-product characterizations for
  `OracleCircuit.mapWires e C`.
* `Papers.arxiv_2212_13969.eval_mapWires_castAddEmb`,
  `Papers.arxiv_2212_13969.eval_mapWires_natAddEmb`: lifting a circuit onto the prefix or suffix
  wires acts as `C ⊗ I` or `I ⊗ C` on `tensorQubits`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum

/-- Canonical equivalence splitting an `(n₁ + n₂)`-bitstring into its prefix and suffix. -/
def splitBitsEquiv (n₁ n₂ : ℕ) :
    (Fin (n₁ + n₂) → Bool) ≃ (Fin n₁ → Bool) × (Fin n₂ → Bool) where
  toFun z := (fun i ↦ z (Fin.castAdd n₂ i), fun j ↦ z (Fin.natAdd n₁ j))
  invFun p i := if h : i.val < n₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n₁, by omega⟩
  left_inv z := by
    ext i
    by_cases h : i.val < n₁
    · simp only [h, ↓reduceDIte]
      exact congrArg z (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv p := by
    ext i
    · have h : (Fin.castAdd n₂ i).val < n₁ := i.isLt
      simp only [h, ↓reduceDIte]
      rfl
    · have h : ¬ (Fin.natAdd n₁ i).val < n₁ := by simp
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp; omega))

theorem splitBitsEquiv_symm_castAdd {n₁ n₂ : ℕ} (x : Fin n₁ → Bool) (y : Fin n₂ → Bool)
    (i : Fin n₁) :
    (splitBitsEquiv n₁ n₂).symm (x, y) (Fin.castAdd n₂ i) = x i := by
  simp [splitBitsEquiv]

theorem splitBitsEquiv_symm_natAdd {n₁ n₂ : ℕ} (x : Fin n₁ → Bool) (y : Fin n₂ → Bool)
    (j : Fin n₂) :
    (splitBitsEquiv n₁ n₂).symm (x, y) (Fin.natAdd n₁ j) = y j := by
  simp [splitBitsEquiv]

theorem splitBitsEquiv_fst_apply {n₁ n₂ : ℕ} (z : Fin (n₁ + n₂) → Bool) (i : Fin n₁) :
    (splitBitsEquiv n₁ n₂ z).1 i = z (Fin.castAdd n₂ i) := by rfl

theorem splitBitsEquiv_snd_apply {n₁ n₂ : ℕ} (z : Fin (n₁ + n₂) → Bool) (j : Fin n₂) :
    (splitBitsEquiv n₁ n₂ z).2 j = z (Fin.natAdd n₁ j) := by rfl

theorem splitBitsEquiv_symm_apply_of_lt {n₁ n₂ : ℕ} (x : Fin n₁ → Bool) (y : Fin n₂ → Bool)
    (i : Fin (n₁ + n₂)) (h : i.val < n₁) :
    (splitBitsEquiv n₁ n₂).symm (x, y) i = x ⟨i.val, h⟩ := by
  simp [splitBitsEquiv, h]

theorem splitBitsEquiv_symm_apply_of_ge {n₁ n₂ : ℕ} (x : Fin n₁ → Bool) (y : Fin n₂ → Bool)
    (i : Fin (n₁ + n₂)) (h : ¬ i.val < n₁) :
    (splitBitsEquiv n₁ n₂).symm (x, y) i = y ⟨i.val - n₁, by omega⟩ := by
  simp [splitBitsEquiv, h]

/-- Tensor product of an `n₁`-qubit state and an `n₂`-qubit state as an `(n₁ + n₂)`-qubit state. -/
noncomputable def tensorQubits {n₁ n₂ : ℕ} (ψ : Qubits n₁) (φ : Qubits n₂) : Qubits (n₁ + n₂) :=
  WithLp.toLp 2 fun z ↦
    ψ.ofLp (splitBitsEquiv n₁ n₂ z).1 * φ.ofLp (splitBitsEquiv n₁ n₂ z).2

theorem tensorQubits_ofLp {n₁ n₂ : ℕ} (ψ : Qubits n₁) (φ : Qubits n₂)
    (z : Fin (n₁ + n₂) → Bool) :
    (tensorQubits ψ φ).ofLp z =
      ψ.ofLp (splitBitsEquiv n₁ n₂ z).1 * φ.ofLp (splitBitsEquiv n₁ n₂ z).2 := by
  rfl

theorem tensorQubits_ket {n₁ n₂ : ℕ} (x : Fin n₁ → Bool) (y : Fin n₂ → Bool) :
    tensorQubits (ket x) (ket y) = ket ((splitBitsEquiv n₁ n₂).symm (x, y)) := by
  ext z
  simp only [tensorQubits_ofLp, ket_apply]
  have hiff : ((splitBitsEquiv n₁ n₂ z).1 = x ∧ (splitBitsEquiv n₁ n₂ z).2 = y) ↔
      z = (splitBitsEquiv n₁ n₂).symm (x, y) := by
    constructor
    · rintro ⟨h1, h2⟩
      apply (splitBitsEquiv n₁ n₂).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext h1 h2
    · rintro rfl
      simp
  by_cases h1 : (splitBitsEquiv n₁ n₂ z).1 = x
  · by_cases h2 : (splitBitsEquiv n₁ n₂ z).2 = y
    · simp only [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩), ↓reduceIte, mul_one]
    · have hne : z ≠ (splitBitsEquiv n₁ n₂).symm (x, y) := fun h ↦ h2 (hiff.mpr h).2
      simp only [eq_true h1, eq_false h2, eq_false hne, ↓reduceIte, mul_zero]
  · have hne : z ≠ (splitBitsEquiv n₁ n₂).symm (x, y) := fun h ↦ h1 (hiff.mpr h).1
    simp only [eq_false h1, eq_false hne, ↓reduceIte, zero_mul]

theorem tensorQubits_add_left {n₁ n₂ : ℕ} (ψ₁ ψ₂ : Qubits n₁) (φ : Qubits n₂) :
    tensorQubits (ψ₁ + ψ₂) φ = tensorQubits ψ₁ φ + tensorQubits ψ₂ φ := by
  ext z; simp [tensorQubits_ofLp, add_mul]

theorem tensorQubits_sub_left {n₁ n₂ : ℕ} (ψ₁ ψ₂ : Qubits n₁) (φ : Qubits n₂) :
    tensorQubits (ψ₁ - ψ₂) φ = tensorQubits ψ₁ φ - tensorQubits ψ₂ φ := by
  ext z; simp [tensorQubits_ofLp, sub_mul]

theorem tensorQubits_smul_left {n₁ n₂ : ℕ} (c : ℂ) (ψ : Qubits n₁) (φ : Qubits n₂) :
    tensorQubits (c • ψ) φ = c • tensorQubits ψ φ := by
  ext z; simp [tensorQubits_ofLp, mul_assoc]

theorem tensorQubits_sum_left {ι : Type*} {n₁ n₂ : ℕ} (s : Finset ι)
    (f : ι → Qubits n₁) (φ : Qubits n₂) :
    tensorQubits (∑ i ∈ s, f i) φ = ∑ i ∈ s, tensorQubits (f i) φ := by
  ext z
  simp only [tensorQubits_ofLp, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]

theorem tensorQubits_sum_right {ι : Type*} {n₁ n₂ : ℕ} (ψ : Qubits n₁)
    (s : Finset ι) (f : ι → Qubits n₂) :
    tensorQubits ψ (∑ i ∈ s, f i) = ∑ i ∈ s, tensorQubits ψ (f i) := by
  ext z
  simp only [tensorQubits_ofLp, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]

theorem tensorQubits_smul_right {n₁ n₂ : ℕ} (ψ : Qubits n₁) (c : ℂ) (φ : Qubits n₂) :
    tensorQubits ψ (c • φ) = c • tensorQubits ψ φ := by
  ext z; simp [tensorQubits_ofLp]; ring

theorem norm_tensorQubits {n₁ n₂ : ℕ} (ψ : Qubits n₁) (φ : Qubits n₂) :
    ‖tensorQubits ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  have hsq : ‖tensorQubits ψ φ‖ ^ 2 = (‖ψ‖ * ‖φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [tensorQubits_ofLp, norm_mul, mul_pow]
    rw [Fintype.sum_equiv (splitBitsEquiv n₁ n₂) _
        (fun p : (Fin n₁ → Bool) × (Fin n₂ → Bool) ↦ ‖ψ.ofLp p.1‖ ^ 2 * ‖φ.ofLp p.2‖ ^ 2)
        (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hnn : 0 ≤ ‖ψ‖ * ‖φ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (tensorQubits ψ φ)]

/-- All-zero bitstring on `k` qubits. -/
def zeroBits (k : ℕ) : Fin k → Bool := fun _ ↦ false

@[simp]
theorem zeroBits_apply (k : ℕ) (i : Fin k) : zeroBits k i = false := by rfl

theorem inner_ket_eq_ofLp {n : ℕ} (a : Fin n → Bool) (φ : Qubits n) :
    inner ℂ (ket a) φ = φ.ofLp a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single a]
  · simp [ket_apply]
  · intro z _ hza; simp [ket_apply, hza]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem ket_inner_ket_eq {n : ℕ} (x y : Fin n → Bool) :
    inner ℂ (ket x) (ket y) = if x = y then (1 : ℂ) else 0 := by
  rw [inner_ket_eq_ofLp, ket_apply]

theorem eval_ket_ofLp_eq_inner {oracles : Set (Σ k, Gate k)} {n : ℕ}
    (C : OracleCircuit oracles n) (x y : Fin n → Bool) :
    (OracleCircuit.eval C (ket x)).ofLp y = inner ℂ (ket y) (OracleCircuit.eval C (ket x)) :=
  (inner_ket_eq_ofLp y _).symm

/-- **Exact matrix-element theorem for `OracleCircuit.mapWires`**: for any injective wire
embedding `e : Fin k ↪ Fin N`, `mapWires e C` acts as `C` on `range e` and as the exact identity
on all wires outside `range e`. -/
theorem inner_ket_eval_mapWires {oracles : Set (Σ k, Gate k)} {k N : ℕ}
    (e : Fin k ↪ Fin N) (C : OracleCircuit oracles k) (x y : Fin N → Bool) :
    inner ℂ (ket y) (OracleCircuit.eval (OracleCircuit.mapWires e C) (ket x)) =
      if ∀ w, (∀ i, e i ≠ w) → y w = x w then
        inner ℂ (ket (y ∘ e)) (OracleCircuit.eval C (ket (x ∘ e)))
      else 0 := by
  have hstep : ∀ (st : CircuitStep oracles k) (u v : Fin N → Bool),
      inner ℂ (ket v) (OracleCircuit.eval (OracleCircuit.mapWires e [st]) (ket u)) =
        if ∀ w, (∀ i, e i ≠ w) → v w = u w then
          inner ℂ (ket (v ∘ e)) (OracleCircuit.eval [st] (ket (u ∘ e)))
        else 0 := by
    intro st u v
    have hpg : ∀ (g : PlacedGate k),
        inner ℂ (ket v) (PlacedGate.eval ⟨g.arity, g.gate, g.wires.trans e⟩ (ket u)) =
          if ∀ w, (∀ i, e i ≠ w) → v w = u w then
            inner ℂ (ket (v ∘ e)) (PlacedGate.eval g (ket (u ∘ e)))
          else 0 := by
      intro g
      rw [inner_ket_eq_ofLp, inner_ket_eq_ofLp, PlacedGate.eval_ket_apply,
        PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PlacedGate.matrix_apply]
      have hiff : (∀ j : Fin N, (¬ ∃ i : Fin g.arity, (g.wires.trans e) i = j) → v j = u j) ↔
          ((∀ w : Fin N, (∀ i : Fin k, e i ≠ w) → v w = u w) ∧
           (∀ j : Fin k, (¬ ∃ i : Fin g.arity, g.wires i = j) → (v ∘ e) j = (u ∘ e) j)) := by
        constructor
        · intro h
          refine ⟨fun w hw ↦ h w (fun ⟨i, hi⟩ ↦ hw (g.wires i) hi), fun j hj ↦ ?_⟩
          apply h (e j)
          rintro ⟨i, hi⟩
          exact hj ⟨i, e.injective hi⟩
        · rintro ⟨hout, hin⟩ w hw
          by_cases hmem : ∃ j : Fin k, e j = w
          · obtain ⟨j, rfl⟩ := hmem
            apply hin j
            rintro ⟨i, hi⟩
            exact hw ⟨i, by simp [hi]⟩
          · exact hout w (fun j hj ↦ hmem ⟨j, hj⟩)
      by_cases hout : ∀ w : Fin N, (∀ i : Fin k, e i ≠ w) → v w = u w
      · by_cases hin : ∀ j : Fin k, (¬ ∃ i : Fin g.arity, g.wires i = j) →
            (v ∘ e) j = (u ∘ e) j
        · simp only [eq_true hout, eq_true hin, eq_true (hiff.mpr ⟨hout, hin⟩), ↓reduceIte]
          rfl
        · have hnot : ¬ ∀ j : Fin N,
              (¬ ∃ i : Fin g.arity, (g.wires.trans e) i = j) → v j = u j :=
            fun h ↦ hin (hiff.mp h).2
          simp only [eq_true hout, eq_false hin, eq_false hnot, ↓reduceIte]
      · have hnot : ¬ ∀ j : Fin N,
            (¬ ∃ i : Fin g.arity, (g.wires.trans e) i = j) → v j = u j :=
          fun h ↦ hout (hiff.mp h).1
        simp only [eq_false hout, eq_false hnot, ↓reduceIte]
    cases st with
    | elem g h =>
      simp only [OracleCircuit.mapWires_singleton_elem, OracleCircuit.eval_singleton_elem]
      exact hpg g
    | oracle g h =>
      simp only [OracleCircuit.mapWires_singleton_oracle, OracleCircuit.eval_singleton_oracle]
      exact hpg g
  induction C generalizing x y with
  | nil =>
    simp only [OracleCircuit.mapWires_nil, OracleCircuit.eval_nil, ket_inner_ket_eq]
    have hiff : y = x ↔ (∀ w, (∀ i, e i ≠ w) → y w = x w) ∧ y ∘ e = x ∘ e := by
      constructor
      · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
      · rintro ⟨hout, hin⟩
        ext w
        by_cases hm : ∃ i : Fin k, e i = w
        · obtain ⟨i, rfl⟩ := hm; exact congrFun hin i
        · exact hout w (fun i hi ↦ hm ⟨i, hi⟩)
    by_cases hout : ∀ w, (∀ i, e i ≠ w) → y w = x w
    · by_cases hin : y ∘ e = x ∘ e
      · simp only [eq_true hout, eq_true hin, eq_true (hiff.mpr ⟨hout, hin⟩), ↓reduceIte]
      · have hne : y ≠ x := fun h ↦ hin (hiff.mp h).2
        simp only [eq_true hout, eq_false hin, eq_false hne, ↓reduceIte]
    · have hne : y ≠ x := fun h ↦ hout (hiff.mp h).1
      simp only [eq_false hout, eq_false hne, ↓reduceIte]
  | cons st rest ih =>
    have hcons : st :: rest = [st] ++ rest := rfl
    have hmap_cons : OracleCircuit.mapWires e (st :: rest) =
        OracleCircuit.mapWires e [st] ++ OracleCircuit.mapWires e rest := by
      rw [hcons, OracleCircuit.mapWires_append]
    rw [hmap_cons, OracleCircuit.eval_append,
      ← sum_smul_ket (OracleCircuit.eval (OracleCircuit.mapWires e [st]) (ket x)),
      map_sum, inner_sum]
    conv_rhs =>
      rw [hcons, OracleCircuit.eval_append,
        ← sum_smul_ket (OracleCircuit.eval [st] (ket (x ∘ e))), map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, eval_ket_ofLp_eq_inner]
    simp_rw [hstep st, ih]
    by_cases hout : ∀ w, (∀ i, e i ≠ w) → y w = x w
    · simp only [eq_true hout, ↓reduceIte]
      have hfactor : ∀ z : Fin N → Bool,
          (if ∀ w, (∀ i, e i ≠ w) → z w = x w then
            inner ℂ (ket (z ∘ e)) (OracleCircuit.eval [st] (ket (x ∘ e))) else 0) *
          (if ∀ w, (∀ i, e i ≠ w) → y w = z w then
            inner ℂ (ket (y ∘ e)) (OracleCircuit.eval rest (ket (z ∘ e))) else 0) =
          if ∀ w, (∀ i, e i ≠ w) → z w = x w then
            inner ℂ (ket (z ∘ e)) (OracleCircuit.eval [st] (ket (x ∘ e))) *
              inner ℂ (ket (y ∘ e)) (OracleCircuit.eval rest (ket (z ∘ e)))
          else 0 := by
        intro z
        by_cases h1 : ∀ w, (∀ i, e i ≠ w) → z w = x w
        · have h2 : ∀ w, (∀ i, e i ≠ w) → y w = z w :=
            fun w hw ↦ (hout w hw).trans (h1 w hw).symm
          simp only [eq_true h1, eq_true h2, ↓reduceIte]
        · simp only [eq_false h1, ↓reduceIte, zero_mul]
      simp_rw [hfactor]
      rw [← Finset.sum_filter (p := fun z : Fin N → Bool ↦ ∀ w, (∀ i, e i ≠ w) → z w = x w)]
      symm
      refine Finset.sum_nbij (fun u : Fin k → Bool ↦ setWires x e u) ?_ ?_ ?_ ?_
      · intro u _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
        exact setWires_apply_of_not_mem x e u hw
      · intro u₁ _ u₂ _ heq
        have := congrArg (fun f ↦ f ∘ e) heq
        simpa [setWires_comp_self] using this
      · intro z hz
        have hzx : ∀ w, (∀ i, e i ≠ w) → z w = x w := (Finset.mem_filter.mp hz).2
        refine ⟨z ∘ e, Finset.mem_univ _, ?_⟩
        ext w
        dsimp only
        by_cases hm : ∃ i : Fin k, e i = w
        · obtain ⟨i, rfl⟩ := hm; rw [setWires_apply_emb]; rfl
        · rw [setWires_apply_of_not_mem x e _ (fun i hi ↦ hm ⟨i, hi⟩)]
          exact (hzx w (fun i hi ↦ hm ⟨i, hi⟩)).symm
      · intro u _
        simp only [setWires_comp_self]
    · simp only [eq_false hout, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ w, (∀ i, e i ≠ w) → z w = x w
      · have h2 : ¬ ∀ w, (∀ i, e i ≠ w) → y w = z w :=
          fun hyz ↦ hout fun w hw ↦ (hyz w hw).trans (h1 w hw)
        simp only [eq_false h2, ↓reduceIte, mul_zero]
      · simp only [eq_false h1, ↓reduceIte, zero_mul]

/-- Lifting an `n₁`-qubit circuit onto the first `n₁` wires of `n₁ + n₂` qubits acts as `C ⊗ I`. -/
theorem eval_mapWires_castAddEmb {oracles : Set (Σ k, Gate k)} {n₁ n₂ : ℕ}
    (C : OracleCircuit oracles n₁) (ψ : Qubits n₁) (φ : Qubits n₂) :
    OracleCircuit.eval (OracleCircuit.mapWires (Fin.castAddEmb n₂) C) (tensorQubits ψ φ) =
      tensorQubits (OracleCircuit.eval C ψ) φ := by
  rw [← sum_smul_ket ψ, ← sum_smul_ket φ, tensorQubits_sum_left, map_sum, map_sum,
    tensorQubits_sum_left]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorQubits_smul_left, map_smul, map_smul, tensorQubits_smul_left]
  congr 1
  rw [tensorQubits_sum_right, map_sum, tensorQubits_sum_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tensorQubits_smul_right, map_smul, tensorQubits_smul_right]
  congr 1
  rw [tensorQubits_ket]
  ext z
  rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, tensorQubits_ofLp, eval_ket_ofLp_eq_inner,
    ket_apply]
  have hcomp_x : (splitBitsEquiv n₁ n₂).symm (x, y) ∘ Fin.castAddEmb n₂ = x := by
    ext i; exact splitBitsEquiv_symm_castAdd x y i
  have hcomp_z : z ∘ Fin.castAddEmb n₂ = (splitBitsEquiv n₁ n₂ z).1 := rfl
  have hout_iff : (∀ w : Fin (n₁ + n₂), (∀ i : Fin n₁, Fin.castAddEmb n₂ i ≠ w) →
      z w = (splitBitsEquiv n₁ n₂).symm (x, y) w) ↔ (splitBitsEquiv n₁ n₂ z).2 = y := by
    constructor
    · intro h
      ext j
      have hne : ∀ i : Fin n₁, Fin.castAddEmb n₂ i ≠ Fin.natAdd n₁ j := fun i heq ↦ by
        have := congrArg Fin.val heq; simp at this; omega
      have hj := h (Fin.natAdd n₁ j) hne
      rw [splitBitsEquiv_symm_natAdd] at hj
      exact hj
    · intro h w hw
      have hge : n₁ ≤ w.val := by
        by_contra hlt
        exact hw ⟨w.val, by omega⟩ (Fin.ext rfl)
      have hw_eq : w = Fin.natAdd n₁ ⟨w.val - n₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [hw_eq, splitBitsEquiv_symm_natAdd]
      exact congrFun h ⟨w.val - n₁, by omega⟩
  rw [hcomp_x, hcomp_z]
  by_cases h2 : (splitBitsEquiv n₁ n₂ z).2 = y
  · simp only [eq_true (hout_iff.mpr h2), eq_true h2, ↓reduceIte, mul_one]
  · have hnot : ¬ ∀ w : Fin (n₁ + n₂), (∀ i : Fin n₁, Fin.castAddEmb n₂ i ≠ w) →
        z w = (splitBitsEquiv n₁ n₂).symm (x, y) w := fun h ↦ h2 (hout_iff.mp h)
    simp only [eq_false hnot, eq_false h2, ↓reduceIte, mul_zero]

/-- Lifting an `n₂`-qubit circuit onto the last `n₂` wires of `n₁ + n₂` qubits acts as `I ⊗ C`. -/
theorem eval_mapWires_natAddEmb {oracles : Set (Σ k, Gate k)} {n₁ n₂ : ℕ}
    (C : OracleCircuit oracles n₂) (ψ : Qubits n₁) (φ : Qubits n₂) :
    OracleCircuit.eval (OracleCircuit.mapWires (Fin.natAddEmb n₁) C) (tensorQubits ψ φ) =
      tensorQubits ψ (OracleCircuit.eval C φ) := by
  rw [← sum_smul_ket ψ, ← sum_smul_ket φ, tensorQubits_sum_left, map_sum, tensorQubits_sum_left]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorQubits_smul_left, map_smul, tensorQubits_smul_left]
  congr 1
  rw [tensorQubits_sum_right, map_sum, map_sum, tensorQubits_sum_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tensorQubits_smul_right, map_smul, map_smul, tensorQubits_smul_right]
  congr 1
  rw [tensorQubits_ket]
  ext z
  rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, tensorQubits_ofLp, eval_ket_ofLp_eq_inner,
    ket_apply]
  have hcomp_y : (splitBitsEquiv n₁ n₂).symm (x, y) ∘ Fin.natAddEmb n₁ = y := by
    ext j; exact splitBitsEquiv_symm_natAdd x y j
  have hcomp_z : z ∘ Fin.natAddEmb n₁ = (splitBitsEquiv n₁ n₂ z).2 := rfl
  have hout_iff : (∀ w : Fin (n₁ + n₂), (∀ j : Fin n₂, Fin.natAddEmb n₁ j ≠ w) →
      z w = (splitBitsEquiv n₁ n₂).symm (x, y) w) ↔ (splitBitsEquiv n₁ n₂ z).1 = x := by
    constructor
    · intro h
      ext i
      have hne : ∀ j : Fin n₂, Fin.natAddEmb n₁ j ≠ Fin.castAdd n₂ i := fun j heq ↦ by
        have := congrArg Fin.val heq; simp at this; omega
      have hi := h (Fin.castAdd n₂ i) hne
      rw [splitBitsEquiv_symm_castAdd] at hi
      exact hi
    · intro h w hw
      have hlt : w.val < n₁ := by
        by_contra hge
        exact hw ⟨w.val - n₁, by omega⟩ (Fin.ext (by simp; omega))
      have hw_eq : w = Fin.castAdd n₂ ⟨w.val, hlt⟩ := Fin.ext rfl
      rw [hw_eq, splitBitsEquiv_symm_castAdd]
      exact congrFun h ⟨w.val, hlt⟩
  rw [hcomp_y, hcomp_z]
  by_cases h1 : (splitBitsEquiv n₁ n₂ z).1 = x
  · simp only [eq_true (hout_iff.mpr h1), eq_true h1, ↓reduceIte, one_mul]
  · have hnot : ¬ ∀ w : Fin (n₁ + n₂), (∀ j : Fin n₂, Fin.natAddEmb n₁ j ≠ w) →
        z w = (splitBitsEquiv n₁ n₂).symm (x, y) w := fun h ↦ h1 (hout_iff.mp h)
    simp only [eq_false hnot, eq_false h1, ↓reduceIte, zero_mul]

/-! ### Right-associated splitting `a + (b + c) ≃ (a + b) + c` for multi-register circuits -/

/-- Prefix wire embedding `Fin (a + b) ↪ Fin (a + (b + c))` preserving index values. -/
def prefixAssocEmb (a b c : ℕ) : Fin (a + b) ↪ Fin (a + (b + c)) :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; exact this)⟩

theorem prefixAssocEmb_val (a b c : ℕ) (i : Fin (a + b)) :
    (prefixAssocEmb a b c i).val = i.val := by rfl

/-- Suffix wire embedding `Fin c ↪ Fin (a + (b + c))` mapping `j ↦ a + b + j`. -/
def suffixAssocEmb (a b c : ℕ) : Fin c ↪ Fin (a + (b + c)) :=
  ⟨fun j ↦ ⟨a + b + j.val, by omega⟩, fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

theorem suffixAssocEmb_val (a b c : ℕ) (j : Fin c) :
    (suffixAssocEmb a b c j).val = a + b + j.val := by rfl

/-- Equivalence splitting `Fin (a + (b + c)) → Bool` into `(Fin (a + b) → Bool) × (Fin c → Bool)`.
-/
def splitBitsAssocEquiv (a b c : ℕ) :
    (Fin (a + (b + c)) → Bool) ≃ (Fin (a + b) → Bool) × (Fin c → Bool) where
  toFun z := (fun i ↦ z (prefixAssocEmb a b c i), fun j ↦ z (suffixAssocEmb a b c j))
  invFun p i := if h : i.val < a + b then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - (a + b), by omega⟩
  left_inv z := by
    ext i
    by_cases h : i.val < a + b
    · simp only [h, ↓reduceDIte]
      exact congrArg z (Fin.ext (by rw [prefixAssocEmb_val]))
    · simp only [h, ↓reduceDIte]
      exact congrArg z (Fin.ext (by rw [suffixAssocEmb_val]; dsimp; omega))
  right_inv p := by
    ext i
    · have h : (prefixAssocEmb a b c i).val < a + b := by rw [prefixAssocEmb_val]; exact i.isLt
      simp only [h, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (by rw [prefixAssocEmb_val]))
    · have h : ¬ (suffixAssocEmb a b c i).val < a + b := by rw [suffixAssocEmb_val]; omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; rw [suffixAssocEmb_val]; omega))

theorem splitBitsAssocEquiv_fst_apply {a b c : ℕ} (z : Fin (a + (b + c)) → Bool)
    (i : Fin (a + b)) :
    (splitBitsAssocEquiv a b c z).1 i = z (prefixAssocEmb a b c i) := by rfl

theorem splitBitsAssocEquiv_snd_apply {a b c : ℕ} (z : Fin (a + (b + c)) → Bool) (j : Fin c) :
    (splitBitsAssocEquiv a b c z).2 j = z (suffixAssocEmb a b c j) := by rfl

theorem splitBitsAssocEquiv_symm_prefix {a b c : ℕ} (x : Fin (a + b) → Bool) (y : Fin c → Bool)
    (i : Fin (a + b)) :
    (splitBitsAssocEquiv a b c).symm (x, y) (prefixAssocEmb a b c i) = x i := by
  have h : (prefixAssocEmb a b c i).val < a + b := by rw [prefixAssocEmb_val]; exact i.isLt
  simp only [splitBitsAssocEquiv, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
  exact congrArg x (Fin.ext (by dsimp only; rw [prefixAssocEmb_val]))

theorem splitBitsAssocEquiv_symm_suffix {a b c : ℕ} (x : Fin (a + b) → Bool) (y : Fin c → Bool)
    (j : Fin c) :
    (splitBitsAssocEquiv a b c).symm (x, y) (suffixAssocEmb a b c j) = y j := by
  have h : ¬ (suffixAssocEmb a b c j).val < a + b := by rw [suffixAssocEmb_val]; omega
  simp only [splitBitsAssocEquiv, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
  exact congrArg y (Fin.ext (by dsimp only; rw [suffixAssocEmb_val]; omega))

/-- Tensor product `Qubits (a + b) → Qubits c → Qubits (a + (b + c))` avoiding `Nat.add_assoc`
casts. -/
noncomputable def tensorQubitsAssoc {a b c : ℕ} (φ : Qubits (a + b)) (χ : Qubits c) :
    Qubits (a + (b + c)) :=
  WithLp.toLp 2 fun z ↦
    φ.ofLp (splitBitsAssocEquiv a b c z).1 * χ.ofLp (splitBitsAssocEquiv a b c z).2

theorem tensorQubitsAssoc_ofLp {a b c : ℕ} (φ : Qubits (a + b)) (χ : Qubits c)
    (z : Fin (a + (b + c)) → Bool) :
    (tensorQubitsAssoc φ χ).ofLp z =
      φ.ofLp (splitBitsAssocEquiv a b c z).1 * χ.ofLp (splitBitsAssocEquiv a b c z).2 := by
  rfl

theorem tensorQubitsAssoc_ket {a b c : ℕ} (x : Fin (a + b) → Bool) (y : Fin c → Bool) :
    tensorQubitsAssoc (ket x) (ket y) = ket ((splitBitsAssocEquiv a b c).symm (x, y)) := by
  ext z
  simp only [tensorQubitsAssoc_ofLp, ket_apply]
  have hiff : ((splitBitsAssocEquiv a b c z).1 = x ∧ (splitBitsAssocEquiv a b c z).2 = y) ↔
      z = (splitBitsAssocEquiv a b c).symm (x, y) := by
    constructor
    · rintro ⟨h1, h2⟩
      apply (splitBitsAssocEquiv a b c).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext h1 h2
    · rintro rfl; simp
  by_cases h1 : (splitBitsAssocEquiv a b c z).1 = x
  · by_cases h2 : (splitBitsAssocEquiv a b c z).2 = y
    · simp only [eq_true h1, eq_true h2, eq_true (hiff.mp ⟨h1, h2⟩), ↓reduceIte, mul_one]
    · have hne : z ≠ (splitBitsAssocEquiv a b c).symm (x, y) := fun h ↦ h2 (hiff.mpr h).2
      simp only [eq_true h1, eq_false h2, eq_false hne, ↓reduceIte, mul_zero]
  · have hne : z ≠ (splitBitsAssocEquiv a b c).symm (x, y) := fun h ↦ h1 (hiff.mpr h).1
    simp only [eq_false h1, eq_false hne, ↓reduceIte, zero_mul]

theorem tensorQubitsAssoc_sub_left {a b c : ℕ} (φ₁ φ₂ : Qubits (a + b)) (χ : Qubits c) :
    tensorQubitsAssoc (φ₁ - φ₂) χ = tensorQubitsAssoc φ₁ χ - tensorQubitsAssoc φ₂ χ := by
  ext z; simp [tensorQubitsAssoc_ofLp, sub_mul]

theorem tensorQubitsAssoc_smul_left {a b c : ℕ} (α : ℂ) (φ : Qubits (a + b)) (χ : Qubits c) :
    tensorQubitsAssoc (α • φ) χ = α • tensorQubitsAssoc φ χ := by
  ext z; simp [tensorQubitsAssoc_ofLp, mul_assoc]

theorem tensorQubitsAssoc_sum_left {ι : Type*} {a b c : ℕ} (s : Finset ι)
    (f : ι → Qubits (a + b)) (χ : Qubits c) :
    tensorQubitsAssoc (∑ i ∈ s, f i) χ = ∑ i ∈ s, tensorQubitsAssoc (f i) χ := by
  ext z
  simp only [tensorQubitsAssoc_ofLp, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]

theorem tensorQubitsAssoc_sum_right {ι : Type*} {a b c : ℕ} (φ : Qubits (a + b))
    (s : Finset ι) (f : ι → Qubits c) :
    tensorQubitsAssoc φ (∑ i ∈ s, f i) = ∑ i ∈ s, tensorQubitsAssoc φ (f i) := by
  ext z
  simp only [tensorQubitsAssoc_ofLp, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]

theorem tensorQubitsAssoc_smul_right {a b c : ℕ} (φ : Qubits (a + b)) (α : ℂ) (χ : Qubits c) :
    tensorQubitsAssoc φ (α • χ) = α • tensorQubitsAssoc φ χ := by
  ext z; simp [tensorQubitsAssoc_ofLp]; ring

theorem norm_tensorQubitsAssoc {a b c : ℕ} (φ : Qubits (a + b)) (χ : Qubits c) :
    ‖tensorQubitsAssoc φ χ‖ = ‖φ‖ * ‖χ‖ := by
  have hsq : ‖tensorQubitsAssoc φ χ‖ ^ 2 = (‖φ‖ * ‖χ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [tensorQubitsAssoc_ofLp, norm_mul, mul_pow]
    rw [Fintype.sum_equiv (splitBitsAssocEquiv a b c) _
        (fun p : (Fin (a + b) → Bool) × (Fin c → Bool) ↦ ‖φ.ofLp p.1‖ ^ 2 * ‖χ.ofLp p.2‖ ^ 2)
        (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hnn : 0 ≤ ‖φ‖ * ‖χ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (tensorQubitsAssoc φ χ)]

/-- Lifting an `(a + b)`-qubit circuit onto the first `a + b` wires of `a + (b + c)` qubits acts
as `C ⊗ I` on `tensorQubitsAssoc`. -/
theorem eval_mapWires_prefixAssocEmb {oracles : Set (Σ k, Gate k)} {a b c : ℕ}
    (C : OracleCircuit oracles (a + b)) (φ : Qubits (a + b)) (χ : Qubits c) :
    OracleCircuit.eval (OracleCircuit.mapWires (prefixAssocEmb a b c) C)
      (tensorQubitsAssoc φ χ) =
      tensorQubitsAssoc (OracleCircuit.eval C φ) χ := by
  rw [← sum_smul_ket φ, ← sum_smul_ket χ, tensorQubitsAssoc_sum_left, map_sum, map_sum,
    tensorQubitsAssoc_sum_left]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorQubitsAssoc_smul_left, map_smul, map_smul, tensorQubitsAssoc_smul_left]
  congr 1
  rw [tensorQubitsAssoc_sum_right, map_sum, tensorQubitsAssoc_sum_right]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [tensorQubitsAssoc_smul_right, map_smul, tensorQubitsAssoc_smul_right]
  congr 1
  rw [tensorQubitsAssoc_ket]
  ext z
  rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, tensorQubitsAssoc_ofLp,
    eval_ket_ofLp_eq_inner, ket_apply]
  have hcomp_x : (splitBitsAssocEquiv a b c).symm (x, y) ∘ prefixAssocEmb a b c = x := by
    ext i; exact splitBitsAssocEquiv_symm_prefix x y i
  have hcomp_z : z ∘ prefixAssocEmb a b c = (splitBitsAssocEquiv a b c z).1 := rfl
  have hout_iff : (∀ w : Fin (a + (b + c)), (∀ i : Fin (a + b), prefixAssocEmb a b c i ≠ w) →
      z w = (splitBitsAssocEquiv a b c).symm (x, y) w) ↔
      (splitBitsAssocEquiv a b c z).2 = y := by
    constructor
    · intro h
      ext j
      have hne : ∀ i : Fin (a + b), prefixAssocEmb a b c i ≠ suffixAssocEmb a b c j :=
        fun i heq ↦ by
          have := congrArg Fin.val heq
          rw [prefixAssocEmb_val, suffixAssocEmb_val] at this; omega
      have hj := h (suffixAssocEmb a b c j) hne
      rw [splitBitsAssocEquiv_symm_suffix] at hj
      exact hj
    · intro h w hw
      have hge : a + b ≤ w.val := by
        by_contra hlt
        exact hw ⟨w.val, by omega⟩ (Fin.ext (by rw [prefixAssocEmb_val]))
      have hw_eq : w = suffixAssocEmb a b c ⟨w.val - (a + b), by omega⟩ :=
        Fin.ext (by rw [suffixAssocEmb_val]; dsimp; omega)
      rw [hw_eq, splitBitsAssocEquiv_symm_suffix]
      exact congrFun h ⟨w.val - (a + b), by omega⟩
  rw [hcomp_x, hcomp_z]
  by_cases h2 : (splitBitsAssocEquiv a b c z).2 = y
  · simp only [eq_true (hout_iff.mpr h2), eq_true h2, ↓reduceIte, mul_one]
  · have hnot : ¬ ∀ w : Fin (a + (b + c)), (∀ i : Fin (a + b), prefixAssocEmb a b c i ≠ w) →
        z w = (splitBitsAssocEquiv a b c).symm (x, y) w := fun h ↦ h2 (hout_iff.mp h)
    simp only [eq_false hnot, eq_false h2, ↓reduceIte, mul_zero]

end Papers.arxiv_2212_13969
