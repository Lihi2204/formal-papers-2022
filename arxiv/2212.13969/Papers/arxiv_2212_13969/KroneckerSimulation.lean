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

public import Papers.arxiv_2212_13969.HamiltonianSimulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensor-Product `H ⊗ D` Hamiltonian Simulation Using Only Sparse Access to `H`

This module decomposes the centered discrete frequency matrix `diagFreqMatrix (2^q) L` in binary
and simulates `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))` via `q + 1` calls to
`ctrlHamiltonianSimCircuit` using **only** `OracleCircuit.sparseOracles sa` (zero extra oracles for
`D`), preserving exact slicewise orthogonality across all `2^q` frequency basis states.

## Main definitions

* `Papers.arxiv_2212_13969.kronBitEmb`, `Papers.arxiv_2212_13969.kronBaseEmb`: wire embeddings
  wiring controlled Hamiltonian evolution to each bit of the `q`-qubit frequency register.
* `Papers.arxiv_2212_13969.kroneckerDiagFreqSimCircuit`: circuit realizing
  `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))` using only `OracleCircuit.sparseOracles sa`.
* `Papers.arxiv_2212_13969.kronDiagFreqTarget`: exact linear operator
  `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))` on `Qubits (m + q)`.

## Main results

* `Papers.arxiv_2212_13969.freqGrid_bitstring_decomp`: exact binary decomposition of
  `freqGrid (2^q) L`.
* `Papers.arxiv_2212_13969.simulate_kronecker_diagFreq`: query, gate, and operator-norm error
  bounds for simulating `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))` using only sparse access to `H`.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-- Exact binary decomposition of the centered Fourier frequency grid on `2^q` points:
`freqGrid (2^q) L (bitstringEquivFin q j) = (π / L) * (-(2^q / 2) + ∑_{r : Fin q} 2^r * j_r)`. -/
theorem freqGrid_bitstring_decomp (q : ℕ) (L : ℝ) (j : Fin q → Bool) :
    freqGrid (2 ^ q) L (bitstringEquivFin q j) =
      -(Real.pi * (2 ^ q : ℝ) / (2 * L)) +
        ∑ r : Fin q, if j r then (Real.pi / L) * (2 : ℝ) ^ r.val else 0 := by
  rw [freqGrid_apply]
  have hval : ((bitstringEquivFin q j).val : ℝ) =
      ∑ r : Fin q, if j r then (2 : ℝ) ^ r.val else 0 := by
    have hnat : (bitstringEquivFin q j).val = ∑ r : Fin q, if j r then 2 ^ r.val else 0 := by
      rw [bitstringEquivFin_apply_val, bitstringToNat_apply]
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  rw [hval, mul_sub, Finset.mul_sum]
  have hterm : ∀ r : Fin q,
      Real.pi / L * (if j r then (2 : ℝ) ^ r.val else 0) =
        if j r then Real.pi / L * (2 : ℝ) ^ r.val else 0 := fun r ↦ by
    split_ifs <;> ring
  simp_rw [hterm]
  push_cast
  ring

/-- Wire embedding placing `(sys[0..m-1], anc[0..A-1], freq[r])` into
`(sys[m], freq[q], anc[A], auxCtrl[1])`. -/
def kronBitEmb (m q A : ℕ) (r : Fin q) :
    Fin (m + A + 1) ↪ Fin ((m + q) + (A + 1)) :=
  ⟨fun w ↦
    if h1 : w.val < m then ⟨w.val, by omega⟩
    else if h2 : w.val < m + A then ⟨m + q + (w.val - m), by omega⟩
    else ⟨m + r.val, by omega⟩, by
    intro w₁ w₂ heq
    have hval := congrArg Fin.val heq
    by_cases h11 : w₁.val < m <;> by_cases h12 : w₂.val < m
    · simp only [h11, h12, ↓reduceDIte] at hval; exact Fin.ext hval
    · by_cases h22 : w₂.val < m + A <;> simp only [h11, h12, h22, ↓reduceDIte] at hval <;> omega
    · by_cases h21 : w₁.val < m + A <;> simp only [h11, h12, h21, ↓reduceDIte] at hval <;> omega
    · by_cases h21 : w₁.val < m + A <;> by_cases h22 : w₂.val < m + A <;>
        simp only [h11, h12, h21, h22, ↓reduceDIte] at hval
      · exact Fin.ext (by omega)
      · omega
      · omega
      · exact Fin.ext (by omega)⟩

/-- Wire embedding placing `(sys[0..m-1], anc[0..A-1], auxCtrl)` into
`(sys[m], freq[q], anc[A], auxCtrl[1])`. -/
def kronBaseEmb (m q A : ℕ) : Fin (m + A + 1) ↪ Fin ((m + q) + (A + 1)) :=
  ⟨fun w ↦
    if h1 : w.val < m then ⟨w.val, by omega⟩
    else ⟨m + q + (w.val - m), by omega⟩, by
    intro w₁ w₂ heq
    have hval := congrArg Fin.val heq
    by_cases h11 : w₁.val < m <;> by_cases h12 : w₂.val < m <;>
      simp only [h11, h12, ↓reduceDIte] at hval
    · exact Fin.ext hval
    · omega
    · omega
    · exact Fin.ext (by omega)⟩

theorem kronBitEmb_val (m q A : ℕ) (r : Fin q) (w : Fin (m + A + 1)) :
    (kronBitEmb m q A r w).val =
      if w.val < m then w.val
      else if w.val < m + A then m + q + (w.val - m)
      else m + r.val := by
  change (if h1 : w.val < m then (⟨w.val, _⟩ : Fin ((m + q) + (A + 1)))
    else if h2 : w.val < m + A then ⟨m + q + (w.val - m), _⟩
    else ⟨m + r.val, _⟩).val = _
  split_ifs <;> rfl

theorem kronBaseEmb_val (m q A : ℕ) (w : Fin (m + A + 1)) :
    (kronBaseEmb m q A w).val =
      if w.val < m then w.val else m + q + (w.val - m) := by
  change (if h1 : w.val < m then (⟨w.val, _⟩ : Fin ((m + q) + (A + 1)))
    else ⟨m + q + (w.val - m), _⟩).val = _
  split_ifs <;> rfl

/-- Generic isometric lift along a wire embedding `emb : Fin d ↪ Fin N` fixing exterior wires to
`base`: `liftEmb base emb χ = ∑ u, χ u • |setWires base emb u⟩`. -/
private noncomputable def liftEmb {d N : ℕ} (base : Fin N → Bool) (emb : Fin d ↪ Fin N)
    (χ : Qubits d) : Qubits N :=
  ∑ u : Fin d → Bool, χ.ofLp u • ket (setWires base emb u)

private theorem liftEmb_norm {d N : ℕ} (base : Fin N → Bool) (emb : Fin d ↪ Fin N)
    (χ : Qubits d) : ‖liftEmb base emb χ‖ = ‖χ‖ := by
  have hinj : Function.Injective (fun u : Fin d → Bool ↦ setWires base emb u) := by
    intro u₁ u₂ heq
    have := congrArg (fun f ↦ f ∘ emb) heq
    simpa [setWires_comp_self] using this
  have hsq : ‖liftEmb base emb χ‖ ^ 2 = ‖χ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ w : Fin N → Bool,
        ‖(liftEmb base emb χ).ofLp w‖ ^ 2 =
          if ∃ u, setWires base emb u = w then ‖χ.ofLp (w ∘ emb)‖ ^ 2 else 0 := by
      intro w
      dsimp only [liftEmb]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hm : ∃ u, setWires base emb u = w
      · obtain ⟨u, rfl⟩ := hm
        rw [Finset.sum_eq_single u]
        · simp [setWires_comp_self]
        · intro v _ hv
          have hne : setWires base emb u ≠ setWires base emb v := fun h ↦ hv (hinj h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ u) h
      · simp only [eq_false hm, ↓reduceIte]
        have h0 : (∑ u : Fin d → Bool,
            χ.ofLp u * if w = setWires base emb u then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            have hne : w ≠ setWires base emb u := fun h ↦ hm ⟨u, h.symm⟩
            simp [hne]
        rw [h0, norm_zero, zero_pow (by norm_num)]
    simp_rw [hcoord]
    rw [← Finset.sum_filter (p := fun w ↦ ∃ u, setWires base emb u = w)]
    symm
    refine Finset.sum_nbij (fun u ↦ setWires base emb u) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩
    · intro u₁ _ u₂ _ h; exact hinj h
    · intro w hw; obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨u, Finset.mem_univ _, hu⟩
    · intro u _; simp [setWires_comp_self]
  nlinarith [norm_nonneg (liftEmb base emb χ), norm_nonneg χ]

private theorem liftEmb_sub {d N : ℕ} (base : Fin N → Bool) (emb : Fin d ↪ Fin N)
    (χ₁ χ₂ : Qubits d) :
    liftEmb base emb (χ₁ - χ₂) = liftEmb base emb χ₁ - liftEmb base emb χ₂ := by
  dsimp only [liftEmb]; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ by simp [sub_smul]

private theorem liftEmb_eval_mapWires {oracles : Set (Σ k, Gate k)} {d N : ℕ}
    (base : Fin N → Bool) (emb : Fin d ↪ Fin N) (C : OracleCircuit oracles d) (χ : Qubits d) :
    OracleCircuit.eval (OracleCircuit.mapWires emb C) (liftEmb base emb χ) =
      liftEmb base emb (OracleCircuit.eval C χ) := by
  have hmap_ket : ∀ u : Fin d → Bool,
      OracleCircuit.eval (OracleCircuit.mapWires emb C) (ket (setWires base emb u)) =
        ∑ v : Fin d → Bool, (OracleCircuit.eval C (ket u)).ofLp v • ket (setWires base emb v) := by
    intro u
    ext w
    rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, eval_ket_ofLp_eq_inner]
    by_cases hout : ∀ z, (∀ i, emb i ≠ z) → w z = setWires base emb u z
    · simp only [eq_true hout, ↓reduceIte, setWires_comp_self]
      have hw_eq : w = setWires base emb (w ∘ emb) := by
        ext z
        by_cases hm : ∃ i, emb i = z
        · obtain ⟨i, rfl⟩ := hm; rw [setWires_apply_emb]; rfl
        · rw [setWires_apply_of_not_mem _ _ _ (fun i hi ↦ hm ⟨i, hi⟩)]
          have hz := hout z (fun i hi ↦ hm ⟨i, hi⟩)
          rwa [setWires_apply_of_not_mem _ _ _ (fun i hi ↦ hm ⟨i, hi⟩)] at hz
      rw [Finset.sum_eq_single (w ∘ emb)]
      · simp only [eq_true hw_eq, ↓reduceIte, mul_one]
      · intro v _ hv
        have hne : w ≠ setWires base emb v := fun heq ↦ by
          apply hv
          have := congrArg (fun f ↦ f ∘ emb) heq
          simpa [setWires_comp_self] using this.symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [eq_false hout, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : w ≠ setWires base emb v := fun heq ↦ by
        apply hout
        intro z hz
        rw [heq, setWires_apply_of_not_mem _ _ _ hz, setWires_apply_of_not_mem _ _ _ hz]
      simp [hne]
  dsimp only [liftEmb]
  rw [map_sum]
  simp_rw [map_smul, hmap_ket]
  ext w
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [← sum_smul_ket χ]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp [smul_eq_mul]

private theorem liftEmb_sum {ι : Type*} [Fintype ι] {d N : ℕ}
    (base : Fin N → Bool) (emb : Fin d ↪ Fin N) (f : ι → Qubits d) :
    liftEmb base emb (∑ x, f x) = ∑ x, liftEmb base emb (f x) := by
  dsimp only [liftEmb]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem liftEmb_smul {d N : ℕ} (base : Fin N → Bool) (emb : Fin d ↪ Fin N)
    (c : ℂ) (χ : Qubits d) : liftEmb base emb (c • χ) = c • liftEmb base emb χ := by
  dsimp only [liftEmb]; rw [Finset.smul_sum]; simp [smul_smul]

private theorem liftEmb_ket {d N : ℕ} (base : Fin N → Bool) (emb : Fin d ↪ Fin N)
    (u0 : Fin d → Bool) : liftEmb base emb (ket u0) = ket (setWires base emb u0) := by
  dsimp only [liftEmb]
  rw [Finset.sum_eq_single u0]
  · simp [ket_apply]
  · intro u _ hu; simp [ket_apply, hu]
  · intro h; exact absurd (Finset.mem_univ u0) h

/-- Applying `mapWires (kronBitEmb m q A r) C` to `(ψ ⊗ |j⟩) ⊗ |0^{A+1}⟩` acts on
`ψ ⊗ |0^A⟩ ⊗ |j r⟩` and leaves `|j⟩` and `auxCtrl` untouched. -/
theorem eval_mapWires_kronBitEmb {oracles : Set (Σ k, Gate k)} {m q A : ℕ}
    (r : Fin q) (C : OracleCircuit oracles (m + A + 1))
    (ψ : Qubits m) (j : Fin q → Bool) :
    ∀ φ : Qubits m, ∀ η : ℝ,
      ‖OracleCircuit.eval C
          (tensorQubits (tensorQubits ψ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ j r))) -
        tensorQubits (tensorQubits φ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ j r))‖ ≤ η →
      ‖OracleCircuit.eval (OracleCircuit.mapWires (kronBitEmb m q A r) C)
          (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits (A + 1)))) -
        tensorQubits (tensorQubits φ (ket j)) (ket (zeroBits (A + 1)))‖ ≤ η := by
  intro φ η hbound
  set emb := kronBitEmb m q A r
  set base : Fin ((m + q) + (A + 1)) → Bool :=
    (splitBitsEquiv (m + q) (A + 1)).symm
      ((splitBitsEquiv m q).symm (zeroBits m, j), zeroBits (A + 1))
  have hlift_tensor : ∀ θ : Qubits m,
      liftEmb base emb
          (tensorQubits (tensorQubits θ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ j r))) =
        tensorQubits (tensorQubits θ (ket j)) (ket (zeroBits (A + 1))) := by
    intro θ
    rw [← sum_smul_ket θ, tensorQubits_sum_left, tensorQubits_sum_left,
      tensorQubits_sum_left, tensorQubits_sum_left, liftEmb_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tensorQubits_smul_left, tensorQubits_smul_left, tensorQubits_smul_left,
      tensorQubits_smul_left, tensorQubits_ket, tensorQubits_ket, tensorQubits_ket,
      tensorQubits_ket, liftEmb_smul, liftEmb_ket]
    congr 2
    ext w
    by_cases h1 : w.val < m
    · have hw : w = emb ⟨w.val, by omega⟩ :=
        Fin.ext (by dsimp only [emb]; rw [kronBitEmb_val]; simp [h1])
      rw [hw, setWires_apply_emb]
      have hw1 : emb ⟨w.val, by omega⟩ =
          Fin.castAdd (A + 1) (Fin.castAdd q ⟨w.val, h1⟩) :=
        Fin.ext (by dsimp only [emb]; rw [kronBitEmb_val]; simp [h1])
      have hu1 : (⟨w.val, by omega⟩ : Fin (m + A + 1)) =
          Fin.castAdd 1 (Fin.castAdd A ⟨w.val, h1⟩) := Fin.ext rfl
      rw [hw1, hu1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd,
        splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
    · by_cases h2 : w.val < m + q
      · by_cases hwr : w.val = m + r.val
        · have hw : w = emb ⟨m + A, by omega⟩ :=
            Fin.ext (by dsimp only [emb]; rw [kronBitEmb_val]; simp; omega)
          rw [hw, setWires_apply_emb]
          have hw1 : emb ⟨m + A, by omega⟩ = Fin.castAdd (A + 1) (Fin.natAdd m r) :=
            Fin.ext (by dsimp only [emb]; rw [kronBitEmb_val]; simp)
          have hu1 : (⟨m + A, by omega⟩ : Fin (m + A + 1)) = Fin.natAdd (m + A) (0 : Fin 1) :=
            Fin.ext (by simp)
          rw [hw1, hu1, splitBitsEquiv_symm_natAdd, splitBitsEquiv_symm_castAdd,
            splitBitsEquiv_symm_natAdd]
        · have hnot : ∀ i, emb i ≠ w := fun i hi ↦ by
            have hval := congrArg Fin.val hi
            dsimp only [emb] at hval; rw [kronBitEmb_val] at hval
            split_ifs at hval <;> omega
          rw [setWires_apply_of_not_mem _ _ _ hnot]
          have hw1 : w = Fin.castAdd (A + 1) (Fin.natAdd m ⟨w.val - m, by omega⟩) :=
            Fin.ext (by simp; omega)
          dsimp only [base]
          rw [hw1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd,
            splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
      · by_cases h3 : w.val < m + q + A
        · have hlt1 : ¬ m + (w.val - (m + q)) < m := by omega
          have hlt2 : m + (w.val - (m + q)) < m + A := by omega
          have hw : w = emb ⟨m + (w.val - (m + q)), by omega⟩ :=
            Fin.ext (by
              dsimp only [emb]; rw [kronBitEmb_val]
              simp only [hlt1, hlt2, ↓reduceIte]; omega)
          rw [hw, setWires_apply_emb]
          have hw1 : emb ⟨m + (w.val - (m + q)), by omega⟩ =
              Fin.natAdd (m + q) ⟨w.val - (m + q), by omega⟩ :=
            Fin.ext (by
              dsimp only [emb]; rw [kronBitEmb_val]
              simp only [hlt1, hlt2, ↓reduceIte, Fin.val_natAdd]; omega)
          have hu1 : (⟨m + (w.val - (m + q)), by omega⟩ : Fin (m + A + 1)) =
              Fin.castAdd 1 (Fin.natAdd m ⟨w.val - (m + q), by omega⟩) :=
            Fin.ext (by simp)
          rw [hw1, hu1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd,
            splitBitsEquiv_symm_natAdd, zeroBits_apply, zeroBits_apply]
        · have hnot : ∀ i, emb i ≠ w := fun i hi ↦ by
            have hval := congrArg Fin.val hi
            dsimp only [emb] at hval; rw [kronBitEmb_val] at hval
            split_ifs at hval <;> omega
          rw [setWires_apply_of_not_mem _ _ _ hnot]
          have hw1 : w = Fin.natAdd (m + q) ⟨w.val - (m + q), by omega⟩ :=
            Fin.ext (by simp; omega)
          dsimp only [base]
          rw [hw1, splitBitsEquiv_symm_natAdd, splitBitsEquiv_symm_natAdd]
  rw [← hlift_tensor ψ, ← hlift_tensor φ, liftEmb_eval_mapWires, ← liftEmb_sub, liftEmb_norm]
  exact hbound

/-- Applying `mapWires (kronBaseEmb m q A) (X_aux ++ C ++ X_aux)` to `(ψ ⊗ |j⟩) ⊗ |0^{A+1}⟩`
acts as `C` on `ctrl = true` and leaves `|j⟩` untouched. -/
theorem eval_mapWires_kronBaseEmb {oracles : Set (Σ k, Gate k)} {m q A : ℕ}
    (C : OracleCircuit oracles (m + A + 1)) (ψ : Qubits m) (j : Fin q → Bool) :
    ∀ φ : Qubits m, ∀ η : ℝ,
      ‖OracleCircuit.eval C
          (tensorQubits (tensorQubits ψ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ true))) -
        tensorQubits (tensorQubits φ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ true))‖ ≤ η →
      let Cwrap : OracleCircuit oracles (m + A + 1) :=
        elem1 Gate.not ⟨m + A, by omega⟩ ++ C ++ elem1 Gate.not ⟨m + A, by omega⟩
      ‖OracleCircuit.eval (OracleCircuit.mapWires (kronBaseEmb m q A) Cwrap)
          (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits (A + 1)))) -
        tensorQubits (tensorQubits φ (ket j)) (ket (zeroBits (A + 1)))‖ ≤ η := by
  intro φ η hbound Cwrap
  have hwrap :
      ‖OracleCircuit.eval Cwrap
          (tensorQubits (tensorQubits ψ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ false))) -
        tensorQubits (tensorQubits φ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ false))‖ ≤ η := by
    have hnot_flip : ∀ (χ : Qubits (m + A)) (b0 : Bool),
        OracleCircuit.eval (elem1 (oracles := oracles) Gate.not ⟨m + A, by omega⟩)
          (tensorQubits χ (ket (fun _ : Fin 1 ↦ b0))) =
        tensorQubits χ (ket (fun _ : Fin 1 ↦ !b0)) := by
      intro χ b0
      have hmap : elem1 (oracles := oracles) Gate.not ⟨m + A, by omega⟩ =
          OracleCircuit.mapWires (Fin.natAddEmb (m + A))
            (elem1 (oracles := oracles) Gate.not (0 : Fin 1)) := by
        rw [elem1_mapWires]; exact congrArg _ (Fin.ext (by simp))
      rw [hmap, eval_mapWires_natAddEmb]; congr 1; rw [elem1_not_eval_ket]
      congr 1; ext i; fin_cases i; simp
    simp only [Cwrap, OracleCircuit.eval_append, hnot_flip, Bool.not_false]
    have hfl : tensorQubits (tensorQubits φ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ false)) =
        OracleCircuit.eval (elem1 (oracles := oracles) Gate.not ⟨m + A, by omega⟩)
          (tensorQubits (tensorQubits φ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ true))) := by
      rw [hnot_flip]; simp
    rw [hfl, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hbound
  set emb := kronBaseEmb m q A
  set base : Fin ((m + q) + (A + 1)) → Bool :=
    (splitBitsEquiv (m + q) (A + 1)).symm
      ((splitBitsEquiv m q).symm (zeroBits m, j), zeroBits (A + 1))
  have hlift_tensor : ∀ θ : Qubits m,
      liftEmb base emb
          (tensorQubits (tensorQubits θ (ket (zeroBits A))) (ket (fun _ : Fin 1 ↦ false))) =
        tensorQubits (tensorQubits θ (ket j)) (ket (zeroBits (A + 1))) := by
    intro θ
    rw [← sum_smul_ket θ, tensorQubits_sum_left, tensorQubits_sum_left,
      tensorQubits_sum_left, tensorQubits_sum_left, liftEmb_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tensorQubits_smul_left, tensorQubits_smul_left, tensorQubits_smul_left,
      tensorQubits_smul_left, tensorQubits_ket, tensorQubits_ket, tensorQubits_ket,
      tensorQubits_ket, liftEmb_smul, liftEmb_ket]
    congr 2
    ext w
    by_cases h1 : w.val < m
    · have hw : w = emb ⟨w.val, by omega⟩ :=
        Fin.ext (by dsimp only [emb]; rw [kronBaseEmb_val]; simp [h1])
      rw [hw, setWires_apply_emb]
      have hw1 : emb ⟨w.val, by omega⟩ =
          Fin.castAdd (A + 1) (Fin.castAdd q ⟨w.val, h1⟩) :=
        Fin.ext (by dsimp only [emb]; rw [kronBaseEmb_val]; simp [h1])
      have hu1 : (⟨w.val, by omega⟩ : Fin (m + A + 1)) =
          Fin.castAdd 1 (Fin.castAdd A ⟨w.val, h1⟩) := Fin.ext rfl
      rw [hw1, hu1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd,
        splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
    · by_cases h2 : w.val < m + q
      · have hnot : ∀ i, emb i ≠ w := fun i hi ↦ by
          have hval := congrArg Fin.val hi
          dsimp only [emb] at hval; rw [kronBaseEmb_val] at hval
          split_ifs at hval <;> omega
        rw [setWires_apply_of_not_mem _ _ _ hnot]
        have hw1 : w = Fin.castAdd (A + 1) (Fin.natAdd m ⟨w.val - m, by omega⟩) :=
          Fin.ext (by simp; omega)
        dsimp only [base]
        rw [hw1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd,
          splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd]
      · have hw : w = emb ⟨m + (w.val - (m + q)), by omega⟩ :=
          Fin.ext (by dsimp only [emb]; rw [kronBaseEmb_val]; simp; omega)
        rw [hw, setWires_apply_emb]
        have hw1 : emb ⟨m + (w.val - (m + q)), by omega⟩ =
            Fin.natAdd (m + q) ⟨w.val - (m + q), by omega⟩ :=
          Fin.ext (by dsimp only [emb]; rw [kronBaseEmb_val]; simp)
        rw [hw1, splitBitsEquiv_symm_natAdd, zeroBits_apply]
        by_cases hlt : w.val - (m + q) < A
        · have hu1 : (⟨m + (w.val - (m + q)), by omega⟩ : Fin (m + A + 1)) =
              Fin.castAdd 1 (Fin.natAdd m ⟨w.val - (m + q), hlt⟩) := Fin.ext (by simp)
          rw [hu1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd, zeroBits_apply]
        · have hu1 : (⟨m + (w.val - (m + q)), by omega⟩ : Fin (m + A + 1)) =
              Fin.natAdd (m + A) (0 : Fin 1) := Fin.ext (by simp; omega)
          rw [hu1, splitBitsEquiv_symm_natAdd]
  rw [← hlift_tensor ψ, ← hlift_tensor φ, liftEmb_eval_mapWires, ← liftEmb_sub, liftEmb_norm]
  exact hwrap

/-- Local segment count `max 1 ⌈blockAlpha m s b scale * |u| / log 2⌉` for bit-controlled
Kronecker simulation steps. -/
private noncomputable def kronSegments (m s b : ℕ) (scale u : ℝ) : ℕ :=
  max 1 (Nat.ceil (blockAlpha m s b scale * |u| / Real.log 2))

/-- Auxiliary sequential product of bit-controlled Hamiltonian evolutions for `r = 0, ..., k - 1`.
-/
noncomputable def kronBitSimSeqAux {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (q : ℕ) (L t : ℝ) (K : ℕ) :
    (k : ℕ) → k ≤ q → OracleCircuit (OracleCircuit.sparseOracles sa)
      ((m + q) + (taylorSegmentAncillas m b K + 1))
  | 0, _ => []
  | k' + 1, hk =>
    let t_k := t * (Real.pi / L) * (2 : ℝ) ^ k'
    let r_k := kronSegments m s b scale t_k
    kronBitSimSeqAux sa q L t K k' (by omega) ++
      OracleCircuit.mapWires (kronBitEmb m q (taylorSegmentAncillas m b K) ⟨k', hk⟩)
        (ctrlHamiltonianSimCircuit sa t_k r_k K)

/-- Full simulation circuit for `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))` using ONLY sparse access
to `H` (`OracleCircuit.sparseOracles sa`). -/
noncomputable def kroneckerDiagFreqSimCircuit {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (q : ℕ) (L t : ℝ) (K : ℕ) :
    OracleCircuit (OracleCircuit.sparseOracles sa) ((m + q) + (taylorSegmentAncillas m b K + 1)) :=
  let tBase := -(t * (Real.pi * (2 ^ q : ℝ) / (2 * L)))
  let rBase := kronSegments m s b scale tBase
  let A := taylorSegmentAncillas m b K
  let baseWrap :=
    elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not ⟨m + A, by omega⟩ ++
    ctrlHamiltonianSimCircuit sa tBase rBase K ++
    elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not ⟨m + A, by omega⟩
  OracleCircuit.mapWires (kronBaseEmb m q A) baseWrap ++
    kronBitSimSeqAux sa q L t K q le_rfl

/-- Exact action of `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))` on `Qubits (m + q)`. -/
noncomputable def kronDiagFreqTarget {m : ℕ}
    (H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L t : ℝ) :
    Qubits (m + q) →ₗ[ℂ] Qubits (m + q) :=
  { toFun := fun Φ ↦
      ∑ j : Fin q → Bool,
        tensorQubits
          (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
            (NormedSpace.exp
              ((-Complex.I * ((t * freqGrid (2 ^ q) L (bitstringEquivFin q j) : ℝ) : ℂ)) • H))
            (WithLp.toLp 2 fun x ↦ Φ.ofLp ((splitBitsEquiv m q).symm (x, j))))
          (ket j)
    map_add' := fun Φ₁ Φ₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← tensorQubits_add_left, ← map_add]
      congr 2
    map_smul' := fun c Φ ↦ by
      simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← tensorQubits_smul_left, ← map_smul]
      congr 2 }

theorem kronDiagFreqTarget_tensorQubits_ket {m : ℕ}
    (H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L t : ℝ)
    (ψ : Qubits m) (j : Fin q → Bool) :
    kronDiagFreqTarget H q L t (tensorQubits ψ (ket j)) =
      tensorQubits
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp
            ((-Complex.I * ((t * freqGrid (2 ^ q) L (bitstringEquivFin q j) : ℝ) : ℂ)) • H)) ψ)
        (ket j) := by
  dsimp only [kronDiagFreqTarget, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · congr 2; ext x
    rw [tensorQubits_ofLp]
    have h1 : splitBitsEquiv m q ((splitBitsEquiv m q).symm (x, j)) = (x, j) :=
      Equiv.apply_symm_apply _ _
    simp [h1, ket_apply]
  · intro j' _ hj'
    have h0 : (WithLp.toLp 2 fun x ↦
        (tensorQubits ψ (ket j)).ofLp ((splitBitsEquiv m q).symm (x, j'))) = 0 := by
      ext x
      rw [tensorQubits_ofLp]
      have h1 : splitBitsEquiv m q ((splitBitsEquiv m q).symm (x, j')) = (x, j') :=
        Equiv.apply_symm_apply _ _
      simp [h1, ket_apply, hj']
    rw [h0, map_zero]
    ext z; simp [tensorQubits_ofLp]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- `kroneckerDiagFreqSimCircuit` preserves the frequency register `|j⟩` on all slices. -/
private theorem kroneckerDiagFreqSimCircuit_preserves_freq {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (q : ℕ) (L t : ℝ) (K : ℕ) (j : Fin q → Bool) (ψ : Qubits m)
    (w : Fin ((m + q) + (taylorSegmentAncillas m b K + 1)) → Bool)
    (hne : (splitBitsEquiv m q
      (splitBitsEquiv (m + q) (taylorSegmentAncillas m b K + 1) w).1).2 ≠ j) :
    (OracleCircuit.eval (kroneckerDiagFreqSimCircuit sa q L t K)
      (tensorQubits (tensorQubits ψ (ket j))
        (ket (zeroBits (taylorSegmentAncillas m b K + 1))))).ofLp w = 0 := by
  let anc := taylorSegmentAncillas m b K + 1
  have hpres_base : ∀ (Csub : OracleCircuit (OracleCircuit.sparseOracles sa)
        (m + taylorSegmentAncillas m b K + 1)) (u : Qubits ((m + q) + anc)),
      (∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j → u.ofLp z = 0) →
      ∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j →
        (OracleCircuit.eval
          (OracleCircuit.mapWires (kronBaseEmb m q (taylorSegmentAncillas m b K)) Csub)
          u).ofLp z = 0 := by
    intro Csub u hu z hz
    rw [← sum_smul_ket u, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : (splitBitsEquiv m q (splitBitsEquiv (m + q) anc x).1).2 = j
    · rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires]
      have hnot : ¬ ∀ v : Fin ((m + q) + anc),
          (∀ i, kronBaseEmb m q (taylorSegmentAncillas m b K) i ≠ v) → z v = x v := by
        intro hout
        apply hz
        rw [← hx]
        ext s'
        have hnot_s : ∀ i, kronBaseEmb m q (taylorSegmentAncillas m b K) i ≠
            Fin.castAdd anc (Fin.natAdd m s') := fun i hi ↦ by
          have hval := congrArg Fin.val hi
          rw [kronBaseEmb_val] at hval
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
          split_ifs at hval <;> omega
        have heq_s := hout _ hnot_s
        simpa [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply] using heq_s
      simp only [eq_false hnot, ↓reduceIte, mul_zero]
    · rw [hu x hx, zero_mul]
  have hpres_step : ∀ (r : Fin q) (u : Qubits ((m + q) + anc)) (u_t : ℝ) (u_r : ℕ),
      (∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j → u.ofLp z = 0) →
      ∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j →
        (OracleCircuit.eval
          (OracleCircuit.mapWires (kronBitEmb m q (taylorSegmentAncillas m b K) r)
            (ctrlHamiltonianSimCircuit sa u_t u_r K)) u).ofLp z = 0 := by
    intro r u u_t u_r hu z hz
    rw [← sum_smul_ket u, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hx : (splitBitsEquiv m q (splitBitsEquiv (m + q) anc x).1).2 = j
    · rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires]
      by_cases hout : ∀ v : Fin ((m + q) + anc),
          (∀ i, kronBitEmb m q (taylorSegmentAncillas m b K) r i ≠ v) → z v = x v
      · simp only [eq_true hout, ↓reduceIte]
        have hdiff : ∃ s' : Fin q,
            (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 s' ≠
            (splitBitsEquiv m q (splitBitsEquiv (m + q) anc x).1).2 s' := by
          by_contra hall
          push Not at hall
          exact hz (by rw [← hx]; ext s'; exact hall s')
        obtain ⟨s', hs'⟩ := hdiff
        by_cases hsr : s' = r
        · subst hsr
          have hne_ctrl : (z ∘ kronBitEmb m q (taylorSegmentAncillas m b K) s')
              (taylorCtrlWire m b K) ≠
              (x ∘ kronBitEmb m q (taylorSegmentAncillas m b K) s') (taylorCtrlWire m b K) := by
            have hw : kronBitEmb m q (taylorSegmentAncillas m b K) s' (taylorCtrlWire m b K) =
                Fin.castAdd anc (Fin.natAdd m s') :=
              Fin.ext (by rw [kronBitEmb_val, taylorCtrlWire_val]; simp)
            simp only [Function.comp_apply, hw]
            simpa [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply] using hs'
          rw [ctrlHamiltonianSimCircuit_preserves_ctrl sa u_t u_r K _ _ hne_ctrl, mul_zero]
        · have hnot : ∀ i, kronBitEmb m q (taylorSegmentAncillas m b K) r i ≠
              Fin.castAdd anc (Fin.natAdd m s') := fun i hi ↦ by
            have hval := congrArg Fin.val hi
            rw [kronBitEmb_val] at hval
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
            split_ifs at hval
            · omega
            · omega
            · exact hsr (Fin.ext (by omega)).symm
          have heq_s := hout _ hnot
          exact absurd heq_s (by
            simpa [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply] using hs')
      · simp only [eq_false hout, ↓reduceIte, mul_zero]
    · rw [hu x hx, zero_mul]
  have hpres_seq : ∀ (k : ℕ) (hk : k ≤ q) (u : Qubits ((m + q) + anc)),
      (∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j → u.ofLp z = 0) →
      ∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j →
        (OracleCircuit.eval (kronBitSimSeqAux sa q L t K k hk) u).ofLp z = 0 := by
    intro k
    induction k with
    | zero => intro _ u hu z hz; simpa [kronBitSimSeqAux] using hu z hz
    | succ k' ih =>
      intro hk u hu z hz
      simp only [kronBitSimSeqAux, OracleCircuit.eval_append]
      exact hpres_step ⟨k', hk⟩ _ _ _ (ih (by omega) u hu) z hz
  have hinit : ∀ z, (splitBitsEquiv m q (splitBitsEquiv (m + q) anc z).1).2 ≠ j →
      (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits anc))).ofLp z = 0 := by
    intro z hz
    rw [tensorQubits_ofLp, tensorQubits_ofLp, ket_apply]
    simp [hz]
  simp only [kroneckerDiagFreqSimCircuit, OracleCircuit.eval_append]
  exact hpres_seq q le_rfl _ (hpres_base _ _ hinit) w hne

/-- Slicewise inductive error bound for `kronBitSimSeqAux` on frequency basis state `|j⟩`. -/
private theorem kronBitSimSeqAux_error_slice {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (q : ℕ) {L t δ : ℝ} (K : ℕ) (hL : 0 < L) (hK1 : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hK_err : 2 / ((K + 1).factorial : ℝ) ≤ δ)
    (hstep_ok : ∀ u : ℝ,
      blockAlpha m s b scale * (|u| / (kronSegments m s b scale u : ℝ)) ≤ Real.log 2)
    (j : Fin q → Bool) :
    let anc := taylorSegmentAncillas m b K + 1
    let bitTime : ℕ → ℝ := fun i ↦
      if hi : i < q then (if j ⟨i, hi⟩ then t * (Real.pi / L) * (2 : ℝ) ^ i else 0) else 0
    ∀ (k : ℕ) (hk : k ≤ q) (φ : Qubits m),
      let tk_sum : ℝ := ∑ i ∈ Finset.range k, bitTime i
      ‖OracleCircuit.eval (kronBitSimSeqAux sa q L t K k hk)
          (tensorQubits (tensorQubits φ (ket j)) (ket (zeroBits anc))) -
        tensorQubits
          (tensorQubits
            (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
              (NormedSpace.exp ((-Complex.I * (tk_sum : ℂ)) • H)) φ)
            (ket j))
          (ket (zeroBits anc))‖ ≤
        ((∑ i ∈ Finset.range k,
            (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
            Real.sqrt (8 * δ) +
          2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ k - 1) / L) *
            (2 : ℝ) ^ (-(b : ℤ))) * ‖φ‖ := by
  intro anc bitTime k
  induction k with
  | zero =>
    intro _ φ
    simp [kronBitSimSeqAux]
  | succ k' ih =>
    intro hk φ
    set tk_prev : ℝ := ∑ i ∈ Finset.range k', bitTime i
    set tk_step : ℝ := t * (Real.pi / L) * (2 : ℝ) ^ k'
    set rk := kronSegments m s b scale tk_step
    have hrk1 : 1 ≤ rk := le_max_left _ _
    set Uprev := NormedSpace.exp ((-Complex.I * (tk_prev : ℂ)) • H)
    have hUprev_unit : Uprev ∈ unitaryGroup (Fin m → Bool) ℂ :=
      exp_neg_I_smul_mem_unitaryGroup sa.isHermitian tk_prev
    set φ1 := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Uprev φ
    have hφ1_norm : ‖φ1‖ = ‖φ‖ := norm_toEuclideanCLM_of_mem_unitaryGroup hUprev_unit φ
    set stepCirc := OracleCircuit.mapWires
      (kronBitEmb m q (taylorSegmentAncillas m b K) ⟨k', hk⟩)
      (ctrlHamiltonianSimCircuit sa tk_step rk K)
    have hstep_single :
        ‖OracleCircuit.eval stepCirc
            (tensorQubits (tensorQubits φ1 (ket j)) (ket (zeroBits anc))) -
          tensorQubits
            (tensorQubits
              (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
                (NormedSpace.exp ((-Complex.I * ((bitTime k' : ℝ) : ℂ)) • H)) φ1)
              (ket j))
            (ket (zeroBits anc))‖ ≤
          ((rk : ℝ) * Real.sqrt (8 * δ) +
            2 * (s : ℝ) * |tk_step| * scale * (2 : ℝ) ^ (-(b : ℤ))) * ‖φ1‖ := by
      refine eval_mapWires_kronBitEmb ⟨k', hk⟩ (ctrlHamiltonianSimCircuit sa tk_step rk K)
        φ1 j _ _ ?_
      have hlt : k' < q := by omega
      have hbt : bitTime k' = if j ⟨k', hk⟩ then tk_step else 0 := by
        dsimp only [bitTime, tk_step]; simp only [hlt, ↓reduceDIte]
      rw [hbt]
      cases hj : j ⟨k', hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_smul,
          NormedSpace.exp_zero, map_one, one_apply_eq_self,
          ctrlHamiltonianSimCircuit_eval_ctrl_false, sub_self, norm_zero]
        have : 0 ≤ (s : ℝ) * |tk_step| * scale * (2 : ℝ) ^ (-(b : ℤ)) := by
          have := sa.scale_pos; positivity
        have : 0 ≤ (rk : ℝ) * Real.sqrt (8 * δ) := by positivity
        nlinarith [norm_nonneg φ1]
      · simp only [↓reduceIte]
        exact ctrlHamiltonianSimCircuit_error_ctrl_true sa tk_step hrk1 hK1
          (hstep_ok tk_step) hδ0 hδ1 hK_err φ1
    have hsum_succ :
        (∑ i ∈ Finset.range (k' + 1), bitTime i) = tk_prev + bitTime k' := by
      rw [Finset.sum_range_succ]
    have hUcomb : Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * ((bitTime k' : ℝ) : ℂ)) • H)) φ1 =
        Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp
            ((-Complex.I * ((∑ i ∈ Finset.range (k' + 1), bitTime i : ℝ) : ℂ)) • H))
          φ := by
      have hmat :
          NormedSpace.exp ((-Complex.I * ((bitTime k' : ℝ) : ℂ)) • H) * Uprev =
          NormedSpace.exp
            ((-Complex.I * ((∑ i ∈ Finset.range (k' + 1), bitTime i : ℝ) : ℂ)) • H) := by
        dsimp only [Uprev]
        rw [← matrix_exp_add_of_commute (by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]),
          ← add_smul, hsum_succ]
        congr 2; push_cast; ring
      dsimp only [φ1]
      change (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * ((bitTime k' : ℝ) : ℂ)) • H)) *
        Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Uprev) φ = _
      rw [← map_mul, hmat]
    simp only [kronBitSimSeqAux, OracleCircuit.eval_append]
    rw [← hUcomb]
    set lhs1 := OracleCircuit.eval (kronBitSimSeqAux sa q L t K k' (by omega))
      (tensorQubits (tensorQubits φ (ket j)) (ket (zeroBits anc)))
    set mid := tensorQubits (tensorQubits φ1 (ket j)) (ket (zeroBits anc))
    set rhs := tensorQubits
      (tensorQubits
        (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * ((bitTime k' : ℝ) : ℂ)) • H)) φ1)
        (ket j))
      (ket (zeroBits anc))
    have htri : OracleCircuit.eval stepCirc lhs1 - rhs =
        OracleCircuit.eval stepCirc (lhs1 - mid) +
          (OracleCircuit.eval stepCirc mid - rhs) := by
      rw [map_sub]; abel
    rw [htri]
    calc
      ‖OracleCircuit.eval stepCirc (lhs1 - mid) + (OracleCircuit.eval stepCirc mid - rhs)‖
          ≤ ‖OracleCircuit.eval stepCirc (lhs1 - mid)‖ +
            ‖OracleCircuit.eval stepCirc mid - rhs‖ := norm_add_le _ _
      _ = ‖lhs1 - mid‖ + ‖OracleCircuit.eval stepCirc mid - rhs‖ := by
            rw [LinearIsometryEquiv.norm_map]
      _ ≤ ((∑ i ∈ Finset.range k',
            (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
            Real.sqrt (8 * δ) +
          2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ k' - 1) / L) *
            (2 : ℝ) ^ (-(b : ℤ))) * ‖φ‖ +
          ((rk : ℝ) * Real.sqrt (8 * δ) +
            2 * (s : ℝ) * |tk_step| * scale * (2 : ℝ) ^ (-(b : ℤ))) * ‖φ1‖ :=
          add_le_add (ih (by omega) φ) hstep_single
      _ = ((∑ i ∈ Finset.range (k' + 1),
            (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
            Real.sqrt (8 * δ) +
          2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ (k' + 1) - 1) / L) *
            (2 : ℝ) ^ (-(b : ℤ))) * ‖φ‖ := by
          rw [hφ1_norm, Finset.sum_range_succ, pow_succ]
          have habs_step : |tk_step| = |t| * (Real.pi / L) * (2 : ℝ) ^ k' := by
            dsimp only [tk_step]
            rw [abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos hL),
              abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k')]
          rw [habs_step]
          ring

/-- **End-to-end simulation of `exp(-i t (H ⊗ₖ diagFreqMatrix (2^q) L))`** using ONLY
`OracleCircuit.sparseOracles sa` (ZERO extra oracles for `D`), with query count
`O((τD + q) log(M) / log log(M))` and gate count `O((τD + q)(m + b) log(M) / log log(M))`. -/
theorem simulate_kronecker_diagFreq {m s b : ℕ} {scale : ℝ}
    {H : Matrix (Fin m → Bool) (Fin m → Bool) ℂ} (sa : SparseAccess H s b scale)
    (q : ℕ) {L t ε : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (hε : 0 < ε)
    (hb_prec : 6 * ((s : ℝ) * |t| * scale * (Real.pi * (2 ^ q : ℝ) / L)) *
        (2 : ℝ) ^ (-(b : ℤ)) ≤ ε) :
    let τD := (s : ℝ) * |t| * scale * (Real.pi * (2 ^ q : ℝ) / L)
    let R_tot := 24 * τD + (q : ℝ) + 1
    let M := max (Real.exp (Real.exp 1)) (12 * R_tot * ((q + 1 : ℕ) : ℝ) / ε)
    let K := taylorOrder M
    let anc := taylorSegmentAncillas m b K + 1
    let C := kroneckerDiagFreqSimCircuit sa q L t K
    (OracleCircuit.queryCount C : ℝ) ≤
      108 * R_tot * Real.log M / Real.log (Real.log M) ∧
    (OracleCircuit.gateCount C : ℝ) ≤
      4491 * R_tot * ((m : ℝ) + (b : ℝ) + 1) * Real.log M / Real.log (Real.log M) + 2 ∧
    ∀ Φ : Qubits (m + q),
      ‖OracleCircuit.eval C (tensorQubits Φ (ket (zeroBits anc))) -
        tensorQubits (kronDiagFreqTarget H q L t Φ) (ket (zeroBits anc))‖ ≤ ε * ‖Φ‖ := by
  intro τD R_tot M K anc C
  have hτD_nn : 0 ≤ τD := by have := sa.scale_pos; have := Real.pi_pos; positivity
  have hR_pos : 0 < R_tot := by dsimp only [R_tot]; positivity
  have hM_ge_ee : Real.exp (Real.exp 1) ≤ M := le_max_left _ _
  have hlogM_ge_e : Real.exp 1 ≤ Real.log M := by
    calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hM_ge_ee
  have hlogM_pos : 0 < Real.log M := lt_of_lt_of_le (Real.exp_pos 1) hlogM_ge_e
  have hloglogM_pos : 0 < Real.log (Real.log M) := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    exact Real.log_pos (lt_of_lt_of_le he1 hlogM_ge_e)
  have hM_ge : 12 * R_tot * ((q + 1 : ℕ) : ℝ) / ε ≤ M := le_max_right _ _
  obtain ⟨hK1, hK_err, hK_le⟩ := taylorOrder_spec hM_ge_ee
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
  have hα_le : blockAlpha m s b scale ≤ 8 * (s : ℝ) * scale :=
    blockAlpha_le m hs b sa.scale_pos
  set tBase := -(t * (Real.pi * (2 ^ q : ℝ) / (2 * L)))
  set rBase := kronSegments m s b scale tBase
  have hr_bound : ∀ u : ℝ,
      (kronSegments m s b scale u : ℝ) ≤ 16 * ((s : ℝ) * |u| * scale) + 1 := by
    intro u
    have hceil_lt : (Nat.ceil (blockAlpha m s b scale * |u| / Real.log 2) : ℝ) <
        blockAlpha m s b scale * |u| / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (blockAlpha_pos m s b sa.scale_pos).le
        (abs_nonneg u)) hlog2_pos.le)
    have hdiv_le : blockAlpha m s b scale * |u| / Real.log 2 ≤ 16 * ((s : ℝ) * |u| * scale) := by
      have hnum : blockAlpha m s b scale * |u| ≤ 8 * ((s : ℝ) * |u| * scale) := by
        calc blockAlpha m s b scale * |u| ≤ (8 * (s : ℝ) * scale) * |u| :=
              mul_le_mul_of_nonneg_right hα_le (abs_nonneg u)
          _ = 8 * ((s : ℝ) * |u| * scale) := by ring
      rw [div_le_iff₀ hlog2_pos]
      have hnn : 0 ≤ (s : ℝ) * |u| * scale := by have := sa.scale_pos; positivity
      nlinarith [half_lt_log_two]
    unfold kronSegments
    by_cases h1 : 1 ≤ Nat.ceil (blockAlpha m s b scale * |u| / Real.log 2)
    · rw [max_eq_right h1]; linarith
    · rw [max_eq_left (by omega)]
      have hnn : 0 ≤ (s : ℝ) * |u| * scale := by have := sa.scale_pos; positivity
      push_cast; linarith
  have hgeom2 : ∀ k : ℕ, (∑ i ∈ Finset.range k, (2 : ℝ) ^ i) = (2 : ℝ) ^ k - 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsum_r_aux : ∀ (k : ℕ) (hk : k ≤ q),
      (∑ i ∈ Finset.range k, (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) ≤
        16 * ((s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ k - 1) / L)) + (k : ℝ) := by
    intro k _
    calc
      (∑ i ∈ Finset.range k, (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ))
          ≤ ∑ i ∈ Finset.range k,
              (16 * ((s : ℝ) * |t * (Real.pi / L) * (2 : ℝ) ^ i| * scale) + 1) :=
            Finset.sum_le_sum fun i _ ↦ hr_bound _
      _ = 16 * ((s : ℝ) * |t| * scale * (Real.pi / L)) * (∑ i ∈ Finset.range k, (2 : ℝ) ^ i) +
            (k : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
              Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_pos (div_pos Real.pi_pos hL),
              abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) i)]
            ring
      _ = 16 * ((s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ k - 1) / L)) + (k : ℝ) := by
            rw [hgeom2 k]; ring
  have hrBase_le : (rBase : ℝ) ≤ 8 * τD + 1 := by
    have h1 := hr_bound tBase
    have hpos_fac : 0 < Real.pi * (2 ^ q : ℝ) / (2 * L) :=
      div_pos (mul_pos Real.pi_pos (by positivity)) (by positivity)
    have habs : |tBase| = |t| * (Real.pi * (2 ^ q : ℝ) / (2 * L)) := by
      dsimp only [tBase]
      rw [abs_neg, abs_mul, abs_of_pos hpos_fac]
    rw [habs] at h1
    have h2 : 16 * ((s : ℝ) * (|t| * (Real.pi * (2 ^ q : ℝ) / (2 * L))) * scale) = 8 * τD := by
      dsimp only [τD]; ring
    linarith
  have htot_r : (rBase : ℝ) +
      ∑ i ∈ Finset.range q, (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ) ≤
      R_tot := by
    have hq := hsum_r_aux q le_rfl
    have h1 : (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) ≤ τD := by
      dsimp only [τD]
      have hle : (2 : ℝ) ^ q - 1 ≤ (2 ^ q : ℝ) := by linarith
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle Real.pi_pos.le) hL.le)
        (by have := sa.scale_pos; positivity)
    dsimp only [R_tot]
    linarith
  have haux_q : ∀ (k : ℕ) (hk : k ≤ q),
      OracleCircuit.queryCount (kronBitSimSeqAux sa q L t K k hk) =
        ∑ i ∈ Finset.range k,
          12 * kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) * K := by
    intro k
    induction k with
    | zero => intro _; simp [kronBitSimSeqAux]
    | succ k' ih =>
      intro hk
      simp only [kronBitSimSeqAux, OracleCircuit.queryCount_append,
        OracleCircuit.queryCount_mapWires, queryCount_ctrlHamiltonianSimCircuit,
        Finset.sum_range_succ, ih (by omega)]
  have haux_g : ∀ (k : ℕ) (hk : k ≤ q),
      OracleCircuit.gateCount (kronBitSimSeqAux sa q L t K k hk) ≤
        (∑ i ∈ Finset.range k,
          kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i)) *
          (K * (51 * m + 144 * b + 483) + 16) := by
    intro k
    induction k with
    | zero => intro _; simp [kronBitSimSeqAux]
    | succ k' ih =>
      intro hk
      simp only [kronBitSimSeqAux, OracleCircuit.gateCount_append,
        OracleCircuit.gateCount_mapWires, Finset.sum_range_succ, add_mul]
      exact Nat.add_le_add (ih (by omega)) (gateCount_ctrlHamiltonianSimCircuit_le sa _ _ K)
  refine ⟨?_, ?_, ?_⟩
  · have hq_eq : (OracleCircuit.queryCount C : ℝ) =
        12 * ((rBase : ℝ) + ∑ i ∈ Finset.range q,
          (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) * (K : ℝ) := by
      simp only [C, kroneckerDiagFreqSimCircuit, OracleCircuit.queryCount_append,
        OracleCircuit.queryCount_mapWires, queryCount_elem1,
        queryCount_ctrlHamiltonianSimCircuit, haux_q q le_rfl, zero_add, add_zero]
      change ((12 * rBase * K + ∑ x ∈ Finset.range q,
        12 * kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ x) * K : ℕ) : ℝ) = _
      push_cast
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hq_eq]
    calc
      12 * ((rBase : ℝ) + _) * (K : ℝ)
          ≤ 12 * R_tot * (9 * Real.log M / Real.log (Real.log M)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left htot_r (by norm_num)) hK_le
              (by positivity) (by positivity)
      _ = 108 * R_tot * Real.log M / Real.log (Real.log M) := by ring
  · have hg_le : (OracleCircuit.gateCount C : ℝ) ≤
        ((rBase : ℝ) + ∑ i ∈ Finset.range q,
          (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
          ((K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 483) + 16) + 2 := by
      have hbase := gateCount_ctrlHamiltonianSimCircuit_le sa tBase rBase K
      have hseq := haux_g q le_rfl
      have hsum : OracleCircuit.gateCount C ≤
          (rBase + ∑ i ∈ Finset.range q,
            kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i)) *
            (K * (51 * m + 144 * b + 483) + 16) + 2 := by
        have hC_gate : OracleCircuit.gateCount C =
            2 + OracleCircuit.gateCount (ctrlHamiltonianSimCircuit sa tBase rBase K) +
              OracleCircuit.gateCount (kronBitSimSeqAux sa q L t K q le_rfl) := by
          simp only [C, kroneckerDiagFreqSimCircuit, OracleCircuit.gateCount_append,
            OracleCircuit.gateCount_mapWires, gateCount_elem1]
          change 1 + OracleCircuit.gateCount (ctrlHamiltonianSimCircuit sa tBase rBase K) + 1 + _ =
            _
          omega
        rw [hC_gate, add_mul]
        omega
      exact_mod_cast hsum
    have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hlin : 51 * (m : ℝ) + 144 * (b : ℝ) + 499 ≤ 499 * ((m : ℝ) + (b : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have hprod : ((rBase : ℝ) + ∑ i ∈ Finset.range q,
        (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
        ((K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 483) + 16) ≤
        4491 * R_tot * ((m : ℝ) + (b : ℝ) + 1) * Real.log M / Real.log (Real.log M) := by
      calc
        ((rBase : ℝ) + _) * ((K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 483) + 16)
            ≤ ((rBase : ℝ) + _) *
                ((K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 483) + 16 * (K : ℝ)) := by
              nlinarith [show (0 : ℝ) ≤ (rBase : ℝ) + ∑ i ∈ Finset.range q,
                (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ) by positivity]
        _ = ((rBase : ℝ) + _) * (K : ℝ) * (51 * (m : ℝ) + 144 * (b : ℝ) + 499) := by ring
        _ ≤ R_tot * (9 * Real.log M / Real.log (Real.log M)) *
              (499 * ((m : ℝ) + (b : ℝ) + 1)) :=
              mul_le_mul (mul_le_mul htot_r hK_le (by positivity) hR_pos.le)
                hlin (by positivity) (by positivity)
        _ = 4491 * R_tot * ((m : ℝ) + (b : ℝ) + 1) * Real.log M / Real.log (Real.log M) := by ring
    linarith
  · intro Φ
    set δ := 1 / M ^ 2
    have hδ0 : 0 ≤ δ := by positivity
    have hM_gt2 : 2 < M := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      have h2 : (2 : ℝ) < Real.exp (Real.exp 1) :=
        lt_trans h1 (Real.exp_lt_exp.mpr (by linarith))
      linarith
    have hδ1 : δ ≤ 1 / 2 := by
      dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hsqrt_le : Real.sqrt (8 * δ) ≤ ε / (4 * R_tot * ((q + 1 : ℕ) : ℝ)) := by
      have hsq : 8 * δ ≤ (ε / (4 * R_tot * ((q + 1 : ℕ) : ℝ))) ^ 2 := by
        dsimp only [δ]
        have hM2 : (12 * R_tot * ((q + 1 : ℕ) : ℝ) / ε) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM_ge 2
        have hinv : 1 / M ^ 2 ≤ ε ^ 2 / (144 * R_tot ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (12 * R_tot * ((q + 1 : ℕ) : ℝ) / ε) ^ 2 =
              144 * R_tot ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by ring
          rw [this, div_le_iff₀ (by positivity)] at hM2
          linarith
        have hq1_pos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
        calc
          8 * (1 / M ^ 2)
              ≤ 8 * (ε ^ 2 / (144 * R_tot ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by linarith
          _ ≤ 9 * (ε ^ 2 / (144 * R_tot ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2)) := by
              have : 0 ≤ ε ^ 2 / (144 * R_tot ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 2) := by positivity
              linarith
          _ = (ε / (4 * R_tot * ((q + 1 : ℕ) : ℝ))) ^ 2 := by
              field_simp [hR_pos.ne', hq1_pos.ne']; ring
      calc Real.sqrt (8 * δ) ≤ Real.sqrt ((ε / (4 * R_tot * ((q + 1 : ℕ) : ℝ))) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = ε / (4 * R_tot * ((q + 1 : ℕ) : ℝ)) := Real.sqrt_sq (by positivity)
    have hstep_ok : ∀ u : ℝ,
        blockAlpha m s b scale * (|u| / (kronSegments m s b scale u : ℝ)) ≤ Real.log 2 := by
      intro u
      have hr1 : 1 ≤ kronSegments m s b scale u := le_max_left _ _
      have hrp : (0 : ℝ) < (kronSegments m s b scale u : ℝ) := by positivity
      have hge : blockAlpha m s b scale * |u| / Real.log 2 ≤
          (kronSegments m s b scale u : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
      rw [mul_div_assoc', div_le_iff₀ hrp]
      rw [div_le_iff₀ hlog2_pos] at hge
      linarith
    have hslice : ∀ (j : Fin q → Bool) (ψ : Qubits m),
        ‖OracleCircuit.eval C (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits anc))) -
          tensorQubits (kronDiagFreqTarget H q L t (tensorQubits ψ (ket j)))
            (ket (zeroBits anc))‖ ≤ ε * ‖ψ‖ := by
      intro j ψ
      rw [kronDiagFreqTarget_tensorQubits_ket]
      let bitTime : ℕ → ℝ := fun i ↦
        if hi : i < q then (if j ⟨i, hi⟩ then t * (Real.pi / L) * (2 : ℝ) ^ i else 0) else 0
      have hseq_err := kronBitSimSeqAux_error_slice sa q (t := t) K hL hK1 hδ0 hδ1 hK_err hstep_ok j
      set Ubase := NormedSpace.exp ((-Complex.I * (tBase : ℂ)) • H)
      have hUbase_unit : Ubase ∈ unitaryGroup (Fin m → Bool) ℂ :=
        exp_neg_I_smul_mem_unitaryGroup sa.isHermitian tBase
      set ψ1 := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Ubase ψ
      have hψ1_norm : ‖ψ1‖ = ‖ψ‖ := norm_toEuclideanCLM_of_mem_unitaryGroup hUbase_unit ψ
      have hrBase1 : 1 ≤ rBase := le_max_left _ _
      have hbase_err :
          ‖OracleCircuit.eval
              (OracleCircuit.mapWires (kronBaseEmb m q (taylorSegmentAncillas m b K))
                (elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not
                  ⟨m + taylorSegmentAncillas m b K, by omega⟩ ++
                ctrlHamiltonianSimCircuit sa tBase rBase K ++
                elem1 (oracles := OracleCircuit.sparseOracles sa) Gate.not
                  ⟨m + taylorSegmentAncillas m b K, by omega⟩))
              (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits anc))) -
            tensorQubits (tensorQubits ψ1 (ket j)) (ket (zeroBits anc))‖ ≤
            ((rBase : ℝ) * Real.sqrt (8 * δ) +
              2 * (s : ℝ) * |tBase| * scale * (2 : ℝ) ^ (-(b : ℤ))) * ‖ψ‖ :=
        eval_mapWires_kronBaseEmb (ctrlHamiltonianSimCircuit sa tBase rBase K) ψ j ψ1 _
          (ctrlHamiltonianSimCircuit_error_ctrl_true sa tBase hrBase1 hK1
            (hstep_ok tBase) hδ0 hδ1 hK_err ψ)
      have htotal_time :
          tBase + ∑ i ∈ Finset.range q, bitTime i =
          t * freqGrid (2 ^ q) L (bitstringEquivFin q j) := by
        rw [freqGrid_bitstring_decomp, mul_add, Finset.mul_sum]
        dsimp only [tBase]
        have hsum_eq : (∑ i ∈ Finset.range q, bitTime i) =
            ∑ i : Fin q, t * if j i then (Real.pi / L) * (2 : ℝ) ^ i.val else 0 := by
          symm
          refine Finset.sum_nbij (fun i : Fin q ↦ i.val)
            (fun i _ ↦ Finset.mem_range.mpr i.isLt)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
            fun i _ ↦ ?_
          dsimp only [bitTime]
          simp only [i.isLt, ↓reduceDIte]
          split_ifs <;> ring
        rw [hsum_eq]; ring
      have hUfinal :
          Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
            (NormedSpace.exp
              ((-Complex.I * ((∑ i ∈ Finset.range q, bitTime i : ℝ) : ℂ)) • H))
            ψ1 =
          Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
            (NormedSpace.exp
              ((-Complex.I * ((t * freqGrid (2 ^ q) L (bitstringEquivFin q j) : ℝ) : ℂ)) • H))
            ψ := by
        have hmat :
            NormedSpace.exp
              ((-Complex.I * ((∑ i ∈ Finset.range q, bitTime i : ℝ) : ℂ)) • H) * Ubase =
            NormedSpace.exp
              ((-Complex.I * ((t * freqGrid (2 ^ q) L (bitstringEquivFin q j) : ℝ) : ℂ)) • H) := by
          dsimp only [Ubase]
          rw [← matrix_exp_add_of_commute (by
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]),
            ← add_smul, ← htotal_time]
          congr 2; push_cast; ring
        dsimp only [ψ1]
        change (Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
            (NormedSpace.exp
              ((-Complex.I * ((∑ i ∈ Finset.range q, bitTime i : ℝ) : ℂ)) • H)) *
          Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) Ubase) ψ = _
        rw [← map_mul, hmat]
      simp only [C, kroneckerDiagFreqSimCircuit, OracleCircuit.eval_append]
      rw [← hUfinal]
      set baseOut := OracleCircuit.eval
        (OracleCircuit.mapWires (kronBaseEmb m q (taylorSegmentAncillas m b K)) _)
        (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits anc)))
      set mid := tensorQubits (tensorQubits ψ1 (ket j)) (ket (zeroBits anc))
      set finalRhs := tensorQubits (tensorQubits _ (ket j)) (ket (zeroBits anc))
      have htri : OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) baseOut - finalRhs =
          OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) (baseOut - mid) +
            (OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) mid - finalRhs) := by
        rw [map_sub]; abel
      rw [htri]
      have hbound_sum :
          ((rBase : ℝ) * Real.sqrt (8 * δ) +
            2 * (s : ℝ) * |tBase| * scale * (2 : ℝ) ^ (-(b : ℤ))) +
          ((∑ i ∈ Finset.range q,
              (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
              Real.sqrt (8 * δ) +
            2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
              (2 : ℝ) ^ (-(b : ℤ))) ≤ ε := by
        have hpart1 : ((rBase : ℝ) + ∑ i ∈ Finset.range q,
            (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
            Real.sqrt (8 * δ) ≤ ε / 2 := by
          have hq1_ge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
          calc
            ((rBase : ℝ) + _) * Real.sqrt (8 * δ)
                ≤ R_tot * (ε / (4 * R_tot * ((q + 1 : ℕ) : ℝ))) :=
                  mul_le_mul htot_r hsqrt_le (Real.sqrt_nonneg _) hR_pos.le
            _ = ε / (4 * ((q + 1 : ℕ) : ℝ)) := by field_simp [hR_pos.ne']
            _ ≤ ε / 2 := by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hpart2 : 2 * (s : ℝ) * |tBase| * scale * (2 : ℝ) ^ (-(b : ℤ)) +
            2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
              (2 : ℝ) ^ (-(b : ℤ)) ≤ ε / 2 := by
          have hpos_fac : 0 < Real.pi * (2 ^ q : ℝ) / (2 * L) :=
            div_pos (mul_pos Real.pi_pos (by positivity)) (by positivity)
          have habs : |tBase| = |t| * (Real.pi * (2 ^ q : ℝ) / (2 * L)) := by
            dsimp only [tBase]
            rw [abs_neg, abs_mul, abs_of_pos hpos_fac]
          rw [habs]
          have h1 : (2 : ℝ) ^ q - 1 ≤ (2 ^ q : ℝ) := by linarith
          have hle : 2 * (s : ℝ) * (|t| * (Real.pi * (2 ^ q : ℝ) / (2 * L))) * scale *
                (2 : ℝ) ^ (-(b : ℤ)) +
              2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                (2 : ℝ) ^ (-(b : ℤ)) ≤ 3 * τD * (2 : ℝ) ^ (-(b : ℤ)) := by
            have hterm2 : 2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                (2 : ℝ) ^ (-(b : ℤ)) ≤ 2 * τD * (2 : ℝ) ^ (-(b : ℤ)) := by
              have h2τ : 2 * (s : ℝ) * |t| * scale * (Real.pi * (2 ^ q : ℝ) / L) = 2 * τD := by
                dsimp only [τD]; ring
              rw [← h2τ]
              have hnn : 0 ≤ 2 * (s : ℝ) * |t| * scale := by have := sa.scale_pos; positivity
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le) hL.le)
                  hnn) (by positivity)
            have hterm1 : 2 * (s : ℝ) * (|t| * (Real.pi * (2 ^ q : ℝ) / (2 * L))) * scale *
                (2 : ℝ) ^ (-(b : ℤ)) = τD * (2 : ℝ) ^ (-(b : ℤ)) := by
              dsimp only [τD]; ring
            calc
              2 * (s : ℝ) * (|t| * (Real.pi * (2 ^ q : ℝ) / (2 * L))) * scale *
                    (2 : ℝ) ^ (-(b : ℤ)) +
                  2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                    (2 : ℝ) ^ (-(b : ℤ))
                  ≤ τD * (2 : ℝ) ^ (-(b : ℤ)) + 2 * τD * (2 : ℝ) ^ (-(b : ℤ)) := by
                    rw [hterm1]; exact add_le_add le_rfl hterm2
              _ = 3 * τD * (2 : ℝ) ^ (-(b : ℤ)) := by ring
          calc
            2 * (s : ℝ) * (|t| * (Real.pi * (2 ^ q : ℝ) / (2 * L))) * scale *
                  (2 : ℝ) ^ (-(b : ℤ)) +
                2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                  (2 : ℝ) ^ (-(b : ℤ))
                ≤ 3 * τD * (2 : ℝ) ^ (-(b : ℤ)) := hle
            _ = (6 * τD * (2 : ℝ) ^ (-(b : ℤ))) / 2 := by ring
            _ ≤ ε / 2 := div_le_div_of_nonneg_right hb_prec (by norm_num)
        have hrearr :
            ((rBase : ℝ) * Real.sqrt (8 * δ) +
              2 * (s : ℝ) * |tBase| * scale * (2 : ℝ) ^ (-(b : ℤ))) +
            ((∑ i ∈ Finset.range q,
                (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
                Real.sqrt (8 * δ) +
              2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                (2 : ℝ) ^ (-(b : ℤ))) =
            ((rBase : ℝ) + ∑ i ∈ Finset.range q,
                (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
              Real.sqrt (8 * δ) +
            (2 * (s : ℝ) * |tBase| * scale * (2 : ℝ) ^ (-(b : ℤ)) +
              2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                (2 : ℝ) ^ (-(b : ℤ))) := by ring
        rw [hrearr]
        have hsum := add_le_add hpart1 hpart2
        rwa [add_halves] at hsum
      calc
        ‖OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) (baseOut - mid) +
            (OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) mid - finalRhs)‖
            ≤ ‖OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) (baseOut - mid)‖ +
              ‖OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) mid - finalRhs‖ :=
              norm_add_le _ _
        _ = ‖baseOut - mid‖ +
              ‖OracleCircuit.eval (kronBitSimSeqAux sa q L t K q le_rfl) mid - finalRhs‖ := by
              rw [LinearIsometryEquiv.norm_map]
        _ ≤ ((rBase : ℝ) * Real.sqrt (8 * δ) +
              2 * (s : ℝ) * |tBase| * scale * (2 : ℝ) ^ (-(b : ℤ))) * ‖ψ‖ +
            ((∑ i ∈ Finset.range q,
                (kronSegments m s b scale (t * (Real.pi / L) * (2 : ℝ) ^ i) : ℝ)) *
                Real.sqrt (8 * δ) +
              2 * (s : ℝ) * |t| * scale * (Real.pi * ((2 : ℝ) ^ q - 1) / L) *
                (2 : ℝ) ^ (-(b : ℤ))) * ‖ψ1‖ :=
            add_le_add hbase_err (hseq_err q le_rfl ψ1)
        _ ≤ ε * ‖ψ‖ := by
            rw [hψ1_norm, ← add_mul]
            exact mul_le_mul_of_nonneg_right hbound_sum (norm_nonneg ψ)
    -- Slicewise orthogonality across `j : Fin q → Bool`
    let slice : (Fin q → Bool) → Qubits m := fun j ↦
      WithLp.toLp 2 fun x ↦ Φ.ofLp ((splitBitsEquiv m q).symm (x, j))
    have hΦ_decomp : Φ = ∑ j : Fin q → Bool, tensorQubits (slice j) (ket j) := by
      ext z
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [tensorQubits_ofLp, ket_apply]
      rw [Finset.sum_eq_single (splitBitsEquiv m q z).2]
      · simp only [↓reduceIte, mul_one, slice]
        exact congrArg Φ.ofLp (Equiv.symm_apply_apply (splitBitsEquiv m q) z).symm
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hC_preserves_freq : ∀ (j : Fin q → Bool) (ψ : Qubits m)
        (w : Fin ((m + q) + anc) → Bool),
        (splitBitsEquiv m q (splitBitsEquiv (m + q) anc w).1).2 ≠ j →
        (OracleCircuit.eval C (tensorQubits (tensorQubits ψ (ket j)) (ket (zeroBits anc)))).ofLp w =
          0 :=
      fun j ψ w hne ↦ kroneckerDiagFreqSimCircuit_preserves_freq sa q L t K j ψ w hne
    set e : (Fin q → Bool) → Qubits ((m + q) + anc) := fun j ↦
      OracleCircuit.eval C (tensorQubits (tensorQubits (slice j) (ket j)) (ket (zeroBits anc))) -
        tensorQubits (kronDiagFreqTarget H q L t (tensorQubits (slice j) (ket j)))
          (ket (zeroBits anc))
    have hdiff_sum : OracleCircuit.eval C (tensorQubits Φ (ket (zeroBits anc))) -
        tensorQubits (kronDiagFreqTarget H q L t Φ) (ket (zeroBits anc)) =
        ∑ j : Fin q → Bool, e j := by
      conv_lhs => rw [hΦ_decomp]
      rw [tensorQubits_sum_left, map_sum, map_sum, tensorQubits_sum_left, ← Finset.sum_sub_distrib]
    have he_supp : ∀ (j : Fin q → Bool) (w : Fin ((m + q) + anc) → Bool),
        (splitBitsEquiv m q (splitBitsEquiv (m + q) anc w).1).2 ≠ j → (e j).ofLp w = 0 := by
      intro j w hne
      dsimp only [e]
      rw [WithLp.ofLp_sub, Pi.sub_apply, hC_preserves_freq j (slice j) w hne,
        kronDiagFreqTarget_tensorQubits_ket, tensorQubits_ofLp, tensorQubits_ofLp, ket_apply]
      simp [hne]
    have hnorm_sq : ‖∑ j : Fin q → Bool, e j‖ ^ 2 = ∑ j : Fin q → Bool, ‖e j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      set jw := (splitBitsEquiv m q (splitBitsEquiv (m + q) anc w).1).2
      rw [Finset.sum_eq_single jw, Finset.sum_eq_single jw]
      · intro j _ hj; rw [he_supp j w (Ne.symm hj), norm_zero, zero_pow (by norm_num)]
      · intro h; exact absurd (Finset.mem_univ jw) h
      · intro j _ hj; exact he_supp j w (Ne.symm hj)
      · intro h; exact absurd (Finset.mem_univ jw) h
    have hΦ_norm_sq : ‖Φ‖ ^ 2 = ∑ j : Fin q → Bool, ‖slice j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [EuclideanSpace.norm_sq_eq, slice]
      rw [Fintype.sum_equiv (splitBitsEquiv m q) _
          (fun p : (Fin m → Bool) × (Fin q → Bool) ↦ ‖Φ.ofLp ((splitBitsEquiv m q).symm p)‖ ^ 2)
          (fun z ↦ by simp),
        Fintype.sum_prod_type, Finset.sum_comm]
    have hsq_le : ‖OracleCircuit.eval C (tensorQubits Φ (ket (zeroBits anc))) -
        tensorQubits (kronDiagFreqTarget H q L t Φ) (ket (zeroBits anc))‖ ^ 2 ≤
        (ε * ‖Φ‖) ^ 2 := by
      rw [hdiff_sum, hnorm_sq, mul_pow, hΦ_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj := hslice j (slice j)
      have hsqj : ‖e j‖ ^ 2 ≤ (ε * ‖slice j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hj 2
      linarith [mul_pow ε ‖slice j‖ 2]
    nlinarith [norm_nonneg (OracleCircuit.eval C (tensorQubits Φ (ket (zeroBits anc))) -
      tensorQubits (kronDiagFreqTarget H q L t Φ) (ket (zeroBits anc))),
      mul_nonneg hε.le (norm_nonneg Φ)]

end Papers.arxiv_2212_13969
