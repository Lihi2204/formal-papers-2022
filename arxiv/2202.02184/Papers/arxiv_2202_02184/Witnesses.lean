module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manideep Mamindlapally, Andreas Winter,
   "Singleton Bounds for Entanglement-Assisted Classical and Quantum Error Correcting Codes",
   arXiv:2202.02184, https://arxiv.org/abs/2202.02184, DOI:
   https://doi.org/10.1109/TIT.2023.3277808. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02184.ContinuityBounds
public import Papers.arxiv_2202_02184.MultipartiteEntropy
public import Papers.arxiv_2202_02184.Converse
public import Papers.arxiv_2202_02184.BlockErasure
public import Papers.arxiv_2202_02184.ErasureGeometry
public import Papers.arxiv_2202_02184.IidErasure

/-!
# Unconditional non-degenerate ground witnesses

This module constructs concrete, genuinely non-degenerate ground witnesses (with all register
dimensions `≥ 2`, zero `Unit`/`Fin 1`/`Subsingleton` degeneracies) exercising every main
definition and theorem of `arXiv:2202.02184`:

* `witness_fannes`: **Lemma 1** on qubit `|0⟩⟨0|` vs. `maximallyMixed (Fin 2)` (`T ≤ 1 / 2`,
  distinct states, entropy gap `1`).
* `witness_alicki_fannes`: **Lemma 2** on the 2-qubit Bell state `maxEntangledState (Fin 2)` vs.
  the maximally mixed 2-qubit state (`condEntropy` `-1` vs. `+1`).
* `witness_multipartite_lemmas`: **Lemmas 3 and 4** on the 3-qubit GHZ state `|GHZ₃⟩` (`n = 3`,
  `q = 2`, `d = 3`, with auxiliary qubit `Z = Fin 2`).
* `witness_converse_catalytic`: **Theorem 5** (`thm_converse` and `thm_converse_zero_error`) on an
  explicit zero-error catalytic `EACQCode` over `QuantumChannel.id (Fin 2)` with all 8 registers
  of cardinality `≥ 2` (`|X| = 4`, all other 7 registers of cardinality `2`, `netQ = 1`).
* `witness_block_erasure_singleton`: **Theorem 8** (`thm_block_erasure` and `singleton_classical`)
  on an explicit 2-qubit classical repetition `EACQCode` over `blockErasureChannel 2 1 2` with all
  8 registers of cardinality `≥ 2`, attaining the classical Singleton bound `C = 1` with exact
  equality.
* `witness_iid_erasure_and_geometry`: **Theorems 6 and 7** and `extremePoints_erasureParamRegion`
  at `q = 2`, `δ = 1 / 3`, certifying `(1 / 3, 1 / 3, 1 / 6)` in the regularized, parameterized,
  and eliminated regions and verifying the two distinct extreme points `(2 / 3, 0, 0)` and
  `(0, 2 / 3, 1 / 3)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_02184

open Finset Cslib.Quantum Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Auxiliary instrument constructors for concrete codes -/

section ConcreteInstruments

/-- Deterministic isometric instrument: outputs classical outcome `k₀` with the isometric CP map
induced by an injection `f : ιA → ιB`, and `0` on all other outcomes `k ≠ k₀`. -/
private def detIsoInstrument {ιA ιB κ : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype κ] [DecidableEq κ]
    (f : ιA → ιB) (hf : Function.Injective f) (k₀ : κ) : QuantumInstrument ιA ιB κ :=
  let V : Matrix ιB ιA ℂ := Matrix.of fun b a => if b = f a then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (f a₁)]
    · by_cases h : a₁ = a₂
      · subst h; simp [V, conjTranspose_apply]
      · have hne : f a₁ ≠ f a₂ := fun heq => h (hf heq)
        simp [V, conjTranspose_apply, h, hne]
    · intro b _ hb; simp [V, conjTranspose_apply, hb]
    · simp
  let Φ : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ :=
    krausLinearMap (Finset.univ : Finset Unit) (fun _ => V)
  { branch := fun k => if k = k₀ then Φ else 0
    isCP := fun k => by
      by_cases hk : k = k₀
      · simp only [hk, ite_true]
        exact isCompletelyPositive_krausLinearMap _ _
      · simp only [hk, ite_false]
        intro α _ _ X _
        have h0 : tensorIdMap α (0 : Matrix ιA ιA ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) X = 0 := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp
        rw [h0]; exact Matrix.PosSemidef.zero
    sum_isTP := by
      have hsum : (∑ k : κ, if k = k₀ then Φ else 0) = Φ := by simp
      rw [hsum]
      exact isTracePreserving_krausLinearMap _ _ (by simpa using hV) }

private theorem detIsoInstrument_branch_apply {ιA ιB κ : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype κ] [DecidableEq κ]
    (f : ιA → ιB) (hf : Function.Injective f) (k₀ k : κ)
    (X : Matrix ιA ιA ℂ) (a₁ a₂ : ιA) :
    (detIsoInstrument f hf k₀).branch k X (f a₁) (f a₂) =
      if k = k₀ then X a₁ a₂ else 0 := by
  by_cases hk : k = k₀
  · subst hk
    simp only [detIsoInstrument, ite_true, krausLinearMap_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    rw [Matrix.mul_apply, Finset.sum_eq_single a₂]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
      · simp [conjTranspose_apply]
      · intro a _ ha
        have hne : f a₁ ≠ f a := fun h => ha (hf h).symm
        simp [hne]
      · simp
    · intro a _ ha
      have hne : f a₂ ≠ f a := fun h => ha (hf h).symm
      simp [conjTranspose_apply, hne]
    · simp
  · simp [detIsoInstrument, hk]

private theorem detIsoInstrument_branch_equiv {ιA ιB κ : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype κ] [DecidableEq κ]
    (e : ιA ≃ ιB) (k₀ k : κ) (X : Matrix ιA ιA ℂ) (b₁ b₂ : ιB) :
    (detIsoInstrument e e.injective k₀).branch k X b₁ b₂ =
      if k = k₀ then X (e.symm b₁) (e.symm b₂) else 0 := by
  have h := detIsoInstrument_branch_apply e e.injective k₀ k X (e.symm b₁) (e.symm b₂)
  simpa only [Equiv.apply_symm_apply] using h

private theorem detIsoInstrument_branch_apply_general {ιA ιB κ : Type*}
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype κ] [DecidableEq κ]
    (f : ιA → ιB) (hf : Function.Injective f) (k₀ k : κ)
    (X : Matrix ιA ιA ℂ) (b₁ b₂ : ιB) :
    (detIsoInstrument f hf k₀).branch k X b₁ b₂ =
      if k = k₀ then
        ∑ a₁ : ιA, ∑ a₂ : ιA,
          if b₁ = f a₁ ∧ b₂ = f a₂ then X a₁ a₂ else 0
      else 0 := by
  by_cases hk : k = k₀
  · subst hk
    simp only [detIsoInstrument, ite_true, krausLinearMap_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Matrix.mul_apply, conjTranspose_apply,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun a₁ _ => ?_
    by_cases h1 : b₁ = f a₁ <;> by_cases h2 : b₂ = f a₂ <;> simp [h1, h2]
  · simp [detIsoInstrument, hk]

/-- Erasure-reading decoding instrument on `ιB × (W × TB) → (X × TB')` with classical outcome
`M = (Fin 2 × V)` obtained by measuring `y : ιB` via `dec : ιB → Fin 2`, tagging with `v : V`,
and preserving `(W, TB) → (X, TB')` via `W = X`, `TB = TB'`. -/
private def measCopyDecoder {ιB X TB V : Type*}
    [Fintype ιB] [DecidableEq ιB] [Fintype X] [DecidableEq X]
    [Fintype TB] [DecidableEq TB] [Fintype V] [DecidableEq V]
    (dec : ιB → Fin 2) (v : V) :
    QuantumInstrument (ιB × (X × TB)) (X × TB) (Fin 2 × V) :=
  let K (y : ιB) : Matrix (X × TB) (ιB × (X × TB)) ℂ :=
    Matrix.of fun p q => if q.1 = y ∧ p = q.2 then 1 else 0
  let branchMap (m' : Fin 2 × V) :
      Matrix (ιB × (X × TB)) (ιB × (X × TB)) ℂ →ₗ[ℂ] Matrix (X × TB) (X × TB) ℂ :=
    if m'.2 = v then krausLinearMap (Finset.univ.filter fun y : ιB => dec y = m'.1) K else 0
  { branch := branchMap
    isCP := fun m' => by
      dsimp only [branchMap]
      by_cases hv : m'.2 = v
      · simp only [hv, ite_true]
        exact isCompletelyPositive_krausLinearMap _ _
      · simp only [hv, ite_false]
        intro α _ _ Y _
        have h0 : tensorIdMap α
            (0 : Matrix (ιB × (X × TB)) (ιB × (X × TB)) ℂ →ₗ[ℂ] Matrix (X × TB) (X × TB) ℂ) Y =
            0 := by
          ext ⟨_, _⟩ ⟨_, _⟩; simp
        rw [h0]; exact Matrix.PosSemidef.zero
    sum_isTP := by
      have hsum : (∑ m' : Fin 2 × V, branchMap m') = krausLinearMap Finset.univ K := by
        ext Y p₁ p₂
        rw [LinearMap.coe_sum, Finset.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type]
        have hinner (b : Fin 2) :
            ∑ v' : V, branchMap (b, v') Y p₁ p₂ =
              krausLinearMap (Finset.univ.filter fun y : ιB => dec y = b) K Y p₁ p₂ := by
          rw [Finset.sum_eq_single v]
          · simp [branchMap]
          · intro v' _ hv'; simp [branchMap, hv']
          · simp
        simp_rw [hinner, krausLinearMap_apply, Matrix.sum_apply]
        have hpart := (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ιB))
          (t := (Finset.univ : Finset (Fin 2))) (g := dec) (fun _ _ => Finset.mem_univ _)
          (fun y => (K y * Y * (K y)ᴴ) p₁ p₂)).symm
        exact hpart.symm
      rw [hsum]
      refine isTracePreserving_krausLinearMap Finset.univ K ?_
      ext ⟨y₁, p₁⟩ ⟨y₂, p₂⟩
      rw [Matrix.sum_apply, Matrix.one_apply, Finset.sum_eq_single y₁]
      · rw [Matrix.mul_apply, Finset.sum_eq_single p₁]
        · by_cases h : (y₁, p₁) = (y₂, p₂)
          · cases h; simp [K, conjTranspose_apply]
          · have hnot : ¬ (y₂ = y₁ ∧ p₁ = p₂) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2)
            simp [K, conjTranspose_apply, h, hnot]
        · intro q _ hq; simp [K, conjTranspose_apply, hq]
        · simp
      · intro y _ hy
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun q _ => by simp [K, conjTranspose_apply, Ne.symm hy]
      · simp }

private theorem measCopyDecoder_branch_apply {ιB X TB V : Type*}
    [Fintype ιB] [DecidableEq ιB] [Fintype X] [DecidableEq X]
    [Fintype TB] [DecidableEq TB] [Fintype V] [DecidableEq V]
    (dec : ιB → Fin 2) (v : V) (m' : Fin 2 × V)
    (Y : Matrix (ιB × (X × TB)) (ιB × (X × TB)) ℂ) (p₁ p₂ : X × TB) :
    (measCopyDecoder (X := X) (TB := TB) dec v).branch m' Y p₁ p₂ =
      if m'.2 = v then
        ∑ y ∈ Finset.univ.filter (fun y : ιB => dec y = m'.1), Y (y, p₁) (y, p₂)
      else 0 := by
  by_cases hv : m'.2 = v
  · simp only [measCopyDecoder, hv, ite_true, krausLinearMap_apply, Matrix.sum_apply]
    refine sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (y, p₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (y, p₁)]
      · simp [conjTranspose_apply]
      · intro q _ hq
        have hnot : ¬ (q.1 = y ∧ p₁ = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2.symm)
        simp [hnot]
      · simp
    · intro q _ hq
      have hnot : ¬ (q.1 = y ∧ p₂ = q.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2.symm)
      simp [conjTranspose_apply, hnot]
    · simp
  · simp [measCopyDecoder, hv]

end ConcreteInstruments

/-! ### Ground witnesses for Lemmas 1–4 and Theorems 5–8 -/

section GroundWitnesses

/-- **Ground witness for Lemma 1 (`lemma_fannes`)**: qubit `|0⟩⟨0|` vs. `maximallyMixed (Fin 2)`
are distinct density matrices with trace distance `≤ 1 / 2` and entropy gap `1`. -/
theorem witness_fannes :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let σ : Matrix (Fin 2) (Fin 2) ℂ := maximallyMixed (Fin 2)
    IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ ρ ≠ σ ∧
      traceDistance ρ σ ≤ 1 / 2 ∧
      |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| = 1 ∧
      |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| ≤
        (1 / 2 : ℝ) * Real.logb 2 (Fintype.card (Fin 2)) + binaryEntropy (1 / 2) := by
  intro ρ σ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_single (0 : Fin 2)
  have hσ : IsDensityMatrix σ := isDensityMatrix_maximallyMixed (Fin 2)
  have hne : ρ ≠ σ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [ρ, σ, maximallyMixed_apply, Matrix.single_apply, Fintype.card_fin, Nat.cast_ofNat,
      ite_true] at h00
    norm_num at h00
  have htd : traceDistance ρ σ ≤ 1 / 2 := by
    have hdiff : ρ - σ = ((1 / 2 : ℂ) • Matrix.single (0 : Fin 2) 0 (1 : ℂ)) +
        ((-1 / 2 : ℂ) • Matrix.single (1 : Fin 2) 1 (1 : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ, σ] <;> norm_num
    rw [traceDistance, hdiff]
    have htri := Matrix.traceNorm_add_le
      ((1 / 2 : ℂ) • Matrix.single (0 : Fin 2) 0 (1 : ℂ))
      ((-1 / 2 : ℂ) • Matrix.single (1 : Fin 2) 1 (1 : ℂ))
    have hnorm_single (i : Fin 2) : (Matrix.single i i (1 : ℂ)).traceNorm = 1 := by
      have hd := isDensityMatrix_single i
      rw [hd.posSemidef.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
      have htr := congrArg Complex.re hd.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [hd.trace_eq_one, Complex.one_re, Complex.re_sum] at htr
      rw [htr]
      refine sum_congr rfl fun k _ => ?_
      rw [abs_of_nonneg (hd.posSemidef.eigenvalues_nonneg k)]
      simp
    rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, hnorm_single 0, hnorm_single 1] at htri
    have hhalf1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hhalf2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf1, hhalf2] at htri
    linarith
  have hgap : |Cslib.Quantum.vonNeumannEntropy ρ - Cslib.Quantum.vonNeumannEntropy σ| = 1 := by
    have hSρ : Cslib.Quantum.vonNeumannEntropy ρ = 0 := vonNeumannEntropy_single (0 : Fin 2)
    have hSσ : Cslib.Quantum.vonNeumannEntropy σ = 1 := by
      simpa [σ] using vonNeumannEntropy_maximallyMixed_state (Fin 2)
    rw [hSρ, hSσ]; norm_num
  exact ⟨hρ, hσ, hne, htd, hgap, lemma_fannes hρ hσ htd (by norm_num)⟩

/-- **Ground witness for Lemma 2 (`lemma_alicki_fannes`)**: the 2-qubit Bell state `|Φ⁺⟩⟨Φ⁺|` vs.
`maximallyMixed (Fin 2) ⊗ₖ maximallyMixed (Fin 2)` are distinct bipartite states with conditional
entropies `-1` and `+1` respectively. -/
theorem witness_alicki_fannes :
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := maxEntangledState (Fin 2)
    let σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      maximallyMixed (Fin 2) ⊗ₖ maximallyMixed (Fin 2)
    IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ ρ ≠ σ ∧
      condEntropy ρ = -1 ∧ condEntropy σ = 1 ∧
      |condEntropy ρ - condEntropy σ| ≤
        2 * (1 : ℝ) * Real.logb 2 (Fintype.card (Fin 2)) + afwFunc 1 := by
  intro ρ σ
  have hρ : IsDensityMatrix ρ := isDensityMatrix_maxEntangledState (ι := Fin 2)
  have hσ : IsDensityMatrix σ :=
    EACQCode.isDensityMatrix_kronecker (isDensityMatrix_maximallyMixed (Fin 2))
      (isDensityMatrix_maximallyMixed (Fin 2))
  have hne : ρ ≠ σ := by
    intro h
    have h01 := congrFun (congrFun h (0, 0)) (1, 1)
    simp only [ρ, σ, maxEntangledState_apply, kroneckerMap_apply, maximallyMixed_apply,
      Fintype.card_fin] at h01
    norm_num at h01
  have htd1 : traceDistance ρ σ ≤ 1 := by
    rw [traceDistance]
    have htri : (ρ - σ).traceNorm ≤ ρ.traceNorm + σ.traceNorm := by
      rw [sub_eq_add_neg]
      have h1 := Matrix.traceNorm_add_le ρ (-σ)
      have hneg : (-σ).traceNorm = σ.traceNorm := by
        simp
      linarith
    have htr1 (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hA : IsDensityMatrix A) :
        A.traceNorm = 1 := by
      rw [hA.posSemidef.isHermitian.traceNorm_eq_sum_abs_eigenvalues]
      have htr := congrArg Complex.re hA.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [hA.trace_eq_one, Complex.one_re, Complex.re_sum] at htr
      rw [htr]
      refine sum_congr rfl fun k _ => ?_
      rw [abs_of_nonneg (hA.posSemidef.eigenvalues_nonneg k)]
      simp
    rw [htr1 ρ hρ, htr1 σ hσ] at htri
    linarith
  have hCρ : condEntropy ρ = -1 := by
    rw [condEntropy_eq_sub, vonNeumannEntropy_maxEntangledState,
      partialTraceLeft_maxEntangledState]
    have h1 : Cslib.Quantum.vonNeumannEntropy
        ((Fintype.card (Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      simpa using vonNeumannEntropy_maximallyMixed (ι := Fin 2)
    rw [h1]; norm_num
  have hCσ : condEntropy σ = 1 := by
    rw [condEntropy_eq_sub, vonNeumannEntropy_kronecker (isDensityMatrix_maximallyMixed (Fin 2))
        (isDensityMatrix_maximallyMixed (Fin 2)),
      EACQCode.partialTraceLeft_kronecker (isDensityMatrix_maximallyMixed (Fin 2))]
    have h1 : Cslib.Quantum.vonNeumannEntropy (maximallyMixed (Fin 2)) = 1 := by
      simpa using vonNeumannEntropy_maximallyMixed_state (Fin 2)
    rw [h1]; norm_num
  exact ⟨hρ, hσ, hne, hCρ, hCσ, lemma_alicki_fannes hρ hσ htd1⟩

/-- **Ground witness for Lemmas 3 and 4 (`lemma_average_entropies_plain`,
`lemma_average_entropies_cond`, `lemma_crazy_inequality`)**: 3-qubit GHZ state
`|GHZ₃⟩ = (1 / √2) (|000⟩ + |111⟩)` with `n = 3`, `q = 2`, `d = 3`, and auxiliary qubit
`Z = Fin 2`. -/
theorem witness_multipartite_lemmas :
    let ghz3 : EuclideanSpace ℂ (Fin 3 → Fin 2) :=
      WithLp.toLp 2 fun x =>
        if x = (fun _ => 0) ∨ x = (fun _ => 1) then ((Real.sqrt 2)⁻¹ : ℂ) else 0
    let ρ : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ := pureState ghz3
    let ρZ : Matrix ((Fin 3 → Fin 2) × Fin 2) ((Fin 3 → Fin 2) × Fin 2) ℂ :=
      ρ ⊗ₖ maximallyMixed (Fin 2)
    IsDensityMatrix ρ ∧ ρ (fun _ => 0) (fun _ => 1) = (2 : ℂ)⁻¹ ∧
      avgSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ 2 ≤
        avgSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ 1 ∧
      avgSubsetCondEntropy (A := fun _ : Fin 3 => Fin 2) ρZ 2 ≤
        avgSubsetCondEntropy (A := fun _ : Fin 3 => Fin 2) ρZ 1 ∧
      (let t := (expectedSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ (3 + 1 - 3) -
          expectedSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ (3 - 1)) /
          ((3 : ℝ) - 2 * (3 : ℕ) + 2);
        0 ≤ t ∧ t ≤ avgSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ (3 - 1) ∧
          avgSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ (3 - 1) ≤ Real.logb 2 2 ∧
          Cslib.Quantum.vonNeumannEntropy ρ ≤
            expectedSubsetEntropy (A := fun _ : Fin 3 => Fin 2) ρ (3 + 1 - 3) +
              ((3 - 1 : ℕ) : ℝ) * t) := by
  intro ghz3 ρ ρZ
  have h01 : (fun _ : Fin 3 => (0 : Fin 2)) ≠ (fun _ : Fin 3 => (1 : Fin 2)) := by
    intro h; have := congrFun h 0; exact absurd this (by decide)
  have hnorm : ‖ghz3‖ = 1 := by
    have hsq : ‖ghz3‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (x : Fin 3 → Fin 2) :
          ‖ghz3.ofLp x‖ ^ 2 = if x = (fun _ => 0) ∨ x = (fun _ => 1) then (2 : ℝ)⁻¹ else 0 := by
        by_cases hx : x = (fun _ => 0) ∨ x = (fun _ => 1)
        · simp only [ghz3, hx, ite_true, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · simp [ghz3, hx]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun x : Fin 3 → Fin 2 =>
          x = (fun _ => 0) ∨ x = (fun _ => 1)) = {(fun _ => 0), (fun _ => 1)} := by
        ext x; simp
      rw [hfilt, Finset.sum_pair h01]
      norm_num
    nlinarith [norm_nonneg ghz3]
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState hnorm
  have hρZ : IsDensityMatrix ρZ :=
    EACQCode.isDensityMatrix_kronecker hρ (isDensityMatrix_maximallyMixed (Fin 2))
  have hoff : ρ (fun _ => 0) (fun _ => 1) = (2 : ℂ)⁻¹ := by
    simp only [ρ, pureState_apply, ghz3, true_or, or_true, ite_true, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
  have hplain := lemma_average_entropies_plain (A := fun _ : Fin 3 => Fin 2) hρ
    (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
  have hcond := lemma_average_entropies_cond (A := fun _ : Fin 3 => Fin 2) (Z := Fin 2) hρZ
    (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) (by omega : 2 ≤ 3)
  have hcrazy := lemma_crazy_inequality (A := fun _ : Fin 3 => Fin 2) (q := 2) (d := 3)
    (fun _ => Fintype.card_fin 2) hρ (by omega) (by omega)
  exact ⟨hρ, hoff, hplain, hcond, hcrazy⟩

private def catalyticEncEquiv :
    ((Fin 2 × Fin 2) × Fin 2) ≃ (Fin 2 × (Fin 2 × Fin 2)) where
  toFun := fun ⟨⟨x₁, x₂⟩, ta⟩ => ⟨ta, ⟨x₁, x₂⟩⟩
  invFun := fun ⟨ta, ⟨x₁, x₂⟩⟩ => ⟨⟨x₁, x₂⟩, ta⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl

private def catalyticDecEquiv :
    (Fin 2 × (Fin 2 × Fin 2)) ≃ ((Fin 2 × Fin 2) × Fin 2) where
  toFun := fun ⟨b, ⟨w, tb⟩⟩ => ⟨⟨b, w⟩, tb⟩
  invFun := fun ⟨⟨b, w⟩, tb⟩ => ⟨b, ⟨w, tb⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl

/-- Explicit zero-error catalytic `EACQCode` over `QuantumChannel.id (Fin 2)` with ALL 8 registers
non-trivial (`X = Fin 2 × Fin 2` of dimension 4; all other 7 registers `Fin 2` of dimension 2),
sending 1 net qubit (`Q₂ = 2`, `Q₁ = 1`, `netQ = 1`), preserving 1 ebit catalytically
(`E₁ = E₂ = 1`, `netE = 0`), and `C₁ = C₂ = 1`, `netC = 0`. -/
def catalyticIdWitnessCode :
    EACQCode (M := Fin 2) (X := Fin 2 × Fin 2) (TA := Fin 2) (TB := Fin 2)
      (TA' := Fin 2) (TB' := Fin 2) (V := Fin 2) (W := Fin 2) (QuantumChannel.id (Fin 2)) where
  phiInit := maxEntangled (Fin 2)
  phiInit_norm := norm_maxEntangled (ι := Fin 2)
  phiFinal := maxEntangled (Fin 2)
  phiFinal_norm := norm_maxEntangled (ι := Fin 2)
  encode m := detIsoInstrument catalyticEncEquiv catalyticEncEquiv.injective m
  decode v := detIsoInstrument catalyticDecEquiv catalyticDecEquiv.injective v

/-- **Ground witness for Theorem 5 (`thm_converse` and `thm_converse_zero_error`)**:
`catalyticIdWitnessCode` has `HasError 0`, `netQ = 1`, `netC = 0`, `netE = 0`, and all 8 registers
have cardinality `≥ 2`. -/
theorem witness_converse_catalytic :
    catalyticIdWitnessCode.HasError 0 ∧
      catalyticIdWitnessCode.netC = 0 ∧
      catalyticIdWitnessCode.netQ = 1 ∧
      catalyticIdWitnessCode.netE = 0 ∧
      (0, (1 : ℝ), 0) ∈ oneShotRateRegion (QuantumChannel.id (Fin 2)) := by
  have hGamma : catalyticIdWitnessCode.GammaBar = catalyticIdWitnessCode.GammaBarIdeal := by
    ext ⟨⟨m₁, m'₁⟩, ⟨⟨r₁, x'₁⟩, ⟨ta'₁, tb'₁⟩⟩⟩ ⟨⟨m₂, m'₂⟩, ⟨⟨r₂, x'₂⟩, ⟨ta'₂, tb'₂⟩⟩⟩
    rw [catalyticIdWitnessCode.GammaBar_apply]
    simp only [EACQCode.GammaBarIdeal_eq_kronecker, kroneckerMap_apply, classicalCorrState_apply]
    by_cases hm : m₁ = m₂ ∧ m'₁ = m'₂
    · obtain ⟨rfl, rfl⟩ := hm
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single m₁]
      · simp only [catalyticIdWitnessCode, detIsoInstrument_branch_equiv, ite_true,
          QuantumChannel.id_apply, Matrix.of_apply, catalyticDecEquiv, catalyticEncEquiv,
          Equiv.coe_fn_symm_mk]
        by_cases hmm : m₁ = m'₁
        · subst hmm
          simp only [ite_true, and_self, Complex.ofReal_natCast]
        · simp [hmm, Ne.symm hmm]
      · intro v _ hv
        have hzero : (Matrix.of fun p₁ p₂ : Fin 2 × (Fin 2 × Fin 2) =>
            QuantumChannel.id (Fin 2)
              (Matrix.of fun a₁ a₂ : Fin 2 =>
                (catalyticIdWitnessCode.encode m₁).branch v
                  (Matrix.of fun q₁ q₂ : (Fin 2 × Fin 2) × Fin 2 =>
                    maxEntangledState (Fin 2 × Fin 2) (r₁, q₁.1) (r₂, q₂.1) *
                      pureState catalyticIdWitnessCode.phiInit (q₁.2, p₁.2.2) (q₂.2, p₂.2.2))
                  (ta'₁, (a₁, p₁.2.1)) (ta'₂, (a₂, p₂.2.1))) p₁.1 p₂.1) = 0 := by
          ext ⟨a₁, ⟨w₁, tb₁⟩⟩ ⟨a₂, ⟨w₂, tb₂⟩⟩
          simp [catalyticIdWitnessCode, detIsoInstrument_branch_equiv, hv]
        rw [hzero, map_zero, Matrix.zero_apply]
      · simp
    · simp only [hm, ite_false]
      have hnot : ¬ (m₁ = m₂ ∧ m₁ = m'₁ ∧ m₁ = m'₂) := fun ⟨h1, h2, h3⟩ =>
        hm ⟨h1, h2.symm.trans h3⟩
      simp [hnot]
  have h0 : catalyticIdWitnessCode.HasError 0 := by
    rw [EACQCode.hasError_iff_traceDistance, hGamma, traceDistance_self]
  have hC : catalyticIdWitnessCode.netC = 0 := by
    simp [EACQCode.netC_eq_sub, EACQCode.C2_eq_logb, EACQCode.C1_eq_logb]
  have hQ : catalyticIdWitnessCode.netQ = 1 := by
    simp only [EACQCode.netQ_eq_sub, EACQCode.Q2_eq_logb, EACQCode.Q1_eq_logb, Fintype.card_prod,
      Fintype.card_fin]
    have h4 : Real.logb 2 ((2 * 2 : ℕ) : ℝ) = 2 := by
      have : ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [h4, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hE : catalyticIdWitnessCode.netE = 0 := by
    simp [EACQCode.netE_eq_sub, EACQCode.E1_eq_entropy, EACQCode.E2_eq_entropy,
      catalyticIdWitnessCode]
  have hmem := thm_converse_zero_error catalyticIdWitnessCode h0
  rw [hC, hQ, hE] at hmem
  exact ⟨h0, hC, hQ, hE, hmem⟩

/-- Helper decoder function extracting the surviving bit from a 1-erasure output on `Fin 2`. -/
private def rep2DecBit (y : Fin 2 → Option (Fin 2)) : Fin 2 :=
  match y 0, y 1 with
  | some b, _ => b
  | none, some b => b
  | none, none => 0

/-- Explicit 2-qubit classical repetition `EACQCode` over `blockErasureChannel 2 1 2` (`q = 2`,
`d = 2`, `n = 2`) with ALL 8 registers of cardinality `≥ 2` (`M = Fin 2 × Fin 2`, all other 7
registers `Fin 2`), achieving `HasError 0`, `netC = 1`, `netQ = 0`, `netE = 0` — attaining the
classical Singleton bound `C = (n - d + 1) log₂ q = 1` with exact equality! -/
def blockErasureRepCode :
    EACQCode (M := Fin 2 × Fin 2) (X := Fin 2) (TA := Fin 2) (TB := Fin 2)
      (TA' := Fin 2) (TB' := Fin 2) (V := Fin 2) (W := Fin 2)
      (blockErasureChannel 2 1 2 (by omega)) where
  phiInit := maxEntangled (Fin 2)
  phiInit_norm := norm_maxEntangled (ι := Fin 2)
  phiFinal := maxEntangled (Fin 2)
  phiFinal_norm := norm_maxEntangled (ι := Fin 2)
  encode m := detIsoInstrument
    (fun p : Fin 2 × Fin 2 => (p.2, (fun _ : Fin 2 => m.1, p.1)))
    (fun ⟨_, _⟩ ⟨_, _⟩ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.1)
    m.2
  decode v := measCopyDecoder rep2DecBit v

/-- **Ground witness for Theorem 8 (`thm_block_erasure` and `singleton_classical`)**:
`blockErasureRepCode` has `HasError 0`, `netC = 1`, `netQ = 0`, `netE = 0`, and attains
`singleton_classical` (`C ≤ (2 - 2 + 1) * log₂ 2 = 1`) with exact equality. -/
theorem witness_block_erasure_singleton :
    blockErasureRepCode.HasError 0 ∧
      blockErasureRepCode.netC = 1 ∧
      blockErasureRepCode.netQ = 0 ∧
      blockErasureRepCode.netE = 0 ∧
      blockErasureRepCode.netC ≤ ((2 : ℝ) - 2 + 1) * Real.logb 2 2 ∧
      blockErasureRepCode.netC = ((2 : ℝ) - 2 + 1) * Real.logb 2 2 := by
  -- Evaluate `blockErasureChannel 2 1 2` on `|b, b⟩⟨b, b|` at diagonal output `(y, y)`.
  have hrep_diag (b : Fin 2) (y : Fin 2 → Option (Fin 2)) :
      blockErasureChannel 2 1 2 (by omega)
          (Matrix.single (fun _ : Fin 2 => b) (fun _ : Fin 2 => b) (1 : ℂ)) y y =
        if y = (fun j : Fin 2 => if j = 0 then none else some b) ∨
            y = (fun j : Fin 2 => if j = 1 then none else some b) then
          (2 : ℂ)⁻¹
        else 0 := by
    rw [blockErasureChannel_apply, Matrix.sum_apply]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{(0 : Fin 2)}, {(1 : Fin 2)}} := by
      decide
    rw [hpow, Finset.sum_pair (by decide : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1})]
    have hch : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
    rw [hch]
    have hJ (j₀ : Fin 2) :
        eraseSubsetChannel 2 2 {j₀}
            (Matrix.single (fun _ : Fin 2 => b) (fun _ : Fin 2 => b) (1 : ℂ)) y y =
          if y = (fun j : Fin 2 => if j = j₀ then none else some b) then 1 else 0 := by
      by_cases hy : y = (fun j : Fin 2 => if j = j₀ then none else some b)
      · subst hy
        simp only [ite_true]
        have her : erasedSet (fun j : Fin 2 => if j = j₀ then none else some b) = {j₀} := by
          ext j; by_cases hj : j = j₀ <;> simp [mem_erasedSet, hj]
        change eraseSubsetChannel 2 2 {j₀} _ _ _ = 1
        rw [eraseSubsetChannel_apply_of_erasedSet_eq {j₀} _ her her]
        rw [Finset.sum_eq_single (fun _ : {j : Fin 2 // j ∈ ({j₀} : Finset (Fin 2))} => b)]
        · simp
        · intro z _ hz
          have hne : (fun j : Fin 2 =>
              if hj : j ∈ ({j₀} : Finset (Fin 2)) then z ⟨j, hj⟩
              else (if j = j₀ then (none : Option (Fin 2)) else some b).get (by
                simp only [Finset.mem_singleton] at hj; simp [hj])) ≠ (fun _ : Fin 2 => b) := by
            intro heq
            apply hz; funext ⟨j, hj⟩
            have hj' : j = j₀ := Finset.mem_singleton.mp hj
            subst hj'
            have := congrFun heq j
            simpa using this
          rw [Matrix.single_apply, ite_eq_right (fun h => hne h.1.symm)]
        · simp
      · simp only [hy, ite_false]
        by_cases her : erasedSet y = {j₀}
        · change eraseSubsetChannel 2 2 {j₀} _ _ _ = 0
          rw [eraseSubsetChannel_apply_of_erasedSet_eq {j₀} _ her her]
          refine Finset.sum_eq_zero fun z _ => ?_
          have hne : (fun j : Fin 2 =>
              if hj : j ∈ ({j₀} : Finset (Fin 2)) then z ⟨j, hj⟩
              else (y j).get (Option.isSome_iff_ne_none.mpr (by
                have : j ∉ erasedSet y := her ▸ hj
                simpa [mem_erasedSet] using this))) ≠ (fun _ : Fin 2 => b) := by
            intro heq
            apply hy; funext j
            by_cases hj : j = j₀
            · subst hj
              have hmem : j ∈ erasedSet y := her ▸ Finset.mem_singleton_self j
              simpa [mem_erasedSet] using hmem
            · simp only [hj, ite_false]
              have hval := congrFun heq j
              have hnot : j ∉ ({j₀} : Finset (Fin 2)) := by simp [hj]
              simp only [hnot, ↓reduceDIte] at hval
              have hsome : (y j).isSome := Option.isSome_iff_ne_none.mpr (by
                have : j ∉ erasedSet y := her ▸ hnot
                simpa [mem_erasedSet] using this)
              rw [← Option.some_get hsome, hval]
          rw [Matrix.single_apply, ite_eq_right (fun h => hne h.1.symm)]
        · exact eraseSubsetChannel_apply_eq_zero_of_ne {j₀} _ (Or.inl her)
    rw [Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.real_smul, hJ 0, hJ 1]
    have hy01 : (fun j : Fin 2 => if j = 0 then (none : Option (Fin 2)) else some b) ≠
        (fun j : Fin 2 => if j = 1 then none else some b) := by
      intro h; have := congrFun h 0; simp at this
    by_cases h0 : y = (fun j : Fin 2 => if j = 0 then none else some b)
    · subst h0; simp [hy01]
    · by_cases h1 : y = (fun j : Fin 2 => if j = 1 then none else some b)
      · subst h1; simp [h0]
      · simp [h0, h1]
  have hGamma : blockErasureRepCode.GammaBar = blockErasureRepCode.GammaBarIdeal := by
    ext ⟨⟨m₁, m'₁⟩, ⟨⟨r₁, x'₁⟩, ⟨ta'₁, tb'₁⟩⟩⟩ ⟨⟨m₂, m'₂⟩, ⟨⟨r₂, x'₂⟩, ⟨ta'₂, tb'₂⟩⟩⟩
    rw [blockErasureRepCode.GammaBar_apply]
    simp only [EACQCode.GammaBarIdeal_eq_kronecker, kroneckerMap_apply, classicalCorrState_apply]
    by_cases hm : m₁ = m₂ ∧ m'₁ = m'₂
    · obtain ⟨rfl, rfl⟩ := hm
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single m₁.2]
      · simp only [blockErasureRepCode, measCopyDecoder_branch_apply, Matrix.of_apply]
        by_cases hv : m'₁.2 = m₁.2
        · simp only [hv, ite_true]
          have hinj : Function.Injective
              (fun p : Fin 2 × Fin 2 => (p.2, (fun _ : Fin 2 => m₁.1, p.1))) := by
            rintro ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2.2 h.1
          have hmat :
              (Matrix.of fun a₁ a₂ : Fin 2 → Fin 2 =>
                (detIsoInstrument
                  (fun p : Fin 2 × Fin 2 => (p.2, (fun _ : Fin 2 => m₁.1, p.1))) hinj m₁.2).branch
                    m₁.2
                  (Matrix.of fun q₁ q₂ : Fin 2 × Fin 2 =>
                    maxEntangledState (Fin 2) (r₁, q₁.1) (r₂, q₂.1) *
                      pureState (maxEntangled (Fin 2)) (q₁.2, tb'₁) (q₂.2, tb'₂))
                  (ta'₁, (a₁, x'₁)) (ta'₂, (a₂, x'₂))) =
              (maxEntangledState (Fin 2) (r₁, x'₁) (r₂, x'₂) *
                  pureState (maxEntangled (Fin 2)) (ta'₁, tb'₁) (ta'₂, tb'₂)) •
                Matrix.single (fun _ : Fin 2 => m₁.1) (fun _ : Fin 2 => m₁.1) (1 : ℂ) := by
            ext a₁ a₂
            rw [Matrix.of_apply, detIsoInstrument_branch_apply_general]
            simp only [ite_true, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
              mul_one, mul_zero]
            by_cases ha : (fun _ : Fin 2 => m₁.1) = a₁ ∧ (fun _ : Fin 2 => m₁.1) = a₂
            · obtain ⟨rfl, rfl⟩ := ha
              simp only [and_self, ite_true]
              rw [Finset.sum_eq_single (x'₁, ta'₁)]
              · rw [Finset.sum_eq_single (x'₂, ta'₂)]
                · simp
                · intro q _ hq
                  rw [ite_eq_right]
                  rintro ⟨_, h⟩
                  simp only [Prod.mk.injEq] at h
                  exact hq (Prod.ext h.2.2.symm h.1.symm)
                · simp
              · intro q _ hq
                refine Finset.sum_eq_zero fun q₂ _ => ?_
                rw [ite_eq_right]
                rintro ⟨h, _⟩
                simp only [Prod.mk.injEq] at h
                exact hq (Prod.ext h.2.2.symm h.1.symm)
              · simp
            · simp only [ha, ite_false]
              refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
              rw [ite_eq_right]
              rintro ⟨hL, hR⟩
              simp only [Prod.mk.injEq] at hL hR
              exact ha ⟨hL.2.1.symm, hR.2.1.symm⟩
          simp_rw [hmat, map_smul, Matrix.smul_apply, smul_eq_mul, hrep_diag, ← Finset.mul_sum]
          let yA : Fin 2 → Option (Fin 2) := fun j => if j = 0 then none else some m₁.1
          let yB : Fin 2 → Option (Fin 2) := fun j => if j = 1 then none else some m₁.1
          have hyAB : yA ≠ yB := by
            intro h; have := congrFun h 0; simp [yA, yB] at this
          have hdecA : rep2DecBit yA = m₁.1 := by simp [rep2DecBit, yA]
          have hdecB : rep2DecBit yB = m₁.1 := by simp [rep2DecBit, yB]
          by_cases hm1 : m'₁.1 = m₁.1
          · have hmeq : m₁ = m'₁ := Prod.ext hm1.symm hv.symm
            have hsum : ∑ y ∈ Finset.univ.filter (fun y => rep2DecBit y = m'₁.1),
                (if y = yA ∨ y = yB then (2 : ℂ)⁻¹ else 0) = 1 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              have hf : (Finset.univ.filter (fun y => rep2DecBit y = m'₁.1)).filter
                  (fun y => y = yA ∨ y = yB) = {yA, yB} := by
                ext y
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton]
                constructor
                · exact fun h => h.2
                · rintro (rfl | rfl)
                  · exact ⟨hdecA.trans hm1.symm, Or.inl rfl⟩
                  · exact ⟨hdecB.trans hm1.symm, Or.inr rfl⟩
              rw [hf, Finset.sum_pair hyAB]
              norm_num
            rw [hsum, mul_one]
            simp [hmeq]
          · have hmeq : m₁ ≠ m'₁ := fun h => hm1 (congrArg Prod.fst h.symm)
            have hsum : ∑ y ∈ Finset.univ.filter (fun y => rep2DecBit y = m'₁.1),
                (if y = yA ∨ y = yB then (2 : ℂ)⁻¹ else 0) = 0 := by
              refine Finset.sum_eq_zero fun y hy => ?_
              have hdy : rep2DecBit y = m'₁.1 := (Finset.mem_filter.mp hy).2
              have hneA : y ≠ yA := fun h => hm1 (hdy.symm.trans (h ▸ hdecA))
              have hneB : y ≠ yB := fun h => hm1 (hdy.symm.trans (h ▸ hdecB))
              simp [hneA, hneB]
            rw [hsum, mul_zero, mul_zero]
            simp [hmeq]
        · have hmeq : m₁ ≠ m'₁ := fun h => hv (congrArg Prod.snd h.symm)
          simp [hv, hmeq]
      · intro v _ hv
        have hzero : (Matrix.of fun p₁ p₂ : (Fin 2 → Option (Fin 2)) × (Fin 2 × Fin 2) =>
            blockErasureChannel 2 1 2 (by omega)
              (Matrix.of fun a₁ a₂ : Fin 2 → Fin 2 =>
                (blockErasureRepCode.encode m₁).branch v
                  (Matrix.of fun q₁ q₂ : Fin 2 × Fin 2 =>
                    maxEntangledState (Fin 2) (r₁, q₁.1) (r₂, q₂.1) *
                      pureState blockErasureRepCode.phiInit (q₁.2, p₁.2.2) (q₂.2, p₂.2.2))
                  (ta'₁, (a₁, p₁.2.1)) (ta'₂, (a₂, p₂.2.1))) p₁.1 p₂.1) = 0 := by
          ext ⟨y₁, ⟨w₁, tb₁⟩⟩ ⟨y₂, ⟨w₂, tb₂⟩⟩
          have hz : (Matrix.of fun a₁ a₂ : Fin 2 → Fin 2 =>
              (blockErasureRepCode.encode m₁).branch v
                (Matrix.of fun q₁ q₂ : Fin 2 × Fin 2 =>
                  maxEntangledState (Fin 2) (r₁, q₁.1) (r₂, q₂.1) *
                    pureState blockErasureRepCode.phiInit (q₁.2, tb₁) (q₂.2, tb₂))
                (ta'₁, (a₁, w₁)) (ta'₂, (a₂, w₂))) = 0 := by
            ext a₁ a₂; simp [blockErasureRepCode, detIsoInstrument, hv]
          simp only [Matrix.of_apply, Matrix.zero_apply]
          rw [hz, map_zero, Matrix.zero_apply]
        rw [hzero, map_zero, Matrix.zero_apply]
      · simp
    · simp only [hm, ite_false]
      have hnot : ¬ (m₁ = m₂ ∧ m₁ = m'₁ ∧ m₁ = m'₂) := fun ⟨h1, h2, h3⟩ =>
        hm ⟨h1, h2.symm.trans h3⟩
      simp [hnot]
  have h0 : blockErasureRepCode.HasError 0 := by
    rw [EACQCode.hasError_iff_traceDistance, hGamma, traceDistance_self]
  have hC : blockErasureRepCode.netC = 1 := by
    simp only [EACQCode.netC_eq_sub, EACQCode.C2_eq_logb, EACQCode.C1_eq_logb, Fintype.card_prod,
      Fintype.card_fin]
    have h4 : Real.logb 2 ((2 * 2 : ℕ) : ℝ) = 2 := by
      have : ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    rw [h4, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hQ : blockErasureRepCode.netQ = 0 := by
    simp [EACQCode.netQ_eq_sub, EACQCode.Q2_eq_logb, EACQCode.Q1_eq_logb]
  have hE : blockErasureRepCode.netE = 0 := by
    simp [EACQCode.netE_eq_sub, EACQCode.E1_eq_entropy, EACQCode.E2_eq_entropy,
      blockErasureRepCode]
  have hbound := singleton_classical (q := 2) (d := 2) (n := 2) (by omega) (by omega) (by omega)
    blockErasureRepCode h0 hQ hE
  have htight : blockErasureRepCode.netC = ((2 : ℝ) - 2 + 1) * Real.logb 2 2 := by
    rw [hC, Real.logb_self_eq_one (by norm_num)]; norm_num
  exact ⟨h0, hC, hQ, hE, hbound, htight⟩

/-- **Ground witness for Theorems 6 & 7 and extreme-point geometry (`thm_iid_erasure`,
`thm_iid_erasure_eliminated`, `extremePoints_erasureParamRegion`)**: at `q = 2` and `δ = 1 / 3`,
the non-trivial point `(1 / 3, 1 / 3, 1 / 6)` belongs to the regularized, parameterized, and
eliminated rate regions, and the two extreme points `(2 / 3, 0, 0)` and `(0, 2 / 3, 1 / 3)` are
distinct. -/
theorem witness_iid_erasure_and_geometry :
    let hδ0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
    let hδ1 : (1 / 3 : ℝ) ≤ 1 := by norm_num
    ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 6 : ℝ)) ∈
        regularizedErasureRateRegion 2 (1 / 3) hδ0 hδ1 ∧
      ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 6 : ℝ)) ∈ erasureEliminatedRegion 2 (1 / 3) ∧
      Set.extremePoints ℝ (erasureParamRegion 2 (1 / 3)) =
        {((2 / 3 : ℝ), (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ))} ∧
      ((2 / 3 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ)) := by
  intro hδ0 hδ1
  have hlog2 : Real.logb 2 (2 : ℕ) = 1 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  have hmem_param : ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 6 : ℝ)) ∈ erasureParamRegion 2 (1 / 3) := by
    refine ⟨1 / 2, by norm_num, by rw [hlog2]; norm_num, ?_, ?_, ?_⟩
    · rw [hlog2]; norm_num
    · norm_num
    · rw [hlog2]; norm_num
  have hmem_reg : ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 6 : ℝ)) ∈
      regularizedErasureRateRegion 2 (1 / 3) hδ0 hδ1 := by
    rw [thm_iid_erasure (by omega) hδ0 hδ1]
    exact hmem_param
  have hmem_elim : ((1 / 3 : ℝ), (1 / 3 : ℝ), (1 / 6 : ℝ)) ∈ erasureEliminatedRegion 2 (1 / 3) := by
    rw [← thm_iid_erasure_eliminated (by omega) hδ0 (by norm_num : (1 / 3 : ℝ) < 1)]
    exact hmem_param
  have hext : Set.extremePoints ℝ (erasureParamRegion 2 (1 / 3)) =
      {((2 / 3 : ℝ), (0 : ℝ), (0 : ℝ)), ((0 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ))} := by
    rw [extremePoints_erasureParamRegion (by omega : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1), erasureApex_zero, erasureApex_logb, hlog2]
    ext ⟨a, b, c⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    norm_num
  have hne : ((2 / 3 : ℝ), (0 : ℝ), (0 : ℝ)) ≠ ((0 : ℝ), (2 / 3 : ℝ), (1 / 3 : ℝ)) := by
    intro h
    have := congrArg Prod.fst h
    norm_num at this
  exact ⟨hmem_reg, hmem_elim, hext, hne⟩

end GroundWitnesses

end Papers.arxiv_2202_02184
