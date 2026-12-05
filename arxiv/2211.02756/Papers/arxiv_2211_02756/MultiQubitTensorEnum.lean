module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.MultiQubitEncoding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Tensor Enumerators, Proposition 5.8, and `[[4, 2, 2]]` Witness

Formalizes Proposition 5.8 (`enumerators_journal.tex`, lines 657–663) relating scalar enumerators
of a `[[n, k]]` stabilizer code to tensor enumerators on `logicalLegs σ σ_L`, together with an
unconditional `k = 2` non-vacuity witness (`stabilizer422_multiEnc_hyps`) for the `[[4, 2, 2]]`
Bacon–Shor code under standard Lean axioms.

## Formalization notes

* Proposition 5.8 (`enumerators_journal.tex`, lines 657–663) states
  `A(C) = 4^k · A^{(L)}(I, I; |T_C⟩⟨T_C|)` and
  `B(C) = 2^k · ∑_P A^{(L)}(P, P; |T_C⟩⟨T_C|)`. Because `|T_C⟩⟨T_C| = 2^k · Π_T`, both hold
  on the trace-1 projector `Π_T`, while on `|T_C⟩⟨T_C|` the `A` factor is `1` and the `B` factor
  is `2^k`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode
open Matrix (unitaryGroup pauliGroup pauliSymplecticRepr pauliHermOp)

/-! ### 1. Proposition 5.8 (`enumerators_journal.tex`, lines 657–663) on `logicalLegs σ σ_L` -/

section Prop58

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := Equiv.sum_comp e fun x ↦ M x x

variable {σ σ_L : Type*} [Fintype σ] [DecidableEq σ] [Fintype σ_L] [DecidableEq σ_L]

private def physLegEquiv : σ ≃ {s : σ ⊕ σ_L // s ∉ logicalLegs σ σ_L} where
  toFun x := ⟨Sum.inl x, not_inl_mem_logicalLegs x⟩
  invFun s := match hs : s.1 with
    | Sum.inl x => x | Sum.inr j => absurd (inr_mem_logicalLegs (σ := σ) j) (hs ▸ s.2)
  left_inv _ := rfl
  right_inv s := by rcases s with ⟨_ | _, h⟩ <;> [rfl; exact absurd (inr_mem_logicalLegs _) h]

omit [Fintype σ] in
private lemma pauliIdxEquiv_legsInsert_logicalLegs (e : logicalLegs σ σ_L → Fin 2 × Fin 2)
    (f : {s : σ ⊕ σ_L // s ∉ logicalLegs σ σ_L} → Fin 2 × Fin 2) :
    let ab := pauliIdxEquiv σ (f ∘ physLegEquiv)
    pauliIdxEquiv (σ ⊕ σ_L) (legsInsert (logicalLegs σ σ_L) e f) =
      (Sum.elim ab.1 fun j ↦ finTwoEquivZModTwo (e (logicalLegEquiv σ σ_L j)).1,
       Sum.elim ab.2 fun j ↦ finTwoEquivZModTwo (e (logicalLegEquiv σ σ_L j)).2) :=
  let hl (j : σ_L) (h : Sum.inr j ∈ logicalLegs σ σ_L) :
      (⟨Sum.inr j, h⟩ : logicalLegs σ σ_L) = logicalLegEquiv σ σ_L j :=
    Subtype.ext (coe_logicalLegEquiv (σ := σ) j).symm
  Prod.ext (funext fun | Sum.inl _ => by simp [physLegEquiv]
                       | Sum.inr j => by simp [hl j])
    (funext fun | Sum.inl _ => by simp [physLegEquiv]
                | Sum.inr j => by simp [hl j])

private lemma opWeight_eq_pauliSymplecticWeight_physLegEquiv
    (f : {s : σ ⊕ σ_L // s ∉ logicalLegs σ σ_L} → Fin 2 × Fin 2) :
    opWeight ((0 : Fin 2), (0 : Fin 2)) f = pauliSymplecticWeight
      (pauliIdxEquiv σ (f ∘ physLegEquiv)).1
      (pauliIdxEquiv σ (f ∘ physLegEquiv)).2 := by
  rw [← opWeight_pauliIdxEquiv (f ∘ physLegEquiv), opWeight_def, opWeight_def,
    opSupport_def, opSupport_def]
  exact (Finset.card_bij (fun x _ ↦ physLegEquiv x)
    (fun x hx ↦ by simpa using hx) (fun _ _ _ _ h ↦ physLegEquiv.injective h)
    fun s hs ↦ ⟨physLegEquiv.symm s, by simpa using hs,
      physLegEquiv.apply_symm_apply s⟩).symm

/-- **Proposition 5.8 (off-diagonal vanishing on `Π_T`, lines 657–663)**: on
`L := logicalLegs σ σ_L`, every off-diagonal entry (`e ≠ e'`) of `tensorEnumA` and `tensorEnumB`
for `stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)` vanishes. -/
theorem tensorEnum_encodingStabilizerK_offdiag {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    {e e' : logicalLegs σ σ_L → Fin 2 × Fin 2} (hne : e ≠ e') :
    tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) e e' = 0 ∧
    tensorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) e e' = 0 := by
  have hT := isStabilizerSubgroup_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
    hZZ_diff hXZ_diff
  refine ⟨by_contra fun hnz ↦ ?_, by_contra fun hnz ↦ ?_⟩
  · obtain ⟨f, hf1, hf2⟩ :=
      (tensorEnumA_stabilizerProjFin2_ne_zero_iff hT (logicalLegs σ σ_L) e e').mp hnz
    rw [pauliIdxEquiv_legsInsert_logicalLegs e f,
      isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
        hZZ_diff hXZ_diff] at hf1
    rw [pauliIdxEquiv_legsInsert_logicalLegs e' f,
      isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
        hZZ_diff hXZ_diff] at hf2
    exact Finset.disjoint_left.mp (multiLogicalCosetSympFinset_disjoint hS hXm hZm hXh hZh hXc hZc
      hXZ_same hXX_diff hZZ_diff hXZ_diff hne) hf1 hf2
  · obtain ⟨_, hmem⟩ :=
      (tensorEnumB_stabilizerProjFin2_ne_zero_iff hT (logicalLegs σ σ_L) e e').mp hnz
    let pSum : logicalLegs σ σ_L → Fin 2 × Fin 2 := fun s ↦
      (finTwoEquivZModTwo.symm (finTwoEquivZModTwo (e s).1 + finTwoEquivZModTwo (e' s).1),
       finTwoEquivZModTwo.symm (finTwoEquivZModTwo (e s).2 + finTwoEquivZModTwo (e' s).2))
    have hmem' : isSignedPauliMem (encodingStabilizerK S Xbar Zbar)
        (Sum.elim (0 : σ → ZMod 2) fun j ↦ finTwoEquivZModTwo (pSum (logicalLegEquiv σ σ_L j)).1)
        (Sum.elim (0 : σ → ZMod 2) fun j ↦
          finTwoEquivZModTwo (pSum (logicalLegEquiv σ σ_L j)).2) := by
      have hl (l : σ_L) (h : Sum.inr l ∈ logicalLegs σ σ_L) :
          (⟨Sum.inr l, h⟩ : logicalLegs σ σ_L) = logicalLegEquiv σ σ_L l :=
        Subtype.ext (coe_logicalLegEquiv l).symm
      have ha : (fun s ↦ if h : s ∈ logicalLegs σ σ_L then
          finTwoEquivZModTwo (e ⟨s, h⟩).1 + finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0) =
          Sum.elim (0 : σ → ZMod 2) fun j ↦
            finTwoEquivZModTwo (pSum (logicalLegEquiv σ σ_L j)).1 :=
        funext fun | Sum.inl _ => by simp | Sum.inr l => by simp [pSum, hl l]
      have hb : (fun s ↦ if h : s ∈ logicalLegs σ σ_L then
          finTwoEquivZModTwo (e ⟨s, h⟩).2 + finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0) =
          Sum.elim (0 : σ → ZMod 2) fun j ↦
            finTwoEquivZModTwo (pSum (logicalLegEquiv σ σ_L j)).2 :=
        funext fun | Sum.inl _ => by simp | Sum.inr l => by simp [pSum, hl l]
      rwa [← ha, ← hb]
    rw [isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff pSum 0 0] at hmem'
    refine hne <| funext fun s ↦ ?_
    have hp := symplecticPairing_multiCoset hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff hmem' s
    simp only [pSum, symplecticPairing_zero_left] at hp
    exact Prod.ext (finTwoEquivZModTwo.injective (CharTwo.add_eq_zero.mp hp.1.symm))
      (finTwoEquivZModTwo.injective (CharTwo.add_eq_zero.mp hp.2.symm))

private lemma tensorEnumA_smul_left_right {ι₀ α ι : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (J : Finset ι₀) (c : ℂ) (M : Matrix (ι₀ → α) (ι₀ → α) ℂ) (e e' : J → ι) :
    tensorEnumA op idIdx J (c • M) (c • M) e e' =
      (c * c) • tensorEnumA op idIdx J M M e e' := by
  rw [tensorEnumA_apply, tensorEnumA_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]
  ring

private lemma tensorEnumB_smul_left_right {ι₀ α ι : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (J : Finset ι₀) (c : ℂ) (M : Matrix (ι₀ → α) (ι₀ → α) ℂ) (e e' : J → ι) :
    tensorEnumB op idIdx J (c • M) (c • M) e e' =
      (c * c) • tensorEnumB op idIdx J M M e e' := by
  rw [tensorEnumB_apply, tensorEnumB_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, map_mul,
    Polynomial.smul_eq_C_mul]; ring

/-- **Proposition 5.8 (off-diagonal vanishing on `|T_C⟩⟨T_C|`, lines 657–663)**: on
`logicalLegs σ σ_L`, all off-diagonal entries of `tensorEnumA` and `tensorEnumB` for
`ketBra (choiEncodingState U)` vanish. -/
theorem tensorEnum_ketBra_encodingStabilizerK_offdiag {σ_A : Type*} [Fintype σ_A] [DecidableEq σ_A]
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    {U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1)
    (hcode : ∀ x : σ_L → ZMod 2,
      (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Xbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (x + Pi.single j 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Zbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ (x j).val) • (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)))
    {e e' : logicalLegs σ σ_L → Fin 2 × Fin 2} (hne : e ≠ e') :
    let M := (ketBra (choiEncodingState U)).submatrix
      (sitePiEquiv (σ ⊕ σ_L)) (sitePiEquiv (σ ⊕ σ_L))
    tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L) M M e e' = 0 ∧
    tensorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L) M M e e' = 0 := by
  intro M
  have hsub : M = ((2 ^ Fintype.card σ_L : ℕ) : ℂ) •
      stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizerK_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff hU hcode hX_act hZ_act]
  have ⟨hA, hB⟩ := tensorEnum_encodingStabilizerK_offdiag hS hXm hZm hXh hZh hXc hZc hXZ_same
    hXX_diff hZZ_diff hXZ_diff hne
  rw [hsub, tensorEnumA_smul_left_right, tensorEnumB_smul_left_right, hA, hB, smul_zero]
  exact ⟨rfl, rfl⟩

/-- **Proposition 5.8 (diagonal formula, lines 657–663)**: for a `[[n, k]]` code `S`, the
diagonal entry `(p, p)` of `tensorEnumA` on `logicalLegs σ σ_L` equals `∑ d, |P̄ S ∩ E_d^n| z^d`.
-/
theorem coeff_tensorEnumA_encodingStabilizerK_diag {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (p : logicalLegs σ σ_L → Fin 2 × Fin 2) (d : ℕ) :
    (tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) p p).coeff d =
      (((multiLogicalCosetSympFinset S hS hXm hZm p).filter fun ab ↦
        pauliSymplecticWeight ab.1 ab.2 = d).card : ℂ) := by
  classical
  have hT := isStabilizerSubgroup_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
    hZZ_diff hXZ_diff
  have hkT := finrank_stabilizerCodespace_encodingStabilizerK hS hk hXm hZm hXh hZh hXc hZc
    hXZ_same hXX_diff hZZ_diff hXZ_diff
  rw [coeff_tensorEnumA_apply, tensorWeightA_def]
  simp_rw [stabilizerProjFin2_def, ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, trace_submatrix_equiv,
    trace_pauliHermOp_mul_stabilizerProjector_mul_self hT, hkT, Nat.cast_one, one_pow,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
  refine Finset.card_bij (fun f _ ↦ pauliIdxEquiv σ (f ∘ physLegEquiv))
    (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun ab hab ↦ ?_)
  · simp only [Finset.mem_filter, mem_weightShell, mem_signedPauliFinset,
      pauliIdxEquiv_legsInsert_logicalLegs,
      isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
        hZZ_diff hXZ_diff,
      opWeight_eq_pauliSymplecticWeight_physLegEquiv] at hf ⊢
    exact ⟨hf.2, hf.1⟩
  · exact funext fun s ↦ by
      have h' := congrFun ((pauliIdxEquiv σ).injective h) (physLegEquiv.symm s)
      simpa using h'
  · simp only [Finset.mem_filter] at hab
    let f : {s : σ ⊕ σ_L // s ∉ logicalLegs σ σ_L} → Fin 2 × Fin 2 :=
      fun s ↦ (pauliIdxEquiv σ).symm ab (physLegEquiv.symm s)
    have hfg : f ∘ physLegEquiv = (pauliIdxEquiv σ).symm ab := funext fun x ↦ by simp [f]
    refine ⟨f, Finset.mem_filter.mpr ⟨mem_weightShell.mpr ?_, mem_signedPauliFinset.mpr ?_⟩, ?_⟩
    · rw [opWeight_eq_pauliSymplecticWeight_physLegEquiv, hfg, (pauliIdxEquiv σ).apply_symm_apply]
      exact hab.2
    · rw [pauliIdxEquiv_legsInsert_logicalLegs,
        isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
          hZZ_diff hXZ_diff,
        hfg, (pauliIdxEquiv σ).apply_symm_apply]
      exact hab.1
    · rw [hfg, (pauliIdxEquiv σ).apply_symm_apply]

omit [DecidableEq σ] in
private lemma sum_Icc_card_filter_coeff (s : Finset ((σ → ZMod 2) × (σ → ZMod 2))) (d : ℕ) :
    ((s.filter fun (ab : (σ → ZMod 2) × (σ → ZMod 2)) ↦
        pauliSymplecticWeight ab.1 ab.2 = d).card : ℂ) =
      (∑ b ∈ Finset.Icc 0 (Fintype.card σ),
        Polynomial.C ((s.filter fun (ab : (σ → ZMod 2) × (σ → ZMod 2)) ↦
          pauliSymplecticWeight ab.1 ab.2 = b).card : ℂ) *
          Polynomial.X ^ b).coeff d := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hd : d ≤ Fintype.card σ
  · rw [Finset.sum_eq_single d (fun _ _ hb ↦ by simp [hb.symm])
      (fun hn ↦ absurd (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hd⟩) hn)]; simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      simp [show d ≠ b from fun hdb ↦ hd (hdb ▸ (Finset.mem_Icc.mp hb).2)]]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun ab _ hwt ↦ hd (hwt ▸ pauliSymplecticWeight_le_card _ _)

/-- **Proposition 5.8 (`A`-identity on trace-1 projector, lines 657–663)**:
`A(Π_S) = 4^k • A^{(L)}(I, I; Π_T)`. -/
theorem scalarEnumA_eq_four_pow_mul_tensorEnumA_encodingStabilizerK
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      (4 ^ Fintype.card σ_L : ℂ) •
        tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L)
          (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
          (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) 0 0 := by
  have hA := scalarEnumA_stabilizerProjFin2 hS
  rw [hk] at hA
  have h4 := congrArg ((4 ^ Fintype.card σ_L : ℂ) • ·) hA
  have hinv : (4 ^ Fintype.card σ_L : ℂ) * (((2 ^ Fintype.card σ_L : ℕ) : ℂ) ^ 2)⁻¹ = 1 := by
    push_cast; rw [← pow_mul, mul_comm (Fintype.card σ_L) 2, pow_mul,
      show (2 : ℂ) ^ 2 = 4 by norm_num, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]
  rw [smul_smul, hinv, one_smul] at h4
  rw [h4]; congr 1; ext d
  rw [coeff_tensorEnumA_encodingStabilizerK_diag hS hk hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
    hZZ_diff hXZ_diff 0 d, multiLogicalCosetSympFinset_zero]
  exact (sum_Icc_card_filter_coeff (signedPauliFinset S) d).symm

/-- **Proposition 5.8 (`B`-identity on trace-1 projector, lines 657–663)**:
`B(Π_S) = 2^k • ∑_P A^{(L)}(P, P; Π_T)`. -/
theorem scalarEnumB_eq_two_pow_mul_sum_tensorEnumA_encodingStabilizerK
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
      (2 ^ Fintype.card σ_L : ℂ) • ∑ p : logicalLegs σ σ_L → Fin 2 × Fin 2,
        tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L)
          (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
          (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) p p := by
  classical
  have hB := scalarEnumB_stabilizerProjFin2 hS
  rw [hk] at hB
  have h2 := congrArg ((2 ^ Fintype.card σ_L : ℂ) • ·) hB
  have hinv : (2 ^ Fintype.card σ_L : ℂ) * ((2 ^ Fintype.card σ_L : ℕ) : ℂ)⁻¹ = 1 := by
    push_cast; exact mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [smul_smul, hinv, one_smul] at h2
  rw [h2]; congr 1; ext d
  conv_rhs => rw [Polynomial.finsetSum_coeff]
  have hcoeff (p : logicalLegs σ σ_L → Fin 2 × Fin 2) :=
    coeff_tensorEnumA_encodingStabilizerK_diag hS hk hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff p d
  simp_rw [hcoeff]
  rw [← Nat.cast_sum, ← Finset.card_biUnion (fun p₁ _ p₂ _ hne ↦ Finset.disjoint_of_subset_left
    (Finset.filter_subset _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
      (multiLogicalCosetSympFinset_disjoint hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
        hZZ_diff hXZ_diff hne))), ← Finset.filter_biUnion,
    biUnion_multiLogicalCosetSympFinset hS hk hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff]
  exact (sum_Icc_card_filter_coeff (normalizerSympFinset S) d).symm

/-- **Proposition 5.8 on unnormalized `|T_C⟩⟨T_C|` (first identity, lines 657–663)**:
`A^{(L)}(I, I; |T_C⟩⟨T_C|) = A(Π_S)`. -/
theorem tensorEnumA_ketBra_encodingStabilizerK_zero_zero {σ_A : Type*} [Fintype σ_A]
    [DecidableEq σ_A] {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    {U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1)
    (hcode : ∀ x : σ_L → ZMod 2,
      (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Xbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (x + Pi.single j 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Zbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ (x j).val) • (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ))) :
    let M := (ketBra (choiEncodingState U)).submatrix
      (sitePiEquiv (σ ⊕ σ_L)) (sitePiEquiv (σ ⊕ σ_L))
    tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L) M M 0 0 =
      scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  intro M
  have hsub : M = ((2 ^ Fintype.card σ_L : ℕ) : ℂ) •
      stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizerK_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff hU hcode hX_act hZ_act]
  rw [hsub, tensorEnumA_smul_left_right,
    show ((2 ^ Fintype.card σ_L : ℕ) : ℂ) * ((2 ^ Fintype.card σ_L : ℕ) : ℂ) =
      (4 ^ Fintype.card σ_L : ℂ) by push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num,
    ← scalarEnumA_eq_four_pow_mul_tensorEnumA_encodingStabilizerK hS hk hXm hZm hXh hZh hXc hZc
      hXZ_same hXX_diff hZZ_diff hXZ_diff]

/-- **Proposition 5.8 on unnormalized `|T_C⟩⟨T_C|` (second identity, factor `2^k` relative to
lines 657–663)**: `∑_P A^{(L)}(P, P; |T_C⟩⟨T_C|) = 2^k • B(Π_S)`. -/
theorem sum_tensorEnumA_ketBra_encodingStabilizerK {σ_A : Type*} [Fintype σ_A] [DecidableEq σ_A]
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    {U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1)
    (hcode : ∀ x : σ_L → ZMod 2,
      (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Xbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (x + Pi.single j 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Zbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ (x j).val) • (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ))) :
    let M := (ketBra (choiEncodingState U)).submatrix
      (sitePiEquiv (σ ⊕ σ_L)) (sitePiEquiv (σ ⊕ σ_L))
    ∑ p : logicalLegs σ σ_L → Fin 2 × Fin 2,
        tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L) M M p p =
      (2 ^ Fintype.card σ_L : ℂ) • scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  intro M
  have hsub : M = ((2 ^ Fintype.card σ_L : ℕ) : ℂ) •
      stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizerK_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff hU hcode hX_act hZ_act]
  have hmul (p : logicalLegs σ σ_L → Fin 2 × Fin 2) :
      tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L) M M p p =
        (4 ^ Fintype.card σ_L : ℂ) •
          tensorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (logicalLegs σ σ_L)
            (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
            (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) p p := by
    rw [hsub, tensorEnumA_smul_left_right,
      show ((2 ^ Fintype.card σ_L : ℕ) : ℂ) * ((2 ^ Fintype.card σ_L : ℕ) : ℂ) =
        (4 ^ Fintype.card σ_L : ℂ) by push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num]
  simp_rw [hmul]
  rw [← Finset.smul_sum, scalarEnumB_eq_two_pow_mul_sum_tensorEnumA_encodingStabilizerK hS hk
    hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff, smul_smul]
  congr 1; rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]

end Prop58

/-! ### 2. Non-vacuity witness for `k = 2` (`[[4, 2, 2]]` Bacon–Shor stabilizer code) -/

section Witness422

private def s422Symp : Fin 2 → (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) :=
  ![(![1, 1, 1, 1], 0), (0, ![1, 1, 1, 1])]

private def s422Gens : Fin 2 → pauliGroup (Fin 4) :=
  fun i ↦ pauliHermOpPauli (s422Symp i).1 (s422Symp i).2

/-- Stabilizer subgroup `⟨XXXX, ZZZZ⟩` of the `[[4, 2, 2]]` Bacon–Shor code on `Fin 4`. -/
def stabilizer422Multi : Subgroup (unitaryGroup (Fin 4 → ZMod 2) ℂ) :=
  Subgroup.closure {(pauliHermOpPauli (![1, 1, 1, 1] : Fin 4 → ZMod 2) 0).1,
    (pauliHermOpPauli (0 : Fin 4 → ZMod 2) ![1, 1, 1, 1]).1}

theorem stabilizer422Multi_def :
    stabilizer422Multi = Subgroup.closure {(pauliHermOpPauli (![1, 1, 1, 1] : Fin 4 → ZMod 2) 0).1,
      (pauliHermOpPauli (0 : Fin 4 → ZMod 2) ![1, 1, 1, 1]).1} := by rfl

private lemma stabilizer422Multi_eq_closure :
    stabilizer422Multi = Subgroup.closure (Set.range fun i ↦ (s422Gens i).1) := by
  rw [stabilizer422Multi_def]; congr 1; ext U
  simp [Fin.exists_fin_succ, s422Gens, s422Symp, eq_comm]

/-- Logical `Xbar = ![XIXI, XXII]` operators for `stabilizer422Multi`. -/
def xbar422 : Fin 2 → unitaryGroup (Fin 4 → ZMod 2) ℂ :=
  ![pauliHermOpUnitary ![1, 0, 1, 0] 0, pauliHermOpUnitary ![1, 1, 0, 0] 0]

theorem xbar422_def :
    xbar422 = ![pauliHermOpUnitary ![1, 0, 1, 0] 0, pauliHermOpUnitary ![1, 1, 0, 0] 0] := by rfl

/-- Logical `Zbar = ![ZZII, ZIZI]` operators for `stabilizer422Multi`. -/
def zbar422 : Fin 2 → unitaryGroup (Fin 4 → ZMod 2) ℂ :=
  ![pauliHermOpUnitary 0 ![1, 1, 0, 0], pauliHermOpUnitary 0 ![1, 0, 1, 0]]

theorem zbar422_def :
    zbar422 = ![pauliHermOpUnitary 0 ![1, 1, 0, 0], pauliHermOpUnitary 0 ![1, 0, 1, 0]] := by rfl

/-- Encoding unitary for the `[[4, 2, 2]]` Bacon–Shor code on `Fin 4` with `k = 2` logical qubits
and `2` ancilla/gauge qubits. -/
def encU422 : Matrix (Fin 4 → ZMod 2) (Fin 2 ⊕ Fin 2 → ZMod 2) ℂ :=
  Matrix.of fun y z ↦ (Real.sqrt 2 : ℂ)⁻¹ *
    (if y 1 + y 0 = z (.inl 0) ∧ y 2 + y 0 = z (.inl 1) ∧ y 0 + y 1 + y 2 + y 3 = z (.inr 1)
      then (-1 : ℂ) ^ (z (.inr 0) * y 0).val else 0)

theorem encU422_def :
    encU422 = Matrix.of fun (y : Fin 4 → ZMod 2) (z : Fin 2 ⊕ Fin 2 → ZMod 2) ↦
      (Real.sqrt 2 : ℂ)⁻¹ *
        (if y 1 + y 0 = z (.inl 0) ∧ y 2 + y 0 = z (.inl 1) ∧ y 0 + y 1 + y 2 + y 3 = z (.inr 1)
          then (-1 : ℂ) ^ (z (.inr 0) * y 0).val else 0) := by rfl

@[simp] theorem encU422_apply (y : Fin 4 → ZMod 2) (z : Fin 2 ⊕ Fin 2 → ZMod 2) :
    encU422 y z = (Real.sqrt 2 : ℂ)⁻¹ *
      (if y 1 + y 0 = z (.inl 0) ∧ y 2 + y 0 = z (.inl 1) ∧ y 0 + y 1 + y 2 + y 3 = z (.inr 1)
        then (-1 : ℂ) ^ (z (.inr 0) * y 0).val else 0) := by rfl

private lemma pauliHermOp_mulVec_x (a : Fin 4 → ZMod 2) (v : (Fin 4 → ZMod 2) → ℂ)
    (y : Fin 4 → ZMod 2) : (pauliHermOp a 0 *ᵥ v) y = v (y + a) := by
  rw [Matrix.mulVec, dotProduct, Matrix.pauliHermOp_eq_smul_pauliOp]
  simp only [Matrix.smul_apply, Matrix.pauliOp_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, ZMod.val_zero, pow_zero, one_mul, mul_ite, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (y + a)
    (fun y' _ hy' ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by
      rw [h]; ext i; simp [add_assoc, CharTwo.add_self_eq_zero]) hy')
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  have hya : y = y + a + a := by ext i; simp [add_assoc, CharTwo.add_self_eq_zero]
  simp [zero_dotProduct, ← hya]

private lemma pauliHermOp_mulVec_z (b : Fin 4 → ZMod 2) (v : (Fin 4 → ZMod 2) → ℂ)
    (y : Fin 4 → ZMod 2) : (pauliHermOp 0 b *ᵥ v) y = (-1 : ℂ) ^ (b ⬝ᵥ y).val * v y := by
  rw [Matrix.mulVec, dotProduct, Matrix.pauliHermOp_eq_smul_pauliOp]
  simp only [Matrix.smul_apply, Matrix.pauliOp_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, ZMod.val_zero, pow_zero, one_mul, add_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single y (fun y' _ hy' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy')
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

private lemma y422_cond_iff (y : Fin 4 → ZMod 2) (x₀ x₁ a₁ : ZMod 2) :
    (y 1 + y 0 = x₀ ∧ y 2 + y 0 = x₁ ∧ y 0 + y 1 + y 2 + y 3 = a₁) ↔
      y = ![y 0, y 0 + x₀, y 0 + x₁, y 0 + x₀ + x₁ + a₁] := by
  have hz : ∀ u : ZMod 2, u + u = 0 := zmod2_add_self
  constructor
  · rintro ⟨h1, h2, h3⟩; ext i; fin_cases i
    · rfl
    · dsimp; rw [← h1, add_comm (y 1) (y 0), ← add_assoc, hz, zero_add]
    · dsimp; rw [← h2, add_comm (y 2) (y 0), ← add_assoc, hz, zero_add]
    · dsimp; rw [← h3, ← h1, ← h2]
      rcases (show y 0 = 0 ∨ y 0 = 1 from match y 0 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with h0 | h0 <;>
      rcases (show y 1 = 0 ∨ y 1 = 1 from match y 1 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with h1' | h1' <;>
      rcases (show y 2 = 0 ∨ y 2 = 1 from match y 2 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with h2' | h2' <;>
      rcases (show y 3 = 0 ∨ y 3 = 1 from match y 3 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with h3' | h3' <;>
      (rw [h0, h1', h2', h3']; decide)
  · intro h; rw [h]; refine ⟨?_, ?_, ?_⟩
    · dsimp; rw [add_comm (y 0) x₀, add_assoc, hz, add_zero]
    · dsimp; rw [add_comm (y 0) x₁, add_assoc, hz, add_zero]
    · dsimp
      rcases (show y 0 = 0 ∨ y 0 = 1 from match y 0 with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with h0 | h0 <;>
      rcases (show x₀ = 0 ∨ x₀ = 1 from match x₀ with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with hx0 | hx0 <;>
      rcases (show x₁ = 0 ∨ x₁ = 1 from match x₁ with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with hx1 | hx1 <;>
      rcases (show a₁ = 0 ∨ a₁ = 1 from match a₁ with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl)
        with ha1 | ha1 <;>
      (rw [h0, hx0, hx1, ha1]; decide)

/-- Unconditional non-vacuity witness for `k = 2`: the `[[4, 2, 2]]` Bacon–Shor code
`stabilizer422Multi`, logical operators `xbar422`, `zbar422`, and encoding unitary `encU422` jointly
satisfy every hypothesis of `vectorEnum_ketBra_encodingStabilizerK_diagonal` and
`sum_tensorEnumA_ketBra_encodingStabilizerK`. -/
theorem stabilizer422_multiEnc_hyps :
    IsStabilizerSubgroup stabilizer422Multi ∧
      Module.finrank ℂ (stabilizerCodespace stabilizer422Multi) = 2 ^ Fintype.card (Fin 2) ∧
      (∀ j : Fin 2, xbar422 j ∈ pauliGroup (Fin 4)) ∧
      (∀ j : Fin 2, zbar422 j ∈ pauliGroup (Fin 4)) ∧
      (∀ j : Fin 2, (xbar422 j).1.IsHermitian) ∧
      (∀ j : Fin 2, (zbar422 j).1.IsHermitian) ∧
      (∀ j : Fin 2, ∀ U ∈ stabilizer422Multi, xbar422 j * U = U * xbar422 j) ∧
      (∀ j : Fin 2, ∀ U ∈ stabilizer422Multi, zbar422 j * U = U * zbar422 j) ∧
      (∀ j : Fin 2, (xbar422 j).1 * (zbar422 j).1 = -((zbar422 j).1 * (xbar422 j).1)) ∧
      (∀ j l : Fin 2, j ≠ l → xbar422 j * xbar422 l = xbar422 l * xbar422 j) ∧
      (∀ j l : Fin 2, j ≠ l → zbar422 j * zbar422 l = zbar422 l * zbar422 j) ∧
      (∀ j l : Fin 2, j ≠ l → xbar422 j * zbar422 l = zbar422 l * xbar422 j) ∧
      encU422ᴴ * encU422 = 1 ∧
      (∀ x : Fin 2 → ZMod 2,
        (encU422 *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) ∈
          stabilizerCodespace stabilizer422Multi) ∧
      (∀ j : Fin 2, ∀ x : Fin 2 → ZMod 2,
        (xbar422 j).1 *ᵥ (encU422 *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
          encU422 *ᵥ Pi.single (Sum.elim (x + Pi.single j 1) (fun _ ↦ 0)) (1 : ℂ)) ∧
      (∀ j : Fin 2, ∀ x : Fin 2 → ZMod 2,
        (zbar422 j).1 *ᵥ (encU422 *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
          ((-1 : ℂ) ^ (x j).val) •
            (encU422 *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ))) := by
  have hrepr : ∀ i, pauliSymplecticRepr (s422Gens i) = s422Symp i := fun _ ↦
    pauliSymplecticRepr_pauliHermOpPauli _ _
  have hcomm : ∀ i j, Commute (s422Gens i) (s422Gens j) := fun i j ↦
    (Matrix.mem_pauliGroup_comm_iff (s422Gens i) (s422Gens j)).mpr
      (by simpa [hrepr] using (by decide : ∀ a b : Fin 2,
        symplecticPairing (s422Symp a).1 (s422Symp a).2 (s422Symp b).1 (s422Symp b).2 = 0) i j)
  have hsq : ∀ i, (s422Gens i).1.1 ^ 2 = 1 := fun _ ↦ pauliHermOpPauli_sq _ _
  have hli : ∀ c : Fin 2 → ZMod 2, (∑ i, c i • pauliSymplecticRepr (s422Gens i)) = 0 → c = 0 :=
    fun c hc ↦ (by decide : ∀ c : Fin 2 → ZMod 2, (∑ i, c i • s422Symp i) = 0 → c = 0) c
      (by simpa [hrepr] using hc)
  have hS : IsStabilizerSubgroup stabilizer422Multi := by
    rw [stabilizer422Multi_eq_closure]
    exact isStabilizerSubgroup_closure_of_linIndep hcomm hsq hli
  have hk : Module.finrank ℂ (stabilizerCodespace stabilizer422Multi) =
      2 ^ Fintype.card (Fin 2) := by
    rw [stabilizer422Multi_eq_closure]
    simpa [Fintype.card_fin] using finrank_stabilizerCodespace_closure_of_linIndep hcomm hsq hli
  have hcommS (a b : Fin 4 → ZMod 2)
      (hp : ∀ i : Fin 2, symplecticPairing a b (s422Symp i).1 (s422Symp i).2 = 0)
      (U : unitaryGroup (Fin 4 → ZMod 2) ℂ) (hU : U ∈ stabilizer422Multi) :
      pauliHermOpUnitary a b * U = U * pauliHermOpUnitary a b := by
    rw [stabilizer422Multi_eq_closure] at hU
    have hm := (normalizerSympMem_closure_iff hcomm hsq a b).mpr fun i ↦ by
      simpa [hrepr] using hp i
    exact Subtype.ext <| by
      simpa [coe_pauliHermOpUnitary] using (normalizerSympMem_def _ a b).mp hm U hU
  have hcommPair (a₁ b₁ a₂ b₂ : Fin 4 → ZMod 2)
      (hp : symplecticPairing a₁ b₁ a₂ b₂ = 0) :
      pauliHermOpUnitary a₁ b₁ * pauliHermOpUnitary a₂ b₂ =
        pauliHermOpUnitary a₂ b₂ * pauliHermOpUnitary a₁ b₁ := by
    have hc := ((Matrix.mem_pauliGroup_comm_iff (pauliHermOpPauli a₁ b₁)
      (pauliHermOpPauli a₂ b₂)).mpr (by simpa [pauliSymplecticRepr_pauliHermOpPauli] using hp)).eq
    have hc' := congrArg (fun g : pauliGroup (Fin 4) ↦ g.1.1) hc
    simp only [Subgroup.coe_mul, Submonoid.coe_mul, coe_pauliHermOpPauli] at hc'
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_pauliHermOpUnitary, coe_pauliHermOpUnitary]
    exact hc'
  have hacPair (a₁ b₁ a₂ b₂ : Fin 4 → ZMod 2)
      (hp : symplecticPairing a₁ b₁ a₂ b₂ = 1) :
      (pauliHermOpUnitary a₁ b₁).1 * (pauliHermOpUnitary a₂ b₂).1 =
        -((pauliHermOpUnitary a₂ b₂).1 * (pauliHermOpUnitary a₁ b₁).1) := by
    have hc := Matrix.pauliGroup_mul_comm (pauliHermOpPauli a₁ b₁) (pauliHermOpPauli a₂ b₂)
    rw [pauliSymplecticRepr_pauliHermOpPauli, pauliSymplecticRepr_pauliHermOpPauli, hp,
      show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul] at hc
    simpa [pauliHermOpPauli_def, Submonoid.coe_mul] using hc
  have hiso : encU422ᴴ * encU422 = 1 := by
    ext z₁ z₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, encU422_apply, star_mul']
    have hstar_sq : star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      have hsq : ((Real.sqrt 2 : ℂ) * Real.sqrt 2) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv,
        ← mul_inv, hsq]
    have hterm (y : Fin 4 → ZMod 2) :
        (star (Real.sqrt 2 : ℂ)⁻¹ *
          star (if y 1 + y 0 = z₁ (.inl 0) ∧ y 2 + y 0 = z₁ (.inl 1) ∧
              y 0 + y 1 + y 2 + y 3 = z₁ (.inr 1)
            then (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val else 0)) *
          ((Real.sqrt 2 : ℂ)⁻¹ *
            (if y 1 + y 0 = z₂ (.inl 0) ∧ y 2 + y 0 = z₂ (.inl 1) ∧
                y 0 + y 1 + y 2 + y 3 = z₂ (.inr 1)
              then (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val else 0)) =
          (2 : ℂ)⁻¹ *
            ((if y 1 + y 0 = z₁ (.inl 0) ∧ y 2 + y 0 = z₁ (.inl 1) ∧
                y 0 + y 1 + y 2 + y 3 = z₁ (.inr 1)
              then (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val else 0) *
             (if y 1 + y 0 = z₂ (.inl 0) ∧ y 2 + y 0 = z₂ (.inl 1) ∧
                y 0 + y 1 + y 2 + y 3 = z₂ (.inr 1)
              then (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val else 0)) := by
      have hst : star ((-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val) =
          (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val := by simp
      split_ifs
      · rw [hst, show star (Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val *
            ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val) =
            (star (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
              ((-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val * (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val) by ring,
          hstar_sq]
      · simp
      · simp
      · simp
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.mul_sum]
    by_cases heq1 : z₁ (.inl 0) = z₂ (.inl 0) ∧ z₁ (.inl 1) = z₂ (.inl 1) ∧
        z₁ (.inr 1) = z₂ (.inr 1)
    · rcases heq1 with ⟨hx0, hx1, ha1⟩
      let y₀ : Fin 4 → ZMod 2 := ![0, z₁ (.inl 0), z₁ (.inl 1), z₁ (.inl 0) + z₁ (.inl 1) +
        z₁ (.inr 1)]
      let y₁ : Fin 4 → ZMod 2 := ![1, 1 + z₁ (.inl 0), 1 + z₁ (.inl 1),
        1 + z₁ (.inl 0) + z₁ (.inl 1) + z₁ (.inr 1)]
      have hne01 : y₀ ≠ y₁ := fun h ↦ by
        have := congrFun h 0; simp [y₀, y₁] at this
      have hsum_eq : (∑ y : Fin 4 → ZMod 2,
          (if y 1 + y 0 = z₁ (.inl 0) ∧ y 2 + y 0 = z₁ (.inl 1) ∧
              y 0 + y 1 + y 2 + y 3 = z₁ (.inr 1)
            then (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val else 0) *
           (if y 1 + y 0 = z₂ (.inl 0) ∧ y 2 + y 0 = z₂ (.inl 1) ∧
              y 0 + y 1 + y 2 + y 3 = z₂ (.inr 1)
            then (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val else 0)) =
          1 + (-1 : ℂ) ^ (z₁ (.inr 0)).val * (-1 : ℂ) ^ (z₂ (.inr 0)).val := by
        have hsupp (y : Fin 4 → ZMod 2) :
            (if y 1 + y 0 = z₁ (.inl 0) ∧ y 2 + y 0 = z₁ (.inl 1) ∧
                y 0 + y 1 + y 2 + y 3 = z₁ (.inr 1)
              then (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val else 0) *
             (if y 1 + y 0 = z₂ (.inl 0) ∧ y 2 + y 0 = z₂ (.inl 1) ∧
                y 0 + y 1 + y 2 + y 3 = z₂ (.inr 1)
              then (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val else 0) =
              if y = y₀ then 1 else if y = y₁ then
                (-1 : ℂ) ^ (z₁ (.inr 0)).val * (-1 : ℂ) ^ (z₂ (.inr 0)).val else 0 := by
          have hy_iff := y422_cond_iff y (z₁ (.inl 0)) (z₁ (.inl 1)) (z₁ (.inr 1))
          by_cases h0 : y = y₀
          · subst h0
            have hc : y₀ 1 + y₀ 0 = z₁ (.inl 0) ∧ y₀ 2 + y₀ 0 = z₁ (.inl 1) ∧
                y₀ 0 + y₀ 1 + y₀ 2 + y₀ 3 = z₁ (.inr 1) :=
              (y422_cond_iff y₀ (z₁ (.inl 0)) (z₁ (.inl 1)) (z₁ (.inr 1))).mpr (by simp [y₀])
            have hc2 : y₀ 1 + y₀ 0 = z₂ (.inl 0) ∧ y₀ 2 + y₀ 0 = z₂ (.inl 1) ∧
                y₀ 0 + y₀ 1 + y₀ 2 + y₀ 3 = z₂ (.inr 1) := by
              simpa [hx0, hx1, ha1] using hc
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc2)),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
            simp [y₀]
          · by_cases h1 : y = y₁
            · subst h1; have hc : y₁ 1 + y₁ 0 = z₁ (.inl 0) ∧ y₁ 2 + y₁ 0 = z₁ (.inl 1) ∧
                  y₁ 0 + y₁ 1 + y₁ 2 + y₁ 3 = z₁ (.inr 1) :=
                (y422_cond_iff y₁ (z₁ (.inl 0)) (z₁ (.inl 1)) (z₁ (.inr 1))).mpr (by simp [y₁])
              have hc2 : y₁ 1 + y₁ 0 = z₂ (.inl 0) ∧ y₁ 2 + y₁ 0 = z₂ (.inl 1) ∧
                  y₁ 0 + y₁ 1 + y₁ 2 + y₁ 3 = z₂ (.inr 1) := by
                simpa [hx0, hx1, ha1] using hc
              have h01 : y₁ ≠ y₀ := hne01.symm
              rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc)),
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h hc2)),
                ite_eq_right_iff.mpr (fun h ↦ False.elim (h01 h)),
                ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
              simp [y₁]
            · have hnc : ¬(y 1 + y 0 = z₁ (.inl 0) ∧ y 2 + y 0 = z₁ (.inl 1) ∧
                  y 0 + y 1 + y 2 + y 3 = z₁ (.inr 1)) := fun hc ↦ by
                have hy' := hy_iff.mp hc
                rcases (show y 0 = 0 ∨ y 0 = 1 from match y 0 with
                  | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl) with h0' | h0'
                · exact h0 (hy'.trans (by simp [h0', y₀]))
                · exact h1 (hy'.trans (by simp [h0', y₁]))
              simp [h0, h1, hnc]
        simp_rw [hsupp]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single y₁ (fun y hy hne ↦ by
            have hy0 : y ≠ y₀ := (Finset.mem_erase.mp hy).1
            simp [hy0, hne])
            (fun hm ↦ absurd (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ _⟩) hm)]
        simp [hne01.symm]
      rw [hsum_eq]
      by_cases ha0 : z₁ (.inr 0) = z₂ (.inr 0)
      · have hz : z₁ = z₂ := funext fun s ↦ by
          rcases s with j | j <;> fin_cases j <;> simp [hx0, hx1, ha0, ha1]
        subst hz
        rcases (show z₁ (.inr 0) = 0 ∨ z₁ (.inr 0) = 1 from match z₁ (.inr 0) with
          | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl) with h | h <;>
          simp [h, show (1 : ZMod 2).val = 1 from rfl] <;> norm_num
      · have hz : z₁ ≠ z₂ := fun h ↦ ha0 (congrFun h (.inr 0))
        have h01 : (z₁ (.inr 0) = 0 ∧ z₂ (.inr 0) = 1) ∨
            (z₁ (.inr 0) = 1 ∧ z₂ (.inr 0) = 0) := by
          rcases (show z₁ (.inr 0) = 0 ∨ z₁ (.inr 0) = 1 from match z₁ (.inr 0) with
            | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl) with h1 | h1 <;>
          rcases (show z₂ (.inr 0) = 0 ∨ z₂ (.inr 0) = 1 from match z₂ (.inr 0) with
            | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl) with h2 | h2
          · exact absurd (h1.trans h2.symm) ha0
          · exact .inl ⟨h1, h2⟩
          · exact .inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) ha0
        rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [hz, h1, h2, show (1 : ZMod 2).val = 1 from rfl]
    · have hz : z₁ ≠ z₂ := fun h ↦ heq1 ⟨congrFun h (.inl 0), congrFun h (.inl 1),
        congrFun h (.inr 1)⟩
      have h0 : ∀ y : Fin 4 → ZMod 2,
          (if y 1 + y 0 = z₁ (.inl 0) ∧ y 2 + y 0 = z₁ (.inl 1) ∧
              y 0 + y 1 + y 2 + y 3 = z₁ (.inr 1)
            then (-1 : ℂ) ^ (z₁ (.inr 0) * y 0).val else 0) *
           (if y 1 + y 0 = z₂ (.inl 0) ∧ y 2 + y 0 = z₂ (.inl 1) ∧
              y 0 + y 1 + y 2 + y 3 = z₂ (.inr 1)
            then (-1 : ℂ) ^ (z₂ (.inr 0) * y 0).val else 0) = 0 := fun y ↦ by
        split_ifs with h1 h2
        · exfalso; exact heq1 ⟨h1.1.symm.trans h2.1, h1.2.1.symm.trans h2.2.1,
            h1.2.2.symm.trans h2.2.2⟩
        · simp
        · simp
        · simp
      simp [hz, h0]
  let ket (x : Fin 2 → ZMod 2) := encU422 *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)
  have hket (x : Fin 2 → ZMod 2) (y : Fin 4 → ZMod 2) :
      ket x y = (Real.sqrt 2 : ℂ)⁻¹ *
        (if y 1 + y 0 = x 0 ∧ y 2 + y 0 = x 1 ∧ y 0 + y 1 + y 2 + y 3 = 0 then 1 else 0) := by
    simp [ket, Matrix.mulVec_single, encU422_apply]
  have j_cases (j : Fin 2) : j = 0 ∨ j = 1 :=
    match j with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl
  have hcode (x : Fin 2 → ZMod 2) : ket x ∈ stabilizerCodespace stabilizer422Multi := by
    rw [mem_stabilizerCodespace_iff, stabilizer422Multi_eq_closure]
    refine fun U hU ↦ Subgroup.closure_induction (p := fun V _ ↦ V.1 *ᵥ ket x = ket x)
      (fun V hV ↦ ?_) (by simp)
      (fun A B _ _ hA hB ↦ by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hB, hA])
      (fun A _ hA ↦ by simpa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using
        (congrArg (A⁻¹.1 *ᵥ ·) hA).symm) hU
    obtain ⟨i, rfl⟩ := hV
    rcases j_cases i with rfl | rfl
    · ext y; dsimp only [s422Gens, s422Symp, Matrix.cons_val_zero]; rw [coe_pauliHermOpPauli]
      rw [pauliHermOp_mulVec_x]; simp only [hket, Pi.add_apply]
      have hcond : (y 1 + 1 + (y 0 + 1) = x 0 ∧ y 2 + 1 + (y 0 + 1) = x 1 ∧
          (y 0 + 1) + (y 1 + 1) + (y 2 + 1) + (y 3 + 1) = 0) ↔
          (y 1 + y 0 = x 0 ∧ y 2 + y 0 = x 1 ∧ y 0 + y 1 + y 2 + y 3 = 0) := by
        refine and_congr ?_ (and_congr ?_ ?_)
        · rw [show y 1 + 1 + (y 0 + 1) = y 1 + y 0 by
            rw [add_assoc, add_left_comm 1 (y 0) 1, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]]
        · rw [show y 2 + 1 + (y 0 + 1) = y 2 + y 0 by
            rw [add_assoc, add_left_comm 1 (y 0) 1, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]]
        · rw [show (y 0 + 1) + (y 1 + 1) + (y 2 + 1) + (y 3 + 1) = y 0 + y 1 + y 2 + y 3 by
            ring_nf; simp [show (4 : ZMod 2) = 0 by decide]]
      dsimp; simp [hcond]
    · ext y; dsimp only [s422Gens, s422Symp, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [coe_pauliHermOpPauli, pauliHermOp_mulVec_z]; simp only [hket]
      have hdot : (![1, 1, 1, 1] : Fin 4 → ZMod 2) ⬝ᵥ y = y 0 + y 1 + y 2 + y 3 := by
        simp [dotProduct, Fin.sum_univ_four, add_assoc]
      rw [hdot]; split_ifs with h
      · simp [h.2.2]
      · simp
  have hZ2_add_one (a b : ZMod 2) : a + 1 = b ↔ a = b + 1 :=
    ⟨fun h ↦ by rw [← h, add_assoc, zmod2_add_self, add_zero],
     fun h ↦ by rw [h, add_assoc, zmod2_add_self, add_zero]⟩
  have hX_act (j : Fin 2) (x : Fin 2 → ZMod 2) :
      (xbar422 j).1 *ᵥ ket x = ket (x + Pi.single j 1) := by
    ext y; rcases j_cases j with rfl | rfl
    · dsimp only [xbar422, Matrix.cons_val_zero]; rw [coe_pauliHermOpUnitary]
      rw [pauliHermOp_mulVec_x]; simp only [hket, Pi.add_apply, Pi.single_apply, Fin.isValue]
      have hcond : (y 1 + (y 0 + 1) = x 0 ∧ (y 2 + 1) + (y 0 + 1) = x 1 ∧
          (y 0 + 1) + y 1 + (y 2 + 1) + y 3 = 0) ↔
          (y 1 + y 0 = x 0 + 1 ∧ y 2 + y 0 = x 1 + 0 ∧ y 0 + y 1 + y 2 + y 3 = 0) := by
        refine and_congr ?_ (and_congr ?_ ?_)
        · rw [← add_assoc, hZ2_add_one]
        · rw [add_zero, show y 2 + 1 + (y 0 + 1) = y 2 + y 0 by
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]]
        · rw [show (y 0 + 1) + y 1 + (y 2 + 1) + y 3 = y 0 + y 1 + y 2 + y 3 by
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]]
      dsimp; simp [hcond]
    · dsimp only [xbar422, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [coe_pauliHermOpUnitary]
      rw [pauliHermOp_mulVec_x]; simp only [hket, Pi.add_apply, Pi.single_apply, Fin.isValue]
      have hcond : ((y 1 + 1) + (y 0 + 1) = x 0 ∧ y 2 + (y 0 + 1) = x 1 ∧
          (y 0 + 1) + (y 1 + 1) + y 2 + y 3 = 0) ↔
          (y 1 + y 0 = x 0 + 0 ∧ y 2 + y 0 = x 1 + 1 ∧ y 0 + y 1 + y 2 + y 3 = 0) := by
        refine and_congr ?_ (and_congr ?_ ?_)
        · rw [add_zero, show y 1 + 1 + (y 0 + 1) = y 1 + y 0 by
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]]
        · rw [← add_assoc, hZ2_add_one]
        · rw [show (y 0 + 1) + (y 1 + 1) + y 2 + y 3 = y 0 + y 1 + y 2 + y 3 by
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]]
      dsimp; simp [hcond]
  have hZ_act (j : Fin 2) (x : Fin 2 → ZMod 2) :
      (zbar422 j).1 *ᵥ ket x = ((-1 : ℂ) ^ (x j).val) • ket x := by
    ext y; rcases j_cases j with rfl | rfl
    · dsimp only [zbar422, Matrix.cons_val_zero]; rw [coe_pauliHermOpUnitary]
      rw [pauliHermOp_mulVec_z]; simp only [Pi.smul_apply, smul_eq_mul, hket]
      have hdot : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ⬝ᵥ y = y 1 + y 0 := by
        simp [dotProduct, Fin.sum_univ_four, add_comm]
      rw [hdot]; split_ifs with h
      · rw [h.1]
      · simp
    · dsimp only [zbar422, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [coe_pauliHermOpUnitary]
      rw [pauliHermOp_mulVec_z]; simp only [Pi.smul_apply, smul_eq_mul, hket]
      have hdot : (![1, 0, 1, 0] : Fin 4 → ZMod 2) ⬝ᵥ y = y 2 + y 0 := by
        simp [dotProduct, Fin.sum_univ_four, add_comm]
      rw [hdot]; split_ifs with h
      · rw [h.2.1]
      · simp
  refine ⟨hS, hk, fun j ↦ by fin_cases j <;> exact pauliHermOpUnitary_mem_pauliGroup _ _,
    fun j ↦ by fin_cases j <;> exact pauliHermOpUnitary_mem_pauliGroup _ _,
    fun j ↦ by rcases j_cases j with rfl | rfl <;>
      [dsimp only [xbar422, Matrix.cons_val_zero];
       dsimp only [xbar422, Matrix.cons_val_one, Matrix.cons_val_zero]] <;>
      rw [coe_pauliHermOpUnitary] <;> exact isHermitian_pauliHermOp _ _,
    fun j ↦ by rcases j_cases j with rfl | rfl <;>
      [dsimp only [zbar422, Matrix.cons_val_zero];
       dsimp only [zbar422, Matrix.cons_val_one, Matrix.cons_val_zero]] <;>
      rw [coe_pauliHermOpUnitary] <;> exact isHermitian_pauliHermOp _ _,
    fun j ↦ by fin_cases j <;> exact hcommS _ _ (by decide),
    fun j ↦ by fin_cases j <;> exact hcommS _ _ (by decide),
    fun j ↦ by fin_cases j <;> exact hacPair _ _ _ _ (by decide),
    fun j l hne ↦ by fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hne | exact hcommPair _ _ _ _ (by decide),
    fun j l hne ↦ by fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hne | exact hcommPair _ _ _ _ (by decide),
    fun j l hne ↦ by fin_cases j <;> fin_cases l <;>
      first | exact absurd rfl hne | exact hcommPair _ _ _ _ (by decide),
    hiso, hcode, hX_act, hZ_act⟩

end Witness422

end Papers.arxiv_2211_02756
