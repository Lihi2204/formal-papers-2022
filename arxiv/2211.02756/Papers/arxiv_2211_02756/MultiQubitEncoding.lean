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

public import Papers.arxiv_2211_02756.MultiQubitEncodingDefs

import Mathlib.Tactic.Ring

/-!
# Multi-Qubit Encoding Stabilizer, Logical Cosets, and Corollary 4.7

Formalizes the stabilizer subgroup properties of `encodingStabilizerK`, the multi-qubit logical
cosets `multiLogicalCosetSympFinset`, and Corollary 4.7 (`enumerators_journal.tex`, lines 441–446)
for a `[[n, k]]` stabilizer code under standard Lean axioms.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode
open Matrix (unitaryGroup pauliGroup pauliSymplecticRepr pauliHermOp pauliHermSingle)

section EncodingStabilizerK

variable {σ σ_L : Type*} [Fintype σ] [DecidableEq σ] [Fintype σ_L]

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_hermitian_sq {U : unitaryGroup (σ → ZMod 2) ℂ} (hU : U.1.IsHermitian) :
    U.1 * U.1 = 1 := by
  simpa [hU.eq] using unitary_mul_conjTranspose U

private structure MultiEncHyp (S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ))
    (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) : Prop where
  hS : IsStabilizerSubgroup S
  hXm : ∀ j, Xbar j ∈ pauliGroup σ
  hZm : ∀ j, Zbar j ∈ pauliGroup σ
  hXh : ∀ j, (Xbar j).1.IsHermitian
  hZh : ∀ j, (Zbar j).1.IsHermitian
  hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j
  hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j
  hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1)
  hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j
  hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j
  hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j

private lemma symplecticPairing_sum_rXZ {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (H : MultiEncHyp S Xbar Zbar)
    (u v : σ_L → ZMod 2) {U : unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) (l : σ_L) :
    let ab := (∑ j : σ_L, (u j • pauliSymplecticRepr ⟨Xbar j, H.hXm j⟩ +
        v j • pauliSymplecticRepr ⟨Zbar j, H.hZm j⟩)) + pauliSymplecticRepr ⟨U, H.hS.1 hU⟩
    symplecticPairing ab.1 ab.2 (pauliSymplecticRepr ⟨Zbar l, H.hZm l⟩).1
        (pauliSymplecticRepr ⟨Zbar l, H.hZm l⟩).2 = u l ∧
      symplecticPairing ab.1 ab.2 (pauliSymplecticRepr ⟨Xbar l, H.hXm l⟩).1
        (pauliSymplecticRepr ⟨Xbar l, H.hXm l⟩).2 = v l := by
  let rX (j : σ_L) := pauliSymplecticRepr ⟨Xbar j, H.hXm j⟩
  let rZ (j : σ_L) := pauliSymplecticRepr ⟨Zbar j, H.hZm j⟩
  have hpair0 {A B : unitaryGroup (σ → ZMod 2) ℂ} (hA : A ∈ pauliGroup σ) (hB : B ∈ pauliGroup σ)
      (h : A * B = B * A) : symplecticPairing (pauliSymplecticRepr ⟨A, hA⟩).1
        (pauliSymplecticRepr ⟨A, hA⟩).2 (pauliSymplecticRepr ⟨B, hB⟩).1
        (pauliSymplecticRepr ⟨B, hB⟩).2 = 0 :=
    (Matrix.mem_pauliGroup_comm_iff ⟨A, hA⟩ ⟨B, hB⟩).mp (Subtype.ext h)
  have hsp_same (j : σ_L) : symplecticPairing (rX j).1 (rX j).2 (rZ j).1 (rZ j).2 = 1 := by
    refine (zmod2_cases _).resolve_left fun h0 ↦ ?_
    have hcm := congrArg (fun g : pauliGroup σ ↦ g.1.1)
      ((Matrix.mem_pauliGroup_comm_iff ⟨Xbar j, H.hXm j⟩ ⟨Zbar j, H.hZm j⟩).mpr h0).eq
    have hmul : ((Zbar j).1 * (Xbar j).1) * ((Xbar j).1 * (Zbar j).1) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Xbar j).1, unitary_hermitian_sq (H.hXh j),
        Matrix.one_mul, unitary_hermitian_sq (H.hZh j)]
    have h00 := congr_fun₂ (show (1 : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) = -1 from by
      simp only [Subgroup.coe_mul, Submonoid.coe_mul] at hcm
      conv_lhs => rw [← hmul, hcm.symm.trans (H.hXZ_same j), Matrix.neg_mul, hmul]) 0 0
    simp at h00; norm_num at h00
  have hsum : (∑ j : σ_L, (u j • rX j + v j • rZ j)) =
      (∑ j : σ_L, u j • (rX j).1 + ∑ j : σ_L, v j • (rZ j).1,
       ∑ j : σ_L, u j • (rX j).2 + ∑ j : σ_L, v j • (rZ j).2) := by
    ext <;> simp [Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
  dsimp only; rw [hsum]; simp only [Prod.fst_add, Prod.snd_add, symplecticPairing_add_left]
  rw [symplecticPairing_finset_sum_left Finset.univ rX u,
    symplecticPairing_finset_sum_left Finset.univ rZ v,
    symplecticPairing_finset_sum_left Finset.univ rX u,
    symplecticPairing_finset_sum_left Finset.univ rZ v]
  refine ⟨?_, ?_⟩
  · change _ + _ + symplecticPairing _ _ (rZ l).1 (rZ l).2 = _
    rw [hpair0 (H.hS.1 hU) (H.hZm l) (H.hZc l U hU).symm, add_zero,
      Finset.sum_eq_single l (fun j _ hj ↦ by
        rw [hpair0 (H.hXm j) (H.hZm l) (H.hXZ_diff j l hj), mul_zero]) (by simp),
      Finset.sum_eq_single l (fun j _ hj ↦ by
        rw [hpair0 (H.hZm j) (H.hZm l) (H.hZZ_diff j l hj), mul_zero]) (by simp),
      hsp_same l, symplecticPairing_self, mul_one, mul_zero, add_zero]
  · change _ + _ + symplecticPairing _ _ (rX l).1 (rX l).2 = _
    rw [hpair0 (H.hS.1 hU) (H.hXm l) (H.hXc l U hU).symm, add_zero,
      Finset.sum_eq_single l (fun j _ hj ↦ by
        rw [hpair0 (H.hXm j) (H.hXm l) (H.hXX_diff j l hj), mul_zero]) (by simp),
      Finset.sum_eq_single l (fun j _ hj ↦ by
        rw [(symplecticPairing_comm _ _ _ _).trans
          (hpair0 (H.hXm l) (H.hZm j) (H.hXZ_diff l j hj.symm)), mul_zero]) (by simp),
      (symplecticPairing_comm _ _ _ _).trans (hsp_same l), symplecticPairing_self,
      mul_zero, zero_add, mul_one]

variable [DecidableEq σ_L]

private lemma isStabilizerSubgroup_encodingStabilizerK_hyp
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (H : MultiEncHyp S Xbar Zbar) : IsStabilizerSubgroup (encodingStabilizerK S Xbar Zbar) := by
  have hle : encodingStabilizerK S Xbar Zbar ≤ pauliGroup (σ ⊕ σ_L) := by
    rw [encodingStabilizerK_def]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ((⟨U, hU, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact sumKronUnitary_mem_pauliGroup (H.hS.1 hU) (one_mem _)
    · dsimp only; rw [siteEncOp_def, encLogicalOp_one_zero]
      exact sumKronUnitary_mem_pauliGroup (H.hXm j) (pauliHermOpUnitary_mem_pauliGroup _ _)
    · dsimp only; rw [siteEncOp_def, encLogicalOp_zero_one]
      exact sumKronUnitary_mem_pauliGroup (H.hZm j) (pauliHermOpUnitary_mem_pauliGroup _ _)
  refine ⟨hle, fun A hA B hB ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨u₁, v₁, U, hU, rfl⟩ := (mem_encodingStabilizerK_iff H.hS H.hXh H.hZh H.hXc H.hZc
      H.hXZ_same H.hXX_diff H.hZZ_diff H.hXZ_diff _).mp hA
    obtain ⟨u₂, v₂, V, hV, rfl⟩ := (mem_encodingStabilizerK_iff H.hS H.hXh H.hZh H.hXc H.hZc
      H.hXZ_same H.hXX_diff H.hZZ_diff H.hXZ_diff _).mp hB
    rw [encQuadK_mul H.hS H.hXh H.hZh H.hXc H.hZc H.hXZ_same H.hXX_diff H.hZZ_diff H.hXZ_diff
        _ _ _ _ hU,
      encQuadK_mul H.hS H.hXh H.hZh H.hXc H.hZc H.hXZ_same H.hXX_diff H.hZZ_diff H.hXZ_diff
        _ _ _ _ hV,
      add_comm u₁ u₂, add_comm v₁ v₂, H.hS.2.1 U hU V hV]
  · obtain ⟨u, v, U, hU, h⟩ := (mem_encodingStabilizerK_iff H.hS H.hXh H.hZh H.hXc H.hZc
      H.hXZ_same H.hXX_diff H.hZZ_diff H.hXZ_diff _).mp hneg
    have hm := encQuadK_mem_pauliGroup H.hS H.hXm H.hZm H.hXh H.hZh H.hXc H.hZc H.hXZ_same
      H.hXX_diff H.hZZ_diff H.hXZ_diff u v hU
    have hr := congrArg (fun W ↦ ((pauliSymplecticRepr W).1 ∘ Sum.inr,
        (pauliSymplecticRepr W).2 ∘ Sum.inr)) (Subtype.ext h :
      (⟨negOneUnitary (σ ⊕ σ_L), hle hneg⟩ : pauliGroup (σ ⊕ σ_L)) = ⟨_, hm⟩)
    rw [pauliSymplecticRepr_negOneUnitary,
      pauliSymplecticRepr_encQuadK H.hS H.hXm H.hZm H.hXh H.hZh H.hXc H.hZc H.hXZ_same H.hXX_diff
        H.hZZ_diff H.hXZ_diff u v hU hm] at hr
    simp only [Function.comp_def, Pi.zero_apply, Sum.elim_inr, Prod.mk.injEq] at hr
    have hu0 : u = 0 := funext fun j ↦ (congrFun hr.1 j).symm
    have hv0 : v = 0 := funext fun j ↦ (congrFun hr.2 j).symm
    subst hu0; subst hv0
    have hneg_eq : negOneUnitary (σ ⊕ σ_L) = sumKronUnitary (negOneUnitary σ) 1 := Subtype.ext <|
      Matrix.ext fun y x ↦ by
        have h1 := congr_fun₂ (congrArg Subtype.val
          (sumKronUnitary_one_one (σ₁ := σ) (σ₂ := σ_L))) y x
        simp only [OneMemClass.coe_one, sumKronUnitary_apply] at h1 ⊢; simp [h1]
    have hUeq : encQuadK Xbar Zbar 0 0 U = sumKronUnitary U 1 := by
      simp [encQuadK_def, encFactorK_zero_zero]
    exact H.hS.2.2 (sumKronUnitary_inj_left (hneg_eq.symm.trans (h.trans hUeq)) ▸ hU)

/-- `encodingStabilizerK S Xbar Zbar` is a stabilizer subgroup on `σ ⊕ σ_L`. -/
theorem isStabilizerSubgroup_encodingStabilizerK {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    IsStabilizerSubgroup (encodingStabilizerK S Xbar Zbar) :=
  isStabilizerSubgroup_encodingStabilizerK_hyp
    ⟨hS, hXm, hZm, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩

/-- `|encodingStabilizerK S Xbar Zbar| = 4 ^ |σ_L| * |S|`. -/
theorem natCard_encodingStabilizerK {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    Nat.card (encodingStabilizerK S Xbar Zbar) = 4 ^ Fintype.card σ_L * Nat.card S := by
  let f : S × ((σ_L → ZMod 2) × (σ_L → ZMod 2)) → encodingStabilizerK S Xbar Zbar := fun p ↦
    ⟨encQuadK Xbar Zbar p.2.1 p.2.2 p.1.1,
      (mem_encodingStabilizerK_iff hS hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff _).mpr
        ⟨_, _, _, p.1.2, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun ⟨⟨U₁, hU₁⟩, ⟨u₁, v₁⟩⟩ ⟨⟨U₂, hU₂⟩, ⟨u₂, v₂⟩⟩ heq ↦ by
      have heq' : encQuadK Xbar Zbar u₁ v₁ U₁ = encQuadK Xbar Zbar u₂ v₂ U₂ :=
        congrArg Subtype.val heq
      have hm₁ := encQuadK_mem_pauliGroup hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
        hXZ_diff u₁ v₁ hU₁
      have hm₂ := encQuadK_mem_pauliGroup hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
        hXZ_diff u₂ v₂ hU₂
      have hr := congrArg (fun W ↦ ((pauliSymplecticRepr W).1 ∘ Sum.inr,
          (pauliSymplecticRepr W).2 ∘ Sum.inr)) (Subtype.ext heq' :
        (⟨_, hm₁⟩ : pauliGroup (σ ⊕ σ_L)) = ⟨_, hm₂⟩)
      rw [pauliSymplecticRepr_encQuadK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
          hXZ_diff u₁ v₁ hU₁ hm₁,
        pauliSymplecticRepr_encQuadK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
          hXZ_diff u₂ v₂ hU₂ hm₂] at hr
      simp only [Function.comp_def, Sum.elim_inr, Prod.mk.injEq] at hr
      have hu : u₁ = u₂ := funext fun j ↦ congrFun hr.1 j
      have hv : v₁ = v₂ := funext fun j ↦ congrFun hr.2 j
      subst hu; subst hv
      rw [encQuadK_def, encQuadK_def] at heq'
      exact Prod.ext (Subtype.ext (sumKronUnitary_inj_left (mul_left_cancel heq'))) rfl,
     fun ⟨_, hW⟩ ↦ by
      obtain ⟨u, v, U, hU, h⟩ := (mem_encodingStabilizerK_iff hS hXh hZh hXc hZc hXZ_same hXX_diff
        hZZ_diff hXZ_diff _).mp hW
      exact ⟨⟨⟨U, hU⟩, (u, v)⟩, Subtype.ext h.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := (σ_L → ZMod 2) × (σ_L → ZMod 2)), Fintype.card_prod,
    Fintype.card_fun, ZMod.card, ← pow_add, ← two_mul, pow_mul, mul_comm]; norm_num

/-- For a `[[n, k]]` code `S`, `encodingStabilizerK S Xbar Zbar` has `dim = 1`. -/
theorem finrank_stabilizerCodespace_encodingStabilizerK
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    Module.finrank ℂ (stabilizerCodespace (encodingStabilizerK S Xbar Zbar)) = 1 := by
  have hT := isStabilizerSubgroup_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
    hZZ_diff hXZ_diff
  have := hS.finite; have := hT.finite
  have h1 := hk ▸ natCard_mul_finrank_stabilizerCodespace hS
  have h2 := natCard_mul_finrank_stabilizerCodespace hT
  rw [natCard_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff,
    Fintype.card_sum, pow_add] at h2
  have h4k : 4 ^ Fintype.card σ_L * Nat.card S = 2 ^ Fintype.card σ_L * 2 ^ Fintype.card σ := by
    rw [← h1, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  rw [h4k, mul_comm (2 ^ Fintype.card σ) (2 ^ Fintype.card σ_L)] at h2
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (h2.trans (mul_one (2 ^ Fintype.card σ_L * 2 ^ Fintype.card σ)).symm)

/-- Coherently mapped `choiEncodingState U` lies in `encodingStabilizerK`. -/
theorem choiEncodingState_mem_stabilizerCodespace {σ_A : Type*} [Fintype σ_A] [DecidableEq σ_A]
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    {U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ}
    (hcode : ∀ x : σ_L → ZMod 2,
      (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Xbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        U *ᵥ Pi.single (Sum.elim (x + Pi.single j 1) (fun _ ↦ 0)) (1 : ℂ))
    (hZ_act : ∀ j : σ_L, ∀ x : σ_L → ZMod 2,
      (Zbar j).1 *ᵥ (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)) =
        ((-1 : ℂ) ^ (x j).val) • (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ))) :
    choiEncodingState U ∈ stabilizerCodespace (encodingStabilizerK S Xbar Zbar) := by
  let ketx (x : σ_L → ZMod 2) := U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 : ℂ)
  have hketx (x w) : ketx x w = U w (Sum.elim x (fun _ ↦ 0)) := by simp [ketx, Matrix.mulVec_single]
  have hmulVec (A : unitaryGroup (σ → ZMod 2) ℂ) (B : unitaryGroup (σ_L → ZMod 2) ℂ)
      (y : σ ⊕ σ_L → ZMod 2) :
      ((sumKronUnitary A B : Matrix _ _ ℂ) *ᵥ choiEncodingState U) y =
        ∑ x : σ_L → ZMod 2, B.1 (y ∘ Sum.inr) x * (A.1 *ᵥ ketx x) (y ∘ Sum.inl) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (sumPiEquiv σ σ_L (ZMod 2)).symm,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, sumPiEquiv_symm_apply, sumKronUnitary_apply,
      choiEncodingState_apply, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hketx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpauliX (j : σ_L) (r x : σ_L → ZMod 2) :
      pauliHermOp (Pi.single j (1 : ZMod 2)) 0 r x =
        if x = r + Pi.single j (1 : ZMod 2) then 1 else 0 := by
    rw [Matrix.pauliHermOp_def, Matrix.piKronecker_apply]
    have hf (i : σ_L) :
        pauliHermSingle ((Pi.single j (1 : ZMod 2) : σ_L → ZMod 2) i) 0 (r i) (x i) =
          if x i = (r + (Pi.single j (1 : ZMod 2) : σ_L → ZMod 2)) i then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        rcases zmod2_cases (r i) with h0 | h0 <;> rcases zmod2_cases (x i) with h1 | h1 <;>
          simp [h0, h1, Matrix.pauliHermSingle_one_zero, Matrix.pauliX_apply,
            show (1 : ZMod 2) + 1 = 0 from by decide]
      · simp [hij, Matrix.pauliHermSingle_zero_zero, Matrix.pauliI_eq_one, Matrix.one_apply,
          eq_comm]
    simp_rw [Pi.zero_apply, hf, Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
  have hpauliZ (j : σ_L) (r x : σ_L → ZMod 2) :
      pauliHermOp 0 (Pi.single j (1 : ZMod 2)) r x =
        if x = r then (-1 : ℂ) ^ (r j).val else 0 := by
    rw [Matrix.pauliHermOp_def, Matrix.piKronecker_apply]
    have hf (i : σ_L) :
        pauliHermSingle 0 ((Pi.single j (1 : ZMod 2) : σ_L → ZMod 2) i) (r i) (x i) =
          (if x i = r i then 1 else 0) * if i = j then (-1 : ℂ) ^ (r j).val else 1 := by
      by_cases hij : i = j
      · subst hij
        rcases zmod2_cases (r i) with h0 | h0 <;> rcases zmod2_cases (x i) with h1 | h1 <;>
          simp [h0, h1, Matrix.pauliHermSingle_zero_one, Matrix.pauliZ_apply,
            show (1 : ZMod 2).val = 1 from rfl]
      · simp [hij, Matrix.pauliHermSingle_zero_zero, Matrix.pauliI_eq_one, Matrix.one_apply,
          eq_comm]
    simp_rw [Pi.zero_apply, hf, Finset.prod_mul_distrib, Finset.prod_boole, Finset.prod_ite_eq',
      Finset.mem_univ]
    simp [← funext_iff, ite_mul, one_mul, zero_mul]
  have hS_gen : ∀ W ∈ ((fun U' ↦ sumKronUnitary U' 1) '' (S : Set _) ∪
      Set.range (fun j ↦ siteEncOp Xbar Zbar j 1 0) ∪
      Set.range (fun j ↦ siteEncOp Xbar Zbar j 0 1)),
      W.1 *ᵥ choiEncodingState U = choiEncodingState U := by
    rintro _ ((⟨V, hV, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) <;> ext y <;> dsimp only
    · rw [hmulVec]; simp only [OneMemClass.coe_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        show ∀ x, V.1 *ᵥ ketx x = ketx x from fun x ↦ mem_stabilizerCodespace_iff.mp (hcode x) V hV]
      rw [choiEncodingState_apply, hketx]
    · rw [siteEncOp_def, hmulVec]; simp_rw [coe_pauliHermOpUnitary, Pi.single_zero, hpauliX]
      simp only [encLogicalOp_one_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, show ∀ x, (Xbar j).1 *ᵥ ketx x = ketx (x + Pi.single j 1)
          from hX_act j]
      have hadd : y ∘ Sum.inr + Pi.single j 1 + Pi.single j 1 = y ∘ Sum.inr := by
        ext l; by_cases hl : l = j <;> simp [hl, add_assoc, CharTwo.add_self_eq_zero]
      rw [hadd, choiEncodingState_apply, hketx]
    · rw [siteEncOp_def, hmulVec]; simp_rw [coe_pauliHermOpUnitary, Pi.single_zero, hpauliZ]
      simp only [encLogicalOp_zero_one, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, show ∀ x, (Zbar j).1 *ᵥ ketx x = ((-1 : ℂ) ^ (x j).val) • ketx x from hZ_act j,
        Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rw [choiEncodingState_apply, hketx]
  refine mem_stabilizerCodespace_iff.mpr fun W hW ↦ by
    rw [encodingStabilizerK_def] at hW
    exact Subgroup.closure_induction
      (p := fun (W : unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ) _ ↦
        W.1 *ᵥ choiEncodingState U = choiEncodingState U) hS_gen (by simp)
      (fun A B _ _ hA hB ↦ by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hB, hA])
      (fun A _ hA ↦ by simpa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using
        (congrArg (A⁻¹.1 *ᵥ ·) hA).symm) hW

/-- Isometric encoding `U` of `[[n, k]]` code `S` gives `Π(T_C) = 2⁻ᵏ • |T_C⟩⟨T_C|`. -/
theorem stabilizerProjector_encodingStabilizerK_eq_ketBra {σ_A : Type*} [Fintype σ_A]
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
    stabilizerProjector (encodingStabilizerK S Xbar Zbar) =
      ((2 ^ Fintype.card σ_L : ℕ) : ℂ)⁻¹ • ketBra (choiEncodingState U) :=
  stabilizerProjector_eq_inv_smul_ketBra
    (isStabilizerSubgroup_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff)
    (finrank_stabilizerCodespace_encodingStabilizerK hS hk hXm hZm hXh hZh hXc hZc hXZ_same
      hXX_diff hZZ_diff hXZ_diff)
    (choiEncodingState_mem_stabilizerCodespace hcode hX_act hZ_act)
    (Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))) (sum_star_mul_choiEncodingState hU)

/-! ### 3. Multi-qubit logical cosets and Corollary 4.7 (`enumerators_journal.tex`, lines 441–446)
-/

/-- Multi-qubit logical coset finset `P̄ S` in symplectic coordinates on `σ`, indexed by
`p : logicalLegs σ σ_L → Fin 2 × Fin 2`. -/
def multiLogicalCosetSympFinset (S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ))
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (p : logicalLegs σ σ_L → Fin 2 × Fin 2) : Finset ((σ → ZMod 2) × (σ → ZMod 2)) := by
  classical
  exact Finset.univ.filter fun ab ↦ ∃ (U : unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
    (∑ j : σ_L,
      (finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 • pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
       finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 • pauliSymplecticRepr ⟨Zbar j, hZm j⟩)) +
      pauliSymplecticRepr ⟨U, hS.1 hU⟩ = ab

@[simp, grind =] theorem mem_multiLogicalCosetSympFinset
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (p : logicalLegs σ σ_L → Fin 2 × Fin 2)
    {ab : (σ → ZMod 2) × (σ → ZMod 2)} :
    ab ∈ multiLogicalCosetSympFinset S hS hXm hZm p ↔
      ∃ (U : unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
        (∑ j : σ_L,
          (finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 •
              pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
           finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 •
              pauliSymplecticRepr ⟨Zbar j, hZm j⟩)) +
          pauliSymplecticRepr ⟨U, hS.1 hU⟩ = ab := by
  classical simp [multiLogicalCosetSympFinset]

theorem multiLogicalCosetSympFinset_zero {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ) :
    multiLogicalCosetSympFinset S hS hXm hZm 0 = signedPauliFinset S := by
  ext ab; simp [mem_signedPauliFinset, isSignedPauliMem_iff_hasSympReprIn hS, hasSympReprIn_def]

theorem isSignedPauliMem_encodingStabilizerK_iff
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (p : logicalLegs σ σ_L → Fin 2 × Fin 2) (a' b' : σ → ZMod 2) :
    isSignedPauliMem (encodingStabilizerK S Xbar Zbar)
        (Sum.elim a' fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1)
        (Sum.elim b' fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2) ↔
      (a', b') ∈ multiLogicalCosetSympFinset S hS hXm hZm p := by
  have hT := isStabilizerSubgroup_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
    hZZ_diff hXZ_diff
  rw [isSignedPauliMem_iff_hasSympReprIn hT, hasSympReprIn_def, mem_multiLogicalCosetSympFinset]
  let u : σ_L → ZMod 2 := fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1
  let v : σ_L → ZMod 2 := fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2
  constructor
  · rintro ⟨W, hW, hr⟩
    obtain ⟨u', v', U, hU, rfl⟩ := (mem_encodingStabilizerK_iff hS hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff _).mp hW
    have hm := encQuadK_mem_pauliGroup hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff u' v' hU
    rw [pauliSymplecticRepr_encQuadK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff u' v' hU hm] at hr
    have hu : u' = u :=
      funext fun j ↦ by simpa [u] using congrFun (congrArg Prod.fst hr) (Sum.inr j)
    have hv : v' = v :=
      funext fun j ↦ by simpa [v] using congrFun (congrArg Prod.snd hr) (Sum.inr j)
    subst hu; subst hv; dsimp only [u, v] at hr; refine ⟨U, hU, ?_⟩
    exact Prod.ext (funext fun x ↦ by simpa using congrFun (congrArg Prod.fst hr) (Sum.inl x))
      (funext fun x ↦ by simpa using congrFun (congrArg Prod.snd hr) (Sum.inl x))
  · rintro ⟨U, hU, hr⟩
    refine ⟨encQuadK Xbar Zbar u v U,
      (mem_encodingStabilizerK_iff hS hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff _).mpr
        ⟨u, v, U, hU, rfl⟩, ?_⟩
    have hm := encQuadK_mem_pauliGroup hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff u v hU
    rw [pauliSymplecticRepr_encQuadK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff u v hU hm, hr]

theorem symplecticPairing_multiCoset {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    {p : logicalLegs σ σ_L → Fin 2 × Fin 2} {ab : (σ → ZMod 2) × (σ → ZMod 2)}
    (hab : ab ∈ multiLogicalCosetSympFinset S hS hXm hZm p) (s : logicalLegs σ σ_L) :
    let l := (logicalLegEquiv σ σ_L).symm s
    symplecticPairing ab.1 ab.2 (pauliSymplecticRepr ⟨Zbar l, hZm l⟩).1
        (pauliSymplecticRepr ⟨Zbar l, hZm l⟩).2 = finTwoEquivZModTwo (p s).1 ∧
      symplecticPairing ab.1 ab.2 (pauliSymplecticRepr ⟨Xbar l, hXm l⟩).1
        (pauliSymplecticRepr ⟨Xbar l, hXm l⟩).2 = finTwoEquivZModTwo (p s).2 := by
  let H : MultiEncHyp S Xbar Zbar :=
    ⟨hS, hXm, hZm, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩
  obtain ⟨U, hU, rfl⟩ := (mem_multiLogicalCosetSympFinset hS hXm hZm p).mp hab
  simpa [(logicalLegEquiv σ σ_L).apply_symm_apply s] using
    symplecticPairing_sum_rXZ H (fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1)
      (fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2) hU
      ((logicalLegEquiv σ σ_L).symm s)

/-- Distinct logical coset indices produce disjoint cosets in `(σ → ZMod 2) × (σ → ZMod 2)`. -/
theorem multiLogicalCosetSympFinset_disjoint {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    {p₁ p₂ : logicalLegs σ σ_L → Fin 2 × Fin 2} (hne : p₁ ≠ p₂) :
    Disjoint (multiLogicalCosetSympFinset S hS hXm hZm p₁)
      (multiLogicalCosetSympFinset S hS hXm hZm p₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne <| funext fun s ↦
    let hp1 := symplecticPairing_multiCoset hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff h1 s
    let hp2 := symplecticPairing_multiCoset hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
      hXZ_diff h2 s
    Prod.ext (finTwoEquivZModTwo.injective (hp1.1.symm.trans hp2.1))
      (finTwoEquivZModTwo.injective (hp1.2.symm.trans hp2.2))

private lemma biUnion_multiLogicalCosetSympFinset_hyp
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (H : MultiEncHyp S Xbar Zbar)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L) :
    (Finset.univ : Finset (logicalLegs σ σ_L → Fin 2 × Fin 2)).biUnion
        (multiLogicalCosetSympFinset S H.hS H.hXm H.hZm) = normalizerSympFinset S := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun ab hab ↦ ?_) ?_
  · obtain ⟨p, _, hab'⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨U, hU, rfl⟩ := (mem_multiLogicalCosetSympFinset H.hS H.hXm H.hZm p).mp hab'
    refine mem_normalizerSympFinset.mpr ((normalizerSympMem_iff_symplecticPairing H.hS _ _).mpr
      fun V hV ↦ ?_)
    let rX (j : σ_L) := pauliSymplecticRepr ⟨Xbar j, H.hXm j⟩
    let rZ (j : σ_L) := pauliSymplecticRepr ⟨Zbar j, H.hZm j⟩
    have hsum : (∑ j : σ_L, (finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 • rX j +
          finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 • rZ j)) =
        (∑ j : σ_L, finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 • (rX j).1 +
          ∑ j : σ_L, finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 • (rZ j).1,
         ∑ j : σ_L, finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 • (rX j).2 +
          ∑ j : σ_L, finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 • (rZ j).2) := by
      ext <;> simp [Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    simp only [Prod.fst_add, Prod.snd_add]; rw [hsum, symplecticPairing_add_left,
      symplecticPairing_add_left, symplecticPairing_finset_sum_left Finset.univ rX,
      symplecticPairing_finset_sum_left Finset.univ rZ]
    have hVX (j : σ_L) : symplecticPairing (rX j).1 (rX j).2
        (pauliSymplecticRepr ⟨V, H.hS.1 hV⟩).1 (pauliSymplecticRepr ⟨V, H.hS.1 hV⟩).2 = 0 :=
      (Matrix.mem_pauliGroup_comm_iff ⟨Xbar j, H.hXm j⟩ ⟨V, H.hS.1 hV⟩).mp
        (Subtype.ext (H.hXc j V hV))
    have hVZ (j : σ_L) : symplecticPairing (rZ j).1 (rZ j).2
        (pauliSymplecticRepr ⟨V, H.hS.1 hV⟩).1 (pauliSymplecticRepr ⟨V, H.hS.1 hV⟩).2 = 0 :=
      (Matrix.mem_pauliGroup_comm_iff ⟨Zbar j, H.hZm j⟩ ⟨V, H.hS.1 hV⟩).mp
        (Subtype.ext (H.hZc j V hV))
    have hVU : symplecticPairing (pauliSymplecticRepr ⟨U, H.hS.1 hU⟩).1
        (pauliSymplecticRepr ⟨U, H.hS.1 hU⟩).2 (pauliSymplecticRepr ⟨V, H.hS.1 hV⟩).1
        (pauliSymplecticRepr ⟨V, H.hS.1 hV⟩).2 = 0 :=
      (Matrix.mem_pauliGroup_comm_iff ⟨U, H.hS.1 hU⟩ ⟨V, H.hS.1 hV⟩).mp
        (Subtype.ext (H.hS.2.1 U hU V hV))
    simp [hVX, hVZ, hVU]
  · rw [Finset.card_biUnion (fun _ _ _ _ hne ↦
        multiLogicalCosetSympFinset_disjoint H.hS H.hXm H.hZm H.hXh H.hZh H.hXc H.hZc H.hXZ_same
          H.hXX_diff H.hZZ_diff H.hXZ_diff hne),
      card_normalizerSympFinset H.hS, hk]
    have hcard (p : logicalLegs σ σ_L → Fin 2 × Fin 2) :
        (multiLogicalCosetSympFinset S H.hS H.hXm H.hZm p).card = Nat.card S := by
      have hf := stabilizer_set_finite H.hS; rw [← card_stabilizer_toFinset H.hS]; symm
      exact Finset.card_bij (fun U hU ↦ (∑ j : σ_L,
          (finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 •
              pauliSymplecticRepr ⟨Xbar j, H.hXm j⟩ +
           finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 •
              pauliSymplecticRepr ⟨Zbar j, H.hZm j⟩)) +
          pauliSymplecticRepr ⟨U, H.hS.1 (hf.mem_toFinset.mp hU)⟩)
        (fun U hU ↦ (mem_multiLogicalCosetSympFinset H.hS H.hXm H.hZm p).mpr
          ⟨U, hf.mem_toFinset.mp hU, rfl⟩)
        (fun _ h1 _ h2 hr ↦ pauliSymplecticRepr_stabilizer_inj H.hS (hf.mem_toFinset.mp h1)
          (hf.mem_toFinset.mp h2) (add_left_cancel hr))
        fun _ hab ↦ let ⟨U, hU, hr⟩ := (mem_multiLogicalCosetSympFinset H.hS H.hXm H.hZm p).mp hab
          ⟨U, hf.mem_toFinset.mpr hU, hr⟩
    simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_congr (logicalLegEquiv σ σ_L).symm, smul_eq_mul]
    have := H.hS.finite; have hnat := natCard_mul_finrank_stabilizerCodespace H.hS; rw [hk] at hnat
    exact le_of_eq <| by
      calc 2 ^ Fintype.card σ_L * 2 ^ Fintype.card σ
          = 2 ^ Fintype.card σ_L * (Nat.card S * 2 ^ Fintype.card σ_L) := by rw [hnat]
        _ = (2 * 2) ^ Fintype.card σ_L * Nat.card S := by rw [mul_pow]; ring
        _ = (2 ^ 2) ^ Fintype.card σ_L * Nat.card S := by norm_num

/-- The `4^k` logical cosets partition `normalizerSympFinset S` when `dim C(S) = 2^k`. -/
theorem biUnion_multiLogicalCosetSympFinset {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2 ^ Fintype.card σ_L)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (hXh : ∀ j, (Xbar j).1.IsHermitian)
    (hZh : ∀ j, (Zbar j).1.IsHermitian) (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j)
    (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    (Finset.univ : Finset (logicalLegs σ σ_L → Fin 2 × Fin 2)).biUnion
        (multiLogicalCosetSympFinset S hS hXm hZm) = normalizerSympFinset S :=
  biUnion_multiLogicalCosetSympFinset_hyp
    ⟨hS, hXm, hZm, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩ hk

/-- No non-identity stabilizer in `encodingStabilizerK S Xbar Zbar` is supported solely on
`Sum.inr j`. -/
theorem no_single_site_encodingStabilizerK_inr {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (j : σ_L) (q : Fin 2 × Fin 2) (hq : q ≠ (0, 0)) :
    ¬isSignedPauliMem (encodingStabilizerK S Xbar Zbar)
      (Pi.single (Sum.inr j) (finTwoEquivZModTwo q.1))
      (Pi.single (Sum.inr j) (finTwoEquivZModTwo q.2)) := by
  intro hmem
  let p : logicalLegs σ σ_L → Fin 2 × Fin 2 := fun s ↦
    if s = logicalLegEquiv σ σ_L j then q else (0, 0)
  have h1 : Pi.single (Sum.inr j) (finTwoEquivZModTwo q.1) =
      Sum.elim (0 : σ → ZMod 2) fun l ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L l)).1 := by
    ext (x | l); · simp
    · by_cases hl : l = j <;> simp [p, hl, Sum.inr.injEq]
  have h2 : Pi.single (Sum.inr j) (finTwoEquivZModTwo q.2) =
      Sum.elim (0 : σ → ZMod 2) fun l ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L l)).2 := by
    ext (x | l); · simp
    · by_cases hl : l = j <;> simp [p, hl, Sum.inr.injEq]
  rw [h1, h2, isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same
    hXX_diff hZZ_diff hXZ_diff p 0 0] at hmem
  have hp := symplecticPairing_multiCoset hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff
    hXZ_diff hmem (logicalLegEquiv σ σ_L j)
  simp only [p, ↓reduceIte, symplecticPairing_zero_left] at hp
  exact hq (Prod.ext (finTwoEquivZModTwo.injective hp.1.symm)
    (finTwoEquivZModTwo.injective hp.2.symm))

/-- **Corollary 4.7 (strong cleaning on logical legs, lines 441–446)**: every Pauli operator on
`logicalLegs σ σ_L` extends to a stabilizer in `encodingStabilizerK`, and no single-site
non-identity stabilizer is supported on any `Sum.inr j`. -/
theorem strong_cleaning_encodingStabilizerK_inr {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) :
    (∀ abJ : (logicalLegs σ σ_L → ZMod 2) × (logicalLegs σ σ_L → ZMod 2),
      ∃ ab : (σ ⊕ σ_L → ZMod 2) × (σ ⊕ σ_L → ZMod 2),
        isSignedPauliMem (encodingStabilizerK S Xbar Zbar) ab.1 ab.2 ∧
        ∀ s : logicalLegs σ σ_L, ab.1 s.1 = abJ.1 s ∧ ab.2 s.1 = abJ.2 s) ∧
    (∀ j : σ_L, ∀ q : Fin 2 × Fin 2, q ≠ (0, 0) →
      ¬isSignedPauliMem (encodingStabilizerK S Xbar Zbar)
        (Pi.single (Sum.inr j) (finTwoEquivZModTwo q.1))
        (Pi.single (Sum.inr j) (finTwoEquivZModTwo q.2))) := by
  refine ⟨fun abJ ↦ ?_, fun j q hq ↦ no_single_site_encodingStabilizerK_inr hS hXm hZm hXh hZh
    hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff j q hq⟩
  let p : logicalLegs σ σ_L → Fin 2 × Fin 2 := fun s ↦
    (finTwoEquivZModTwo.symm (abJ.1 s), finTwoEquivZModTwo.symm (abJ.2 s))
  let ab' := ∑ j : σ_L,
    (finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1 • pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
     finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2 • pauliSymplecticRepr ⟨Zbar j, hZm j⟩)
  have hmem' : (ab'.1, ab'.2) ∈ multiLogicalCosetSympFinset S hS hXm hZm p :=
    (mem_multiLogicalCosetSympFinset hS hXm hZm p).mpr ⟨1, S.one_mem, by
      rw [show (⟨1, hS.1 S.one_mem⟩ : pauliGroup σ) = 1 from rfl,
        Matrix.pauliSymplecticRepr_one]
      change ab' + 0 = (ab'.1, ab'.2); rw [add_zero]⟩
  refine ⟨(Sum.elim ab'.1 fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).1,
      Sum.elim ab'.2 fun j ↦ finTwoEquivZModTwo (p (logicalLegEquiv σ σ_L j)).2),
    (isSignedPauliMem_encodingStabilizerK_iff hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff p ab'.1 ab'.2).mpr hmem', fun s ↦ ?_⟩
  rcases s with ⟨_ | j, hs⟩
  · exact absurd hs (not_inl_mem_logicalLegs _)
  · simp only [Sum.elim_inr, p, Equiv.apply_symm_apply]
    exact ⟨congrArg abJ.1 (Subtype.ext (coe_logicalLegEquiv j)),
      congrArg abJ.2 (Subtype.ext (coe_logicalLegEquiv j))⟩

/-- **Corollary 4.7 (`vectorEnum` diagonality on `Π_T`, lines 441–446)**: for every logical qubit
`j : σ_L`, `vectorEnumA` and `vectorEnumB` of `stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)`
at leg `Sum.inr j` are diagonal. -/
theorem vectorEnum_encodingStabilizerK_diagonal {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) (j : σ_L) :
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) =
      Matrix.diagonal (reducedVectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))) ∧
    vectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar)) =
      Matrix.diagonal (reducedVectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j)
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))
        (stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar))) :=
  vectorEnum_stabilizerProjFin2_eq_diagonal_of_no_single_site
    (isStabilizerSubgroup_encodingStabilizerK hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff) (Sum.inr j)
    (no_single_site_encodingStabilizerK_inr hS hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff
      hZZ_diff hXZ_diff j)

private lemma vectorEnumA_smul_left_right {ι₀ α ι : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : ι₀) (c : ℂ)
    (M : Matrix (ι₀ → α) (ι₀ → α) ℂ) (p p' : ι) :
    vectorEnumA op idIdx j (c • M) (c • M) p p' =
      (c * c) • vectorEnumA op idIdx j M M p p' := by
  rw [vectorEnumA_apply, vectorEnumA_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul]
  ring

private lemma vectorEnumB_smul_left_right {ι₀ α ι : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : ι₀) (c : ℂ)
    (M : Matrix (ι₀ → α) (ι₀ → α) ℂ) (p p' : ι) :
    vectorEnumB op idIdx j (c • M) (c • M) p p' =
      (c * c) • vectorEnumB op idIdx j M M p p' := by
  rw [vectorEnumB_apply, vectorEnumB_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, map_mul,
    Polynomial.smul_eq_C_mul]; ring

/-- **Corollary 4.7 on `|T_C⟩⟨T_C|` (lines 441–446)**: for every logical qubit `j : σ_L`,
`vectorEnumA` and `vectorEnumB` of `ketBra (choiEncodingState U)` at leg `Sum.inr j` are
diagonal. -/
theorem vectorEnum_ketBra_encodingStabilizerK_diagonal {σ_A : Type*} [Fintype σ_A] [DecidableEq σ_A]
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
    (j : σ_L) :
    let M := (ketBra (choiEncodingState U)).submatrix
      (sitePiEquiv (σ ⊕ σ_L)) (sitePiEquiv (σ ⊕ σ_L))
    vectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j) M M =
      Matrix.diagonal
        (reducedVectorEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j) M M) ∧
    vectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j) M M =
      Matrix.diagonal
        (reducedVectorEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (Sum.inr j) M M) := by
  intro M
  have hsub : M = ((2 ^ Fintype.card σ_L : ℕ) : ℂ) •
      stabilizerProjFin2 (encodingStabilizerK S Xbar Zbar) := by
    ext; simp [M, stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizerK_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ_same hXX_diff hZZ_diff hXZ_diff hU hcode hX_act hZ_act]
  have ⟨hA, hB⟩ := vectorEnum_encodingStabilizerK_diagonal hS hXm hZm hXh hZh hXc hZc hXZ_same
    hXX_diff hZZ_diff hXZ_diff j
  refine ⟨vectorEnumA_eq_diagonal_reduced _ _ _ _ _ fun p p' hp ↦ ?_,
    vectorEnumB_eq_diagonal_reduced _ _ _ _ _ fun p p' hp ↦ ?_⟩
  · have hA0 := congr_fun₂ hA p p'; rw [Matrix.diagonal_apply_ne _ hp] at hA0
    rw [hsub, vectorEnumA_smul_left_right, hA0, smul_zero]
  · have hB0 := congr_fun₂ hB p p'; rw [Matrix.diagonal_apply_ne _ hp] at hB0
    rw [hsub, vectorEnumB_smul_left_right, hB0, smul_zero]

end EncodingStabilizerK

end Papers.arxiv_2211_02756
