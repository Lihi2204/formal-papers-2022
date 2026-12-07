module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.CanonicalCore

import Mathlib.Tactic.FinCases

/-!
# Canonically Integrable Functions: Canonical Integral, Linear Operations, and Finite Sums

This module continues the formalization of Section 10 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*,
defining the canonical integral `canonIntegral`, interleaving addition `canonAdd`, 3-term block
indexing helpers `block3Seq` / `block3Elt` / `block3Assemble`, scalar multiplication `canonSmul`,
subtraction `canonSub`, and finite sums `canonFinSum` on `CanonRep L`, together with their
partial-function equivalences, integral linearity laws, congruence lemmas, and compatibility with
`canonEmbed`.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.canonRep_summable_integral`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_def`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_canonEmbed`
- `Papers.arxiv_2207_08684.BishopMeasure.canonAdd`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonAdd_apply_inl`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonAdd_apply_inr`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonAdd_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_canonAdd`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed_addOp_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonAdd_congr`
- `Papers.arxiv_2207_08684.BishopMeasure.block3Seq`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Seq_apply`,
  `Papers.arxiv_2207_08684.BishopMeasure.summable_block3`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Elt`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Elt_toFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Elt_apply`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Assemble`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Assemble_toFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.block3Assemble_apply`
- `Papers.arxiv_2207_08684.BishopMeasure.canonSmul`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSmul_apply_zero`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSmul_apply_one`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSmul_apply_two`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonSmul_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_canonSmul`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed_smulOp_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSmul_congr`
- `Papers.arxiv_2207_08684.BishopMeasure.canonSub`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSub_def`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonSub_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_canonSub`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonSub_congr`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonFinSum`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonFinSum_one`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonFinSum_add_one`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_canonFinSum`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonFinSum_of_family`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonFinSum_extract`

## Source correspondence

`PetrakisZeuner.tex` (Section 10, lines 2955–2972):
- Canonical addition, scalar multiplication, and integral (lines 2955–2972): `canonIntegral`,
  `canonIntegral_canonEmbed`, `canonAdd`, `canonPartialFun_canonAdd_equiv`,
  `canonIntegral_canonAdd`, `canonEmbed_addOp_equiv`, `canonSmul`,
  `canonPartialFun_canonSmul_equiv`, `canonIntegral_canonSmul`, `canonEmbed_smulOp_equiv`,
  `canonSub`, `canonFinSum`, `canonIntegral_canonFinSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

/-! ### 1. Canonical Integral, Addition, Scalar Multiplication, and Finite Sums -/

section CanonicalIntegralAndOps
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

private lemma pnat_coe_add_one (k : ℕ+) : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := by
  rw [PNat.add_coe, PNat.one_coe]

private lemma pnat_rec_ops {P : ℕ+ → Prop} (h1 : P 1) (hs : ∀ k : ℕ+, P k → P (k + 1)) (K : ℕ+) :
    P K := by
  have h : ∀ n : ℕ, P (natEquivPNat n) := fun n ↦ by
    induction n with
    | zero => rw [natEquivPNat_zero]; exact h1
    | succ n ih =>
      have hn : natEquivPNat (n + 1) = natEquivPNat n + 1 :=
        PNat.coe_inj.mp (by rw [pnat_coe_add_one, pnat_coe_natEquivPNat, pnat_coe_natEquivPNat])
      rw [hn]; exact hs (natEquivPNat n) ih
  have hKe : natEquivPNat ((K : ℕ) - 1) = K :=
    PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat]; exact Nat.sub_add_cancel K.pos)
  rw [← hKe]; exact h ((K : ℕ) - 1)

/-- For every `α : CanonRep L`, the sequence `n ↦ L.integral (α n)` is summable. -/
theorem canonRep_summable_integral (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    Summable fun n : ℕ+ ↦ L.integral (α n) :=
  (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ abs_integral_le_integral_abs L (α n)) α.summable_abs).of_abs

/-- The canonical integral `∫ α := ∑_{n ∈ ℕ+} ∫ α_n` on `CanonRep L`. -/
@[expose]
noncomputable def canonIntegral (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) : ℝ :=
  ∑' n : ℕ+, L.integral (α n)

/-- Definitional unfolding of `canonIntegral`. -/
lemma canonIntegral_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    canonIntegral L α = ∑' n : ℕ+, L.integral (α n) := rfl

/-- `canonIntegral` commutes with `canonEmbed`: `∫ (canonEmbed L i) = ∫ i`. -/
theorem canonIntegral_canonEmbed (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    canonIntegral L (canonEmbed L i) = L.integral i := by
  rw [canonIntegral_def]
  have hfun : (fun n : ℕ+ ↦ L.integral (canonEmbed L i n)) =
      fun n ↦ if n = 1 then L.integral i else 0 := by
    funext n; by_cases hn : n = 1
    · subst hn; simp [canonEmbed_apply_one]
    · simp [hn, canonEmbed_apply_of_ne_one L i hn, L.pis1_int]
  rw [hfun, tsum_ite_eq]

/-- Pointwise addition on `CanonRep L` via interleaving `(α₁, β₁, α₂, β₂, ...)`. -/
@[expose]
def canonAdd (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) : CanonRep L where
  seq m := Sum.elim α β (pnatSumEquiv.symm m)
  summable_abs := by
    refine pnatSumEquiv.summable_iff.mp (summable_pnatSum_iff.mpr ⟨?_, ?_⟩)
    · simpa [Function.comp_def] using α.summable_abs
    · simpa [Function.comp_def] using β.summable_abs

@[simp] lemma canonAdd_apply_inl (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L)
    (k : ℕ+) : canonAdd L α β (pnatSumEquiv (Sum.inl k)) = α k := by
  change Sum.elim α β (pnatSumEquiv.symm (pnatSumEquiv (Sum.inl k))) = α k; simp

@[simp] lemma canonAdd_apply_inr (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L)
    (k : ℕ+) : canonAdd L α β (pnatSumEquiv (Sum.inr k)) = β k := by
  change Sum.elim α β (pnatSumEquiv.symm (pnatSumEquiv (Sum.inr k))) = β k; simp

private lemma canonAdd_apply_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L)
    (m : ℕ+) : Sum.elim α β (pnatSumEquiv.symm m) = canonAdd L α β m := rfl

private lemma canonAdd_le_pAdd (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) :
    PartialFun.LE (canonPartialFun L (canonAdd L α β))
      (pAdd (canonPartialFun L α) (canonPartialFun L β)) := by
  refine partialFun_real_le_iff.mpr fun (Φ : (canonDom L (canonAdd L α β)).Carrier) ↦ ?_
  let seqL : ∀ k : ℕ+, (L.family.domFamily.subset (α k)).Carrier := fun k ↦
    domCast L (canonAdd_apply_inl L α β k) (canonDomElt L Φ (pnatSumEquiv (Sum.inl k)))
  let seqR : ∀ k : ℕ+, (L.family.domFamily.subset (β k)).Carrier := fun k ↦
    domCast L (canonAdd_apply_inr L α β k) (canonDomElt L Φ (pnatSumEquiv (Sum.inr k)))
  have hL_eq : ∀ k : ℕ+, (L.family.domFamily.subset (α k)).toFun (seqL k) ≈
      (canonDom L (canonAdd L α β)).toFun Φ := fun k ↦ by
    dsimp only [seqL]; rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L _ Φ _)
  have hR_eq : ∀ k : ℕ+, (L.family.domFamily.subset (β k)).toFun (seqR k) ≈
      (canonDom L (canonAdd L α β)).toFun Φ := fun k ↦ by
    dsimp only [seqR]; rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L _ Φ _)
  have hsum_split : Summable (fun z : ℕ+ ⊕ ℕ+ ↦
      |L.family.apply (canonAdd L α β (pnatSumEquiv z)) (canonDomElt L Φ (pnatSumEquiv z))|) :=
    pnatSumEquiv.summable_iff.mpr (canonDom_summable_abs L (canonAdd L α β) Φ)
  obtain ⟨hsumL, hsumR⟩ := summable_pnatSum_iff.mp hsum_split
  obtain ⟨ΦL, hΦL_dom, hΦL_elt⟩ := canonDomMk_spec L α seqL hL_eq
    (hsumL.congr fun k ↦ by dsimp only [Function.comp_def, seqL]; rw [domCast_apply])
  obtain ⟨ΦR, hΦR_dom, hΦR_elt⟩ := canonDomMk_spec L β seqR hR_eq
    (hsumR.congr fun k ↦ by dsimp only [Function.comp_def, seqR]; rw [domCast_apply])
  refine ⟨⟨(ΦL, ΦR), Setoid.trans hΦL_dom (Setoid.symm hΦR_dom)⟩, hΦL_dom, ?_⟩
  change (canonPartialFun L α).toFun ΦL + (canonPartialFun L β).toFun ΦR =
    (canonPartialFun L (canonAdd L α β)).toFun Φ
  rw [canonPartialFun_toFun, canonPartialFun_toFun, canonPartialFun_toFun,
    pnatSumEquiv_tsum_split (fun m ↦ L.family.apply (canonAdd L α β m) (canonDomElt L Φ m))
      hsumL.of_abs hsumR.of_abs]
  exact congrArg₂ (· + ·)
    (tsum_congr fun k ↦ by rw [hΦL_elt]; exact domCast_apply L _ _)
    (tsum_congr fun k ↦ by rw [hΦR_elt]; exact domCast_apply L _ _)

private def pAddDomSeq (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (ΦL : (canonDom L α).Carrier) (ΦR : (canonDom L β).Carrier) (m : ℕ+) :
    (L.family.domFamily.subset (canonAdd L α β m)).Carrier :=
  domCast L (canonAdd_apply_symm L α β m)
    (Sum.rec (canonDomElt L ΦL) (canonDomElt L ΦR) (pnatSumEquiv.symm m))

private lemma pAddDomSeq_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (ΦL : (canonDom L α).Carrier) (ΦR : (canonDom L β).Carrier)
    (hLR : (canonDom L α).toFun ΦL ≈ (canonDom L β).toFun ΦR) (m : ℕ+) :
    (L.family.domFamily.subset (canonAdd L α β m)).toFun (pAddDomSeq L ΦL ΦR m) ≈
      (canonDom L α).toFun ΦL := by
  dsimp only [pAddDomSeq]; rw [domCast_toFun]
  cases pnatSumEquiv.symm m with
  | inl k => exact Setoid.symm (canonDom_toFun_eq L α ΦL k)
  | inr k => exact Setoid.trans (Setoid.symm (canonDom_toFun_eq L β ΦR k)) (Setoid.symm hLR)

private lemma pAddDomSeq_elim (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (ΦL : (canonDom L α).Carrier) (ΦR : (canonDom L β).Carrier) (z : ℕ+ ⊕ ℕ+) :
    L.family.apply (canonAdd L α β (pnatSumEquiv z)) (pAddDomSeq L ΦL ΦR (pnatSumEquiv z)) =
      L.family.apply (Sum.elim α β z) (Sum.rec (canonDomElt L ΦL) (canonDomElt L ΦR) z) := by
  dsimp only [pAddDomSeq]; rw [domCast_apply]
  have hcon : ∀ a b : ℕ+ ⊕ ℕ+, a = b →
      L.family.apply (Sum.elim α β a) (Sum.rec (canonDomElt L ΦL) (canonDomElt L ΦR) a) =
        L.family.apply (Sum.elim α β b) (Sum.rec (canonDomElt L ΦL) (canonDomElt L ΦR) b) := by
    rintro a _ rfl; rfl
  exact hcon _ z (pnatSumEquiv.left_inv z)

private lemma pAdd_le_canonAdd (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) :
    PartialFun.LE (pAdd (canonPartialFun L α) (canonPartialFun L β))
      (canonPartialFun L (canonAdd L α β)) := by
  refine partialFun_real_le_iff.mpr fun (p : ((canonDom L α).inter (canonDom L β)).Carrier) ↦ ?_
  let ΦL := p.1.1; let ΦR := p.1.2; let seq := pAddDomSeq L ΦL ΦR
  have hinl : ∀ k : ℕ+, L.family.apply (canonAdd L α β (pnatSumEquiv (Sum.inl k)))
      (seq (pnatSumEquiv (Sum.inl k))) = L.family.apply (α k) (canonDomElt L ΦL k) :=
    fun k ↦ pAddDomSeq_elim L ΦL ΦR (Sum.inl k)
  have hinr : ∀ k : ℕ+, L.family.apply (canonAdd L α β (pnatSumEquiv (Sum.inr k)))
      (seq (pnatSumEquiv (Sum.inr k))) = L.family.apply (β k) (canonDomElt L ΦR k) :=
    fun k ↦ pAddDomSeq_elim L ΦL ΦR (Sum.inr k)
  have hsum_abs : Summable fun m : ℕ+ ↦ |L.family.apply (canonAdd L α β m) (seq m)| :=
    pnatSumEquiv.summable_iff.mp (summable_pnatSum_iff.mpr
      ⟨(canonDom_summable_abs L α ΦL).congr fun k ↦ by dsimp only [Function.comp_def]; rw [hinl],
       (canonDom_summable_abs L β ΦR).congr fun k ↦ by dsimp only [Function.comp_def]; rw [hinr]⟩)
  obtain ⟨Φ, hΦ_dom, hΦ_elt⟩ :=
    canonDomMk_spec L (canonAdd L α β) seq (pAddDomSeq_toFun L ΦL ΦR p.2) hsum_abs
  refine ⟨Φ, hΦ_dom, ?_⟩
  change (canonPartialFun L (canonAdd L α β)).toFun Φ =
    (canonPartialFun L α).toFun ΦL + (canonPartialFun L β).toFun ΦR
  rw [canonPartialFun_toFun, canonPartialFun_toFun, canonPartialFun_toFun]
  have hl : Summable fun k : ℕ+ ↦ L.family.apply (canonAdd L α β (pnatSumEquiv (Sum.inl k)))
      (canonDomElt L Φ (pnatSumEquiv (Sum.inl k))) :=
    (canonDom_summable L α ΦL).congr fun k ↦ by rw [hΦ_elt, hinl]
  have hr : Summable fun k : ℕ+ ↦ L.family.apply (canonAdd L α β (pnatSumEquiv (Sum.inr k)))
      (canonDomElt L Φ (pnatSumEquiv (Sum.inr k))) :=
    (canonDom_summable L β ΦR).congr fun k ↦ by rw [hΦ_elt, hinr]
  rw [pnatSumEquiv_tsum_split (fun m ↦ L.family.apply (canonAdd L α β m) (canonDomElt L Φ m))
    hl hr]
  exact congrArg₂ (· + ·)
    (tsum_congr fun k ↦ by rw [hΦ_elt, hinl]) (tsum_congr fun k ↦ by rw [hΦ_elt, hinr])

/-- The partial function of `canonAdd L α β` is equivalent to
`pAdd (canonPartialFun L α) (canonPartialFun L β)`. -/
theorem canonPartialFun_canonAdd_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α β : CanonRep L) :
    PartialFun.Equiv (canonPartialFun L (canonAdd L α β))
      (pAdd (canonPartialFun L α) (canonPartialFun L β)) :=
  ⟨canonAdd_le_pAdd L α β, pAdd_le_canonAdd L α β⟩

/-- Additivity of `canonIntegral`: `∫ (α + β) = ∫ α + ∫ β`. -/
theorem canonIntegral_canonAdd (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) :
    canonIntegral L (canonAdd L α β) = canonIntegral L α + canonIntegral L β := by
  rw [canonIntegral_def, canonIntegral_def, canonIntegral_def]
  have hl : Summable fun k ↦ L.integral (canonAdd L α β (pnatSumEquiv (Sum.inl k))) :=
    (canonRep_summable_integral L α).congr fun k ↦
      congrArg L.integral (canonAdd_apply_inl L α β k).symm
  have hr : Summable fun k ↦ L.integral (canonAdd L α β (pnatSumEquiv (Sum.inr k))) :=
    (canonRep_summable_integral L β).congr fun k ↦
      congrArg L.integral (canonAdd_apply_inr L α β k).symm
  rw [pnatSumEquiv_tsum_split (fun m ↦ L.integral (canonAdd L α β m)) hl hr]
  exact congrArg₂ (· + ·)
    (tsum_congr fun k ↦ by rw [canonAdd_apply_inl])
    (tsum_congr fun k ↦ by rw [canonAdd_apply_inr])

/-- Compatibility of `canonEmbed` with addition: `h(i + j) ≈ h(i) + h(j)`. -/
theorem canonEmbed_addOp_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    canonEmbed L (L.addOp i j) ≈ canonAdd L (canonEmbed L i) (canonEmbed L j) := by
  rw [canonRep_equiv_iff]
  exact PartialFun.equiv_trans (canonPartialFun_canonEmbed_equiv L (L.addOp i j))
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis2_fun i j))
      (PartialFun.equiv_trans
        (pAdd_congr (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L i))
          (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L j)))
        (PartialFun.equiv_symm
          (canonPartialFun_canonAdd_equiv L (canonEmbed L i) (canonEmbed L j)))))

/-- `canonAdd L` respects `≈` on `CanonRep L` in both arguments. -/
lemma canonAdd_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α₁ α₂ β₁ β₂ : CanonRep L}
    (hα : α₁ ≈ α₂) (hβ : β₁ ≈ β₂) : canonAdd L α₁ β₁ ≈ canonAdd L α₂ β₂ := by
  rw [canonRep_equiv_iff] at hα hβ ⊢
  exact PartialFun.equiv_trans (canonPartialFun_canonAdd_equiv L α₁ β₁)
    (PartialFun.equiv_trans (pAdd_congr hα hβ)
      (PartialFun.equiv_symm (canonPartialFun_canonAdd_equiv L α₂ β₂)))

end CanonicalIntegralAndOps

section Block3Ops
variable {I : Type uᵢ}

/-- Interleave a `ℕ+ × Fin 3`-indexed block of `I`-elements into a single `ℕ+`-indexed sequence. -/
@[expose] def block3Seq (block : ℕ+ → Fin 3 → I) (m : ℕ+) : I :=
  let p := pnatProdFin3Equiv.symm m; block p.1 p.2

@[simp] lemma block3Seq_apply (block : ℕ+ → Fin 3 → I) (k : ℕ+) (r : Fin 3) :
    block3Seq block (pnatProdFin3Equiv (k, r)) = block k r := by
  simp [block3Seq]

lemma summable_block3 (block : ℕ+ → Fin 3 → I) (f : I → ℝ)
    (h : ∀ r : Fin 3, Summable fun k : ℕ+ ↦ f (block k r)) :
    Summable fun m : ℕ+ ↦ f (block3Seq block m) := by
  refine pnatProdFin3Equiv.summable_iff.mp (summable_prod_fin3_iff.mpr fun r ↦ ?_)
  simpa only [Function.comp_def, block3Seq_apply] using h r

end Block3Ops

section CanonSmulSubFinSum
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Scalar multiplication on `CanonRep L` via 3-term blocks
`(a • α₁, α₁, (-1) • α₁, a • α₂, α₂, (-1) • α₂, ...)`, ensuring exact domain preservation
even when `a = 0`. -/
@[expose]
def canonSmul (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (α : CanonRep L) : CanonRep L where
  seq := block3Seq (fun k r ↦ match r with
    | ⟨0, _⟩ => L.smulOp a (α k) | ⟨1, _⟩ => α k | ⟨2, _⟩ => L.smulOp (-1) (α k))
  summable_abs := by
    refine summable_block3 _ (fun i ↦ L.integral (L.absOp i)) fun r ↦ ?_
    fin_cases r
    · simpa [integral_absOp_smulOp] using α.summable_abs.mul_left |a|
    · simpa using α.summable_abs
    · simpa [integral_absOp_smulOp] using α.summable_abs

@[simp] lemma canonSmul_apply_zero (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) (k : ℕ+) :
    canonSmul L a α (pnatProdFin3Equiv (k, 0)) = L.smulOp a (α k) := by
  dsimp only [canonSmul]; rw [CanonRep.coe_mk, block3Seq_apply]

@[simp] lemma canonSmul_apply_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) (k : ℕ+) :
    canonSmul L a α (pnatProdFin3Equiv (k, 1)) = α k := by
  dsimp only [canonSmul]; rw [CanonRep.coe_mk, block3Seq_apply]

@[simp] lemma canonSmul_apply_two (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) (k : ℕ+) :
    canonSmul L a α (pnatProdFin3Equiv (k, 2)) = L.smulOp (-1) (α k) := by
  dsimp only [canonSmul]; rw [CanonRep.coe_mk, block3Seq_apply]

/-- Extract the `(k, r)`-th block domain element from a `canonDom L γ` element. -/
@[expose] def block3Elt (L : PreIntegrationSpace.{uᵢ, u, v} X I) {blk : ℕ+ → Fin 3 → I}
    {γ : CanonRep L} (hγ : ∀ k r, γ (pnatProdFin3Equiv (k, r)) = blk k r)
    (Φ : (canonDom L γ).Carrier) (k : ℕ+) (r : Fin 3) :
    (L.family.domFamily.subset (blk k r)).Carrier :=
  domCast L (hγ k r) (canonDomElt L Φ (pnatProdFin3Equiv (k, r)))

lemma block3Elt_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) {blk : ℕ+ → Fin 3 → I}
    {γ : CanonRep L} (hγ : ∀ k r, γ (pnatProdFin3Equiv (k, r)) = blk k r)
    (Φ : (canonDom L γ).Carrier) (k : ℕ+) (r : Fin 3) :
    (L.family.domFamily.subset (blk k r)).toFun (block3Elt L hγ Φ k r) ≈
      (canonDom L γ).toFun Φ := by
  dsimp only [block3Elt]; rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L γ Φ _)

lemma block3Elt_apply (L : PreIntegrationSpace.{uᵢ, u, v} X I) {blk : ℕ+ → Fin 3 → I}
    {γ : CanonRep L} (hγ : ∀ k r, γ (pnatProdFin3Equiv (k, r)) = blk k r)
    (Φ : (canonDom L γ).Carrier) (k : ℕ+) (r : Fin 3) :
    L.family.apply (γ (pnatProdFin3Equiv (k, r)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, r))) =
      L.family.apply (blk k r) (block3Elt L hγ Φ k r) :=
  (domCast_apply L (hγ k r) (canonDomElt L Φ (pnatProdFin3Equiv (k, r)))).symm

/-- Reassemble a `3`-block collection of domain elements along `pnatProdFin3Equiv`. -/
@[expose] def block3Assemble (L : PreIntegrationSpace.{uᵢ, u, v} X I) {blk : ℕ+ → Fin 3 → I}
    {γ : CanonRep L}
    (hγ : ∀ m, blk (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 = γ m)
    (col : ∀ (k : ℕ+) (r : Fin 3), (L.family.domFamily.subset (blk k r)).Carrier)
    (m : ℕ+) : (L.family.domFamily.subset (γ m)).Carrier :=
  domCast L (hγ m) (col (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2)

lemma block3Assemble_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) {blk : ℕ+ → Fin 3 → I}
    {γ : CanonRep L}
    (hγ : ∀ m, blk (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 = γ m)
    (col : ∀ (k : ℕ+) (r : Fin 3), (L.family.domFamily.subset (blk k r)).Carrier) (m : ℕ+) :
    (L.family.domFamily.subset (γ m)).toFun (block3Assemble L hγ col m) ≈
      (L.family.domFamily.subset
        (blk (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2)).toFun
        (col (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2) := by
  dsimp only [block3Assemble]; rw [domCast_toFun]

lemma block3Assemble_apply (L : PreIntegrationSpace.{uᵢ, u, v} X I) {blk : ℕ+ → Fin 3 → I}
    {γ : CanonRep L}
    (hγ : ∀ m, blk (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 = γ m)
    (col : ∀ (k : ℕ+) (r : Fin 3), (L.family.domFamily.subset (blk k r)).Carrier)
    (k : ℕ+) (r : Fin 3) :
    L.family.apply (γ (pnatProdFin3Equiv (k, r)))
        (block3Assemble L hγ col (pnatProdFin3Equiv (k, r))) =
      L.family.apply (blk k r) (col k r) := by
  dsimp only [block3Assemble]; rw [domCast_apply]
  have hcon : ∀ p q : ℕ+ × Fin 3, p = q →
      L.family.apply (blk p.1 p.2) (col p.1 p.2) =
        L.family.apply (blk q.1 q.2) (col q.1 q.2) := by rintro p _ rfl; rfl
  exact hcon _ (k, r) (pnatProdFin3Equiv.left_inv (k, r))

private def canonSmulBlk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (α : CanonRep L) :
    ℕ+ → Fin 3 → I
  | k, ⟨0, _⟩ => L.smulOp a (α k) | k, ⟨1, _⟩ => α k | k, ⟨2, _⟩ => L.smulOp (-1) (α k)

private lemma canonSmul_eq_block3 (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) (k : ℕ+) (r : Fin 3) :
    canonSmul L a α (pnatProdFin3Equiv (k, r)) = canonSmulBlk L a α k r := by
  dsimp only [canonSmul]; rw [CanonRep.coe_mk, block3Seq_apply]; fin_cases r <;> rfl

private lemma canonSmulBlk_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) (m : ℕ+) :
    canonSmulBlk L a α (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 =
      canonSmul L a α m := by
  dsimp only [canonSmul]; rw [CanonRep.coe_mk, block3Seq]
  generalize (pnatProdFin3Equiv.symm m).2 = r; fin_cases r <;> rfl

private lemma canonSmul_le_pSmul (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) :
    PartialFun.LE (canonPartialFun L (canonSmul L a α)) (pSmul a (canonPartialFun L α)) := by
  refine partialFun_real_le_iff.mpr fun (Φ : (canonDom L (canonSmul L a α)).Carrier) ↦ ?_
  let hγ := canonSmul_eq_block3 L a α
  let seq : ∀ k, (L.family.domFamily.subset (α k)).Carrier := fun k ↦ block3Elt L hγ Φ k 1
  have hseq_eq : ∀ k, (L.family.domFamily.subset (α k)).toFun (seq k) ≈
      (canonDom L (canonSmul L a α)).toFun Φ := fun k ↦ block3Elt_toFun L hγ Φ k 1
  have hsum_prod := pnatProdFin3Equiv.summable_iff.mpr (canonDom_summable_abs L (canonSmul L a α) Φ)
  have hsum1 : Summable fun k ↦ |L.family.apply (α k) (seq k)| :=
    (summable_prod_fin3_iff.mp hsum_prod 1).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [block3Elt_apply L hγ Φ k 1]; rfl
  obtain ⟨Ψ, hΨ_dom, hΨ_elt⟩ := canonDomMk_spec L α seq hseq_eq hsum1
  refine ⟨Ψ, hΨ_dom, ?_⟩
  change a * (canonPartialFun L α).toFun Ψ = (canonPartialFun L (canonSmul L a α)).toFun Φ
  rw [canonPartialFun_toFun, canonPartialFun_toFun,
    pnatProdFin3Equiv_tsum (canonDom_summable L (canonSmul L a α) Φ)]
  have hcol : ∀ k : ℕ+,
      L.family.apply (canonSmul L a α (pnatProdFin3Equiv (k, 0)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 0))) +
      L.family.apply (canonSmul L a α (pnatProdFin3Equiv (k, 1)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 1))) +
      L.family.apply (canonSmul L a α (pnatProdFin3Equiv (k, 2)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 2))) =
      a * L.family.apply (α k) (canonDomElt L Ψ k) := fun k ↦ by
    rw [block3Elt_apply L hγ Φ k 0, block3Elt_apply L hγ Φ k 1, block3Elt_apply L hγ Φ k 2]
    obtain ⟨u0, hu0, hv0⟩ := exists_of_smulOp_pt L a (block3Elt L hγ Φ k 0)
    obtain ⟨u2, hu2, hv2⟩ := exists_of_smulOp_pt L (-1) (block3Elt L hγ Φ k 2)
    have hs0 := L.apply_eq_of_toFun_equiv (Setoid.trans hu0
      (Setoid.trans (block3Elt_toFun L hγ Φ k 0) (Setoid.symm (hseq_eq k))))
    have hs2 := L.apply_eq_of_toFun_equiv (Setoid.trans hu2
      (Setoid.trans (block3Elt_toFun L hγ Φ k 2) (Setoid.symm (hseq_eq k))))
    change L.family.apply (L.smulOp a (α k)) (block3Elt L hγ Φ k 0) +
      L.family.apply (α k) (seq k) +
      L.family.apply (L.smulOp (-1) (α k)) (block3Elt L hγ Φ k 2) = _
    rw [hv0, hv2, hs0, hs2, hΨ_elt]; ring
  rw [tsum_congr hcol, tsum_mul_left]

private lemma pSmul_le_canonSmul (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) :
    PartialFun.LE (pSmul a (canonPartialFun L α)) (canonPartialFun L (canonSmul L a α)) := by
  refine partialFun_real_le_iff.mpr fun (Ψ : (canonDom L α).Carrier) ↦ ?_
  let col : ∀ (k : ℕ+) (r : Fin 3), (L.family.domFamily.subset (canonSmulBlk L a α k r)).Carrier :=
    fun k r ↦ match r with
      | ⟨0, _⟩ => Classical.choose (exists_smulOp_pt L a (canonDomElt L Ψ k))
      | ⟨1, _⟩ => canonDomElt L Ψ k
      | ⟨2, _⟩ => Classical.choose (exists_smulOp_pt L (-1) (canonDomElt L Ψ k))
  let seq := block3Assemble L (canonSmulBlk_symm L a α) col
  have hcol0 : ∀ k, L.family.apply (canonSmulBlk L a α k 0) (col k 0) =
      a * L.family.apply (α k) (canonDomElt L Ψ k) :=
    fun k ↦ (Classical.choose_spec (exists_smulOp_pt L a (canonDomElt L Ψ k))).2
  have hcol2 : ∀ k, L.family.apply (canonSmulBlk L a α k 2) (col k 2) =
      (-1) * L.family.apply (α k) (canonDomElt L Ψ k) :=
    fun k ↦ (Classical.choose_spec (exists_smulOp_pt L (-1) (canonDomElt L Ψ k))).2
  have hcol_dom : ∀ (k : ℕ+) (r : Fin 3),
      (L.family.domFamily.subset (canonSmulBlk L a α k r)).toFun (col k r) ≈
        (canonDom L α).toFun Ψ := fun k r ↦ by
    fin_cases r
    · exact Setoid.trans (Classical.choose_spec (exists_smulOp_pt L a (canonDomElt L Ψ k))).1
        (Setoid.symm (canonDom_toFun_eq L α Ψ k))
    · exact Setoid.symm (canonDom_toFun_eq L α Ψ k)
    · exact Setoid.trans (Classical.choose_spec (exists_smulOp_pt L (-1) (canonDomElt L Ψ k))).1
        (Setoid.symm (canonDom_toFun_eq L α Ψ k))
  have hseq_eq : ∀ m, (L.family.domFamily.subset (canonSmul L a α m)).toFun (seq m) ≈
      (canonDom L α).toFun Ψ := fun m ↦
    Setoid.trans (block3Assemble_toFun L (canonSmulBlk_symm L a α) col m) (hcol_dom _ _)
  have hsum_abs : Summable fun m : ℕ+ ↦ |L.family.apply (canonSmul L a α m) (seq m)| := by
    refine pnatProdFin3Equiv.summable_iff.mp (summable_prod_fin3_iff.mpr fun r ↦ ?_)
    have hΨ := canonDom_summable_abs L α Ψ
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
    rcases hr with rfl | rfl | rfl
    · exact (hΨ.mul_left |a|).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [block3Assemble_apply, hcol0, abs_mul]
    · exact hΨ.congr fun k ↦ by dsimp only [Function.comp_def]; rw [block3Assemble_apply]; rfl
    · exact hΨ.congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [block3Assemble_apply, hcol2, abs_mul]; norm_num
  obtain ⟨Φ, hΦ_dom, hΦ_elt⟩ := canonDomMk_spec L (canonSmul L a α) seq hseq_eq hsum_abs
  refine ⟨Φ, hΦ_dom, ?_⟩
  change (canonPartialFun L (canonSmul L a α)).toFun Φ = a * (canonPartialFun L α).toFun Ψ
  rw [canonPartialFun_toFun, canonPartialFun_toFun,
    pnatProdFin3Equiv_tsum (canonDom_summable L (canonSmul L a α) Φ)]
  have hgrp : ∀ k : ℕ+,
      L.family.apply (canonSmul L a α (pnatProdFin3Equiv (k, 0)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 0))) +
      L.family.apply (canonSmul L a α (pnatProdFin3Equiv (k, 1)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 1))) +
      L.family.apply (canonSmul L a α (pnatProdFin3Equiv (k, 2)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 2))) =
      a * L.family.apply (α k) (canonDomElt L Ψ k) := fun k ↦ by
    rw [hΦ_elt, hΦ_elt, hΦ_elt, block3Assemble_apply, block3Assemble_apply,
      block3Assemble_apply, hcol0, hcol2]
    change a * L.family.apply (α k) (canonDomElt L Ψ k) +
      L.family.apply (α k) (canonDomElt L Ψ k) +
      (-1) * L.family.apply (α k) (canonDomElt L Ψ k) = _
    ring
  rw [tsum_congr hgrp, tsum_mul_left]

/-- The partial function of `canonSmul L a α` is equivalent to `pSmul a (canonPartialFun L α)`. -/
theorem canonPartialFun_canonSmul_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) :
    PartialFun.Equiv (canonPartialFun L (canonSmul L a α)) (pSmul a (canonPartialFun L α)) :=
  ⟨canonSmul_le_pSmul L a α, pSmul_le_canonSmul L a α⟩

/-- Linearity of `canonIntegral` under scalar multiplication: `∫ (a • α) = a * ∫ α`. -/
theorem canonIntegral_canonSmul (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) :
    canonIntegral L (canonSmul L a α) = a * canonIntegral L α := by
  rw [canonIntegral_def, canonIntegral_def,
    pnatProdFin3Equiv_tsum (canonRep_summable_integral L (canonSmul L a α))]
  have hgrp : ∀ k : ℕ+,
      L.integral (canonSmul L a α (pnatProdFin3Equiv (k, 0))) +
      L.integral (canonSmul L a α (pnatProdFin3Equiv (k, 1))) +
      L.integral (canonSmul L a α (pnatProdFin3Equiv (k, 2))) = a * L.integral (α k) := fun k ↦ by
    rw [canonSmul_apply_zero, canonSmul_apply_one, canonSmul_apply_two, L.pis1_int, L.pis1_int]
    ring
  rw [tsum_congr hgrp, tsum_mul_left]

/-- Compatibility of `canonEmbed` with scalar multiplication: `h(a • i) ≈ a • h(i)`. -/
theorem canonEmbed_smulOp_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (i : I) :
    canonEmbed L (L.smulOp a i) ≈ canonSmul L a (canonEmbed L i) := by
  rw [canonRep_equiv_iff]
  exact PartialFun.equiv_trans (canonPartialFun_canonEmbed_equiv L (L.smulOp a i))
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis1_fun i a))
      (PartialFun.equiv_trans
        (pSmul_congr a (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L i)))
        (PartialFun.equiv_symm (canonPartialFun_canonSmul_equiv L a (canonEmbed L i)))))

/-- `canonSmul L a` respects `≈` on `CanonRep L`. -/
lemma canonSmul_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) {α β : CanonRep L}
    (h : α ≈ β) : canonSmul L a α ≈ canonSmul L a β := by
  rw [canonRep_equiv_iff] at h ⊢
  exact PartialFun.equiv_trans (canonPartialFun_canonSmul_equiv L a α)
    (PartialFun.equiv_trans (pSmul_congr a h)
      (PartialFun.equiv_symm (canonPartialFun_canonSmul_equiv L a β)))

/-- Pointwise subtraction `α - β := α + (-1) • β` on `CanonRep L`. -/
@[expose] def canonSub (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) : CanonRep L :=
  canonAdd L α (canonSmul L (-1) β)

/-- Definitional unfolding of `canonSub`. -/
lemma canonSub_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) :
    canonSub L α β = canonAdd L α (canonSmul L (-1) β) := rfl

/-- The partial function of `canonSub L α β` is equivalent to
`pSub (canonPartialFun L α) (canonPartialFun L β)`. -/
theorem canonPartialFun_canonSub_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α β : CanonRep L) :
    PartialFun.Equiv (canonPartialFun L (canonSub L α β))
      (pSub (canonPartialFun L α) (canonPartialFun L β)) := by
  rw [canonSub_def, pSub_def]
  exact PartialFun.equiv_trans (canonPartialFun_canonAdd_equiv L α (canonSmul L (-1) β))
    (pAdd_congr (PartialFun.equiv_refl _) (canonPartialFun_canonSmul_equiv L (-1) β))

/-- Linearity of `canonIntegral` under subtraction: `∫ (α - β) = ∫ α - ∫ β`. -/
theorem canonIntegral_canonSub (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α β : CanonRep L) :
    canonIntegral L (canonSub L α β) = canonIntegral L α - canonIntegral L β := by
  rw [canonSub_def, canonIntegral_canonAdd, canonIntegral_canonSmul]; ring

/-- `canonSub L` respects `≈` on `CanonRep L` in both arguments. -/
lemma canonSub_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α₁ α₂ β₁ β₂ : CanonRep L}
    (hα : α₁ ≈ α₂) (hβ : β₁ ≈ β₂) : canonSub L α₁ β₁ ≈ canonSub L α₂ β₂ :=
  canonAdd_congr L hα (canonSmul_congr L (-1) hβ)

/-- Finite sum `Γ 1 + ... + Γ K` in `CanonRep L` formed via `canonAdd`. -/
@[expose] def canonFinSum (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L) (K : ℕ+) :
    CanonRep L :=
  Nat.rec (Γ 1) (fun n acc ↦ canonAdd L acc (Γ (natEquivPNat (n + 1)))) ((K : ℕ) - 1)

@[simp] lemma canonFinSum_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L) :
    canonFinSum L Γ 1 = Γ 1 := rfl

@[simp] lemma canonFinSum_add_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (Γ : ℕ+ → CanonRep L)
    (k : ℕ+) : canonFinSum L Γ (k + 1) = canonAdd L (canonFinSum L Γ k) (Γ (k + 1)) := by
  have hk : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.pos
  have h1 : ((k + 1 : ℕ+) : ℕ) - 1 = ((k : ℕ) - 1) + 1 := by rw [pnat_coe_add_one]; omega
  have h2 : natEquivPNat ((k : ℕ) - 1 + 1) = k + 1 :=
    PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, pnat_coe_add_one, hk])
  change Nat.rec (Γ 1) (fun n acc ↦ canonAdd L acc (Γ (natEquivPNat (n + 1))))
      (((k + 1 : ℕ+) : ℕ) - 1) =
    canonAdd L (Nat.rec (Γ 1) (fun n acc ↦ canonAdd L acc (Γ (natEquivPNat (n + 1))))
      ((k : ℕ) - 1)) (Γ (k + 1))
  rw [h1, ← h2]

/-- The integral of `canonFinSum L Γ K` equals `∑ j ∈ range K, ∫ (Γ (natEquivPNat j))`. -/
theorem canonIntegral_canonFinSum (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (K : ℕ+) :
    canonIntegral L (canonFinSum L Γ K) =
      ∑ j ∈ Finset.range (K : ℕ), canonIntegral L (Γ (natEquivPNat j)) := by
  refine pnat_rec_ops (P := fun K ↦ canonIntegral L (canonFinSum L Γ K) =
      ∑ j ∈ Finset.range (K : ℕ), canonIntegral L (Γ (natEquivPNat j))) ?_ ?_ K
  · rw [PNat.one_coe, Finset.sum_range_one, natEquivPNat_zero, canonFinSum_one]
  · intro k ih
    have hk : natEquivPNat (k : ℕ) = k + 1 :=
      PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, pnat_coe_add_one])
    rw [canonFinSum_add_one, canonIntegral_canonAdd, ih, pnat_coe_add_one,
      Finset.sum_range_succ, hk]

private def canonDomCast (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L} (h : α = β)
    (Φ : (canonDom L α).Carrier) : (canonDom L β).Carrier := h ▸ Φ

private lemma canonDomCast_toFun (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (h : α = β) (Φ : (canonDom L α).Carrier) :
    (canonDom L β).toFun (canonDomCast L h Φ) = (canonDom L α).toFun Φ := by subst h; rfl

private lemma canonDomCast_apply (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (h : α = β) (Φ : (canonDom L α).Carrier) :
    (canonPartialFun L β).toFun (canonDomCast L h Φ) = (canonPartialFun L α).toFun Φ := by
  subst h; rfl

/-- Forward partial-function witness for `canonFinSum L Γ K` from a compatible family of domain
witnesses. -/
lemma canonPartialFun_canonFinSum_of_family (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (Ψ : ∀ n : ℕ+, (canonDom L (Γ n)).Carrier)
    (hΨ : ∀ m n : ℕ+, (canonDom L (Γ m)).toFun (Ψ m) ≈ (canonDom L (Γ n)).toFun (Ψ n))
    (K : ℕ+) :
    ∃ Φ : (canonDom L (canonFinSum L Γ K)).Carrier,
      (canonDom L (canonFinSum L Γ K)).toFun Φ ≈ (canonDom L (Γ 1)).toFun (Ψ 1) ∧
      (canonPartialFun L (canonFinSum L Γ K)).toFun Φ =
        ∑ j ∈ Finset.range (K : ℕ),
          (canonPartialFun L (Γ (natEquivPNat j))).toFun (Ψ (natEquivPNat j)) := by
  refine pnat_rec_ops (P := fun K ↦ ∃ Φ : (canonDom L (canonFinSum L Γ K)).Carrier,
      (canonDom L (canonFinSum L Γ K)).toFun Φ ≈ (canonDom L (Γ 1)).toFun (Ψ 1) ∧
      (canonPartialFun L (canonFinSum L Γ K)).toFun Φ =
        ∑ j ∈ Finset.range (K : ℕ),
          (canonPartialFun L (Γ (natEquivPNat j))).toFun (Ψ (natEquivPNat j))) ?_ ?_ K
  · rw [PNat.one_coe, Finset.sum_range_one, natEquivPNat_zero]
    exact ⟨canonDomCast L (canonFinSum_one L Γ).symm (Ψ 1),
      by rw [canonDomCast_toFun], by rw [canonDomCast_apply]⟩
  · rintro k ⟨Φk, hΦk_dom, hΦk_val⟩
    have hk : natEquivPNat (k : ℕ) = k + 1 :=
      PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, pnat_coe_add_one])
    let q : (pAdd (canonPartialFun L (canonFinSum L Γ k))
        (canonPartialFun L (Γ (k + 1)))).dom.Carrier :=
      ⟨(Φk, Ψ (k + 1)), Setoid.trans hΦk_dom (hΨ 1 (k + 1))⟩
    obtain ⟨w, hw_dom, hw_val⟩ :=
      exists_eq_of_le (canonPartialFun_canonAdd_equiv L (canonFinSum L Γ k) (Γ (k + 1))).2 q
    let w' : (canonDom L (canonAdd L (canonFinSum L Γ k) (Γ (k + 1)))).Carrier := w
    refine ⟨canonDomCast L (canonFinSum_add_one L Γ k).symm w', ?_, ?_⟩
    · rw [canonDomCast_toFun]; exact Setoid.trans hw_dom hΦk_dom
    · rw [canonDomCast_apply]
      change (canonPartialFun L (canonAdd L (canonFinSum L Γ k) (Γ (k + 1)))).toFun w = _
      rw [hw_val]
      change (canonPartialFun L (canonFinSum L Γ k)).toFun Φk +
        (canonPartialFun L (Γ (k + 1))).toFun (Ψ (k + 1)) = _
      rw [hΦk_val, pnat_coe_add_one, Finset.sum_range_succ, hk]

/-- Backward extraction of component domain witnesses from `canonDom L (canonFinSum L Γ K)`. -/
lemma canonPartialFun_canonFinSum_extract (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ+ → CanonRep L) (K : ℕ+) (Φ : (canonDom L (canonFinSum L Γ K)).Carrier) :
    ∃ (Ψ : ∀ m : ℕ+, (m : ℕ) ≤ (K : ℕ) → (canonDom L (Γ m)).Carrier) (val : ℕ+ → ℝ),
      (∀ (m : ℕ+) (hm : (m : ℕ) ≤ (K : ℕ)),
        (canonDom L (Γ m)).toFun (Ψ m hm) ≈ (canonDom L (canonFinSum L Γ K)).toFun Φ ∧
        val m = (canonPartialFun L (Γ m)).toFun (Ψ m hm)) ∧
      (canonPartialFun L (canonFinSum L Γ K)).toFun Φ =
        ∑ j ∈ Finset.range (K : ℕ), val (natEquivPNat j) := by
  refine pnat_rec_ops (P := fun K ↦ ∀ (Φ : (canonDom L (canonFinSum L Γ K)).Carrier),
      ∃ (Ψ : ∀ m : ℕ+, (m : ℕ) ≤ (K : ℕ) → (canonDom L (Γ m)).Carrier) (val : ℕ+ → ℝ),
        (∀ (m : ℕ+) (hm : (m : ℕ) ≤ (K : ℕ)),
          (canonDom L (Γ m)).toFun (Ψ m hm) ≈ (canonDom L (canonFinSum L Γ K)).toFun Φ ∧
          val m = (canonPartialFun L (Γ m)).toFun (Ψ m hm)) ∧
        (canonPartialFun L (canonFinSum L Γ K)).toFun Φ =
          ∑ j ∈ Finset.range (K : ℕ), val (natEquivPNat j)) ?_ ?_ K Φ
  · intro Φ
    have h1 : ∀ (m : ℕ+), (m : ℕ) ≤ ((1 : ℕ+) : ℕ) → m = 1 := fun m hm ↦
      PNat.coe_inj.mp (le_antisymm hm (PNat.one_coe ▸ Nat.succ_le_of_lt m.pos))
    let Φ₁ : (canonDom L (Γ 1)).Carrier := canonDomCast L (canonFinSum_one L Γ) Φ
    refine ⟨fun m hm ↦ canonDomCast L (congrArg Γ (h1 m hm).symm) Φ₁,
      fun _ ↦ (canonPartialFun L (canonFinSum L Γ 1)).toFun Φ, fun m hm ↦ ⟨?_, ?_⟩, ?_⟩
    · dsimp only; rw [canonDomCast_toFun, canonDomCast_toFun]
    · dsimp only; rw [canonDomCast_apply, canonDomCast_apply]
    · rw [PNat.one_coe, Finset.sum_range_one]
  · intro k ih Φ
    let Φ' := canonDomCast L (canonFinSum_add_one L Γ k) Φ
    obtain ⟨p, hp_dom, hp_val⟩ :=
      exists_eq_of_le (canonPartialFun_canonAdd_equiv L (canonFinSum L Γ k) (Γ (k + 1))).1 Φ'
    change (canonDom L (canonFinSum L Γ k)).toFun p.1.1 ≈
      (canonDom L (canonAdd L (canonFinSum L Γ k) (Γ (k + 1)))).toFun Φ' at hp_dom
    obtain ⟨Ψ', val', hΨ', hsum'⟩ := ih p.1.1
    have hΦ_eq := canonDomCast_toFun L (canonFinSum_add_one L Γ k) Φ
    let p2 : (canonDom L (Γ (k + 1))).Carrier := p.1.2
    let Ψ : ∀ m : ℕ+, (m : ℕ) ≤ ((k + 1 : ℕ+) : ℕ) → (canonDom L (Γ m)).Carrier := fun m hm ↦
      if h : (m : ℕ) ≤ (k : ℕ) then Ψ' m h
      else canonDomCast L (congrArg Γ (PNat.coe_inj.mp (by
        have hk1 := pnat_coe_add_one k; omega)).symm) p2
    let val : ℕ+ → ℝ := fun m ↦
      if (m : ℕ) ≤ (k : ℕ) then val' m else (canonPartialFun L (Γ (k + 1))).toFun p2
    refine ⟨Ψ, val, fun m hm ↦ ?_, ?_⟩
    · dsimp only [Ψ, val]; split_ifs with h
      · exact ⟨Setoid.trans (hΨ' m h).1 (Setoid.trans hp_dom (hΦ_eq ▸ Setoid.refl _)), (hΨ' m h).2⟩
      · refine ⟨?_, ?_⟩
        · rw [canonDomCast_toFun]
          exact Setoid.trans (Setoid.symm p.2) (Setoid.trans hp_dom (hΦ_eq ▸ Setoid.refl _))
        · rw [canonDomCast_apply]
    · rw [← canonDomCast_apply L (canonFinSum_add_one L Γ k) Φ]
      change (canonPartialFun L (canonAdd L (canonFinSum L Γ k) (Γ (k + 1)))).toFun Φ' = _
      rw [← hp_val]
      change (canonPartialFun L (canonFinSum L Γ k)).toFun p.1.1 +
        (canonPartialFun L (Γ (k + 1))).toFun p.1.2 = _
      rw [hsum', pnat_coe_add_one, Finset.sum_range_succ]; congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : (natEquivPNat j : ℕ) ≤ (k : ℕ) := by
          rw [pnat_coe_natEquivPNat]; exact Finset.mem_range.mp hj
        dsimp only [val]; split_ifs; rfl
      · have hn : ¬ (natEquivPNat (k : ℕ) : ℕ) ≤ (k : ℕ) := by rw [pnat_coe_natEquivPNat]; omega
        dsimp only [val]; split_ifs; rfl

end CanonSmulSubFinSum

end Papers.arxiv_2207_08684.BishopMeasure
