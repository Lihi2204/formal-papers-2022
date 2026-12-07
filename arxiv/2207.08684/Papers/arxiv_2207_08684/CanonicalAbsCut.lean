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

public import Papers.arxiv_2207_08684.CanonicalOps
import Mathlib.Tactic.FinCases

/-!
# Canonical Absolute Value, Truncation, and Compression (Lemma 10.3)

This module formalizes the telescoping 3-term block constructions `canonAbs` and `canonCutOne`,
general positive truncation `canonCutOp`, the integral monotonicity and congruence properties
(Lemma 10.3(i)–(iii)), and the compression map `canonPsi`
(Lemma 10.3(iv)) from Section 10 of Petrakis and Zeuner, *Pre-measure spaces and
pre-integration spaces in predicative Bishop-Cheng measure theory*.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.teleHead`,
  `Papers.arxiv_2207_08684.BishopMeasure.teleBlk`,
  `Papers.arxiv_2207_08684.BishopMeasure.teleBlk_summable_abs`
- `Papers.arxiv_2207_08684.BishopMeasure.canonAbs`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonAbs_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_canonAbs_eq_tendsto`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed_absOp_equiv`
- `Papers.arxiv_2207_08684.BishopMeasure.canonCutOne`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonCutOne_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbed_cutOneOp_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonCutOp`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPartialFun_canonCutOp_equiv`
- `Papers.arxiv_2207_08684.BishopMeasure.abs_canonIntegral_le_canonIntegral_abs`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_nonneg_of_isNonneg`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_le_of_le`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonIntegral_congr`
- `Papers.arxiv_2207_08684.BishopMeasure.canonPsi`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPsi_equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPsi_sum_abs_lt`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonPsi_sum_abs_le`

## Source correspondence

`PetrakisZeuner.tex` (Section 10, lines 2964–2992):
- `|·|` and `∧_1` (lines 2964–2972): `canonAbs`, `canonCutOne`, `canonCutOp`,
  `canonEmbed_absOp_equiv`, `canonEmbed_cutOneOp_equiv`.
- Lemma 10.3 (lines 2983–2992):
  - `(i)`: `abs_canonIntegral_le_canonIntegral_abs`.
  - `(ii)`: `canonIntegral_nonneg_of_isNonneg`.
  - `(iii)`: `canonIntegral_le_of_le`, `canonIntegral_congr`.
  - `(iv)`: `canonPsi`, `canonPsi_equiv`, `canonPsi_sum_abs_lt`, `canonPsi_sum_abs_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

/-! ### 2. Canonical Absolute Value and Truncation Operations -/

section TeleAndAbsCutOne
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

private lemma pnat_coe_add_one (k : ℕ+) : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := by
  rw [PNat.add_coe, PNat.one_coe]

/-- Telescoping head sequence for `op : I → I` applied to `finSum L α`:
`op(α₁)` at `1` and `op(finSum α k) - op(finSum α (k - 1))` for `k > 1`. -/
@[expose] noncomputable def teleHead (L : PreIntegrationSpace.{uᵢ, u, v} X I) (op : I → I)
    (α : ℕ+ → I) (k : ℕ+) : I :=
  if k = 1 then op (finSum L α 1) else L.subOp (op (finSum L α k)) (op (finSum L α (k - 1)))

private lemma teleHead_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (op : I → I)
    (α : ℕ+ → I) : teleHead L op α 1 = op (finSum L α 1) := by
  simp [teleHead]

private lemma teleHead_add_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (op : I → I)
    (α : ℕ+ → I) (k : ℕ+) :
    teleHead L op α (k + 1) = L.subOp (op (finSum L α (k + 1))) (op (finSum L α k)) := by
  simp [teleHead, pnat_add_one_ne_one k, PNat.add_sub]

/-- 3-term block `(teleHead L op α k, α k, (-1) • α k)` used for `canonAbs` and `canonCutOne`. -/
@[expose]
noncomputable def teleBlk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (op : I → I) (α : ℕ+ → I) :
    ℕ+ → Fin 3 → I
  | k, ⟨0, _⟩ => teleHead L op α k | k, ⟨1, _⟩ => α k | k, ⟨2, _⟩ => L.smulOp (-1) (α k)

private lemma teleHead_summable_abs (L : PreIntegrationSpace.{uᵢ, u, v} X I) (op : I → I)
    (φ : ℝ → ℝ) (α : CanonRep L)
    (hof : ∀ (i : I) (v : (L.family.domFamily.subset (op i)).Carrier),
      ∃ u : (L.family.domFamily.subset i).Carrier,
        (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (op i)).toFun v ∧
        L.family.apply (op i) v = φ (L.family.apply i u))
    (hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y|) (hφ_zero : ∀ x : ℝ, |φ x| ≤ |x|) :
    Summable fun k : ℕ+ ↦ L.integral (L.absOp (teleHead L op α k)) := by
  have hle : ∀ k : ℕ+, L.integral (L.absOp (teleHead L op α k)) ≤ L.integral (L.absOp (α k)) := by
    intro k
    by_cases hk : k = 1
    · subst hk; rw [teleHead_one]
      refine integral_le_of_le L fun p ↦ ?_
      obtain ⟨v, hv, hvp⟩ := exists_of_absOp_pt L p.1.1
      obtain ⟨u, hu, hvu⟩ := hof (finSum L α 1) v
      obtain ⟨u', hu', hup⟩ := exists_of_absOp_pt L p.1.2
      have hu_eq : L.family.apply (finSum L α 1) u = L.family.apply (α 1) u' :=
        L.family.apply_eq_of_equiv (finSum_one L α ▸ Setoid.refl _)
          (Setoid.trans hu (Setoid.trans hv (Setoid.trans p.2 (Setoid.symm hu'))))
      change L.family.apply (L.absOp (op (finSum L α 1))) p.1.1 ≤
        L.family.apply (L.absOp (α 1)) p.1.2
      rw [hvp, hvu, hu_eq, hup]; exact hφ_zero _
    · have hk1 : (k - 1 : ℕ+) + 1 = k :=
        PNat.sub_add_of_lt (lt_of_le_of_ne one_le (Ne.symm hk))
      rw [← hk1, teleHead_add_one]
      refine integral_le_of_le L fun p ↦ ?_
      obtain ⟨v, hv, hvp⟩ := exists_of_absOp_pt L p.1.1
      obtain ⟨v₁, v₂, hv₁, hv₂, hvsub⟩ := exists_of_subOp_pt L v
      obtain ⟨w₁, hw₁, hwv₁⟩ := hof (finSum L α ((k - 1) + 1)) v₁
      obtain ⟨w₂, hw₂, hwv₂⟩ := hof (finSum L α (k - 1)) v₂
      obtain ⟨w₂', u', hw₂', hu', hadd⟩ :=
        exists_of_addOp_pt L (domCast L (finSum_add_one L α (k - 1)) w₁)
      obtain ⟨u'', hu'', hup⟩ := exists_of_absOp_pt L p.1.2
      have hdw₁ := domCast_toFun L (finSum_add_one L α (k - 1)) w₁
      have hsame_w : L.family.apply (finSum L α (k - 1)) w₂ =
          L.family.apply (finSum L α (k - 1)) w₂' := L.apply_eq_of_toFun_equiv (by
        have h1 := Setoid.trans hw₂ (Setoid.trans hv₂ (Setoid.symm hv₁))
        have h2 := Setoid.trans (Setoid.symm (hdw₁.symm ▸ hw₁)) (Setoid.symm hw₂')
        exact Setoid.trans h1 h2)
      have hsame_u : L.family.apply (α ((k - 1) + 1)) u' =
          L.family.apply (α ((k - 1) + 1)) u'' := L.apply_eq_of_toFun_equiv (by
        have hu''1 : (L.family.domFamily.subset (α ((k - 1) + 1))).toFun u' ≈
            (L.family.domFamily.subset (finSum L α ((k - 1) + 1))).toFun w₁ := hdw₁ ▸ hu'
        exact Setoid.trans hu''1 (Setoid.trans hw₁
          (Setoid.trans hv₁ (Setoid.trans hv (Setoid.trans p.2 (Setoid.symm hu''))))))
      change L.family.apply (L.absOp (L.subOp (op (finSum L α ((k - 1) + 1)))
          (op (finSum L α (k - 1))))) p.1.1 ≤ L.family.apply (L.absOp (α ((k - 1) + 1))) p.1.2
      rw [hvp, hvsub, hwv₁, hwv₂, ← domCast_apply L (finSum_add_one L α (k - 1)) w₁, hadd,
        hsame_w, hsame_u, hup]
      have hstep := hφ_lip (L.family.apply (finSum L α (k - 1)) w₂' +
        L.family.apply (α ((k - 1) + 1)) u'') (L.family.apply (finSum L α (k - 1)) w₂')
      simpa only [add_sub_cancel_left] using hstep
  exact Summable.of_nonneg_of_le
    (fun k ↦ integral_nonneg_of_isNonneg L (L.isNonneg_absOp _)) hle α.summable_abs

/-- Summability of the absolute integrals along the 3-term telescoping block sequence. -/
lemma teleBlk_summable_abs (L : PreIntegrationSpace.{uᵢ, u, v} X I) (op : I → I)
    (φ : ℝ → ℝ) (α : CanonRep L)
    (hof : ∀ (i : I) (v : (L.family.domFamily.subset (op i)).Carrier),
      ∃ u : (L.family.domFamily.subset i).Carrier,
        (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (op i)).toFun v ∧
        L.family.apply (op i) v = φ (L.family.apply i u))
    (hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y|) (hφ_zero : ∀ x : ℝ, |φ x| ≤ |x|) :
    Summable fun m : ℕ+ ↦ L.integral (L.absOp (block3Seq (teleBlk L op α) m)) := by
  refine summable_block3 _ (fun i ↦ L.integral (L.absOp i)) fun r ↦ ?_
  fin_cases r
  · exact teleHead_summable_abs L op φ α hof hφ_lip hφ_zero
  · exact α.summable_abs
  · simpa [teleBlk, integral_absOp_smulOp] using α.summable_abs

private noncomputable def teleFun (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) (φ : ℝ → ℝ) : PartialFun.{u, v, 0} X ℝ where
  dom := canonDom L α
  toFun Ψ := φ ((canonPartialFun L α).toFun Ψ)
  map_equiv h := by
    rw [real_equiv_iff]
    exact congrArg φ ((real_equiv_iff _ _).mp ((canonPartialFun L α).map_equiv h))

private lemma tele_block_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I) {φ : ℝ → ℝ}
    (hφ_cont : Continuous φ) (α γ : CanonRep L) (Φ : (canonDom L γ).Carrier)
    (Ψ : (canonDom L α).Carrier)
    (hblock : ∀ k : ℕ+,
      L.family.apply (γ (pnatProdFin3Equiv (k, 0)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 0))) +
      L.family.apply (γ (pnatProdFin3Equiv (k, 1)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 1))) +
      L.family.apply (γ (pnatProdFin3Equiv (k, 2)))
        (canonDomElt L Φ (pnatProdFin3Equiv (k, 2))) =
      let S := fun K : ℕ+ ↦ ∑ j ∈ Finset.range (K : ℕ),
        L.family.apply (α (natEquivPNat j)) (canonDomElt L Ψ (natEquivPNat j))
      if k = 1 then φ (S 1) else φ (S k) - φ (S (k - 1))) :
    (canonPartialFun L γ).toFun Φ = φ ((canonPartialFun L α).toFun Ψ) := by
  let S : ℕ+ → ℝ := fun K ↦ ∑ j ∈ Finset.range (K : ℕ),
    L.family.apply (α (natEquivPNat j)) (canonDomElt L Ψ (natEquivPNat j))
  have hS_lim : Filter.Tendsto (fun K ↦ φ (S K)) Filter.atTop
      (nhds (φ ((canonPartialFun L α).toFun Ψ))) := by
    rw [canonPartialFun_toFun]
    exact (hφ_cont.tendsto _).comp (pnat_tendsto_sum_range (canonDom_summable L α Ψ))
  have htele : Filter.Tendsto (fun K ↦ φ (S K)) Filter.atTop
      (nhds ((canonPartialFun L γ).toFun Φ)) := by
    rw [canonPartialFun_toFun]
    exact tendsto_of_block3_telescope (canonDom_summable L γ Φ) (u := fun K ↦ φ (S K))
      (by have h1 := hblock 1; dsimp only at h1; simp only [↓reduceIte] at h1; exact h1)
      (fun k ↦ by
        have hk := hblock (k + 1); dsimp only at hk
        simp only [pnat_add_one_ne_one k, ↓reduceIte, PNat.add_sub] at hk; exact hk)
  exact tendsto_nhds_unique htele hS_lim

private lemma teleFun_partialFun_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (op : I → I) (φ : ℝ → ℝ) (α γ : CanonRep L)
    (hγ_eq : ∀ k r, γ (pnatProdFin3Equiv (k, r)) = teleBlk L op α k r)
    (hγ_symm : ∀ m, teleBlk L op α (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 = γ m)
    (hop : ∀ (i : I) (u : (L.family.domFamily.subset i).Carrier),
      ∃ v : (L.family.domFamily.subset (op i)).Carrier,
        (L.family.domFamily.subset (op i)).toFun v ≈ (L.family.domFamily.subset i).toFun u ∧
        L.family.apply (op i) v = φ (L.family.apply i u))
    (hof : ∀ (i : I) (v : (L.family.domFamily.subset (op i)).Carrier),
      ∃ u : (L.family.domFamily.subset i).Carrier,
        (L.family.domFamily.subset i).toFun u ≈ (L.family.domFamily.subset (op i)).toFun v ∧
        L.family.apply (op i) v = φ (L.family.apply i u))
    (hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y|) (hφ_zero : ∀ x : ℝ, |φ x| ≤ |x|)
    (hφ_cont : Continuous φ) :
    PartialFun.Equiv (canonPartialFun L γ) (teleFun L α φ) := by
  refine ⟨partialFun_real_le_iff.mpr fun (Φ : (canonDom L γ).Carrier) ↦ ?_,
    partialFun_real_le_iff.mpr fun (Ψ : (canonDom L α).Carrier) ↦ ?_⟩
  · let seq : ∀ k, (L.family.domFamily.subset (α k)).Carrier := fun k ↦ block3Elt L hγ_eq Φ k 1
    have hseq_eq : ∀ k, (L.family.domFamily.subset (α k)).toFun (seq k) ≈
        (canonDom L γ).toFun Φ := fun k ↦ block3Elt_toFun L hγ_eq Φ k 1
    have hsum_prod := pnatProdFin3Equiv.summable_iff.mpr (canonDom_summable_abs L γ Φ)
    have hsum1 : Summable fun k ↦ |L.family.apply (α k) (seq k)| :=
      (summable_prod_fin3_iff.mp hsum_prod 1).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [block3Elt_apply L hγ_eq Φ k 1]; rfl
    obtain ⟨Ψ, hΨ_dom, hΨ_elt⟩ := canonDomMk_spec L α seq hseq_eq hsum1
    refine ⟨Ψ, hΨ_dom, ?_⟩
    change φ ((canonPartialFun L α).toFun Ψ) = (canonPartialFun L γ).toFun Φ
    let S : ℕ+ → ℝ := fun K ↦ ∑ j ∈ Finset.range (K : ℕ),
      L.family.apply (α (natEquivPNat j)) (canonDomElt L Ψ (natEquivPNat j))
    have hhead : ∀ K : ℕ+, ∀ uK : (L.family.domFamily.subset (op (finSum L α K))).Carrier,
        (L.family.domFamily.subset (op (finSum L α K))).toFun uK ≈ (canonDom L α).toFun Ψ →
        L.family.apply (op (finSum L α K)) uK = φ (S K) := fun K uK huK ↦ by
      obtain ⟨w, hw_dom, hw_val⟩ := hof (finSum L α K) uK
      obtain ⟨u, hu_dom, hu_val⟩ := finSum_exists_of_interiorInter L α Ψ.1 K
      have hw_eq := L.apply_eq_of_toFun_equiv
        (Setoid.trans hw_dom (Setoid.trans huK (Setoid.symm hu_dom)))
      rw [hw_val, hw_eq, hu_val]; rfl
    refine (tele_block_tendsto L hφ_cont α γ Φ Ψ fun k ↦ ?_).symm
    rw [block3Elt_apply L hγ_eq Φ k 0, block3Elt_apply L hγ_eq Φ k 1,
      block3Elt_apply L hγ_eq Φ k 2]
    obtain ⟨u2, hu2, hv2⟩ := exists_of_smulOp_pt L (-1) (block3Elt L hγ_eq Φ k 2)
    have hs2 := L.apply_eq_of_toFun_equiv (Setoid.trans hu2
      (Setoid.trans (block3Elt_toFun L hγ_eq Φ k 2) (Setoid.symm (hseq_eq k))))
    have h12 : L.family.apply (teleBlk L op α k 1) (block3Elt L hγ_eq Φ k 1) +
        L.family.apply (teleBlk L op α k 2) (block3Elt L hγ_eq Φ k 2) = 0 := by
      change L.family.apply (α k) (seq k) + L.family.apply (L.smulOp (-1) (α k)) _ = 0
      rw [hv2, hs2]; ring
    rw [add_assoc, h12, add_zero]
    let b0 : (L.family.domFamily.subset (teleHead L op α k)).Carrier := block3Elt L hγ_eq Φ k 0
    have hb0_eq : (L.family.domFamily.subset (teleHead L op α k)).toFun b0 ≈
        (canonDom L α).toFun Ψ :=
      Setoid.trans (block3Elt_toFun L hγ_eq Φ k 0) (Setoid.symm hΨ_dom)
    change L.family.apply (teleHead L op α k) b0 = _
    by_cases hk : k = 1
    · subst hk; simp only [↓reduceIte]
      have hdom1 : (L.family.domFamily.subset (op (finSum L α 1))).toFun
          (domCast L (teleHead_one L op α) b0) ≈ (canonDom L α).toFun Ψ := by
        rw [domCast_toFun]; exact hb0_eq
      rw [← domCast_apply L (teleHead_one L op α) b0]; exact hhead 1 _ hdom1
    · simp only [hk, ↓reduceIte]
      have hk1 : (k - 1 : ℕ+) + 1 = k :=
        PNat.sub_add_of_lt (lt_of_le_of_ne one_le (Ne.symm hk))
      have hth : teleHead L op α k = L.subOp (op (finSum L α k)) (op (finSum L α (k - 1))) := by
        rw [← hk1, teleHead_add_one, hk1]
      obtain ⟨u₁, u₂, hu₁, hu₂, hsub⟩ := exists_of_subOp_pt L (domCast L hth b0)
      rw [← domCast_apply L hth b0]
      change L.family.apply (L.subOp (op (finSum L α k)) (op (finSum L α (k - 1))))
        (domCast L hth b0) = _
      rw [hsub, hhead k u₁ (Setoid.trans hu₁ (by rw [domCast_toFun]; exact hb0_eq)),
        hhead (k - 1) u₂ (Setoid.trans hu₂ (by rw [domCast_toFun]; exact hb0_eq))]
  · let S : ℕ+ → ℝ := fun K ↦ ∑ j ∈ Finset.range (K : ℕ),
      L.family.apply (α (natEquivPNat j)) (canonDomElt L Ψ (natEquivPNat j))
    have hw : ∀ K : ℕ+, ∃ w : (L.family.domFamily.subset (op (finSum L α K))).Carrier,
        (L.family.domFamily.subset (op (finSum L α K))).toFun w ≈ (canonDom L α).toFun Ψ ∧
        L.family.apply (op (finSum L α K)) w = φ (S K) := fun K ↦ by
      obtain ⟨u, hu_dom, hu_val⟩ := finSum_exists_of_interiorInter L α Ψ.1 K
      obtain ⟨w, hw_dom, hw_val⟩ := hop (finSum L α K) u
      exact ⟨w, Setoid.trans hw_dom hu_dom, by rw [hw_val, hu_val]; rfl⟩
    let w : ∀ K, _ := fun K ↦ Classical.choose (hw K)
    have hw_dom : ∀ K, _ ≈ (canonDom L α).toFun Ψ := fun K ↦ (Classical.choose_spec (hw K)).1
    have hw_val : ∀ K, _ = φ (S K) := fun K ↦ (Classical.choose_spec (hw K)).2
    have hv0_ex : ∀ k : ℕ+, ∃ v0 : (L.family.domFamily.subset (teleHead L op α k)).Carrier,
        (L.family.domFamily.subset (teleHead L op α k)).toFun v0 ≈ (canonDom L α).toFun Ψ ∧
        L.family.apply (teleHead L op α k) v0 =
          if k = 1 then φ (S 1) else φ (S k) - φ (S (k - 1)) := fun k ↦ by
      by_cases hk : k = 1
      · subst hk; exact ⟨domCast L (teleHead_one L op α).symm (w 1),
          by rw [domCast_toFun]; exact hw_dom 1, by rw [domCast_apply, hw_val 1]; simp⟩
      · have hk1 : (k - 1 : ℕ+) + 1 = k :=
          PNat.sub_add_of_lt (lt_of_le_of_ne one_le (Ne.symm hk))
        have hth : L.subOp (op (finSum L α k)) (op (finSum L α (k - 1))) = teleHead L op α k := by
          rw [← hk1, teleHead_add_one, hk1]
        obtain ⟨u, hu_dom, hu_val⟩ := exists_subOp_pt L (w k) (w (k - 1))
          (Setoid.trans (hw_dom k) (Setoid.symm (hw_dom (k - 1))))
        exact ⟨domCast L hth u, by rw [domCast_toFun]; exact Setoid.trans hu_dom (hw_dom k),
          by rw [domCast_apply, hu_val, hw_val k, hw_val (k - 1)]; simp [hk]⟩
    let col : ∀ (k : ℕ+) (r : Fin 3), (L.family.domFamily.subset (teleBlk L op α k r)).Carrier :=
      fun k r ↦ match r with
        | ⟨0, _⟩ => Classical.choose (hv0_ex k)
        | ⟨1, _⟩ => canonDomElt L Ψ k
        | ⟨2, _⟩ => Classical.choose (exists_smulOp_pt L (-1) (canonDomElt L Ψ k))
    let seq := block3Assemble L hγ_symm col
    have hcol0 : ∀ k, L.family.apply (teleBlk L op α k 0) (col k 0) =
        if k = 1 then φ (S 1) else φ (S k) - φ (S (k - 1)) :=
      fun k ↦ (Classical.choose_spec (hv0_ex k)).2
    have hcol2 : ∀ k, L.family.apply (teleBlk L op α k 2) (col k 2) =
        (-1) * L.family.apply (α k) (canonDomElt L Ψ k) :=
      fun k ↦ (Classical.choose_spec (exists_smulOp_pt L (-1) (canonDomElt L Ψ k))).2
    have hcol_dom : ∀ (k : ℕ+) (r : Fin 3),
        (L.family.domFamily.subset (teleBlk L op α k r)).toFun (col k r) ≈
          (canonDom L α).toFun Ψ := fun k r ↦ by
      fin_cases r
      · exact (Classical.choose_spec (hv0_ex k)).1
      · exact Setoid.symm (canonDom_toFun_eq L α Ψ k)
      · exact Setoid.trans (Classical.choose_spec (exists_smulOp_pt L (-1) (canonDomElt L Ψ k))).1
          (Setoid.symm (canonDom_toFun_eq L α Ψ k))
    have hseq_eq : ∀ m, (L.family.domFamily.subset (γ m)).toFun (seq m) ≈
        (canonDom L α).toFun Ψ := fun m ↦
      Setoid.trans (block3Assemble_toFun L hγ_symm col m) (hcol_dom _ _)
    have hcol0_le : ∀ k : ℕ+, |L.family.apply (teleBlk L op α k 0) (col k 0)| ≤
        |L.family.apply (α k) (canonDomElt L Ψ k)| := fun k ↦ by
      rw [hcol0]; by_cases hk : k = 1
      · subst hk; simp only [↓reduceIte, S, PNat.one_coe, Finset.sum_range_one, natEquivPNat_zero]
        exact hφ_zero _
      · simp only [hk, ↓reduceIte]
        have hk1 : (k - 1 : ℕ+) + 1 = k :=
          PNat.sub_add_of_lt (lt_of_le_of_ne one_le (Ne.symm hk))
        have hd : S k - S (k - 1) = L.family.apply (α k) (canonDomElt L Ψ k) := by
          have hk' : natEquivPNat ((k - 1 : ℕ+) : ℕ) = k :=
            PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat, ← pnat_coe_add_one, hk1])
          dsimp only [S]; nth_rw 1 [← hk1]; rw [pnat_coe_add_one, Finset.sum_range_succ, hk']; ring
        exact le_trans (hφ_lip (S k) (S (k - 1))) (by rw [hd])
    have hsum_abs : Summable fun m : ℕ+ ↦ |L.family.apply (γ m) (seq m)| := by
      refine pnatProdFin3Equiv.summable_iff.mp (summable_prod_fin3_iff.mpr fun r ↦ ?_)
      have hΨ := canonDom_summable_abs L α Ψ
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> simp
      rcases hr with rfl | rfl | rfl
      · exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
          dsimp only [Function.comp_def]; rw [block3Assemble_apply]; exact hcol0_le k) hΨ
      · exact hΨ.congr fun k ↦ by dsimp only [Function.comp_def]; rw [block3Assemble_apply]; rfl
      · exact hΨ.congr fun k ↦ by
          dsimp only [Function.comp_def]; rw [block3Assemble_apply, hcol2, abs_mul]; norm_num
    obtain ⟨Φ, hΦ_dom, hΦ_elt⟩ := canonDomMk_spec L γ seq hseq_eq hsum_abs
    refine ⟨Φ, hΦ_dom, ?_⟩
    refine tele_block_tendsto L hφ_cont α γ Φ Ψ fun k ↦ ?_
    rw [hΦ_elt, hΦ_elt, hΦ_elt, block3Assemble_apply, block3Assemble_apply,
      block3Assemble_apply, hcol0, hcol2]
    change (if k = 1 then φ (S 1) else φ (S k) - φ (S (k - 1))) +
      L.family.apply (α k) (canonDomElt L Ψ k) +
      (-1) * L.family.apply (α k) (canonDomElt L Ψ k) = _
    ring

private lemma abs_min1_sub_le (x y : ℝ) : |min x 1 - min y 1| ≤ |x - y| := by
  have h1 : ∀ a b : ℝ, min a 1 - min b 1 ≤ |a - b| := fun a b ↦ by
    have h : min a 1 ≤ min (b + |a - b|) (1 + |a - b|) :=
      le_min (le_trans (min_le_left _ _) (by linarith [le_abs_self (a - b)]))
        (le_trans (min_le_right _ _) (by linarith [abs_nonneg (a - b)]))
    rw [min_add_add_right] at h; linarith
  have h2 := h1 y x; rw [abs_sub_comm] at h2; exact abs_le.mpr ⟨by linarith, h1 x y⟩

private lemma abs_min1_le (x : ℝ) : |min x 1| ≤ |x| := by
  rcases le_total x 1 with hx | hx
  · simp [min_eq_left hx]
  · rw [min_eq_right hx, abs_of_nonneg zero_le_one, abs_of_nonneg (le_trans zero_le_one hx)]
    exact hx

/-- Pointwise absolute value `|α|` on `CanonRep L` via the 3-term telescoping blocks of
`|α₁ + ... + α_k| - |α₁ + ... + α_{k-1}|`, `α_k`, `(-1) • α_k`. -/
@[expose] noncomputable def canonAbs (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    CanonRep L where
  seq := block3Seq (teleBlk L L.absOp α)
  summable_abs := by
    exact teleBlk_summable_abs L L.absOp abs α (fun _ ↦ exists_of_absOp_pt L)
      abs_abs_sub_abs_le_abs_sub (fun x ↦ le_of_eq (abs_abs x))

private lemma canonAbs_eq_block3 (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (k : ℕ+) (r : Fin 3) :
    canonAbs L α (pnatProdFin3Equiv (k, r)) = teleBlk L L.absOp α k r := by
  dsimp only [canonAbs]; rw [CanonRep.coe_mk, block3Seq_apply]

private lemma canonAbsBlk_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (m : ℕ+) :
    teleBlk L L.absOp α (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 =
      canonAbs L α m := rfl

/-- The partial function of `canonAbs L α` is equivalent to `pAbs (canonPartialFun L α)`. -/
theorem canonPartialFun_canonAbs_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) :
    PartialFun.Equiv (canonPartialFun L (canonAbs L α)) (pAbs (canonPartialFun L α)) := by
  have heqv := teleFun_partialFun_equiv L L.absOp abs α (canonAbs L α)
    (canonAbs_eq_block3 L α) (canonAbsBlk_symm L α) (fun _ ↦ exists_absOp_pt L)
    (fun _ ↦ exists_of_absOp_pt L) abs_abs_sub_abs_le_abs_sub
    (fun x ↦ le_of_eq (abs_abs x)) continuous_abs
  exact PartialFun.equiv_trans heqv ⟨PartialFun.le_refl _, PartialFun.le_refl _⟩

/-- The integral of `canonAbs L α` is the limit of `L.integral (L.absOp (finSum L α K))`. -/
theorem canonIntegral_canonAbs_eq_tendsto (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) :
    Filter.Tendsto (fun K : ℕ+ ↦ L.integral (L.absOp (finSum L α K)))
      Filter.atTop (nhds (canonIntegral L (canonAbs L α))) := by
  rw [canonIntegral_def]
  refine tendsto_of_block3_telescope (canonRep_summable_integral L (canonAbs L α)) ?_ fun k ↦ ?_
  · rw [canonAbs_eq_block3 L α 1 0, canonAbs_eq_block3 L α 1 1, canonAbs_eq_block3 L α 1 2]
    change L.integral (teleHead L L.absOp α 1) + L.integral (α 1) +
      L.integral (L.smulOp (-1) (α 1)) = _
    rw [teleHead_one, L.pis1_int]; ring
  · rw [canonAbs_eq_block3 L α (k + 1) 0, canonAbs_eq_block3 L α (k + 1) 1,
      canonAbs_eq_block3 L α (k + 1) 2]
    change L.integral (teleHead L L.absOp α (k + 1)) + L.integral (α (k + 1)) +
      L.integral (L.smulOp (-1) (α (k + 1))) = _
    rw [teleHead_add_one, L.pis_sub_int, L.pis1_int]; ring

/-- Compatibility of `canonEmbed` with absolute value: `h(|i|) ≈ |h(i)|`. -/
theorem canonEmbed_absOp_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    canonEmbed L (L.absOp i) ≈ canonAbs L (canonEmbed L i) := by
  rw [canonRep_equiv_iff]
  exact PartialFun.equiv_trans (canonPartialFun_canonEmbed_equiv L (L.absOp i))
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis3 i))
      (PartialFun.equiv_trans
        (pAbs_congr (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L i)))
        (PartialFun.equiv_symm (canonPartialFun_canonAbs_equiv L (canonEmbed L i)))))

/-- `canonAbs L` respects `≈` on `CanonRep L`. -/
lemma canonAbs_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L} (h : α ≈ β) :
    canonAbs L α ≈ canonAbs L β := by
  rw [canonRep_equiv_iff] at h ⊢
  exact PartialFun.equiv_trans (canonPartialFun_canonAbs_equiv L α)
    (PartialFun.equiv_trans (pAbs_congr h)
      (PartialFun.equiv_symm (canonPartialFun_canonAbs_equiv L β)))

/-- Pointwise truncation `α ∧ 1` on `CanonRep L` via 3-term telescoping blocks. -/
@[expose] noncomputable def canonCutOne (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) :
    CanonRep L where
  seq := block3Seq (teleBlk L L.cutOneOp α)
  summable_abs := by
    exact teleBlk_summable_abs L L.cutOneOp (fun x ↦ min x 1) α
      (fun _ ↦ exists_of_cutOneOp_pt L) abs_min1_sub_le abs_min1_le

private lemma canonCutOne_eq_block3 (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (k : ℕ+) (r : Fin 3) :
    canonCutOne L α (pnatProdFin3Equiv (k, r)) = teleBlk L L.cutOneOp α k r := by
  dsimp only [canonCutOne]; rw [CanonRep.coe_mk, block3Seq_apply]

private lemma canonCutOneBlk_symm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (m : ℕ+) :
    teleBlk L L.cutOneOp α (pnatProdFin3Equiv.symm m).1 (pnatProdFin3Equiv.symm m).2 =
      canonCutOne L α m := rfl

/-- The partial function of `canonCutOne L α` is equivalent to
`pMinConst (canonPartialFun L α) 1`. -/
theorem canonPartialFun_canonCutOne_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) :
    PartialFun.Equiv (canonPartialFun L (canonCutOne L α))
      (pMinConst (canonPartialFun L α) 1) := by
  have heqv := teleFun_partialFun_equiv L L.cutOneOp (fun x ↦ min x 1) α (canonCutOne L α)
    (canonCutOne_eq_block3 L α) (canonCutOneBlk_symm L α) (fun _ ↦ exists_cutOneOp_pt L)
    (fun _ ↦ exists_of_cutOneOp_pt L) abs_min1_sub_le abs_min1_le
    (continuous_id.min continuous_const)
  refine PartialFun.equiv_trans heqv ⟨partialFun_real_le_iff.mpr fun Φ ↦ ?_,
    partialFun_real_le_iff.mpr fun p ↦ ?_⟩
  · exact ⟨⟨(Φ, (canonDom L α).toFun Φ), Setoid.refl _⟩, Setoid.refl _, rfl⟩
  · exact ⟨p.1.1, Setoid.refl _, rfl⟩

/-- Compatibility of `canonEmbed` with unit truncation: `h(i ∧ 1) ≈ h(i) ∧ 1`. -/
theorem canonEmbed_cutOneOp_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    canonEmbed L (L.cutOneOp i) ≈ canonCutOne L (canonEmbed L i) := by
  rw [canonRep_equiv_iff]
  exact PartialFun.equiv_trans (canonPartialFun_canonEmbed_equiv L (L.cutOneOp i))
    (PartialFun.equiv_trans (PartialFun.equiv_symm (L.pis4 i))
      (PartialFun.equiv_trans
        (pMinConst_congr 1 (PartialFun.equiv_symm (canonPartialFun_canonEmbed_equiv L i)))
        (PartialFun.equiv_symm (canonPartialFun_canonCutOne_equiv L (canonEmbed L i)))))

/-- `canonCutOne L` respects `≈` on `CanonRep L`. -/
lemma canonCutOne_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L} (h : α ≈ β) :
    canonCutOne L α ≈ canonCutOne L β := by
  rw [canonRep_equiv_iff] at h ⊢
  exact PartialFun.equiv_trans (canonPartialFun_canonCutOne_equiv L α)
    (PartialFun.equiv_trans (pMinConst_congr 1 h)
      (PartialFun.equiv_symm (canonPartialFun_canonCutOne_equiv L β)))

/-- Pointwise truncation `α ∧ a := a • ((a⁻¹ • α) ∧ 1)` on `CanonRep L` for `a > 0`. -/
@[expose] noncomputable def canonCutOp (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ)
    (α : CanonRep L) : CanonRep L :=
  canonSmul L a (canonCutOne L (canonSmul L a⁻¹ α))

/-- Definitional unfolding of `canonCutOp`. -/
lemma canonCutOp_def (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) (α : CanonRep L) :
    canonCutOp L a α = canonSmul L a (canonCutOne L (canonSmul L a⁻¹ α)) := rfl

/-- For `0 < a`, the partial function of `canonCutOp L a α` is equivalent to
`pMinConst (canonPartialFun L α) a`. -/
theorem canonPartialFun_canonCutOp_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) {a : ℝ}
    (ha : 0 < a) (α : CanonRep L) :
    PartialFun.Equiv (canonPartialFun L (canonCutOp L a α))
      (pMinConst (canonPartialFun L α) a) := by
  rw [canonCutOp_def]
  have heqv : PartialFun.Equiv
      (canonPartialFun L (canonSmul L a (canonCutOne L (canonSmul L a⁻¹ α))))
      (pSmul a (pMinConst (pSmul a⁻¹ (canonPartialFun L α)) 1)) :=
    PartialFun.equiv_trans (canonPartialFun_canonSmul_equiv L a _)
      (pSmul_congr a (PartialFun.equiv_trans (canonPartialFun_canonCutOne_equiv L _)
        (pMinConst_congr 1 (canonPartialFun_canonSmul_equiv L a⁻¹ α))))
  refine PartialFun.equiv_trans heqv ⟨partialFun_real_le_iff.mpr fun p ↦ ?_,
    partialFun_real_le_iff.mpr fun p ↦ ?_⟩
  · refine ⟨p, Setoid.refl _, ?_⟩
    change min ((canonPartialFun L α).toFun p.1.1) a =
      a * min (a⁻¹ * (canonPartialFun L α).toFun p.1.1) 1
    rw [mul_min_of_nonneg _ _ ha.le, mul_inv_cancel_left₀ ha.ne', mul_one]
  · refine ⟨p, Setoid.refl _, ?_⟩
    change a * min (a⁻¹ * (canonPartialFun L α).toFun p.1.1) 1 =
      min ((canonPartialFun L α).toFun p.1.1) a
    rw [mul_min_of_nonneg _ _ ha.le, mul_inv_cancel_left₀ ha.ne', mul_one]

/-- `canonCutOp L a` respects `≈` on `CanonRep L`. -/
lemma canonCutOp_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) (a : ℝ) {α β : CanonRep L}
    (h : α ≈ β) : canonCutOp L a α ≈ canonCutOp L a β :=
  canonSmul_congr L a (canonCutOne_congr L (canonSmul_congr L a⁻¹ h))

end TeleAndAbsCutOne

/-! ### 3. Properties of the Canonical Integral and `canonPsi` (Lemma 10.3) -/

section CanonicalIntegralLemmas
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-- Triangle inequality on `CanonRep L`: `|∫ α| ≤ ∫ |α|`. -/
theorem abs_canonIntegral_le_canonIntegral_abs (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) : |canonIntegral L α| ≤ canonIntegral L (canonAbs L α) := by
  have h1 : Filter.Tendsto (fun K : ℕ+ ↦ |L.integral (finSum L α K)|)
      Filter.atTop (nhds |canonIntegral L α|) := by
    refine (continuous_abs.tendsto _).comp ?_
    rw [canonIntegral_def]
    exact (pnat_tendsto_sum_range (canonRep_summable_integral L α)).congr fun K ↦
      (integral_finSum L α K).symm
  exact le_of_tendsto_of_tendsto h1 (canonIntegral_canonAbs_eq_tendsto L α)
    (Filter.Eventually.of_forall fun K ↦ abs_integral_le_integral_abs L (finSum L α K))

/-- Non-negativity of `canonIntegral`: if `0 ≤ g_α` on `canonDom L α`, then `0 ≤ ∫ α`. -/
theorem canonIntegral_nonneg_of_isNonneg (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    {α : CanonRep L} (hα : (canonPartialFun L α).IsNonneg) : 0 ≤ canonIntegral L α := by
  by_contra hlt; push Not at hlt
  let c := canonIntegral L α
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((pnat_tendsto_shift (fun n : ℕ+ ↦ L.integral (L.absOp (α n))))
      (Iio_mem_nhds (by linarith : 0 < -c / 2)))
  let N : ℕ+ := Nat.succPNat N₀
  have hRN_lt : ∑' m : ℕ+, L.integral (L.absOp (α (pnatShift N m))) < -c / 2 :=
    hN₀ N (by dsimp only [N]; rw [Nat.succPNat_coe]; omega)
  let κ : ℕ+ → I := fun m ↦ L.absOp (α (pnatShift N m))
  let j : I := L.smulOp (-1) (finSum L α N)
  have hκ_nonneg : ∀ m : ℕ+, (L.partialFun (κ m)).IsNonneg := fun m ↦ L.isNonneg_absOp _
  have hκ_summ : Summable fun m : ℕ+ ↦ L.integral (κ m) :=
    (pnat_summable_shift_iff N (fun n ↦ L.integral (L.absOp (α n)))).mpr α.summable_abs
  have hj_eq : L.integral j = -c + ∑' m : ℕ+, L.integral (α (pnatShift N m)) := by
    have hsum := pnat_tsum_shift_N (N : ℕ) (canonRep_summable_integral L α)
    dsimp only [j, c]; rw [L.pis1_int, integral_finSum, neg_one_mul, canonIntegral_def]
    linarith
  have htail_bd : -(∑' m : ℕ+, L.integral (κ m)) ≤ ∑' m : ℕ+, L.integral (α (pnatShift N m)) := by
    have hs := (pnat_summable_shift_iff N (fun n ↦ L.integral (α n))).mpr
      (canonRep_summable_integral L α)
    have hle := Summable.tsum_le_tsum (fun m ↦ (abs_le.mp (abs_integral_le_integral_abs L _)).1)
      hκ_summ.neg hs
    simpa only [tsum_neg] using hle
  have hlt_pis5 : ∑' m : ℕ+, L.integral (κ m) < L.integral j := by linarith
  obtain ⟨Φ, u, hΦu, s', hs'_sum, hs'_lt⟩ := L.pis5 j κ hκ_nonneg _ hκ_summ.hasSum hlt_pis5
  change HasSum (fun m : ℕ+ ↦ L.family.apply (κ m) (interElt L Φ m)) s' at hs'_sum
  obtain ⟨u_sum, hu_sum, hu_val⟩ := exists_of_smulOp_pt L (-1) u
  have hseq_sub : ∀ m : ℕ+, ∃ w : (L.family.domFamily.subset (α (pnatShift N m))).Carrier,
      (L.family.domFamily.subset (α (pnatShift N m))).toFun w ≈
        (L.family.domFamily.subset (κ m)).toFun (interElt L Φ m) ∧
      L.family.apply (κ m) (interElt L Φ m) =
        |L.family.apply (α (pnatShift N m)) w| := fun m ↦ exists_of_absOp_pt L (interElt L Φ m)
  let Φ' : ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).Carrier :=
    ⟨fun m ↦ Classical.choose (hseq_sub m), fun m₁ m₂ ↦
      Setoid.trans (Classical.choose_spec (hseq_sub m₁)).1
        (Setoid.trans (Φ.2 m₁ m₂) (Setoid.symm (Classical.choose_spec (hseq_sub m₂)).1))⟩
  have halign : (L.family.domFamily.subset (finSum L α N)).toFun u_sum ≈
      ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).toFun Φ' :=
    Setoid.trans hu_sum (Setoid.trans (Setoid.symm hΦu)
      (Setoid.trans (Φ.2 1 1) (Setoid.symm (Classical.choose_spec (hseq_sub 1)).1)))
  obtain ⟨Ψ, _, hΨ_pre, hΨ_shift⟩ := patchTail_exists L α N u_sum Φ' halign
  have htail_abs : ∀ m : ℕ+, |L.family.apply (α (pnatShift N m)) (interElt L Ψ (pnatShift N m))| =
      L.family.apply (κ m) (interElt L Φ m) := fun m ↦ by
    rw [hΨ_shift m]; exact (Classical.choose_spec (hseq_sub m)).2.symm
  have hsum_abs : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (interElt L Ψ n)| :=
    (pnat_summable_shift_iff N (fun n ↦ |L.family.apply (α n) (interElt L Ψ n)|)).mp
      (hs'_sum.summable.congr fun m ↦ (htail_abs m).symm)
  let Θ : (canonDom L α).Carrier := ⟨Ψ, hsum_abs⟩
  have hΘ_nonneg : 0 ≤ (canonPartialFun L α).toFun Θ := hα Θ
  rw [canonPartialFun_toFun] at hΘ_nonneg
  have hsplit : Summable fun m : ℕ+ ↦
      L.family.apply (α (pnatShift N m)) (interElt L Ψ (pnatShift N m)) :=
    ((pnat_summable_shift_iff N _).mpr hsum_abs).of_abs
  have hΘ_sum : ∑' n : ℕ+, L.family.apply (α n) (canonDomElt L Θ n) =
      L.family.apply (finSum L α N) u_sum +
        ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ (pnatShift N m)) := by
    have h := pnat_tsum_shift_N (N : ℕ) hsum_abs.of_abs
    change ∑' n : ℕ+, L.family.apply (α n) (canonDomElt L Θ n) =
      (∑ k ∈ Finset.range (N : ℕ),
        L.family.apply (α (natEquivPNat k)) (interElt L Ψ (natEquivPNat k))) +
      ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ (pnatShift N m)) at h
    rw [h, hΨ_pre]
  have htail_le : ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ (pnatShift N m)) ≤
      s' := by
    rw [← hs'_sum.tsum_eq]
    exact Summable.tsum_le_tsum (fun m ↦ by rw [← htail_abs m]; exact le_abs_self _)
      hsplit hs'_sum.summable
  rw [hu_val, neg_one_mul] at hs'_lt
  linarith

/-- Monotonicity of `canonIntegral`: if `g_α ≤ g_β` on `canonDom L α ∩ canonDom L β`, then
`∫ α ≤ ∫ β`. -/
theorem canonIntegral_le_of_le (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (h : ∀ p : ((canonDom L α).inter (canonDom L β)).Carrier,
      (canonPartialFun L α).toFun p.1.1 ≤ (canonPartialFun L β).toFun p.1.2) :
    canonIntegral L α ≤ canonIntegral L β := by
  let γ := canonSub L β α
  have hγ_nonneg : (canonPartialFun L γ).IsNonneg := fun Φ ↦ by
    obtain ⟨p, _, hp_val⟩ := exists_eq_of_le (canonPartialFun_canonSub_equiv L β α).1 Φ
    have hcmp := h ⟨(p.1.2, p.1.1), Setoid.symm p.2⟩
    change 0 ≤ (canonPartialFun L γ).toFun Φ
    rw [← hp_val, pSub_toFun]; linarith
  have hγ_int := canonIntegral_nonneg_of_isNonneg L hγ_nonneg
  dsimp only [γ] at hγ_int
  rw [canonIntegral_canonSub] at hγ_int
  linarith

/-- Congruence of `canonIntegral` with respect to equivalence `α ≈ β` on `CanonRep L`. -/
theorem canonIntegral_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L}
    (h : α ≈ β) : canonIntegral L α = canonIntegral L β := by
  rw [canonRep_equiv_iff] at h
  have hle : canonIntegral L α ≤ canonIntegral L β := canonIntegral_le_of_le L fun p ↦ by
    have heq := toFun_eq_of_equiv h p.2
    change (canonPartialFun L α).toFun p.1.1 = (canonPartialFun L β).toFun p.1.2 at heq
    exact le_of_eq heq
  have hge : canonIntegral L β ≤ canonIntegral L α := canonIntegral_le_of_le L fun p ↦ by
    have heq := toFun_eq_of_equiv (PartialFun.equiv_symm h) p.2
    change (canonPartialFun L β).toFun p.1.1 = (canonPartialFun L α).toFun p.1.2 at heq
    exact le_of_eq heq
  exact le_antisymm hle hge

/-- Existence of a prefix length `N : ℕ+` whose tail plus prefix `L¹`-norm is within `2⁻ⁿ` of
`∫ |α|`. -/
lemma canonPsi_exists_N (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) (n : ℕ+) :
    ∃ N : ℕ+, L.integral (L.absOp (finSum L α N)) +
        ∑' m : ℕ+, L.integral (L.absOp (α (pnatShift N m))) <
      (2 : ℝ) ^ (-(n : ℤ)) + canonIntegral L (canonAbs L α) := by
  have h1 := canonIntegral_canonAbs_eq_tendsto L α
  have h2 : Filter.Tendsto (fun K : ℕ+ ↦ ∑' m : ℕ+, L.integral (L.absOp (α (pnatShift K m))))
      Filter.atTop (nhds 0) :=
    (pnat_tendsto_shift (fun k : ℕ+ ↦ L.integral (L.absOp (α k)))).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.succPNat b, fun K hK ↦
        by have hK' : (Nat.succPNat b : ℕ) ≤ (K : ℕ) := hK; rw [Nat.succPNat_coe] at hK'; omega⟩)
  have hsum := h1.add h2; rw [add_zero] at hsum
  have hlt : canonIntegral L (canonAbs L α) <
      (2 : ℝ) ^ (-(n : ℤ)) + canonIntegral L (canonAbs L α) := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos zero_lt_two _
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsum (Iio_mem_nhds hlt))
  exact ⟨N, hN N le_rfl⟩

/-- Sequence underlying `canonPsi L α n`: `finSum L α N` at index `1`, and `α (N + k - 1)` for
`k > 1`. -/
@[expose] noncomputable def canonPsiSeq (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (N : ℕ+) (k : ℕ+) : I :=
  if k = 1 then finSum L α N else α (pnatShift N (k - 1))

private lemma canonPsiSeq_of_ne_one (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (N : ℕ+) {k : ℕ+} (hk : k ≠ 1) : canonPsiSeq L α N k = α (pnatShift N (k - 1)) := by
  simp [canonPsiSeq, hk]

private lemma canonPsiSeq_summable (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (N : ℕ+) : Summable fun k : ℕ+ ↦ L.integral (L.absOp (canonPsiSeq L α N k)) := by
  have hshift : Summable fun k : ℕ+ ↦ L.integral (L.absOp (canonPsiSeq L α N (k + 1))) := by
    have hfun : (fun k : ℕ+ ↦ L.integral (L.absOp (canonPsiSeq L α N (k + 1)))) =
        fun k : ℕ+ ↦ L.integral (L.absOp (α (pnatShift N k))) := by
      funext k; simp [canonPsiSeq, pnat_add_one_ne_one k]
    rw [hfun]; exact (pnat_summable_shift_iff N _).mpr α.summable_abs
  exact (pnat_summable_shift_iff 1 (fun k ↦ L.integral (L.absOp (canonPsiSeq L α N k)))).mp
    (hshift.congr fun k ↦ by
      have hk : pnatShift 1 k = k + 1 :=
        PNat.coe_inj.mp (by rw [pnatShift_coe, pnat_coe_add_one]; omega)
      rw [hk])

/-- Compression `ψ(α, n)` of `α : CanonRep L` (Lemma 10.3(iv)), replacing a
long finite prefix of `α` by its single `finSum` element so `∑_k ∫ |ψ(α, n)_k| ≤ 2^{-n} + ∫ |α|`. -/
@[expose] noncomputable def canonPsi (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (n : ℕ+) : CanonRep L where
  seq := canonPsiSeq L α (Classical.choose (canonPsi_exists_N L α n))
  summable_abs := by exact canonPsiSeq_summable L α _

private lemma canonPsiSeq_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L)
    (N : ℕ+) (hsum : Summable fun k : ℕ+ ↦ L.integral (L.absOp (canonPsiSeq L α N k))) :
    PartialFun.Equiv
      (canonPartialFun L ⟨canonPsiSeq L α N, hsum⟩) (canonPartialFun L α) := by
  let ψ : CanonRep L := ⟨canonPsiSeq L α N, hsum⟩
  have hψ1 : ψ 1 = finSum L α N := by simp [ψ, canonPsiSeq]
  have hψs : ∀ m : ℕ+, ψ (m + 1) = α (pnatShift N m) := fun m ↦ by
    simp [ψ, canonPsiSeq, pnat_add_one_ne_one m]
  refine ⟨partialFun_real_le_iff.mpr fun (Φ : (canonDom L ψ).Carrier) ↦ ?_,
    partialFun_real_le_iff.mpr fun (Ψ : (canonDom L α).Carrier) ↦ ?_⟩
  · let u_sum := domCast L hψ1 (canonDomElt L Φ 1)
    let Φ_tail :
        ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).Carrier :=
      ⟨fun m ↦ domCast L (hψs m) (canonDomElt L Φ (m + 1)), fun m₁ m₂ ↦ by
        change (L.family.domFamily.subset (α (pnatShift N m₁))).toFun _ ≈
          (L.family.domFamily.subset (α (pnatShift N m₂))).toFun _
        rw [domCast_toFun, domCast_toFun]
        exact Setoid.trans (Setoid.symm (canonDom_toFun_eq L ψ Φ (m₁ + 1)))
          (canonDom_toFun_eq L ψ Φ (m₂ + 1))⟩
    have halign : (L.family.domFamily.subset (finSum L α N)).toFun u_sum ≈
        ((L.family.subseq (fun m ↦ α (pnatShift N m))).domFamily.interiorInter 1).toFun Φ_tail := by
      rw [SubsetFamily.interiorInter_toFun]
      change (L.family.domFamily.subset (finSum L α N)).toFun u_sum ≈
        (L.family.domFamily.subset (α (pnatShift N 1))).toFun
          (domCast L (hψs 1) (canonDomElt L Φ (1 + 1)))
      dsimp only [u_sum]; rw [domCast_toFun, domCast_toFun]
      exact Setoid.trans (Setoid.symm (canonDom_toFun_eq L ψ Φ 1))
        (canonDom_toFun_eq L ψ Φ (1 + 1))
    obtain ⟨Ψ₀, hΨ₀_eq, hΨ₀_pre, hΨ₀_shift⟩ := patchTail_exists L α N u_sum Φ_tail halign
    have htail_eq : ∀ m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ₀ (pnatShift N m)) =
        L.family.apply (ψ (m + 1)) (canonDomElt L Φ (m + 1)) := fun m ↦ by
      rw [hΨ₀_shift m]; exact domCast_apply L (hψs m) _
    have hsum_tail_abs : Summable fun m : ℕ+ ↦
        |L.family.apply (α (pnatShift N m)) (interElt L Ψ₀ (pnatShift N m))| := by
      have h1 : Summable fun m : ℕ+ ↦ |L.family.apply (ψ (m + 1)) (canonDomElt L Φ (m + 1))| := by
        have h := (pnat_summable_shift_iff 1
          (fun n ↦ |L.family.apply (ψ n) (canonDomElt L Φ n)|)).mpr (canonDom_summable_abs L ψ Φ)
        exact h.congr fun m ↦ by
          have hm : pnatShift 1 m = m + 1 :=
            PNat.coe_inj.mp (by rw [pnatShift_coe, pnat_coe_add_one]; omega)
          rw [hm]
      exact h1.congr fun m ↦ by rw [htail_eq m]
    have hsum_abs : Summable fun n : ℕ+ ↦ |L.family.apply (α n) (interElt L Ψ₀ n)| :=
      (pnat_summable_shift_iff N _).mp hsum_tail_abs
    let Ψ : (canonDom L α).Carrier := ⟨Ψ₀, hsum_abs⟩
    refine ⟨Ψ, Setoid.trans hΨ₀_eq (by
      dsimp only [u_sum]; rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L ψ Φ 1)), ?_⟩
    rw [canonPartialFun_toFun, canonPartialFun_toFun]
    have h1 := pnat_tsum_shift_N (N : ℕ) hsum_abs.of_abs
    have h2 := pnat_tsum_shift_one (canonDom_summable L ψ Φ)
    have hpre_eq : ∑ k ∈ Finset.range (N : ℕ),
        L.family.apply (α (natEquivPNat k)) (interElt L Ψ₀ (natEquivPNat k)) =
        L.family.apply (ψ 1) (canonDomElt L Φ 1) := by
      rw [hΨ₀_pre]; exact (domCast_apply L hψ1 (canonDomElt L Φ 1)).symm
    have hts : ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (interElt L Ψ₀ (pnatShift N m)) =
        ∑' m : ℕ+, L.family.apply (ψ (m + 1)) (canonDomElt L Φ (m + 1)) :=
      tsum_congr htail_eq
    change ∑' n : ℕ+, L.family.apply (α n) (interElt L Ψ₀ n) = _
    linarith
  · obtain ⟨u, hu_dom, hu_val⟩ := finSum_exists_of_interiorInter L α Ψ.1 N
    let seq : ∀ k : ℕ+, (L.family.domFamily.subset (ψ k)).Carrier := fun k ↦
      if h : k = 1 then domCast L (h.symm ▸ hψ1.symm) u
      else domCast L (by change _ = canonPsiSeq L α N k; rw [canonPsiSeq_of_ne_one L α N h])
        (canonDomElt L Ψ (pnatShift N (k - 1)))
    have hseq_eq : ∀ k : ℕ+, (L.family.domFamily.subset (ψ k)).toFun (seq k) ≈
        (canonDom L α).toFun Ψ := fun k ↦ by
      dsimp only [seq]; split_ifs with hk
      · rw [domCast_toFun]; exact hu_dom
      · rw [domCast_toFun]; exact Setoid.symm (canonDom_toFun_eq L α Ψ _)
    have hseq1 : L.family.apply (ψ 1) (seq 1) = L.family.apply (finSum L α N) u := by
      dsimp only [seq]; simp only [↓reduceDIte]; rw [domCast_apply]
    have hseqs : ∀ m : ℕ+, L.family.apply (ψ (m + 1)) (seq (m + 1)) =
        L.family.apply (α (pnatShift N m)) (canonDomElt L Ψ (pnatShift N m)) := fun m ↦ by
      dsimp only [seq]; simp only [pnat_add_one_ne_one m, ↓reduceDIte]
      rw [domCast_apply]
      have hcon : ∀ k' : ℕ+, k' = m →
          L.family.apply (α (pnatShift N k')) (canonDomElt L Ψ (pnatShift N k')) =
            L.family.apply (α (pnatShift N m)) (canonDomElt L Ψ (pnatShift N m)) := by
        rintro k' rfl; rfl
      exact hcon _ (by simp)
    have hsum_abs : Summable fun k : ℕ+ ↦ |L.family.apply (ψ k) (seq k)| := by
      have hs : Summable fun m : ℕ+ ↦ |L.family.apply (ψ (m + 1)) (seq (m + 1))| := by
        have h := (pnat_summable_shift_iff N
          (fun n ↦ |L.family.apply (α n) (canonDomElt L Ψ n)|)).mpr (canonDom_summable_abs L α Ψ)
        exact h.congr fun m ↦ by rw [hseqs m]
      exact (pnat_summable_shift_iff 1 (fun k ↦ |L.family.apply (ψ k) (seq k)|)).mp
        (hs.congr fun m ↦ by
          have hm : pnatShift 1 m = m + 1 :=
            PNat.coe_inj.mp (by rw [pnatShift_coe, pnat_coe_add_one]; omega)
          rw [hm])
    obtain ⟨Φ, hΦ_dom, hΦ_elt⟩ := canonDomMk_spec L ψ seq hseq_eq hsum_abs
    refine ⟨Φ, hΦ_dom, ?_⟩
    rw [canonPartialFun_toFun, canonPartialFun_toFun]
    have h1 := pnat_tsum_shift_one (canonDom_summable L ψ Φ)
    have h2 := pnat_tsum_shift_N (N : ℕ) (canonDom_summable L α Ψ)
    have hts : ∑' m : ℕ+, L.family.apply (ψ (m + 1)) (canonDomElt L Φ (m + 1)) =
        ∑' m : ℕ+, L.family.apply (α (pnatShift N m)) (canonDomElt L Ψ (pnatShift N m)) :=
      tsum_congr fun m ↦ by rw [hΦ_elt, hseqs m]
    have hu_val' : L.family.apply (finSum L α N) u = ∑ j ∈ Finset.range (N : ℕ),
        L.family.apply (α (natEquivPNat j)) (canonDomElt L Ψ (natEquivPNat j)) := hu_val
    rw [hΦ_elt 1, hseq1, hu_val'] at h1
    linarith

/-- `canonPsi L α n` is equivalent to `α` in `CanonRep L`. -/
theorem canonPsi_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) (n : ℕ+) :
    canonPsi L α n ≈ α := by
  rw [canonRep_equiv_iff]; dsimp only [canonPsi]
  exact canonPsiSeq_equiv L α (Classical.choose (canonPsi_exists_N L α n))
    (canonPsiSeq_summable L α _)

/-- `canonPsi L · n` respects `≈` on `CanonRep L`. -/
lemma canonPsi_congr (L : PreIntegrationSpace.{uᵢ, u, v} X I) {α β : CanonRep L} (h : α ≈ β)
    (n : ℕ+) : canonPsi L α n ≈ canonPsi L β n :=
  Setoid.trans (canonPsi_equiv L α n) (Setoid.trans h (Setoid.symm (canonPsi_equiv L β n)))

/-- Domain equivalence `canonDom L (canonPsi L α n) ≈ canonDom L α`. -/
theorem canonPsi_dom_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) (n : ℕ+) :
    SubsetEquiv (canonDom L (canonPsi L α n)) (canonDom L α) := by
  have heqv := (canonRep_equiv_iff L (canonPsi L α n) α).mp (canonPsi_equiv L α n)
  rcases heqv.1 with ⟨φ⟩; rcases heqv.2 with ⟨ψ⟩
  exact ⟨⟨φ.emb⟩, ⟨ψ.emb⟩⟩

/-- Pointwise evaluation agreement between `canonPartialFun L (canonPsi L α n)` and
`canonPartialFun L α` on matching domain elements. -/
theorem canonPsi_toFun_eq (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) (n : ℕ+)
    {Φ : (canonDom L (canonPsi L α n)).Carrier} {Ψ : (canonDom L α).Carrier}
    (hdom : (canonDom L (canonPsi L α n)).toFun Φ ≈ (canonDom L α).toFun Ψ) :
    (canonPartialFun L (canonPsi L α n)).toFun Φ = (canonPartialFun L α).toFun Ψ :=
  toFun_eq_of_equiv ((canonRep_equiv_iff L (canonPsi L α n) α).mp (canonPsi_equiv L α n)) hdom

/-- Strict `L¹`-norm bound for `canonPsi`: `∑_k ∫ |ψ(α, n)_k| < 2^{-n} + ∫ |α|`. -/
theorem canonPsi_sum_abs_lt (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) (n : ℕ+) :
    ∑' k : ℕ+, L.integral (L.absOp (canonPsi L α n k)) <
      (2 : ℝ) ^ (-(n : ℤ)) + canonIntegral L (canonAbs L α) := by
  let N := Classical.choose (canonPsi_exists_N L α n)
  have hN := Classical.choose_spec (canonPsi_exists_N L α n)
  have h1 := pnat_tsum_shift_one (canonPsi L α n).summable_abs
  have hhead : (canonPsi L α n).seq 1 = finSum L α N := by
    change canonPsiSeq L α N 1 = finSum L α N; simp [canonPsiSeq]
  have htail : ∀ m : ℕ+, (canonPsi L α n).seq (m + 1) = α (pnatShift N m) := fun m ↦ by
    change canonPsiSeq L α N (m + 1) = α (pnatShift N m)
    rw [canonPsiSeq_of_ne_one L α N (pnat_add_one_ne_one m), PNat.add_sub]
  have hts : ∑' m : ℕ+, L.integral (L.absOp ((canonPsi L α n).seq (m + 1))) =
      ∑' m : ℕ+, L.integral (L.absOp (α (pnatShift N m))) :=
    tsum_congr fun m ↦ by rw [htail m]
  rw [hhead, hts] at h1
  change ∑' k : ℕ+, L.integral (L.absOp ((canonPsi L α n).seq k)) < _
  linarith

/-- Non-strict `L¹`-norm bound for `canonPsi`: `∑_k ∫ |ψ(α, n)_k| ≤ 2^{-n} + ∫ |α|`. -/
theorem canonPsi_sum_abs_le (L : PreIntegrationSpace.{uᵢ, u, v} X I) (α : CanonRep L) (n : ℕ+) :
    ∑' k : ℕ+, L.integral (L.absOp (canonPsi L α n k)) ≤
      (2 : ℝ) ^ (-(n : ℤ)) + canonIntegral L (canonAbs L α) :=
  le_of_lt (canonPsi_sum_abs_lt L α n)

end CanonicalIntegralLemmas

end Papers.arxiv_2207_08684.BishopMeasure
