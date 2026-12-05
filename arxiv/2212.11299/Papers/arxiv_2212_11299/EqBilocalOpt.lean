module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurens T. Ligthart, David Gross, "The
   inflation hierarchy and the polarization hierarchy are complete for the quantum bilocal
   scenario", arXiv:2212.11299 (v2), https://arxiv.org/abs/2212.11299, DOI:
   https://doi.org/10.1063/5.0143792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11299.ModelEquivalences
public import Papers.arxiv_2212_11299.UniversalAlgebra

/-!
# Eq. (4): Exact Characterization of Bilocal Correlations via `bilocalOptVal`

This module formalizes Eq. (4) (`eq:bilocal_opt`, `bilocal_arxiv_v2.tex` lines 914–923) under
standard Lean axioms: exact characterization of bilocal quantum correlations via
`bilocalOptVal p = 0`, arbitrary-universe soundness across all six bilocal models, and their
infeasibility certificates when `0 < bilocalOptVal p`.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11299

open Set WeakDual CStarAlgebra

section EqBilocalOpt

universe u w

private lemma list_prod_mem_starSubalgebra {D ι : Type*} [CStarAlgebra D]
    (S : StarSubalgebra ℂ D) (f : ι → D) (hf : ∀ i, f i ∈ S) (l : List ι) :
    (l.map f).prod ∈ S := by
  induction l with
  | nil => simp
  | cons x l ih => simpa using S.mul_mem (hf x) ih

/-- Pullback of a factorized universal state yields a reduced bilocal realization for its real
expectation values. -/
theorem isBilocalReducedRealization_of_factorized_re {X Y Z A B C : Type u}
    [Fintype A] [Fintype B] [Fintype C]
    {σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)}
    (hσ : IsFactorizedUniversalState σ) :
    IsBilocalReducedRealization
      (fun x y z a b c ↦ (σ (genA x a * genB y b * genC z c)).re)
      (aliceSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C))
      bobSubalgebra charlieSubalgebra genA genB genC σ := by
  have hσ_mem := (isFactorizedUniversalState_iff.mp hσ).1
  refine (isBilocalReducedRealization_iff _
    (aliceSubalgebra (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C))
    bobSubalgebra charlieSubalgebra genA genB genC σ).mpr
    ⟨fun _ ha _ hb ↦ commute_of_mem_aliceSubalgebra_bobSubalgebra ha hb,
     fun _ hb _ hc ↦ commute_of_mem_bobSubalgebra_charlieSubalgebra hb hc,
     fun _ ha _ hc ↦ (commute_of_mem_charlieSubalgebra_aliceSubalgebra hc ha).symm,
     fun x ↦ (isSubalgebraPOVM_iff _ _).mpr
       ⟨(isPOVM_iff _).mpr ⟨fun a ↦ genA_nonneg x a, sum_genA x⟩, fun a ↦ by
          simpa [aliceWord_apply] using aliceWord_mem_aliceSubalgebra
            (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) [(x, a)]⟩,
     fun y ↦ (isSubalgebraPOVM_iff _ _).mpr
       ⟨(isPOVM_iff _).mpr ⟨fun b ↦ genB_nonneg y b, sum_genB y⟩, fun b ↦ by
          simpa [bobWord_apply] using bobWord_mem_bobSubalgebra
            (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) [(y, b)]⟩,
     fun z ↦ (isSubalgebraPOVM_iff _ _).mpr
       ⟨(isPOVM_iff _).mpr ⟨fun c ↦ genC_nonneg z c, sum_genC z⟩, fun c ↦ by
          simpa [charlieWord_apply] using charlieWord_mem_charlieSubalgebra
            (X := X) (Y := Y) (Z := Z) (A := A) (B := B) (C := C) [(z, c)]⟩,
     hσ_mem, (isFactorizedUniversalState_iff.mp hσ).2, fun x y z a b c ↦ ?_⟩
  exact Complex.ext rfl (state_tripleGen_bounds hσ_mem x y z a b c).1.symm

variable {X Y Z A B C : Type u} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
  [Fintype C]

/-- Arbitrary-universe soundness of Eq. (4): every reduced bilocal correlation satisfies
`bilocalOptVal p = 0`. -/
theorem bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalReducedCorrelation.{u, u, u, u, u, u, w} p) :
    bilocalOptVal p = 0 := by
  obtain ⟨D, _, _, _, calA, calB, calC, _, _, _, EA, EB, EC, ρ, hreal⟩ :=
    (isBilocalReducedCorrelation_iff p).mp hp
  obtain ⟨hAB, hBC, hAC, hEA, hEB, hEC, hρ, hfact, hp_eq⟩ :=
    (isBilocalReducedRealization_iff p calA calB calC EA EB EC ρ).mp hreal
  let Φ : UniversalBilocalCStar X Y Z A B C →⋆ₐ[ℂ] D :=
    liftUniversalBilocal EA EB EC (fun x a ↦ (hEA x).isPOVM.nonneg a)
      (fun x ↦ (hEA x).isPOVM.sum_eq_one) (fun y b ↦ (hEB y).isPOVM.nonneg b)
      (fun y ↦ (hEB y).isPOVM.sum_eq_one) (fun z c ↦ (hEC z).isPOVM.nonneg c)
      (fun z ↦ (hEC z).isPOVM.sum_eq_one)
      (fun x a y b ↦ hAB _ ((hEA x).mem a) _ ((hEB y).mem b))
      (fun y b z c ↦ hBC _ ((hEB y).mem b) _ ((hEC z).mem c))
      (fun z c x a ↦ (hAC _ ((hEA x).mem a) _ ((hEC z).mem c)).symm)
  let σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C) :=
    TauCeti.pullbackFunctional (UniversalBilocalCStar X Y Z A B C) Φ ρ
  have hσ_mem : σ ∈ TauCeti.stateSpace (UniversalBilocalCStar X Y Z A B C) :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace Φ hρ
  have hσ_fact : IsFactorizedUniversalState σ := by
    refine isFactorizedUniversalState_iff_words.mpr ⟨hσ_mem, fun lA lC ↦ ?_⟩
    have hΦA : Φ (aliceWord lA) ∈ calA := by
      rw [aliceWord_apply, map_list_prod, List.map_map]
      exact list_prod_mem_starSubalgebra calA _ (fun q ↦ by
        dsimp only [Φ]
        rw [Function.comp_apply, liftUniversalBilocal_genA]
        exact (hEA q.1).mem q.2) lA
    have hΦC : Φ (charlieWord lC) ∈ calC := by
      rw [charlieWord_apply, map_list_prod, List.map_map]
      exact list_prod_mem_starSubalgebra calC _ (fun q ↦ by
        dsimp only [Φ]
        rw [Function.comp_apply, liftUniversalBilocal_genC]
        exact (hEC q.1).mem q.2) lC
    simp only [σ, TauCeti.pullbackFunctional_apply, map_mul]
    exact hfact _ hΦA _ hΦC
  have hobj : bilocalObjective p σ = 0 := by
    rw [bilocalObjective_apply]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun a _ ↦
        Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hval : σ (genA x a * genB y b * genC z c) = (p x y z a b c : ℂ) := by
      simp only [σ, TauCeti.pullbackFunctional_apply, map_mul, Φ,
        liftUniversalBilocal_genA, liftUniversalBilocal_genB, liftUniversalBilocal_genC]
      exact (hp_eq x y z a b c).symm
    rw [hval, Complex.ofReal_re, sub_self, sq_eq_zero_iff]
  exact le_antisymm ((bilocalOptVal_le p hσ_fact).trans hobj.le) (bilocalOptVal_nonneg p)

/-- Arbitrary-universe soundness: every bilocal tensor-product correlation satisfies
`bilocalOptVal p = 0`. -/
theorem bilocalOptVal_eq_zero_of_isBilocalTensorCorrelation {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalTensorCorrelation.{u, u, u, u, u, u, w} p) : bilocalOptVal p = 0 :=
  bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation hp.to_reduced

/-- Arbitrary-universe soundness: every literal norm-closed commuting bilocal correlation
satisfies `bilocalOptVal p = 0`. -/
theorem bilocalOptVal_eq_zero_of_isBilocalCommutingNormCorrelation
    {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalCommutingNormCorrelation.{u, u, u, u, u, u, w} p) : bilocalOptVal p = 0 :=
  bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation hp.to_reduced

/-- Arbitrary-universe soundness: every commuting-observables bilocal correlation satisfies
`bilocalOptVal p = 0`. -/
theorem bilocalOptVal_eq_zero_of_isBilocalCommutingCorrelation {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalCommutingCorrelation.{u, u, u, u, u, u, w} p) : bilocalOptVal p = 0 :=
  bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation hp.to_reduced

/-- Arbitrary-universe soundness: every mixed bilocal correlation satisfies
`bilocalOptVal p = 0`. -/
theorem bilocalOptVal_eq_zero_of_isBilocalMixedCorrelation {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalMixedCorrelation.{u, u, u, u, u, u, w} p) : bilocalOptVal p = 0 :=
  bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation hp.to_reduced

/-- Arbitrary-universe soundness: every Renou–Xu bilocal correlation satisfies
`bilocalOptVal p = 0`. -/
theorem bilocalOptVal_eq_zero_of_isBilocalRenouXuCorrelation {p : X → Y → Z → A → B → C → ℝ}
    (hp : IsBilocalRenouXuCorrelation.{u, u, u, u, u, u, w} p) : bilocalOptVal p = 0 :=
  bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation hp.to_reduced

/-- Infeasibility certificate: `0 < bilocalOptVal p` rules out reduced bilocal realizations in
every universe. -/
theorem not_isBilocalReducedCorrelation_of_pos_bilocalOptVal {p : X → Y → Z → A → B → C → ℝ}
    (hpos : 0 < bilocalOptVal p) : ¬ IsBilocalReducedCorrelation.{u, u, u, u, u, u, w} p :=
  fun hp ↦ hpos.ne' (bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation hp)

/-- Infeasibility certificate: `0 < bilocalOptVal p` rules out tensor-product bilocal realizations
in every universe. -/
theorem not_isBilocalTensorCorrelation_of_pos_bilocalOptVal {p : X → Y → Z → A → B → C → ℝ}
    (hpos : 0 < bilocalOptVal p) : ¬ IsBilocalTensorCorrelation.{u, u, u, u, u, u, w} p :=
  fun hp ↦ hpos.ne' (bilocalOptVal_eq_zero_of_isBilocalTensorCorrelation hp)

/-- Infeasibility certificate: `0 < bilocalOptVal p` rules out literal norm-closed commuting
bilocal realizations in every universe. -/
theorem not_isBilocalCommutingNormCorrelation_of_pos_bilocalOptVal
    {p : X → Y → Z → A → B → C → ℝ} (hpos : 0 < bilocalOptVal p) :
    ¬ IsBilocalCommutingNormCorrelation.{u, u, u, u, u, u, w} p :=
  fun hp ↦ hpos.ne' (bilocalOptVal_eq_zero_of_isBilocalCommutingNormCorrelation hp)

/-- Infeasibility certificate: `0 < bilocalOptVal p` rules out commuting-observables bilocal
realizations in every universe. -/
theorem not_isBilocalCommutingCorrelation_of_pos_bilocalOptVal
    {p : X → Y → Z → A → B → C → ℝ} (hpos : 0 < bilocalOptVal p) :
    ¬ IsBilocalCommutingCorrelation.{u, u, u, u, u, u, w} p :=
  fun hp ↦ hpos.ne' (bilocalOptVal_eq_zero_of_isBilocalCommutingCorrelation hp)

/-- Infeasibility certificate: `0 < bilocalOptVal p` rules out mixed bilocal realizations in
every universe. -/
theorem not_isBilocalMixedCorrelation_of_pos_bilocalOptVal {p : X → Y → Z → A → B → C → ℝ}
    (hpos : 0 < bilocalOptVal p) : ¬ IsBilocalMixedCorrelation.{u, u, u, u, u, u, w} p :=
  fun hp ↦ hpos.ne' (bilocalOptVal_eq_zero_of_isBilocalMixedCorrelation hp)

/-- Infeasibility certificate: `0 < bilocalOptVal p` rules out Renou–Xu bilocal realizations in
every universe. -/
theorem not_isBilocalRenouXuCorrelation_of_pos_bilocalOptVal {p : X → Y → Z → A → B → C → ℝ}
    (hpos : 0 < bilocalOptVal p) : ¬ IsBilocalRenouXuCorrelation.{u, u, u, u, u, u, w} p :=
  fun hp ↦ hpos.ne' (bilocalOptVal_eq_zero_of_isBilocalRenouXuCorrelation hp)

private lemma state_tripleGen_re_eq_of_bilocalObjective_eq_zero
    {p : X → Y → Z → A → B → C → ℝ}
    {σ : WeakDual ℂ (UniversalBilocalCStar X Y Z A B C)}
    (hobj : bilocalObjective p σ = 0) (x : X) (y : Y) (z : Z) (a : A) (b : B) (c : C) :
    (σ (genA x a * genB y b * genC z c)).re = p x y z a b c := by
  rw [bilocalObjective_apply] at hobj
  have hz {α : Type u} [Fintype α] {f : α → ℝ} (hnn : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0) i :
      f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hs i (Finset.mem_univ i)
  have hsn : ∀ {α : Type u} [Fintype α] {f : α → ℝ}, (∀ i, 0 ≤ f i) → 0 ≤ ∑ i, f i :=
    fun h ↦ Finset.sum_nonneg fun i _ ↦ h i
  have h1 := hz (fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ hsn fun _ ↦
    sq_nonneg _) hobj x
  have h2 := hz (fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ sq_nonneg _) h1 y
  have h3 := hz (fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ sq_nonneg _) h2 z
  have h4 := hz (fun _ ↦ hsn fun _ ↦ hsn fun _ ↦ sq_nonneg _) h3 a
  have h5 := hz (fun _ ↦ hsn fun _ ↦ sq_nonneg _) h4 b
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz (fun _ ↦ sq_nonneg _) h5 c))

/-- Completeness direction of Eq. (4): if `bilocalOptVal p = 0`, then `p` admits a reduced bilocal
realization. -/
theorem isBilocalReducedCorrelation_of_bilocalOptVal_eq_zero [Nonempty A] [Nonempty B] [Nonempty C]
    {p : X → Y → Z → A → B → C → ℝ} (h0 : bilocalOptVal p = 0) :
    IsBilocalReducedCorrelation.{u, u, u, u, u, u, u} p := by
  obtain ⟨σ, hσ, hobj⟩ := exists_isLeast_bilocalOptVal p
  rw [h0] at hobj
  have hpre : (fun x y z a b c ↦ (σ (genA x a * genB y b * genC z c)).re) = p :=
    funext fun x ↦ funext fun y ↦ funext fun z ↦ funext fun a ↦ funext fun b ↦ funext fun c ↦
      state_tripleGen_re_eq_of_bilocalObjective_eq_zero hobj x y z a b c
  have hreal := isBilocalReducedRealization_of_factorized_re hσ
  rw [hpre] at hreal
  exact (isBilocalReducedCorrelation_iff p).mpr
    ⟨UniversalBilocalCStar X Y Z A B C, inferInstance, inferInstance, inferInstance,
      aliceSubalgebra, bobSubalgebra, charlieSubalgebra,
      (closure_span_range_aliceWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
        (C := C)).symm ▸ isClosed_closure,
      (closure_span_range_bobWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
        (C := C)).symm ▸ isClosed_closure,
      (closure_span_range_charlieWord (X := X) (Y := Y) (Z := Z) (A := A) (B := B)
        (C := C)).symm ▸ isClosed_closure,
      genA, genB, genC, σ, hreal⟩

/-- **Equation (`eq:bilocal_opt`)**: `bilocalOptVal p = 0` iff `p` lies in the reduced bilocal
model. -/
theorem bilocalOptVal_eq_zero_iff_isBilocalReducedCorrelation [Nonempty A] [Nonempty B]
    [Nonempty C] (p : X → Y → Z → A → B → C → ℝ) :
    bilocalOptVal p = 0 ↔ IsBilocalReducedCorrelation.{u, u, u, u, u, u, u} p :=
  ⟨isBilocalReducedCorrelation_of_bilocalOptVal_eq_zero,
   bilocalOptVal_eq_zero_of_isBilocalReducedCorrelation⟩

/-- **Equation (`eq:bilocal_opt`)**: `bilocalOptVal p = 0` iff `p` lies in the
commuting-observables bilocal model. -/
theorem bilocalOptVal_eq_zero_iff_isBilocalCommutingCorrelation [Nonempty A] [Nonempty B]
    [Nonempty C] (p : X → Y → Z → A → B → C → ℝ) :
    bilocalOptVal p = 0 ↔ IsBilocalCommutingCorrelation.{u, u, u, u, u, u, u} p :=
  (bilocalOptVal_eq_zero_iff_isBilocalReducedCorrelation p).trans
    (isBilocalCommutingCorrelation_iff_reduced p).symm

/-- **Equation (`eq:bilocal_opt`)**: `bilocalOptVal p = 0` iff `p` lies in the mixed bilocal
model. -/
theorem bilocalOptVal_eq_zero_iff_isBilocalMixedCorrelation [Nonempty A] [Nonempty B]
    [Nonempty C] (p : X → Y → Z → A → B → C → ℝ) :
    bilocalOptVal p = 0 ↔ IsBilocalMixedCorrelation.{u, u, u, u, u, u, u} p :=
  (bilocalOptVal_eq_zero_iff_isBilocalReducedCorrelation p).trans
    (isBilocalReducedCorrelation_iff_mixed p)

/-- **Equation (`eq:bilocal_opt`)**: `bilocalOptVal p = 0` iff `p` lies in the Renou–Xu bilocal
model. -/
theorem bilocalOptVal_eq_zero_iff_isBilocalRenouXuCorrelation [Nonempty A] [Nonempty B]
    [Nonempty C] (p : X → Y → Z → A → B → C → ℝ) :
    bilocalOptVal p = 0 ↔ IsBilocalRenouXuCorrelation.{u, u, u, u, u, u, u} p :=
  (bilocalOptVal_eq_zero_iff_isBilocalReducedCorrelation p).trans
    (isBilocalReducedCorrelation_iff_renouXu p)

end EqBilocalOpt

end Papers.arxiv_2212_11299
