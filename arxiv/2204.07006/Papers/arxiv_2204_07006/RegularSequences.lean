module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Brochard, "Independent sequences
   and freeness criteria", arXiv:2204.07006, https://arxiv.org/abs/2204.07006, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.001. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Regular.QuasiRegular.Basic
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Papers.arxiv_2204_07006.Defs

import PaperLib.RingTheory.Regular.QuasiRegular.Matsumura
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.KoszulComplex.Presentation
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.LocalRing.ProjectiveDimension
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Regular.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Regular Sequences and Vasconcelos's Characterization

Relationships between $M$-regular sequences, $M$-independent and strongly $M$-independent
sequences, and projective dimension over Noetherian local rings, formalized in Lean under
standard Lean axioms following Section 2 of Sylvain Brochard, *Independent sequences and freeness
criteria* (`arXiv:2204.07006`).

## Main declarations

* `Papers.arxiv_2204_07006.isIndependentSeq_of_isWeaklyQuasiRegular`,
  `Papers.arxiv_2204_07006.isIndependentSeq_of_isWeaklyRegular`,
  `Papers.arxiv_2204_07006.isStronglyIndependentSeq_of_isRegular`: weakly quasi-regular and
  weakly regular sequences are $M$-independent, and $M$-regular sequences over a Noetherian local
  ring are strongly $M$-independent.
* `Papers.arxiv_2204_07006.isRegular_iff_finite_projectiveDimension_and_isIndependentSeq`,
  `Papers.arxiv_2204_07006.isRegular_iff_projectiveDimension_lt_top_and_isIndependentSeq`,
  `Papers.arxiv_2204_07006.isRegular_iff_isIndependentSeq_of_isRegularLocalRing`: Vasconcelos's
  characterization of regular sequences by finite projective dimension of $J_x$ together with
  $A$-independence, and its specialization to regular local rings.
* `Papers.arxiv_2204_07006.isIndependentSeq_quotient_span_sq`,
  `Papers.arxiv_2204_07006.depth_dvr_mod_sq_eq_zero`,
  `Papers.arxiv_2204_07006.not_isRegular_dvr_mod_sq`,
  `Papers.arxiv_2204_07006.dvr_quotient_span_sq_example`: over a discrete valuation ring $A$ with
  uniformizer $\varpi$ and $M = A / (\varpi^2)$, $(\varpi)$ is $M$-independent whereas
  $\mathrm{depth}_A(M) = 0$ and $(\varpi)$ is not $M$-regular.

## Source correspondence

* Section 2, regular sequences imply strong $M$-independence (`balanced.tex:191`):
  `isIndependentSeq_of_isWeaklyQuasiRegular`, `isIndependentSeq_of_isWeaklyRegular`,
  `isStronglyIndependentSeq_of_isRegular`.
* Proposition 2.5 (, `balanced.tex:197-213`):
  `isRegular_iff_finite_projectiveDimension_and_isIndependentSeq`,
  `isRegular_iff_projectiveDimension_lt_top_and_isIndependentSeq`,
  `isRegular_iff_isIndependentSeq_of_isRegularLocalRing`.
* Example 2.6 (, `balanced.tex:215-218`):
  `isIndependentSeq_quotient_span_sq`, `depth_dvr_mod_sq_eq_zero`, `not_isRegular_dvr_mod_sq`,
  `dvr_quotient_span_sq_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_07006

open CategoryTheory IsLocalRing Pointwise TensorProduct
open scoped Matrix

/-! ### 1. Regular sequences and Vasconcelos's characterization -/

section RegularAndVasconcelos

/-- Every weakly $M$-quasi-regular sequence `List.ofFn x` is $M$-independent. -/
theorem isIndependentSeq_of_isWeaklyQuasiRegular {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {n : ℕ} {x : Fin n → A}
    (hq : RingTheory.Sequence.IsWeaklyQuasiRegular M (List.ofFn x)) :
    IsIndependentSeq M x := by
  classical
  have hofList : Ideal.ofList (List.ofFn x) = Ideal.span (Set.range x) := by
    rw [Ideal.ofList]; congr 1; ext a; simp [List.mem_ofFn]
  let elen : Fin n ≃ Fin (List.ofFn x).length := finCongr (List.length_ofFn).symm
  let emb1 : Fin n ↪ (Fin (List.ofFn x).length →₀ ℕ) :=
    ⟨fun j ↦ Finsupp.single (elen j) 1, fun j₁ j₂ h12 ↦ by
      by_contra hne
      have hval := DFunLike.congr_fun h12 (elen j₁)
      simp only [Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (elen.injective.ne hne)] at hval
      exact one_ne_zero hval⟩
  rw [isIndependentSeq_iff]
  intro m hm i
  let mf : (Fin (List.ofFn x).length →₀ ℕ) →₀ M :=
    (Finsupp.equivFunOnFinite.symm m).embDomain emb1
  have hsupp : ∀ α ∈ mf.support, α.degree = 1 := fun α hα ↦ by
    rw [Finsupp.support_embDomain, Finset.mem_map] at hα; obtain ⟨j, -, rfl⟩ := hα
    exact Finsupp.degree_single (elen j) 1
  have hsum_mf : mf.sum (fun α z ↦ RingTheory.Sequence.evalMonomial (List.ofFn x) α • z) =
      ∑ j, x j • m j := by
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ smul_zero _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change RingTheory.Sequence.evalMonomial (List.ofFn x) (Finsupp.single (elen j) 1) • m j =
      x j • m j
    rw [RingTheory.Sequence.evalMonomial_single, pow_one]; simp [elen]
  have happ : mf (Finsupp.single (elen i) 1) = m i := by change mf (emb1 i) = m i; simp [mf]
  have hmem0 : mf.sum (fun α z ↦ RingTheory.Sequence.evalMonomial (List.ofFn x) α • z) ∈
      (Ideal.ofList (List.ofFn x) ^ (1 + 1)) • (⊤ : Submodule A M) := by
    rw [hsum_mf, hm]; exact zero_mem _
  have hi := (RingTheory.Sequence.isWeaklyQuasiRegular_def.mp hq) 1 mf hsupp hmem0
    (Finsupp.single (elen i) 1) (Finsupp.degree_single (elen i) 1)
  rwa [happ, hofList] at hi

/-- Every weakly $M$-regular sequence `List.ofFn x` over a commutative ring `A` is
$M$-independent. -/
theorem isIndependentSeq_of_isWeaklyRegular {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {n : ℕ} {x : Fin n → A}
    (hreg : RingTheory.Sequence.IsWeaklyRegular M (List.ofFn x)) :
    IsIndependentSeq M x :=
  isIndependentSeq_of_isWeaklyQuasiRegular hreg.isWeaklyQuasiRegular

/-- Every $M$-regular sequence `List.ofFn x` over a Noetherian local ring `A` is strongly
$M$-independent. -/
theorem isStronglyIndependentSeq_of_isRegular {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] {n : ℕ} {x : Fin n → A}
    (hreg : RingTheory.Sequence.IsRegular M (List.ofFn x)) :
    IsStronglyIndependentSeq M x := by
  classical
  have hq := RingTheory.Sequence.isWeaklyQuasiRegular_iff.mp
    hreg.toIsWeaklyRegular.isWeaklyQuasiRegular
  set I := Ideal.span (Set.range x)
  have hofList : Ideal.ofList (List.ofFn x) = I := by
    rw [Ideal.ofList]; congr 1; ext a; simp [List.mem_ofFn]
  rw [isStronglyIndependentSeq_iff, isStronglyIndependentIdeal_iff]
  intro d _
  let idx := {α : Fin (List.ofFn x).length →₀ ℕ // α.degree = d}
  let ecard : Fin (Fintype.card idx) ≃ idx := (Fintype.equivFin idx).symm
  let monTuple : Fin (Fintype.card idx) → A :=
    fun j ↦ RingTheory.Sequence.evalMonomial (List.ofFn x) (ecard j).1
  have hmon_span : Ideal.span (Set.range monTuple) = I ^ d := by
    rw [← hofList, RingTheory.Sequence.ofList_pow_eq_span_evalMonomial]; congr 1; ext a
    simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨ecard j, hj⟩, fun ⟨α, ha⟩ ↦ ⟨ecard.symm α, by
      change RingTheory.Sequence.evalMonomial (List.ofFn x) (ecard (ecard.symm α)).1 = a
      rw [Equiv.apply_symm_apply]; exact ha⟩⟩
  have hrel_I : ∀ m : Fin (Fintype.card idx) → M, ∑ k, monTuple k • m k = 0 →
      ∀ j, m j ∈ I • (⊤ : Submodule A M) := fun m hm j ↦ by
    let mIdx : idx → M := fun α ↦ m (ecard.symm α)
    have hsum : ∑ α : idx, RingTheory.Sequence.evalMonomial (List.ofFn x) α.1 • mIdx α ∈
        (Ideal.ofList (List.ofFn x) ^ (d + 1)) • (⊤ : Submodule A M) := by
      rw [← Equiv.sum_comp ecard fun α : idx ↦
        RingTheory.Sequence.evalMonomial (List.ofFn x) α.1 • mIdx α]
      have heq : (∑ k, RingTheory.Sequence.evalMonomial (List.ofFn x) (ecard k).1 •
          mIdx (ecard k)) = ∑ k, monTuple k • m k := by simp [monTuple, mIdx]
      rw [heq, hm]; exact zero_mem _
    simpa [mIdx, hofList] using hq d mIdx hsum (ecard j)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : M, m₀ ∉ I • (⊤ : Submodule A M) := by
    by_contra! hall
    exact hreg.top_ne_smul (hofList ▸ (top_le_iff.mp fun z _ ↦ hall z).symm)
  have hmon_min : (I ^ d).spanFinrank = Fintype.card idx :=
    hmon_span ▸ spanFinrank_eq_of_notMem_maximalIdeal_smul hm₀ fun _ hc j ↦ hrel_I _ hc j
  rw [relationSubmodule_eq_of_span_eq M hmon_span hmon_min, relationSubmoduleOfSeq_le_iff]
  exact hrel_I

private theorem isWeaklyRegular_of_ker_le_koszulRelations {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {n : ℕ} {x : Fin n → A}
    (hxm : ∀ i, x i ∈ maximalIdeal A)
    (hker : LinearMap.ker (Fintype.linearCombination A x) ≤
      TauCeti.koszulRelations (Fintype.linearCombination A x)) :
    RingTheory.Sequence.IsWeaklyRegular A (List.ofFn x) := by
  induction n with
  | zero => exact RingTheory.Sequence.IsWeaklyRegular.nil A A
  | succ m ih =>
    set x' : Fin m → A := fun i ↦ x i.castSucc
    set a : A := x (Fin.last m)
    set φ := Fintype.linearCombination A x'
    set ψ := Fintype.linearCombination A x
    have hψ_eq : ∀ w : Fin (m + 1) → A,
        ψ w = φ (fun i ↦ w i.castSucc) + w (Fin.last m) * a := fun w ↦ by
      simp only [ψ, φ, Fintype.linearCombination_apply, Fin.sum_univ_castSucc, x', a, smul_eq_mul]
    have hrel : ∀ w ∈ TauCeti.koszulRelations ψ, ∃ v : Fin m → A,
        (fun i ↦ w i.castSucc) - a • v ∈ TauCeti.koszulRelations φ ∧
          w (Fin.last m) = -φ v := by
      intro w hw; rw [TauCeti.koszulRelations_eq_span] at hw
      have hz0 : (fun i : Fin m ↦ (0 : Fin (m + 1) → A) i.castSucc) - a • (0 : Fin m → A) ∈
          TauCeti.koszulRelations φ := by
        convert (TauCeti.koszulRelations φ).zero_mem; ext; simp
      refine Submodule.span_induction ?_ ⟨0, hz0, by simp⟩ ?_ ?_ hw
      · rintro _ ⟨p, q, rfl⟩
        let u₁ : Fin m → A := fun i ↦ p i.castSucc
        let u₂ : Fin m → A := fun i ↦ q i.castSucc
        refine ⟨p (Fin.last m) • u₂ - q (Fin.last m) • u₁, ?_, ?_⟩
        · convert TauCeti.smul_sub_smul_mem_koszulRelations φ u₁ u₂ using 1
          ext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hψ_eq p, hψ_eq q, u₁, u₂]
          ring
        · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hψ_eq p, hψ_eq q, map_sub,
            map_smul]
          ring
      · rintro _ _ _ _ ⟨v₁, hv₁, hl₁⟩ ⟨v₂, hv₂, hl₂⟩
        refine ⟨v₁ + v₂, ?_, by simp [hl₁, hl₂]; abel⟩
        convert add_mem hv₁ hv₂ using 1; ext i; simp; ring
      · rintro c _ _ ⟨v, hv, hl⟩
        refine ⟨c • v, ?_, by simp [hl]⟩
        convert Submodule.smul_mem _ c hv using 1; ext i; simp [smul_eq_mul]; ring
    have hker_φ : LinearMap.ker φ ≤ TauCeti.koszulRelations φ := by
      set K := LinearMap.ker φ
      set R₀ : Submodule A K := (TauCeti.koszulRelations φ).comap K.subtype
      suffices htop : (⊤ : Submodule A K) ≤ R₀ from
        fun u hu ↦ htop (Submodule.mem_top (x := ⟨u, hu⟩))
      have haJ : Ideal.span {a} ≤ Ring.jacobson A :=
        ((Ideal.span_singleton_le_iff_mem _).mpr (hxm (Fin.last m))).trans
          (ringJacobson_eq_maximalIdeal A).ge
      refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top haJ fun ⟨u, hu⟩ _ ↦ ?_
      have hsnoc : Fin.snoc u 0 ∈ LinearMap.ker ψ := by
        rw [LinearMap.mem_ker, hψ_eq]
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using LinearMap.mem_ker.mp hu
      obtain ⟨v, hv_rel, hv_φ⟩ := hrel _ (hker hsnoc)
      have hvK : v ∈ K := LinearMap.mem_ker.mpr (neg_eq_zero.mp (by simpa using hv_φ.symm))
      have hsubK : u - a • v ∈ K := sub_mem hu (K.smul_mem a hvK)
      have heq : (⟨u, hu⟩ : K) = ⟨u - a • v, hsubK⟩ + a • ⟨v, hvK⟩ := by ext; simp
      rw [heq]
      exact Submodule.mem_sup.mpr ⟨_, by simpa [R₀, Fin.snoc_castSucc] using hv_rel,
        _, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) Submodule.mem_top, rfl⟩
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨ih (fun i ↦ hxm i.castSucc) hker_φ, ?_⟩
    have hrange : (Ideal.ofList (List.ofFn x') • ⊤ : Submodule A A) = LinearMap.range φ := by
      rw [Fintype.range_linearCombination, smul_eq_mul, Ideal.mul_top, Ideal.ofList]
      congr 1; ext r; simp [List.mem_ofFn]
    rw [hrange, isSMulRegular_quotient_iff_mem_of_smul_mem]
    rintro r ⟨u, hu⟩
    have hsnoc : Fin.snoc u (-r) ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker, hψ_eq]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hu, smul_eq_mul]
      ring
    obtain ⟨v, -, hv_φ⟩ := hrel _ (hker hsnoc)
    rw [Fin.snoc_last, neg_inj] at hv_φ
    exact ⟨v, hv_φ.symm⟩

private theorem isRegular_of_vecMul_isUnit_det {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {n : ℕ} {x : Fin n → A} (hxm : ∀ i, x i ∈ maximalIdeal A)
    {V : Matrix (Fin n) (Fin n) A} (hV : IsUnit V.det)
    (hreg : RingTheory.Sequence.IsRegular A (List.ofFn (x ᵥ* V))) :
    RingTheory.Sequence.IsRegular A (List.ofFn x) := by
  have hexV := (TauCeti.koszulComplex.exactAt_succ_iff _ 0).mp
    (TauCeti.koszulComplex.exactAt_of_isWeaklyRegular (x ᵥ* V) hreg.toIsWeaklyRegular 0)
  have hhg : Matrix.mulVecLin V ∘ₗ Matrix.mulVecLin V⁻¹ = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv V hV, Matrix.mulVecLin_one]
  have hψ : Fintype.linearCombination A x ∘ₗ Matrix.mulVecLin V =
      Fintype.linearCombination A (x ᵥ* V) := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, Matrix.vecMul, dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hex := TauCeti.exact_koszulDifferential_of_retract (Matrix.mulVecLin V⁻¹)
    (Matrix.mulVecLin V) hhg hψ 0 hexV
  have hker : LinearMap.ker (Fintype.linearCombination A x) ≤
      TauCeti.koszulRelations (Fintype.linearCombination A x) := fun u hu ↦ by
    have hd0 : TauCeti.koszulDifferential (Fintype.linearCombination A x) 0
        ((exteriorPower.oneEquiv A (Fin n → A)).symm u) = 0 :=
      (exteriorPower.zeroEquiv A (Fin n → A)).injective
        (by simpa using LinearMap.mem_ker.mp hu)
    obtain ⟨z, hz⟩ := (hex _).mp hd0
    rw [TauCeti.koszulRelations_def]
    exact ⟨z, by simpa using congrArg (exteriorPower.oneEquiv A (Fin n → A)) hz⟩
  exact RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A
    (fun r hr ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact hxm i)
    (isWeaklyRegular_of_ker_le_koszulRelations hxm hker)

private theorem not_le_of_mem_associatedPrimes_of_pd {A : Type*} [CommRing A]
    [IsNoetherianRing A] {m k : ℕ} {x : Fin (m + 1) → A} (hindep : IsIndependentSeq A x)
    [HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ Ideal.span (Set.range x))) k]
    {p : Ideal A} (hp : p ∈ associatedPrimes A A) :
    ¬ (Ideal.span (Set.range x) ≤ p) := by
  set I := Ideal.span (Set.range x)
  intro hpI
  have _ : p.IsPrime := hp.isPrime
  have _ : IsLocalizedModule p.primeCompl (Algebra.linearMap A (Localization.AtPrime p)) :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  have hmR : maximalIdeal (Localization.AtPrime p) ∈
      associatedPrimes (Localization.AtPrime p) (Localization.AtPrime p) :=
    Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      p.primeCompl (Algebra.linearMap A (Localization.AtPrime p)) _
      (by simpa [Localization.AtPrime.under_maximalIdeal] using hp)
  have _ : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  let Q := ModuleCat.of A (A ⧸ I)
  let Qp := Q.localizedModule p.primeCompl
  have _ : HasProjectiveDimensionLE Qp k :=
    ModuleCat.localizedModule_hasProjectiveDimensionLE k p.primeCompl Q
  let fQ := Q.localizedModuleMkLinearMap p.primeCompl
  have _ : IsLocalizedModule p.primeCompl fQ := ModuleCat.localizedModule_isLocalizedModule Q _
  let v₀ : Qp := fQ (Ideal.Quotient.mk I 1)
  have _ : Module.Finite (Localization.AtPrime p) Qp :=
    Module.Finite.of_surjective
      (LinearMap.toSpanSingleton (Localization.AtPrime p) Qp v₀) fun u ↦ by
      obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalizedModule.mk'_surjective p.primeCompl fQ u
      rw [Function.uncurry_apply_pair] at hqs
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨IsLocalization.mk' (Localization.AtPrime p) a s, ?_⟩
      obtain ⟨us, hus⟩ := IsLocalization.map_units (Localization.AtPrime p) s
      apply MulAction.injective us
      change (us : Localization.AtPrime p) • _ = (us : Localization.AtPrime p) • u
      rw [LinearMap.toSpanSingleton_apply, smul_smul, hus, IsLocalization.mk'_spec',
        algebraMap_smul, ← map_smul,
        show a • (Ideal.Quotient.mk I 1 : A ⧸ I) = Ideal.Quotient.mk I a by
          change Ideal.Quotient.mk I a * Ideal.Quotient.mk I 1 = _; rw [map_one, mul_one],
        ← hqs, show (algebraMap A (Localization.AtPrime p)) s.1 •
          IsLocalizedModule.mk' fQ (Ideal.Quotient.mk I a) s =
          fQ (Ideal.Quotient.mk I a) by
          rw [algebraMap_smul]; exact IsLocalizedModule.mk'_cancel' fQ _ s]
  have _ : Module.Free (Localization.AtPrime p) Qp :=
    Module.free_of_hasProjectiveDimensionLE_of_maximalIdeal_mem_associatedPrimes hmR k Qp
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl fQ).mp h0
    have hs1 : Ideal.Quotient.mk I s.1 = 0 := by
      change s • (Ideal.Quotient.mk I 1 : A ⧸ I) = 0 at hs
      simpa [Submonoid.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using hs
    exact s.2 (hpI ((Ideal.Quotient.eq_zero_iff_mem).mp hs1))
  let b := Module.Free.chooseBasis (Localization.AtPrime p) Qp
  have hne_idx : Nonempty (Module.Free.ChooseBasisIndex (Localization.AtPrime p) Qp) := by
    by_contra! hempty; exact hv₀ (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨i₀⟩ := hne_idx
  let r₀ : Localization.AtPrime p := algebraMap A (Localization.AtPrime p) (x 0)
  have hann : r₀ • b i₀ = 0 := by
    obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalizedModule.mk'_surjective p.primeCompl fQ (b i₀)
    rw [Function.uncurry_apply_pair] at hqs
    have hmul : algebraMap A (Localization.AtPrime p) s.1 • (r₀ • b i₀) = 0 := by
      rw [← hqs, smul_comm, algebraMap_smul (Localization.AtPrime p) s.1,
        show (s.1 : A) • IsLocalizedModule.mk' fQ q s = fQ q from
          IsLocalizedModule.mk'_cancel' fQ q s,
        show r₀ • fQ q = x 0 • fQ q from algebraMap_smul _ _ _, ← map_smul,
        show x 0 • q = 0 by
          change Ideal.Quotient.mk I (x 0) * q = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (s := Set.range x) ⟨0, rfl⟩), zero_mul],
        map_zero]
    obtain ⟨us, hus⟩ := IsLocalization.map_units (Localization.AtPrime p) s
    apply MulAction.injective us
    change (us : Localization.AtPrime p) • (r₀ • b i₀) = (us : Localization.AtPrime p) • 0
    rw [smul_zero, hus]; exact hmul
  have hr₀ : r₀ = 0 := by
    simpa [LinearEquiv.map_smul, Module.Basis.repr_self] using
      congrArg (fun w ↦ b.repr w i₀) hann
  obtain ⟨s, hs⟩ :=
    (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) (x 0)).mp hr₀
  have hrel : ∑ i, x i • (Pi.single 0 s.1 : Fin (m + 1) → A) i = 0 := by
    rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]) (by simp)]
    simp only [Pi.single_eq_same, smul_eq_mul]; linear_combination hs
  exact s.2 (hpI (by simpa [I, Ideal.smul_eq_mul, Ideal.mul_top] using
    isIndependentSeq_iff.mp hindep _ hrel 0))

private theorem exists_mem_notMem_smul_mem_nonZeroDivisors {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {I : Ideal A} (hIM : I ≤ maximalIdeal A)
    (hI_ne_bot : I ≠ ⊥) (hass : ∀ p ∈ associatedPrimes A A, ¬ (I ≤ p)) :
    ∃ y ∈ I, y ∉ maximalIdeal A • I ∧ y ∈ nonZeroDivisors A := by
  classical
  obtain ⟨z, hzI, hz_reg⟩ := (I.exists_mem_isSMulRegular_iff (M := A)).mpr hass
  have hz_notMem : ∀ p ∈ associatedPrimes A A, z ∉ p := fun p hp hzp ↦ by
    have hmem : z ∈ ⋃ q ∈ associatedPrimes A A, (q : Set A) := Set.mem_biUnion hp hzp
    rw [biUnion_associatedPrimes_eq_compl_regular A A] at hmem; exact hmem hz_reg
  have hz_nzd : z ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_right.mpr fun a ha ↦
    hz_reg (by simpa [smul_eq_mul, mul_comm] using ha)
  by_cases hz_smul : z ∉ maximalIdeal A • I
  · exact ⟨z, hzI, hz_smul, hz_nzd⟩
  rw [not_not] at hz_smul
  obtain ⟨w, hwI, hw_not⟩ : ∃ w ∈ I, w ∉ maximalIdeal A • I := by
    by_contra! hall
    exact hI_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A) I
      I.fg_of_isNoetherianRing hall (ringJacobson_eq_maximalIdeal A).ge)
  set S : Set (Ideal A) :=
    {p ∈ associatedPrimes A A | ∀ q ∈ associatedPrimes A A, p ≤ q → p = q}
  have hS_fin : S.Finite := (associatedPrimes.finite A A).subset fun _ hp ↦ hp.1
  have hmax_le : ∀ q ∈ associatedPrimes A A, ∃ p ∈ S, q ≤ p := fun q hq ↦ by
    have hfin_ge : {p ∈ associatedPrimes A A | q ≤ p}.Finite :=
      (associatedPrimes.finite A A).subset fun _ hp ↦ hp.1
    obtain ⟨p, hpm⟩ := hfin_ge.exists_maximal ⟨q, hq, le_rfl⟩
    exact ⟨p, ⟨hpm.prop.1, fun q' hq' hpq' ↦
      (hpm.eq_of_ge ⟨hq', hpm.prop.2.trans hpq'⟩ hpq').symm⟩, hpm.prop.2⟩
  set S₁ : Set (Ideal A) := {p ∈ S | w ∈ p}
  have hS₁_fin : S₁.Finite := hS_fin.subset fun _ h ↦ h.1
  obtain ⟨F₂, hF₂⟩ :=
    (hS_fin.subset (fun _ h ↦ h.1 : {p ∈ S | w ∉ p} ⊆ S)).exists_finset_coe
  set K : Ideal A := maximalIdeal A * ∏ q ∈ F₂, q
  have hprod_prime : ∀ (F : Finset (Ideal A)) {p : Ideal A}, p.IsPrime →
      ∏ q ∈ F, q ≤ p → ∃ q ∈ F, q ≤ p := by
    intro F; induction F using Finset.induction_on with
    | empty =>
      intro p hp hle; rw [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at hle
      exact absurd hle hp.ne_top
    | insert q₀ T hq₀ ihT =>
      intro p hp hle; rw [Finset.prod_insert hq₀] at hle
      exact (hp.mul_le.mp hle).elim (fun h ↦ ⟨q₀, Finset.mem_insert_self _ _, h⟩)
        fun h ↦ let ⟨q, hqT, hqp⟩ := ihT hp h; ⟨q, Finset.mem_insert_of_mem hqT, hqp⟩
  have hK_not_le : ∀ p ∈ S₁, ¬ (K ≤ p) := fun p hp hKp ↦ by
    rcases hp.1.1.isPrime.mul_le.mp hKp with hm_le | hprod_le
    · exact hass p hp.1.1 (hIM.trans hm_le)
    · obtain ⟨q, hqF₂, hqp⟩ := hprod_prime F₂ hp.1.1.isPrime hprod_le
      have hqS₂ : q ∈ {p' ∈ S | w ∉ p'} := hF₂ ▸ Finset.mem_coe.mpr hqF₂
      exact hqS₂.2 (hqS₂.1.2 p hp.1.1 hqp ▸ hp.2)
  obtain ⟨r, hrK, hr_not⟩ : ∃ r ∈ K, ∀ p ∈ S₁, r ∉ p := by
    by_contra! hall
    obtain ⟨p, hp, hKp⟩ := (Ideal.subset_union_prime_finite (R := A) (s := S₁) hS₁_fin
      (f := fun q : Ideal A ↦ q) (⊥ : Ideal A) (⊥ : Ideal A)
      (fun q hq _ _ ↦ hq.1.1.isPrime) (I := K)).mp fun r hr ↦
      let ⟨p, hp, hrp⟩ := hall r hr; Set.mem_biUnion hp hrp
    exact hK_not_le p hp hKp
  refine ⟨w + r * z, add_mem hwI (I.mul_mem_left r hzI), fun hmem ↦ hw_not ?_, ?_⟩
  · have hrz : r * z ∈ maximalIdeal A • I := by
      rw [Ideal.smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mul_le_left hrK) hzI
    simpa using sub_mem hmem hrz
  · have hnot_u : w + r * z ∉ ⋃ q ∈ associatedPrimes A A, (q : Set A) := by
      rw [Set.mem_iUnion₂]; rintro ⟨q, hq, hyq⟩
      obtain ⟨p, hpS, hqp⟩ := hmax_le q hq
      have hyp : w + r * z ∈ p := hqp hyq
      by_cases hwp : w ∈ p
      · rcases hpS.1.isPrime.mem_or_mem
            (by simpa using sub_mem hyp hwp : r * z ∈ p) with hrp | hzp
        · exact hr_not p ⟨hpS, hwp⟩ hrp
        · exact hz_notMem p hpS.1 hzp
      · have hpF₂ : p ∈ F₂ := Finset.mem_coe.mp (hF₂.symm ▸ ⟨hpS, hwp⟩)
        obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem (fun q' : Ideal A ↦ q') hpF₂
        have hr_prod : r ∈ ∏ q' ∈ F₂, q' := Ideal.mul_le_right hrK
        rw [hu] at hr_prod
        have hrp : r ∈ p := Ideal.mul_le_left hr_prod
        exact hwp (by simpa using sub_mem hyp (p.mul_mem_right z hrp))
    rwa [biUnion_associatedPrimes_eq_compl_nonZeroDivisors, Set.notMem_compl_iff] at hnot_u

/-- Vasconcelos's characterization of regular sequences over a Noetherian local ring `A`: for
any sequence `x : Fin n → A` in `maximalIdeal A`, `List.ofFn x` is `A`-regular if and only if
the ideal `J_x = Ideal.span (Set.range x)` has finite projective dimension over `A` and `x` is
$A$-independent. -/
theorem isRegular_iff_finite_projectiveDimension_and_isIndependentSeq {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {n : ℕ} {x : Fin n → A}
    (hxm : ∀ i, x i ∈ maximalIdeal A) :
    RingTheory.Sequence.IsRegular A (List.ofFn x) ↔
      projectiveDimension (ModuleCat.of A (Ideal.span (Set.range x))) ≠ ⊤ ∧
        IsIndependentSeq A x := by
  set I := Ideal.span (Set.range x)
  have hIM : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
  constructor
  · intro hreg
    refine ⟨?_, isIndependentSeq_of_isWeaklyRegular hreg.toIsWeaklyRegular⟩
    have hpd_quot : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) n := by
      clear hIM; induction n generalizing A with
      | zero =>
        have hI0 : I = ⊥ := by simp [I]
        let e : (A ⧸ I) ≃ₗ[A] A :=
          (Submodule.quotEquivOfEq (I : Submodule A A) (⊥ : Submodule A A) hI0).trans
            (Submodule.quotEquivOfEqBot ⊥ rfl)
        have : HasProjectiveDimensionLE (ModuleCat.of A A) 0 :=
          projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
        exact hasProjectiveDimensionLT_of_iso e.symm.toModuleIso 1
      | succ m ih =>
        rw [List.ofFn_succ, RingTheory.Sequence.isRegular_cons_iff'] at hreg
        obtain ⟨hx0_reg, htail_reg⟩ := hreg
        have hx0_nzd : x 0 ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_right.mpr fun a ha ↦
          hx0_reg (by simpa [smul_eq_mul, mul_comm] using ha)
        set B := A ⧸ Ideal.span {x 0}
        have _ : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
          (maximalIdeal.isMaximal A).ne_top
            (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr (hxm 0)))
        let _ : IsLocalRing B := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
        let _ : IsNoetherianRing B := Ideal.Quotient.isNoetherianRing _
        let y : Fin m → B := fun j ↦ Ideal.Quotient.mk (Ideal.span {x 0}) (x j.succ)
        have hy_m : ∀ j, y j ∈ maximalIdeal B := fun j ↦ by
          rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {x 0}))
            Ideal.Quotient.mk_surjective]
          exact Ideal.mem_map_of_mem _ (hxm j.succ)
        let eQuot : QuotSMulTop (x 0) A ≃ₗ[B] B :=
          (Submodule.quotEquivOfEq _ _ (by
            rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
              Ideal.mul_top])).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
        have htail_B : RingTheory.Sequence.IsRegular B (List.ofFn y) := by
          rw [show List.ofFn y = (List.ofFn fun j : Fin m ↦ x j.succ).map
            (Ideal.Quotient.mk (Ideal.span {x 0})) by simp [y, List.ofFn_eq_map]]
          exact (eQuot.isRegular_congr _).mp htail_reg
        have _ : HasProjectiveDimensionLE (ModuleCat.of B (B ⧸ Ideal.span (Set.range y))) m :=
          ih hy_m htail_B
        have hI_split :
            I = Ideal.span {x 0} ⊔ Ideal.span (Set.range fun j : Fin m ↦ x j.succ) := by
          change Ideal.span (Set.range x) = _
          rw [show Set.range x = {x 0} ∪ Set.range (fun j : Fin m ↦ x j.succ) by
            ext a; simp [Fin.exists_fin_succ, eq_comm], Ideal.span_union]
        have hmap_y : Ideal.span (Set.range y) =
            (Ideal.span (Set.range fun j : Fin m ↦ x j.succ)).map
              (Ideal.Quotient.mk (Ideal.span {x 0})) := by
          rw [Ideal.map_span, ← Set.range_comp]; rfl
        let eRing : (B ⧸ Ideal.span (Set.range y)) ≃+* (A ⧸ I) :=
          (Ideal.quotEquivOfEq hmap_y).trans
            ((DoubleQuot.quotQuotEquivQuotSup (Ideal.span {x 0}) _).trans
              (Ideal.quotEquivOfEq hI_split.symm))
        let eModA : (B ⧸ Ideal.span (Set.range y)) ≃ₗ[A] (A ⧸ I) :=
          { eRing with
            map_smul' := fun a q ↦ by
              obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
              rfl }
        have _ :
            HasProjectiveDimensionLE (ModuleCat.of A (B ⧸ Ideal.span (Set.range y))) (m + 1) :=
          ModuleCat.hasProjectiveDimensionLE_of_isScalarTower_quotient hx0_nzd m _
        exact hasProjectiveDimensionLT_of_iso eModA.toModuleIso (m + 2)
    have hpd_I : HasProjectiveDimensionLE (ModuleCat.of A I) n := by
      have h1 : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) (n + 1) :=
        hasProjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega)
      have _ := (LinearMap.hasProjectiveDimensionLE_succ_iff_ker (f := I.mkQ)
        I.mkQ_surjective n).mp h1
      exact hasProjectiveDimensionLT_of_iso (LinearEquiv.ofEq _ _ I.ker_mkQ).toModuleIso (n + 1)
    intro htop
    have hle := (projectiveDimension_le_iff _ n).mpr hpd_I
    rw [htop, ← WithBot.coe_natCast] at hle
    exact ENat.natCast_ne_top n (WithBot.coe_eq_top.mp (top_le_iff.mp hle))
  · rintro ⟨hpd_ne_top, hindep⟩
    clear hIM; induction n generalizing A with
    | zero =>
      exact ⟨RingTheory.Sequence.IsWeaklyRegular.nil A A, by simp [Ideal.ofList]⟩
    | succ m ih =>
      have hIM : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
      obtain ⟨k, hk_pd⟩ : ∃ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of A I) k :=
        (projectiveDimension_ne_top_iff _).mp hpd_ne_top
      have _ : HasProjectiveDimensionLE (ModuleCat.of A I) k := hk_pd
      have _ : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ I)) (k + 1) := by
        have _ : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker I.mkQ)) k :=
          hasProjectiveDimensionLT_of_iso
            (LinearEquiv.ofEq _ _ I.ker_mkQ).symm.toModuleIso (k + 1)
        exact (LinearMap.hasProjectiveDimensionLE_succ_iff_ker (f := I.mkQ)
          I.mkQ_surjective k).mpr inferInstance
      have hn_min : I.spanFinrank = m + 1 := spanFinrank_eq_of_isIndependentSeq hxm hindep
      have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
        have := hbot ▸ hn_min; rw [Submodule.spanFinrank_bot] at this; omega
      obtain ⟨y, hyI, hy_not_smul, hy_nzd⟩ := exists_mem_notMem_smul_mem_nonZeroDivisors hIM
        hI_ne_bot fun p hp ↦ not_le_of_mem_associatedPrimes_of_pd (k := k + 1) hindep hp
      obtain ⟨c, hc_eq⟩ : y ∈ LinearMap.range (Fintype.linearCombination A x) := by
        rwa [Fintype.range_linearCombination]
      obtain ⟨i₀, u, hu⟩ : ∃ i₀ : Fin (m + 1), IsUnit (c i₀) := by
        by_contra! hnot; refine hy_not_smul (hc_eq ▸ ?_); rw [Fintype.linearCombination_apply]
        exact sum_mem fun i _ ↦ Submodule.smul_mem_smul
          (by by_contra hm; exact hnot i (notMem_maximalIdeal.mp hm))
          (Ideal.subset_span ⟨i, rfl⟩)
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let y_seq : Fin (m + 1) → A := Fin.cons y (fun j : Fin m ↦ x (σ j.succ))
      have hy_span : Ideal.span (Set.range y_seq) = I := by
        refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦
          Fin.cases hyI (fun j ↦ Ideal.subset_span ⟨σ j.succ, rfl⟩) j))
          (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ ?_))
        rcases eq_or_ne (σ j) 0 with hσ0 | hσ_ne
        · have hji₀ : j = i₀ := by
            rw [← Equiv.swap_apply_self 0 i₀ j, hσ0, Equiv.swap_apply_left]
          have hsum_σ : y = c i₀ * x i₀ + ∑ j' : Fin m, c (σ j'.succ) * y_seq j'.succ := by
            rw [← hc_eq, Fintype.linearCombination_apply,
              ← Equiv.sum_comp σ (fun i ↦ c i • x i), Fin.sum_univ_succ]
            simp [σ, y_seq, smul_eq_mul]
          have hcx : c i₀ * x i₀ = y - ∑ j' : Fin m, c (σ j'.succ) * y_seq j'.succ :=
            eq_sub_of_add_eq hsum_σ.symm
          have hx_i₀ : x i₀ = ↑u⁻¹ * (y - ∑ j' : Fin m, c (σ j'.succ) * y_seq j'.succ) := by
            calc x i₀ = ↑u⁻¹ * ((u : A) * x i₀) := by simp
              _ = ↑u⁻¹ * (y - ∑ j' : Fin m, c (σ j'.succ) * y_seq j'.succ) := by rw [hu, hcx]
          rw [hji₀, hx_i₀]
          exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨0, rfl⟩)
            (sum_mem fun j' _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j'.succ, rfl⟩)))
        · obtain ⟨j', hj'⟩ := Fin.eq_succ_of_ne_zero hσ_ne
          have hj_eq : x j = y_seq j'.succ := by
            change x j = x (σ j'.succ); rw [← hj', Equiv.swap_apply_self]
          rw [hj_eq]; exact Ideal.subset_span ⟨j'.succ, rfl⟩
      obtain ⟨V, hV, hVy⟩ := exists_isUnit_det_vecMul_eq_of_minimal_span rfl hy_span hn_min
      have hy_indep : IsIndependentSeq A y_seq :=
        hVy ▸ (isIndependentSeq_vecMul_of_isUnit_det x V hV).mpr hindep
      set B := A ⧸ Ideal.span {y}
      set q : A →+* B := Ideal.Quotient.mk (Ideal.span {y})
      have _ : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
        (maximalIdeal.isMaximal A).ne_top
          (top_le_iff.mp (htop ▸ (Ideal.span_singleton_le_iff_mem _).mpr (hIM hyI)))
      let _ : IsLocalRing B := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
      let _ : IsNoetherianRing B := Ideal.Quotient.isNoetherianRing _
      let ybar : Fin m → B := fun j ↦ q (y_seq j.succ)
      have hybar_m : ∀ j, ybar j ∈ maximalIdeal B := fun j ↦
        map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective ▸
          Ideal.mem_map_of_mem q (hIM (hy_span ▸ Ideal.subset_span ⟨j.succ, rfl⟩))
      have hybar_indep : IsIndependentSeq B ybar := by
        let e1m : Fin (1 + m) ≃ Fin (m + 1) := finCongr (Nat.add_comm 1 m)
        have happ : Fin.append (fun _ : Fin 1 ↦ y) (fun j : Fin m ↦ y_seq j.succ) =
            y_seq ∘ e1m := by
          ext j; refine Fin.addCases (fun i ↦ by fin_cases i; rfl) (fun j' ↦ ?_) j
          have he : e1m (Fin.natAdd 1 j') = j'.succ := Fin.ext (Nat.add_comm 1 j'.1)
          simp [Fin.append_right, he]
        have htail_quot := ((isIndependentSeq_append_iff (fun _ : Fin 1 ↦ y)
          (fun j : Fin m ↦ y_seq j.succ)).mp
            (happ ▸ (isIndependentSeq_comp_equiv_iff e1m y_seq).mpr hy_indep)).2
        have hsp1 : Ideal.span (Set.range fun _ : Fin 1 ↦ y) • (⊤ : Submodule A A) =
            Ideal.span {y} := by rw [Set.range_const, Ideal.smul_eq_mul, Ideal.mul_top]
        exact (isIndependentSeq_algebraMap_comp_iff (A := A) (B := B) B _).mp
          ((isIndependentSeq_congr (Submodule.quotEquivOfEq _ _ hsp1) _).mp htail_quot)
      set JB := Ideal.span (Set.range ybar)
      have hJB_map : JB = I.map q := by
        have hr : Set.range y_seq = {y} ∪ Set.range (fun j : Fin m ↦ y_seq j.succ) := by
          ext a; constructor
          · rintro ⟨j, rfl⟩; exact Fin.cases (Or.inl rfl) (fun j' ↦ Or.inr ⟨j', rfl⟩) j
          · rintro (rfl | ⟨j', rfl⟩); exacts [⟨0, rfl⟩, ⟨j'.succ, rfl⟩]
        rw [← hy_span, hr, Ideal.span_union, Ideal.map_sup, Ideal.map_span,
          Set.image_singleton,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self y),
          Ideal.span_singleton_zero, bot_sup_eq, Ideal.map_span, ← Set.range_comp]; rfl
      have hy_reg_A : IsSMulRegular A y := fun a₁ a₂ h ↦ sub_eq_zero.mp
        ((mem_nonZeroDivisors_iff.mp hy_nzd).1 (a₁ - a₂)
          (by simpa [sub_mul, smul_eq_mul, mul_comm y] using sub_eq_zero.mpr h))
      have _ : HasProjectiveDimensionLE
          (ModuleCat.of B (I ⧸ Ideal.span {y} • (⊤ : Submodule A I))) k :=
        ModuleCat.hasProjectiveDimensionLE_quotient_smul_top hy_nzd k (ModuleCat.of A I)
          (hy_reg_A.of_injective I.subtype I.injective_subtype)
      have hJB_pd : HasProjectiveDimensionLE (ModuleCat.of B JB) k := by
        let w : Fin (m + 1) → I := fun i ↦ ⟨y_seq i, hy_span ▸ Ideal.subset_span ⟨i, rfl⟩⟩
        let bCot := cotangentBasisOfIndependentSeq hy_span hy_indep
        set QI := I ⧸ Ideal.span {y} • (⊤ : Submodule A I)
        let πA : I →ₗ[A] JB :=
          { toFun := fun u ↦ ⟨q u.1, hJB_map ▸ Ideal.mem_map_of_mem q u.2⟩
            map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add q u₁.1 u₂.1)
            map_smul' := fun a u ↦ Subtype.ext (map_mul q a u.1) }
        have hker_πA : Ideal.span {y} • (⊤ : Submodule A I) ≤ LinearMap.ker πA := by
          rw [Submodule.smul_le]; intro r hr u _; rw [LinearMap.mem_ker]; ext
          change q (r * u.1) = 0
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
        let πB : QI →ₗ[B] JB :=
          (Submodule.liftQ _ πA hker_πA).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
        have hπB_surj : Function.Surjective πB := fun ⟨b, hb⟩ ↦ by
          rw [hJB_map] at hb
          obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective q
            Ideal.Quotient.mk_surjective).mp hb
          exact ⟨Submodule.Quotient.mk ⟨a, ha⟩, rfl⟩
        let ρ₀ : I →ₗ[A] (A ⧸ I) := (bCot.coord 0).restrictScalars A ∘ₗ I.toCotangent
        have hker_ρ₀ : Ideal.span {y} • (⊤ : Submodule A I) ≤ LinearMap.ker ρ₀ := by
          rw [Submodule.smul_le]; intro r hr u _
          have hrI : r ∈ I := (Ideal.span_singleton_le_iff_mem _).mpr hyI hr
          have hru0 : I.toCotangent (r • u) = 0 := (I.toCotangent_eq_zero _).mpr (by
            rw [pow_two]; exact Ideal.mul_mem_mul hrI u.2)
          change (bCot.coord 0) (I.toCotangent (r • u)) = 0
          rw [hru0, map_zero]
        let ιA : (A ⧸ I) →ₗ[A] QI := Submodule.liftQ I
          ((Ideal.span {y} • (⊤ : Submodule A I)).mkQ ∘ₗ
            LinearMap.toSpanSingleton A I (w 0))
          fun a ha ↦ by
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero, LinearMap.toSpanSingleton_apply]
            have heq : a • w 0 = y • (⟨a, ha⟩ : I) :=
              Subtype.ext (by simp [w, y_seq, mul_comm])
            rw [heq]; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self y)
              Submodule.mem_top
        let projB : QI →ₗ[B] QI :=
          (ιA ∘ₗ Submodule.liftQ _ ρ₀ hker_ρ₀).extendScalarsOfSurjective
            Ideal.Quotient.mk_surjective
        let endB : QI →ₗ[B] QI := LinearMap.id - projB
        have hρ₀_w0 : ρ₀ (w 0) = 1 := by
          change bCot.coord 0 (I.toCotangent (w 0)) = 1
          have hw0 : I.toCotangent (w 0) = bCot 0 :=
            (cotangentBasisOfIndependentSeq_apply hy_span hy_indep 0).symm
          rw [hw0, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
        have hker_le : LinearMap.ker πB ≤ LinearMap.ker endB := fun z hz ↦ by
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
            (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hz)))
          rw [LinearMap.mem_ker, show u = c • w 0 from Subtype.ext hc.symm]
          change Submodule.Quotient.mk (c • w 0) -
            (ιA (Submodule.liftQ _ ρ₀ hker_ρ₀ (Submodule.Quotient.mk (c • w 0)))) = 0
          have hqmk : (Ideal.span {y} • (⊤ : Submodule A I)).liftQ ρ₀ hker_ρ₀
              (Submodule.Quotient.mk (c • w 0)) = Ideal.Quotient.mk I c := by
            rw [Submodule.liftQ_apply, map_smul, hρ₀_w0, Algebra.smul_def, mul_one,
              Ideal.Quotient.algebraMap_eq]
          rw [hqmk]
          exact sub_self _
        let eπ : (QI ⧸ LinearMap.ker πB) ≃ₗ[B] JB :=
          LinearMap.quotKerEquivOfSurjective πB hπB_surj
        let σB : JB →ₗ[B] QI := Submodule.liftQ (LinearMap.ker πB) endB hker_le ∘ₗ
          eπ.symm.toLinearMap
        have hπ_proj : πB ∘ₗ projB = 0 := LinearMap.ext fun z ↦ by
          obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (ρ₀ u)
          change πB (ιA (ρ₀ u)) = 0; rw [← hc]
          change πA (c • w 0) = 0; ext; change q (c * y) = 0
          rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self y),
            mul_zero]
        have hπσ : πB ∘ₗ σB = LinearMap.id := LinearMap.ext fun v ↦ by
          obtain ⟨z, rfl⟩ := hπB_surj v
          have hsymm : eπ.symm (πB z) = Submodule.Quotient.mk z := eπ.injective (by simp [eπ])
          change πB (Submodule.liftQ (LinearMap.ker πB) endB hker_le (eπ.symm (πB z))) = πB z
          rw [hsymm, Submodule.liftQ_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
          exact sub_eq_self.mpr (LinearMap.congr_fun hπ_proj z)
        let ret : Retract (ModuleCat.of B JB) (ModuleCat.of B QI) :=
          { i := ModuleCat.ofHom σB, r := ModuleCat.ofHom πB, retract := ModuleCat.hom_ext hπσ }
        exact ret.hasProjectiveDimensionLT (k + 1)
      have hJB_ne_top : projectiveDimension (ModuleCat.of B JB) ≠ ⊤ := fun htop ↦ by
        have hle := (projectiveDimension_le_iff _ k).mpr hJB_pd
        rw [htop, ← WithBot.coe_natCast] at hle
        exact ENat.natCast_ne_top k (WithBot.coe_eq_top.mp (top_le_iff.mp hle))
      have hybar_reg : RingTheory.Sequence.IsRegular B (List.ofFn ybar) :=
        ih hybar_m hJB_ne_top hybar_indep
      let eQuot : QuotSMulTop y A ≃ₗ[B] B :=
        (Submodule.quotEquivOfEq _ _ (by
          rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
            Ideal.mul_top])).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      have hy_seq_reg : RingTheory.Sequence.IsRegular A (List.ofFn y_seq) := by
        rw [List.ofFn_succ, RingTheory.Sequence.isRegular_cons_iff']
        refine ⟨hy_reg_A, ?_⟩
        change RingTheory.Sequence.IsRegular (QuotSMulTop y A)
          ((List.ofFn fun j : Fin m ↦ y_seq j.succ).map q)
        rw [show (List.ofFn fun j : Fin m ↦ y_seq j.succ).map q = List.ofFn ybar by
          simp [ybar, List.ofFn_eq_map]]
        exact (eQuot.symm.isRegular_congr _).mp hybar_reg
      exact isRegular_of_vecMul_isUnit_det hxm hV (hVy.symm ▸ hy_seq_reg)

/-- Variant of Vasconcelos's characterization written with `< ⊤` on `projectiveDimension`. -/
theorem isRegular_iff_projectiveDimension_lt_top_and_isIndependentSeq {A : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {n : ℕ} {x : Fin n → A}
    (hxm : ∀ i, x i ∈ maximalIdeal A) :
    RingTheory.Sequence.IsRegular A (List.ofFn x) ↔
      projectiveDimension (ModuleCat.of A (Ideal.span (Set.range x))) < ⊤ ∧
        IsIndependentSeq A x := by
  rw [lt_top_iff_ne_top]
  exact isRegular_iff_finite_projectiveDimension_and_isIndependentSeq hxm

/-- Over a regular local ring `A`, a sequence `x : Fin n → A` in `maximalIdeal A` is regular if
and only if it is $A$-independent. -/
theorem isRegular_iff_isIndependentSeq_of_isRegularLocalRing {A : Type*} [CommRing A]
    [IsRegularLocalRing A] {n : ℕ} {x : Fin n → A} (hxm : ∀ i, x i ∈ maximalIdeal A) :
    RingTheory.Sequence.IsRegular A (List.ofFn x) ↔ IsIndependentSeq A x := by
  rw [isRegular_iff_projectiveDimension_lt_top_and_isIndependentSeq hxm]
  exact and_iff_right ((ModuleCat.projectiveDimension_le_globalDimension _).trans_lt
    TauCeti.IsRegularLocalRing.globalDimension_lt_top)

end RegularAndVasconcelos

/-! ### 2. Discrete valuation ring example where M-independence does not imply regularity -/

section DVRExample

/-- Over an integral domain `A` and any nonzero element `ϖ ≠ 0`, the single-element sequence
`![ϖ]` is $M$-independent for `M = A ⧸ Ideal.span {ϖ ^ 2}`. -/
theorem isIndependentSeq_quotient_span_sq {A : Type*} [CommRing A] [IsDomain A]
    {ϖ : A} (hϖ : ϖ ≠ 0) :
    IsIndependentSeq (A ⧸ Ideal.span {ϖ ^ 2}) ![ϖ] := by
  rw [isIndependentSeq_iff]
  intro m hm i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (m 0)
  have h0 : Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) (ϖ * a) = 0 := by
    have hm0 : ϖ • m 0 = 0 := by simpa using hm
    rw [← ha] at hm0
    simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul] using hm0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hab : a = ϖ * b := mul_left_cancel₀ hϖ (by linear_combination hb)
  rw [← ha, hab, map_mul]
  change ϖ • Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) b ∈
    Ideal.span (Set.range ![ϖ]) • (⊤ : Submodule A (A ⧸ Ideal.span {ϖ ^ 2}))
  exact Submodule.smul_mem_smul (Ideal.subset_span ⟨0, rfl⟩) Submodule.mem_top

/-- Over a discrete valuation ring `A` with uniformizer `ϖ` (`Irreducible ϖ`), the quotient module
`M = A ⧸ Ideal.span {ϖ ^ 2}` has `IsLocalRing.depth (ModuleCat.of A M) = 0`. -/
theorem depth_dvr_mod_sq_eq_zero {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {ϖ : A} (hϖ : Irreducible ϖ) :
    IsLocalRing.depth (ModuleCat.of A (A ⧸ Ideal.span {ϖ ^ 2})) = 0 := by
  have hmax : maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  rw [IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes, AssociatedPrimes.mem_iff,
    isAssociatedPrime_iff]
  refine ⟨(maximalIdeal.isMaximal A).isPrime,
    Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) ϖ, ?_⟩
  ext r
  rw [hmax, Ideal.mem_span_singleton, Submodule.mem_colon_singleton, Submodule.mem_bot,
    Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc]; ring⟩, fun ⟨c, hc⟩ ↦
    ⟨c, mul_left_cancel₀ hϖ.ne_zero (by linear_combination hc)⟩⟩

/-- Over a discrete valuation ring `A` with uniformizer `ϖ` (`Irreducible ϖ`), the sequence
`List.ofFn ![ϖ] = [ϖ]` is not regular on `M = A ⧸ Ideal.span {ϖ ^ 2}`. -/
theorem not_isRegular_dvr_mod_sq {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {ϖ : A} (hϖ : Irreducible ϖ) :
    ¬ RingTheory.Sequence.IsRegular (A ⧸ Ideal.span {ϖ ^ 2}) (List.ofFn ![ϖ]) := by
  intro hreg
  have hdepth := IsLocalRing.depth_add_length_eq_depth_of_isRegular
    (R := A) (M := A ⧸ Ideal.span {ϖ ^ 2}) [ϖ] (by simpa using hreg)
  rw [depth_dvr_mod_sq_eq_zero hϖ, List.length_singleton, Nat.cast_one] at hdepth
  simp at hdepth

/-- Complete DVR witness: over a discrete valuation ring `A` with uniformizer `ϖ`
(`Irreducible ϖ`), `![ϖ]` is $M$-independent for `M = A ⧸ Ideal.span {ϖ ^ 2}`, whereas
`depth_A(M) = 0` and `[ϖ]` is not $M$-regular. -/
theorem dvr_quotient_span_sq_example {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] {ϖ : A} (hϖ : Irreducible ϖ) :
    IsIndependentSeq (A ⧸ Ideal.span {ϖ ^ 2}) ![ϖ] ∧
      IsLocalRing.depth (ModuleCat.of A (A ⧸ Ideal.span {ϖ ^ 2})) = 0 ∧
      ¬ RingTheory.Sequence.IsRegular (A ⧸ Ideal.span {ϖ ^ 2}) (List.ofFn ![ϖ]) :=
  ⟨isIndependentSeq_quotient_span_sq hϖ.ne_zero,
    depth_dvr_mod_sq_eq_zero hϖ,
    not_isRegular_dvr_mod_sq hϖ⟩

end DVRExample

end Papers.arxiv_2204_07006
