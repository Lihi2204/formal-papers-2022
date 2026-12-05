module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05532.HomogNoetherNorm

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Classification of Low-Multiplicity Height-2 Homogeneous Primes (`alg-geom.tex`, §3.2)

Proves the two classical prime-classification theorems invoked in Proposition 3.7 of
`arXiv:2203.05532` (`alg-geom.tex:129`) directly from first principles on standard Lean axioms:

* `isLinearPrime_of_hsMultiplicity_eq_one_of_height_eq_two` (`[EG84, p. 112]`): every homogeneous
  prime `P` of height `2` and `e(S / P) = 1` over an infinite field has the form `P = (x, y)` for
  linearly independent linear forms `x, y ∈ S_1`.
* `isQuadraticPrime_of_hsMultiplicity_eq_two_of_height_eq_two` (`[Eng07, Prop. 11]`): every
  homogeneous prime `P` of height `2` and `e(S / P) = 2` over an algebraically closed field of
  characteristic zero has the form `P = (x, Q)` for `0 ≠ x ∈ S_1` and `Q ∈ S_2` irreducible
  modulo `x`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section PrimeClassificationTheorems

private lemma height_two_noether_dim_eq {σ K : Type*} [Field K] [Fintype σ]
    {P : Ideal (MvPolynomial σ K)} [P.IsPrime] {d : ℕ}
    (hht : P.height = 2) (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = (d : WithBot ℕ∞)) :
    d + 2 = Fintype.card σ := by
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  rw [hht, hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at hsum
  have hsum' : 2 + d = Fintype.card σ := by exact_mod_cast hsum
  omega

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Classification of multiplicity-1 height-2 homogeneous primes** (`[EG84, p. 112]`, invoked at
`alg-geom.tex:129`):
over an infinite field `K`, every homogeneous prime ideal `P` of `MvPolynomial σ K` with
`P.height = 2` and `hsMultiplicity P = 1` has the form `P = Ideal.span {x, y}` for linearly
independent linear forms `x, y ∈ linearForms σ K`. -/
theorem isLinearPrime_of_hsMultiplicity_eq_one_of_height_eq_two {σ K : Type*} [Field K]
    [Infinite K] [Finite σ] {P : Ideal (MvPolynomial σ K)} [P.IsPrime]
    (hP_hom : P.IsHomogeneous (homogeneousSubmodule σ K))
    (hht : P.height = 2) (hmult : hsMultiplicity P = 1) :
    ∃ x y : MvPolynomial σ K,
      x ∈ linearForms σ K ∧ y ∈ linearForms σ K ∧
      LinearIndependent K ![x, y] ∧ P = Ideal.span ({x, y} : Set (MvPolynomial σ K)) := by
  have : Fintype σ := Fintype.ofFinite σ
  have hPne : P ≠ ⊤ := Ideal.IsPrime.ne_top'
  obtain ⟨d, hd_le, g, hg_inj, hg_int, hg_hom, hdim⟩ :=
    exists_homogeneous_noether_normalization hP_hom hPne
  have hd_eq : d + 2 = Fintype.card σ := height_two_noether_dim_eq hht hdim
  let g1 : homogeneousSubmodule (Fin d) K 1 →ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 1 :=
    (g.toLinearMap.domRestrict _).codRestrict _ fun b ↦ hg_hom 1 b.1 b.2
  have hg1_surj : Function.Surjective g1 := by
    rintro ⟨a, ha⟩
    have hnot_ind : ¬ ∀ c : Fin 2 → MvPolynomial (Fin d) K,
        (∑ i, g (c i) * (![1, a] : Fin 2 → MvPolynomial σ K ⧸ P) i = 0) → ∀ i, c i = 0 := by
      intro hind
      have hle := card_le_hsMultiplicity_of_linearIndependent hP_hom hPne g hg_hom hdim
        (deg := ![0, 1]) (a := ![1, a])
        (fun i ↦ by
          fin_cases i
          · exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_one σ K)
          · exact ha)
        hind
      omega
    push Not at hnot_ind
    obtain ⟨c, hc_sum, i₀, hci₀⟩ := hnot_ind
    rw [Fin.sum_univ_two] at hc_sum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hc_sum
    have hc1_ne : c 1 ≠ 0 := by
      intro hc1
      rw [hc1, map_zero, zero_mul, add_zero] at hc_sum
      have hc0 : c 0 = 0 := hg_inj (by rw [hc_sum, map_zero])
      fin_cases i₀
      · exact hci₀ hc0
      · exact hci₀ hc1
    have hmul_eq : g (c 1) * a = g (-c 0) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right hc_sum
    obtain ⟨b, hgb⟩ := mem_range_of_mul_eq_algHom g hg_inj hg_int hc1_ne hmul_eq
    have hb1 : b = homogeneousComponent 1 b := by
      apply hg_inj
      rw [← quotientHomogComp_algHom hP_hom g hg_hom 1 b, hgb,
        quotientHomogComp_of_mem_quotientPiece hP_hom ha]
      simp
    refine ⟨⟨b, ?_⟩, Subtype.ext hgb⟩
    rw [hb1]
    exact homogeneousComponent_isHomogeneous 1 b
  have hpiece_le :
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 1) ≤
        d := by
    have hle := LinearMap.finrank_le_finrank_of_surjective hg1_surj
    simpa [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq] using hle
  let U : Submodule K (MvPolynomial σ K) := P.restrictScalars K ⊓ linearForms σ K
  have hker_ge : 2 ≤ Module.finrank K U := by
    have htot := finrank_inf_linearForms_add_quotientPiece_one P
    change Module.finrank K U + _ = Fintype.card σ at htot
    omega
  have : FiniteDimensional K U := Submodule.finiteDimensional_inf_right _ _
  let bU := Module.finBasis K U
  let i0 : Fin (Module.finrank K U) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank K U) := ⟨1, by omega⟩
  let x : MvPolynomial σ K := (bU i0).1
  let y : MvPolynomial σ K := (bU i1).1
  have hxP : x ∈ P := (bU i0).2.1
  have hx_lin : x ∈ linearForms σ K := (bU i0).2.2
  have hyP : y ∈ P := (bU i1).2.1
  have hy_lin : y ∈ linearForms σ K := (bU i1).2.2
  have hind : LinearIndependent K ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcomb : c 0 • bU i0 + c 1 • bU i1 = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two, x, y] using hc
    have hi01 : i0 ≠ i1 := by
      intro heq
      have := congrArg Fin.val heq
      simp [i0, i1] at this
    have hsum : ∑ j : Fin (Module.finrank K U),
        (if j = i0 then c 0 else if j = i1 then c 1 else 0) • bU j = 0 := by
      have hsplit : ∑ j : Fin (Module.finrank K U),
          (if j = i0 then c 0 else if j = i1 then c 1 else 0) • bU j =
          c 0 • bU i0 + c 1 • bU i1 := by
        rw [Finset.sum_eq_add i0 i1 hi01]
        · simp [hi01.symm]
        · intro j _ hj; simp [hj.1, hj.2]
        · simp
        · simp
      rw [hsplit, hcomb]
    have hcoeff := Fintype.linearIndependent_iff.mp bU.linearIndependent _ hsum
    intro j
    fin_cases j
    · simpa using hcoeff i0
    · simpa [hi01.symm] using hcoeff i1
  have hQ_prime : (Ideal.span ({x, y} : Set (MvPolynomial σ K))).IsPrime :=
    isPrime_span_pair_linearForms hx_lin hy_lin
  have hQ_le : Ideal.span ({x, y} : Set (MvPolynomial σ K)) ≤ P := by
    rw [Ideal.span_le]
    rintro z (rfl | rfl) <;> assumption
  have hQ_ht : (Ideal.span ({x, y} : Set (MvPolynomial σ K))).height = 2 :=
    height_span_pair_linearForms hx_lin hy_lin hind
  have hEq := eq_of_le_of_height_eq_of_isPrime hQ_le (hQ_ht.trans hht.symm)
  exact ⟨x, y, hx_lin, hy_lin, hind, hEq.symm⟩

/-- Homogeneous linear coordinate-change equivalence mapping `X 0 ↦ x` for any nonzero `x ∈ S_1`. -/
theorem exists_homog_algEquiv_X_zero {σ K : Type*} [Field K] [Fintype σ]
    {m : ℕ} (hcard : Fintype.card σ = m + 1)
    {x : MvPolynomial σ K} (hx_lin : x ∈ linearForms σ K) (hx0 : x ≠ 0) :
    ∃ Φ : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial σ K,
      Φ (X 0) = x ∧
      (∀ (k : ℕ) (p : MvPolynomial (Fin (m + 1)) K), p.IsHomogeneous k → (Φ p).IsHomogeneous k) ∧
      (∀ (k : ℕ) (p : MvPolynomial σ K), p.IsHomogeneous k → (Φ.symm p).IsHomogeneous k) := by
  let L := linearForms σ K
  let xL : L := ⟨x, hx_lin⟩
  have hxL0 : xL ≠ 0 := fun h0 ↦ hx0 (congrArg Subtype.val h0)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ xL)
  have hfinL : Module.finrank K L = m + 1 := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, hcard]
    simp [Nat.multichoose_eq]
  have hfin_span : Module.finrank K (K ∙ xL) = 1 := finrank_span_singleton hxL0
  have hfinW : Module.finrank K W = m := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    omega
  let bW : Module.Basis (Fin m) K W := Module.finBasisOfFinrankEq K W hfinW
  let v : Fin (m + 1) → L := Fin.cases xL (fun j ↦ (bW j).1)
  have hv_ind : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    have h0_mem : c 0 • xL ∈ K ∙ xL := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hW_mem : (∑ j : Fin m, c j.succ • (bW j).1) ∈ W :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (bW j).2
    have hneg : c 0 • xL = -(∑ j : Fin m, c j.succ • (bW j).1) := eq_neg_of_add_eq_zero_left hc
    have hbot : c 0 • xL ∈ (K ∙ xL) ⊓ W := ⟨h0_mem, hneg ▸ W.neg_mem hW_mem⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hbot
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hbot).resolve_right hxL0
    have hW0 : ∑ j : Fin m, c j.succ • bW j = 0 := by
      apply Subtype.ext
      simpa [v, hc0] using hc
    have hcs := Fintype.linearIndependent_iff.mp bW.linearIndependent (fun j ↦ c j.succ) hW0
    intro i
    exact Fin.cases hc0 hcs i
  let bL : Module.Basis (Fin (m + 1)) K L := basisOfLinearIndependentOfCardEqFinrank hv_ind (by
    rw [Fintype.card_fin, hfinL])
  have hbL0 : (bL 0).1 = x := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  let L' := linearForms (Fin (m + 1)) K
  let v' : Fin (m + 1) → L' := fun i ↦ ⟨X i, isHomogeneous_X K i⟩
  have hv'_ind : LinearIndependent K v' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv_val : (∑ j : Fin (m + 1), c j • (X j : MvPolynomial (Fin (m + 1)) K)) = 0 := by
      simpa [v'] using congrArg Subtype.val hc
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (m + 1)) K ↦ p.coeff (Finsupp.single i 1))
      hv_val
    rw [coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq ↦
        hji ((Finsupp.single_left_inj (by omega : 1 ≠ 0)).mp heq)
      simp [hne]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let bL' : Module.Basis (Fin (m + 1)) K L' :=
    basisOfLinearIndependentOfCardEqFinrank hv'_ind (by
      rw [Fintype.card_fin, TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
      simp [Nat.multichoose_eq])
  have hbL'_eq (i : Fin (m + 1)) : bL' i = v' i := by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let eL : L' ≃ₗ[K] L := bL'.equiv bL (Equiv.refl _)
  have heL_X (i : Fin (m + 1)) : (eL (v' i)).1 = (bL i).1 := by
    rw [← hbL'_eq i]
    simp [eL]
  let fwd : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun i ↦ (eL (v' i)).1
  let inv : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    MvPolynomial.aeval fun s ↦ (eL.symm ⟨X s, isHomogeneous_X K s⟩).1
  have hfwd_on_L' : ∀ u : L', fwd u.1 = (eL u).1 := by
    intro u
    have hu : u = ∑ i : Fin (m + 1), (bL'.repr u i) • bL' i := (bL'.sum_repr u).symm
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [hbL'_eq i]
    exact MvPolynomial.aeval_X _ i
  have hinv_on_L : ∀ u : L, inv u.1 = (eL.symm u).1 := by
    intro u
    have hu : u.1 = ∑ s : σ, (u.1.coeff (Finsupp.single s 1)) • X s :=
      MvPolynomial.homogeneousComponent_one_eq_sum u.1 ▸ (homogeneousComponent_eq_self u.2).symm
    have huL : u = ∑ s : σ, (u.1.coeff (Finsupp.single s 1)) • ⟨X s, isHomogeneous_X K s⟩ :=
      Subtype.ext (by simpa using hu)
    conv_lhs => rw [huL]
    conv_rhs => rw [huL]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    exact MvPolynomial.aeval_X _ s
  let Φ : MvPolynomial (Fin (m + 1)) K ≃ₐ[K] MvPolynomial σ K :=
    AlgEquiv.ofAlgHom fwd inv
      (MvPolynomial.algHom_ext fun s ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change fwd (inv (X s)) = X s
        have h1 : inv (X s) = (eL.symm ⟨X s, isHomogeneous_X K s⟩).1 :=
          hinv_on_L ⟨X s, isHomogeneous_X K s⟩
        rw [h1, hfwd_on_L', LinearEquiv.apply_symm_apply])
      (MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change inv (fwd (X i)) = X i
        have h1 : fwd (X i) = (eL (v' i)).1 := hfwd_on_L' (v' i)
        rw [h1, hinv_on_L, LinearEquiv.symm_apply_apply])
  refine ⟨Φ, ?_, fun k p hp ↦ isHomogeneous_aeval_of_linear (fun i ↦ (eL _).2) hp,
    fun k p hp ↦ isHomogeneous_aeval_of_linear (fun s ↦ (eL.symm _).2) hp⟩
  change fwd (X 0) = x
  rw [hfwd_on_L' (v' 0), heL_X 0, hbL0]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Step A of `[Eng07, Prop. 11]`: every homogeneous prime ideal `P` of `MvPolynomial σ K` with
`P.height = 2` and `hsMultiplicity P = 2` over an algebraically closed field of characteristic zero
contains a nonzero linear form `x ∈ S_1`. -/
private lemma exists_linearForm_mem_of_hsMultiplicity_eq_two {σ K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [Finite σ] {P : Ideal (MvPolynomial σ K)} [P.IsPrime]
    (hP_hom : P.IsHomogeneous (homogeneousSubmodule σ K))
    (hht : P.height = 2) (hmult : hsMultiplicity P = 2) :
    ∃ x ∈ P, x ∈ linearForms σ K ∧ x ≠ 0 := by
  have : Fintype σ := Fintype.ofFinite σ
  have hPne : P ≠ ⊤ := Ideal.IsPrime.ne_top'
  obtain ⟨d, _, g, hg_inj, hg_int, hg_hom, hdim⟩ :=
    exists_homogeneous_noether_normalization hP_hom hPne
  have hd_eq : d + 2 = Fintype.card σ := height_two_noether_dim_eq hht hdim
  by_contra! hno_lin
  have hker_bot : (P.restrictScalars K ⊓ linearForms σ K : Submodule K (MvPolynomial σ K)) = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyP, hylin⟩
    exact (Submodule.mem_bot K).mpr (hno_lin y hyP hylin)
  have hdimA1 :
      Module.finrank K (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 1) =
        d + 2 := by
    have htot := finrank_inf_linearForms_add_quotientPiece_one P
    rw [hker_bot, finrank_bot, zero_add] at htot
    omega
  let A1 := TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 1
  let g1 : homogeneousSubmodule (Fin d) K 1 →ₗ[K] A1 :=
    (g.toLinearMap.domRestrict _).codRestrict _ fun b ↦ hg_hom 1 b.1 b.2
  have hg1_inj : Function.Injective g1 := fun b₁ b₂ h ↦
    Subtype.ext (hg_inj (congrArg Subtype.val h))
  let W : Submodule K A1 := LinearMap.range g1
  have hdimW : Module.finrank K W = d := by
    rw [LinearMap.finrank_range_of_inj hg1_inj,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
    simp [Nat.multichoose_eq]
  have hdimQ : Module.finrank K (A1 ⧸ W) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank W
    change Module.finrank K (A1 ⧸ W) + Module.finrank K W = Module.finrank K A1 at h
    rw [hdimW] at h
    have hA1 : Module.finrank K A1 = d + 2 := hdimA1
    omega
  have : FiniteDimensional K (A1 ⧸ W) := Module.finite_of_finrank_pos (by omega)
  let bQ : Module.Basis (Fin 2) K (A1 ⧸ W) := Module.finBasisOfFinrankEq K (A1 ⧸ W) hdimQ
  obtain ⟨z₁, hz₁⟩ := Submodule.Quotient.mk_surjective W (bQ 0)
  obtain ⟨z₂, hz₂⟩ := Submodule.Quotient.mk_surjective W (bQ 1)
  have hz_ind : ∀ c₁ c₂ : K, c₁ • z₁ + c₂ • z₂ ∈ W → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hmem
    have hq0 : c₁ • bQ 0 + c₂ • bQ 1 = 0 := by
      rw [← hz₁, ← hz₂]
      change c₁ • W.mkQ z₁ + c₂ • W.mkQ z₂ = 0
      rw [← map_smul, ← map_smul, ← map_add]
      exact (Submodule.Quotient.mk_eq_zero W).mpr hmem
    have hdep := Fintype.linearIndependent_iff.mp bQ.linearIndependent ![c₁, c₂] (by
      simpa [Fin.sum_univ_two] using hq0)
    exact ⟨hdep 0, hdep 1⟩
  have hmem_W_of_range : ∀ z : A1, z.1 ∈ Set.range g → z ∈ W := by
    rintro z ⟨b, hgb⟩
    have hb1 : b = homogeneousComponent 1 b := by
      apply hg_inj
      rw [← quotientHomogComp_algHom hP_hom g hg_hom 1 b, hgb,
        quotientHomogComp_of_mem_quotientPiece hP_hom z.2]
      simp
    exact ⟨⟨b, hb1 ▸ homogeneousComponent_isHomogeneous 1 b⟩, Subtype.ext hgb⟩
  have hz₁_not_range : z₁.1 ∉ Set.range g := fun hr ↦ by
    have hW1 : (1 : K) • z₁ + (0 : K) • z₂ ∈ W := by simpa using hmem_W_of_range z₁ hr
    exact one_ne_zero (hz_ind 1 0 hW1).1
  have hz₂_not_range : z₂.1 ∉ Set.range g := fun hr ↦ by
    have hW2 : (0 : K) • z₁ + (1 : K) • z₂ ∈ W := by simpa using hmem_W_of_range z₂ hr
    exact one_ne_zero (hz_ind 0 1 hW2).2
  let _ : Algebra (MvPolynomial (Fin d) K) (MvPolynomial σ K ⧸ P) := g.toRingHom.toAlgebra
  have : Module.IsTorsionFree (MvPolynomial (Fin d) K) (MvPolynomial σ K ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hg_inj
  have hz₁_sq_mem : z₁.1 ^ 2 ∈
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P 2 := by
    rw [sq]
    exact TauCeti.GradedAlgebra.quotientPiece_mul_quotientPiece_le
      (𝒜 := homogeneousSubmodule σ K) (I := P) 1 1 (Submodule.mul_mem_mul z₁.2 z₁.2)
  -- Step A1: `{1, z₁, z₁^2}` is `B`-dependent, giving `w₁ = z₁ + (1/2) g(u₁)` with `w₁^2 = g(f)`.
  have hdep1 : ¬ ∀ c : Fin 3 → MvPolynomial (Fin d) K,
      (∑ i, g (c i) * (![1, z₁.1, z₁.1 ^ 2] : Fin 3 → MvPolynomial σ K ⧸ P) i = 0) →
      ∀ i, c i = 0 := by
    intro hind
    have hle := card_le_hsMultiplicity_of_linearIndependent hP_hom hPne g hg_hom hdim
      (deg := ![0, 1, 2]) (a := ![1, z₁.1, z₁.1 ^ 2])
      (fun i ↦ by
        fin_cases i
        · exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_one σ K)
        · exact z₁.2
        · exact hz₁_sq_mem)
      hind
    omega
  push Not at hdep1
  obtain ⟨c, hc_sum, i₀, hci₀⟩ := hdep1
  rw [Fin.sum_univ_three] at hc_sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hc_sum
  have hc2_ne : c 2 ≠ 0 := by
    intro hc2
    rw [hc2, map_zero, zero_mul, add_zero] at hc_sum
    have hc1_ne : c 1 ≠ 0 := by
      intro hc1
      rw [hc1, map_zero, zero_mul, add_zero] at hc_sum
      have hc0 : c 0 = 0 := hg_inj (by rw [hc_sum, map_zero])
      fin_cases i₀
      · exact hci₀ hc0
      · exact hci₀ hc1
      · exact hci₀ hc2
    exact hz₁_not_range (mem_range_of_mul_eq_algHom g hg_inj hg_int hc1_ne
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hc_sum))
  let p₁ : Polynomial (MvPolynomial (Fin d) K) :=
    Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0)
  have hp₁_root : Polynomial.aeval z₁.1 p₁ = 0 := by
    dsimp only [p₁]
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change g (c 2) * z₁.1 ^ 2 + g (c 1) * z₁.1 + g (c 0) = 0
    linear_combination hc_sum
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial _ ↦ q.coeff 2) h0
    exact hc2_ne (by simpa [p₁] using hc)
  have hμ₁_dvd : minpoly (MvPolynomial (Fin d) K) z₁.1 ∣ p₁ :=
    minpoly.isIntegrallyClosed_dvd (hg_int z₁.1) hp₁_root
  have hμ₁_deg_le : (minpoly (MvPolynomial (Fin d) K) z₁.1).natDegree ≤ 2 := by
    have h1 := Polynomial.natDegree_le_of_dvd hμ₁_dvd hp₁_ne
    have h2 : p₁.natDegree ≤ 2 := by
      dsimp only [p₁]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact h1.trans h2
  have hμ₁_deg_ge : 2 ≤ (minpoly (MvPolynomial (Fin d) K) z₁.1).natDegree := by
    by_contra hlt
    have hpos := minpoly.natDegree_pos (hg_int z₁.1)
    have hdeg1 : (minpoly (MvPolynomial (Fin d) K) z₁.1).natDegree = 1 := by omega
    have hmon := minpoly.monic (hg_int z₁.1)
    have hlin : minpoly (MvPolynomial (Fin d) K) z₁.1 =
        Polynomial.X + Polynomial.C ((minpoly (MvPolynomial (Fin d) K) z₁.1).coeff 0) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      rcases k with _ | _ | k
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
        change (minpoly (MvPolynomial (Fin d) K) z₁.1).coeff 1 = Polynomial.X.coeff 1
        rw [Polynomial.coeff_X_one, ← hdeg1]; exact hmon.leadingCoeff
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X,
          show (1 : ℕ) ≠ k + 2 by omega, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hr := minpoly.aeval (MvPolynomial (Fin d) K) z₁.1
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hr
    apply hz₁_not_range
    refine ⟨-((minpoly (MvPolynomial (Fin d) K) z₁.1).coeff 0), ?_⟩
    rw [map_neg]
    exact eq_of_sub_eq_zero (by linear_combination -hr)
  have hμ₁_deg : (minpoly (MvPolynomial (Fin d) K) z₁.1).natDegree = 2 := by omega
  set u_raw := (minpoly (MvPolynomial (Fin d) K) z₁.1).coeff 1
  set v_raw := (minpoly (MvPolynomial (Fin d) K) z₁.1).coeff 0
  have hμ₁_eq : minpoly (MvPolynomial (Fin d) K) z₁.1 =
      Polynomial.X ^ 2 + Polynomial.C u_raw * Polynomial.X + Polynomial.C v_raw := by
    have hmon := minpoly.monic (hg_int z₁.1)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    rcases k with _ | _ | _ | k
    · simp [v_raw]
    · simp [u_raw]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero,
        show (1 : ℕ) ≠ 2 by omega, mul_zero]
      change (minpoly (MvPolynomial (Fin d) K) z₁.1).coeff 2 = 1
      rw [← hμ₁_deg]
      exact hmon.leadingCoeff
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero, show k + 3 ≠ 2 by omega,
        show (1 : ℕ) ≠ k + 3 by omega, ↓reduceIte, mul_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hquad_raw : z₁.1 ^ 2 + g u_raw * z₁.1 + g v_raw = 0 := by
    have hr := minpoly.aeval (MvPolynomial (Fin d) K) z₁.1
    rw [hμ₁_eq, map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C] at hr
    exact hr
  set u₁ := homogeneousComponent 1 u_raw
  set v₂ := homogeneousComponent 2 v_raw
  have hquad : z₁.1 ^ 2 + g u₁ * z₁.1 + g v₂ = 0 := by
    have hcomp := congrArg (quotientHomogComp hP_hom 2) hquad_raw
    rw [map_add, map_add, map_zero,
      quotientHomogComp_of_mem_quotientPiece hP_hom hz₁_sq_mem,
      quotientHomogComp_algHom_mul_one hP_hom g hg_hom 1 u_raw z₁.2,
      quotientHomogComp_algHom hP_hom g hg_hom 2 v_raw] at hcomp
    simpa using hcomp
  let w₁_val : MvPolynomial σ K ⧸ P := z₁.1 + (2⁻¹ : K) • g u₁
  have hw₁_mem : w₁_val ∈ A1 := Submodule.add_mem _ z₁.2
    (Submodule.smul_mem _ _ (hg_hom 1 u₁ (homogeneousComponent_isHomogeneous 1 u_raw)))
  let w₁ : A1 := ⟨w₁_val, hw₁_mem⟩
  let f : MvPolynomial (Fin d) K := ((2⁻¹ : K) • u₁) ^ 2 - v₂
  have hf_hom : f.IsHomogeneous 2 := by
    have h1 : ((2⁻¹ : K) • u₁).IsHomogeneous 1 :=
      Submodule.smul_mem (homogeneousSubmodule (Fin d) K 1) (2⁻¹ : K)
        (homogeneousComponent_isHomogeneous 1 u_raw)
    exact (h1.pow 2).sub (homogeneousComponent_isHomogeneous 2 v_raw)
  have hw₁_sq : w₁.1 ^ 2 = g f := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    change (z₁.1 + (2⁻¹ : K) • g u₁) ^ 2 = g (((2⁻¹ : K) • u₁) ^ 2 - v₂)
    rw [map_sub, map_pow, map_smul]
    have h2mul : (2 : MvPolynomial σ K ⧸ P) * ((2⁻¹ : K) • g u₁) = g u₁ := by
      rw [two_mul, ← add_smul, ← two_mul, mul_inv_cancel₀ h2, one_smul]
    have hexp : (z₁.1 + (2⁻¹ : K) • g u₁) ^ 2 =
        (z₁.1 ^ 2 + g u₁ * z₁.1 + g v₂) + (((2⁻¹ : K) • g u₁) ^ 2 - g v₂) := by
      linear_combination z₁.1 * h2mul
    rw [hexp, hquad, zero_add]
  have hw₁_not_range : w₁.1 ∉ Set.range g := by
    rintro ⟨b, hgb⟩
    apply hz₁_not_range
    refine ⟨b - (2⁻¹ : K) • u₁, ?_⟩
    rw [map_sub, map_smul, hgb]
    dsimp only [w₁, w₁_val]
    abel
  have hf_ne : f ≠ 0 := by
    intro hf0
    rw [hf0, map_zero, sq_eq_zero_iff] at hw₁_sq
    exact hw₁_not_range ⟨0, by rw [map_zero, hw₁_sq]⟩
  -- Step A2: `f` is squarefree in `MvPolynomial (Fin d) K`.
  have hf_sqfree : Squarefree f := by
    rw [squarefree_iff_no_irreducibles hf_ne]
    rintro q hq_irr ⟨r, hr⟩
    have hq_ne : q ≠ 0 := hq_irr.ne_zero
    have hr_ne : r ≠ 0 := fun hr0 ↦ hf_ne (by rw [hr, hr0, mul_zero])
    have hqq_ne : q * q ≠ 0 := mul_ne_zero hq_ne hq_ne
    have hdq : q.IsHomogeneous q.totalDegree := (show ((q * r) * q).IsHomogeneous 2 by
      rw [show (q * r) * q = f by rw [hr]; ring]; exact hf_hom).of_mul_right
      (mul_ne_zero hq_ne hr_ne)
    have hdr : r.IsHomogeneous r.totalDegree := (hr ▸ hf_hom).of_mul_right hqq_ne
    set dq := q.totalDegree
    set dr := r.totalDegree
    have hdeg_sum : dq + dq + dr = 2 := by
      have hprod : (q * q * r).IsHomogeneous (dq + dq + dr) := (hdq.mul hdq).mul hdr
      rw [← hr] at hprod
      exact MvPolynomial.IsHomogeneous.inj_right hprod hf_hom hf_ne
    have hdq_pos : 1 ≤ dq := by
      by_contra hdq0
      have hdq' : dq = 0 := by omega
      have hqC : q = C (constantCoeff q) :=
        (homogeneousComponent_eq_self (hdq' ▸ hdq : q.IsHomogeneous 0)).symm.trans
          (homogeneousComponent_zero q)
      have hc0 : constantCoeff q ≠ 0 := fun h0 ↦ hq_ne (by rw [hqC, h0, map_zero])
      exact hq_irr.not_isUnit (hqC ▸ hc0.isUnit.map MvPolynomial.C)
    have hdr0 : dr = 0 := by omega
    have hrC : r = C (constantCoeff r) :=
      (homogeneousComponent_eq_self (hdr0 ▸ hdr : r.IsHomogeneous 0)).symm.trans
        (homogeneousComponent_zero r)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff r) two_pos
    have hf_eq_sq : f = (α • q) ^ 2 := by
      rw [hr, hrC, ← hα, sq, MvPolynomial.smul_eq_C_mul, map_mul]
      ring
    have hsq_eq : w₁.1 ^ 2 = (g (α • q)) ^ 2 := by
      rw [hw₁_sq, hf_eq_sq, map_pow]
    have hfac : (w₁.1 - g (α • q)) * (w₁.1 + g (α • q)) = 0 := by linear_combination hsq_eq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hw₁_not_range ⟨α • q, (sub_eq_zero.mp h1).symm⟩
    · exact hw₁_not_range ⟨-(α • q), by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h2).symm⟩
  -- Step A3: `{1, w₁, z₂}` is `B`-dependent; squaring forces `z₂ = g u + g v * w₁`.
  have hdep2 : ¬ ∀ c : Fin 3 → MvPolynomial (Fin d) K,
      (∑ i, g (c i) * (![1, w₁.1, z₂.1] : Fin 3 → MvPolynomial σ K ⧸ P) i = 0) →
      ∀ i, c i = 0 := by
    intro hind
    have hle := card_le_hsMultiplicity_of_linearIndependent hP_hom hPne g hg_hom hdim
      (deg := ![0, 1, 1]) (a := ![1, w₁.1, z₂.1])
      (fun i ↦ by
        fin_cases i
        · exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_one σ K)
        · exact w₁.2
        · exact z₂.2)
      hind
    omega
  push Not at hdep2
  obtain ⟨b, hb_sum, j₀, hbj₀⟩ := hdep2
  rw [Fin.sum_univ_three] at hb_sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at hb_sum
  have hb2_ne : b 2 ≠ 0 := by
    intro hb2
    rw [hb2, map_zero, zero_mul, add_zero] at hb_sum
    have hb1_ne : b 1 ≠ 0 := by
      intro hb1
      rw [hb1, map_zero, zero_mul, add_zero] at hb_sum
      have hb0 : b 0 = 0 := hg_inj (by rw [hb_sum, map_zero])
      fin_cases j₀
      · exact hbj₀ hb0
      · exact hbj₀ hb1
      · exact hbj₀ hb2
    exact hw₁_not_range (mem_range_of_mul_eq_algHom g hg_inj hg_int hb1_ne
      (by rw [map_neg]; exact eq_neg_of_add_eq_zero_right hb_sum))
  set a₀ := -b 0
  set a₁ := -b 1
  set b₂ := b 2
  have hrel : g b₂ * z₂.1 = g a₀ + g a₁ * w₁.1 := by
    dsimp only [a₀, a₁, b₂]
    rw [map_neg, map_neg]
    linear_combination hb_sum
  let c₂ : MvPolynomial (Fin d) K := b₂ ^ 2
  let c₁ : MvPolynomial (Fin d) K := 2 * b₂ * a₀
  let c₀ : MvPolynomial (Fin d) K := a₀ ^ 2 - a₁ ^ 2 * f
  let p₂ : Polynomial (MvPolynomial (Fin d) K) :=
    Polynomial.C c₂ * Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
  have hp₂_root : Polynomial.aeval z₂.1 p₂ = 0 := by
    dsimp only [p₂]
    simp only [Polynomial.aeval_add, Polynomial.aeval_sub, Polynomial.aeval_mul,
      Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change g c₂ * z₂.1 ^ 2 - g c₁ * z₂.1 + g c₀ = 0
    dsimp only [c₂, c₁, c₀]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination (g b₂ * z₂.1 - g a₀ + g a₁ * w₁.1) * hrel + (g a₁) ^ 2 * hw₁_sq
  have hp₂_c2 : p₂.coeff 2 = c₂ := by
    simp only [p₂, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_succ, ↓reduceIte,
      show (1 : ℕ) ≠ 2 by omega, mul_one, mul_zero, sub_zero, add_zero]
  have hp₂_c1 : p₂.coeff 1 = -c₁ := by
    simp only [p₂, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_succ, ↓reduceIte,
      show (1 : ℕ) ≠ 2 by omega, mul_one, mul_zero, zero_sub, add_zero]
  have hp₂_c0 : p₂.coeff 0 = c₀ := by
    simp only [p₂, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C_zero, ↓reduceIte,
      show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 0 by omega, mul_zero, sub_zero, zero_add]
  have hp₂_deg : p₂.natDegree ≤ 2 := by
    dsimp only [p₂]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial _ ↦ q.coeff 2) h0
    rw [hp₂_c2, Polynomial.coeff_zero] at hc
    exact hb2_ne (sq_eq_zero_iff.mp hc)
  have hμ₂_dvd : minpoly (MvPolynomial (Fin d) K) z₂.1 ∣ p₂ :=
    minpoly.isIntegrallyClosed_dvd (hg_int z₂.1) hp₂_root
  have hμ₂_deg_le : (minpoly (MvPolynomial (Fin d) K) z₂.1).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd hμ₂_dvd hp₂_ne).trans hp₂_deg
  have hμ₂_deg_ge : 2 ≤ (minpoly (MvPolynomial (Fin d) K) z₂.1).natDegree := by
    by_contra hlt
    have hpos := minpoly.natDegree_pos (hg_int z₂.1)
    have hdeg1 : (minpoly (MvPolynomial (Fin d) K) z₂.1).natDegree = 1 := by omega
    have hmon := minpoly.monic (hg_int z₂.1)
    have hlin : minpoly (MvPolynomial (Fin d) K) z₂.1 =
        Polynomial.X + Polynomial.C ((minpoly (MvPolynomial (Fin d) K) z₂.1).coeff 0) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      rcases k with _ | _ | k
      · simp
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero]
        change (minpoly (MvPolynomial (Fin d) K) z₂.1).coeff 1 = Polynomial.X.coeff 1
        rw [Polynomial.coeff_X_one, ← hdeg1]; exact hmon.leadingCoeff
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, add_zero, Polynomial.coeff_X,
          show (1 : ℕ) ≠ k + 2 by omega, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hr := minpoly.aeval (MvPolynomial (Fin d) K) z₂.1
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hr
    apply hz₂_not_range
    refine ⟨-((minpoly (MvPolynomial (Fin d) K) z₂.1).coeff 0), ?_⟩
    rw [map_neg]
    exact eq_of_sub_eq_zero (by linear_combination -hr)
  have hμ₂_deg : (minpoly (MvPolynomial (Fin d) K) z₂.1).natDegree = 2 := by omega
  obtain ⟨q₂, hq₂⟩ := hμ₂_dvd
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ hp₂_ne (by rw [hq₂, h0, mul_zero])
  have hq₂_deg : q₂.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul (minpoly.ne_zero (hg_int z₂.1)) hq₂_ne
    rw [← hq₂, hμ₂_deg] at hmul_deg
    omega
  have hq₂_eq : q₂ = Polynomial.C (b₂ ^ 2) := by
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hq₂_deg
    have hlead : (minpoly (MvPolynomial (Fin d) K) z₂.1).coeff 2 = 1 := by
      rw [← hμ₂_deg]
      exact (minpoly.monic (hg_int z₂.1)).leadingCoeff
    have hcoeff2 := congrArg (fun q : Polynomial _ ↦ q.coeff 2) hq₂
    rw [hp₂_c2, hC, Polynomial.coeff_mul_C, hlead, one_mul] at hcoeff2
    rw [hC, ← hcoeff2]
  set s := (minpoly (MvPolynomial (Fin d) K) z₂.1).coeff 1
  set t := (minpoly (MvPolynomial (Fin d) K) z₂.1).coeff 0
  have hc1_eq : -(2 * b₂ * a₀) = s * b₂ ^ 2 := by
    have h := congrArg (fun q : Polynomial _ ↦ q.coeff 1) hq₂
    rw [hp₂_c1, hq₂_eq, Polynomial.coeff_mul_C] at h
    exact h
  have hc0_eq : a₀ ^ 2 - a₁ ^ 2 * f = t * b₂ ^ 2 := by
    have h := congrArg (fun q : Polynomial _ ↦ q.coeff 0) hq₂
    rw [hp₂_c0, hq₂_eq, Polynomial.coeff_mul_C] at h
    exact h
  set u := -((2⁻¹ : K) • s)
  have ha₀_eq : a₀ = b₂ * u := by
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have hcancel : -(2 * a₀) = s * b₂ := by
      apply mul_left_cancel₀ hb2_ne
      linear_combination hc1_eq
    have h2smul : (2 : K) • a₀ = (2 : MvPolynomial (Fin d) K) * a₀ := by
      rw [two_smul, two_mul]
    have hinv : (2⁻¹ : K) • ((2 : K) • a₀) = a₀ := by
      rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    rw [← hinv, h2smul]
    have hneg : (2 : MvPolynomial (Fin d) K) * a₀ = -(s * b₂) := by linear_combination -hcancel
    rw [hneg, smul_neg, mul_comm s b₂, ← mul_smul_comm, ← mul_neg]
  have hb₂_sq_dvd : b₂ ^ 2 ∣ a₁ ^ 2 * f := by
    refine ⟨u ^ 2 - t, ?_⟩
    linear_combination -hc0_eq + (a₀ + b₂ * u) * ha₀_eq
  obtain ⟨v, hv⟩ := dvd_of_sq_dvd_sq_mul_squarefree hf_sqfree hb₂_sq_dvd
  have hz₂_eq : z₂.1 = g u + g v * w₁.1 := by
    have hgb₂_ne : g b₂ ≠ 0 := fun h0 ↦ hb2_ne (hg_inj (by rw [h0, map_zero]))
    apply mul_left_cancel₀ hgb₂_ne
    rw [hrel, ha₀_eq, hv, map_mul, map_mul]
    ring
  have hcomp1 := congrArg (quotientHomogComp hP_hom 1) hz₂_eq
  rw [quotientHomogComp_of_mem_quotientPiece hP_hom z₂.2, map_add,
    quotientHomogComp_algHom hP_hom g hg_hom 1 u,
    quotientHomogComp_algHom_mul_one hP_hom g hg_hom 0 v w₁.2] at hcomp1
  simp only [↓reduceIte] at hcomp1
  have hv0 : g (homogeneousComponent 0 v) =
      algebraMap K (MvPolynomial σ K ⧸ P) (constantCoeff v) := by
    rw [homogeneousComponent_zero, ← MvPolynomial.algebraMap_eq]
    exact AlgHom.commutes g (constantCoeff v)
  rw [hv0, ← Algebra.smul_def] at hcomp1
  have hcomb_W : (-(constantCoeff v)) • z₁ + (1 : K) • z₂ ∈ W := by
    refine ⟨⟨homogeneousComponent 1 u + (constantCoeff v * 2⁻¹) • u₁,
      Submodule.add_mem _ (homogeneousComponent_isHomogeneous 1 u)
        (Submodule.smul_mem _ _ (homogeneousComponent_isHomogeneous 1 u_raw))⟩, ?_⟩
    apply Subtype.ext
    change g (homogeneousComponent 1 u + (constantCoeff v * 2⁻¹) • u₁) =
      (-(constantCoeff v)) • z₁.1 + (1 : K) • z₂.1
    rw [map_add, map_smul, one_smul, hcomp1]
    dsimp only [w₁, w₁_val]
    rw [smul_add, smul_smul, neg_smul]
    abel
  exact one_ne_zero (hz_ind (-(constantCoeff v)) 1 hcomb_W).2

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Classification of multiplicity-2 height-2 homogeneous primes** (`[Eng07, Prop. 11]`, cited at
`alg-geom.tex:129`):
over an algebraically closed field `K` of characteristic zero, every homogeneous prime ideal `P` of
`MvPolynomial σ K` with `P.height = 2` and `hsMultiplicity P = 2` has the form
`P = Ideal.span {x, Q}` where `0 ≠ x ∈ linearForms σ K`, `Q ∈ quadForms σ K`, and the image of `Q`
modulo `(x)` is irreducible. -/
theorem isQuadraticPrime_of_hsMultiplicity_eq_two_of_height_eq_two {σ K : Type*} [Field K]
    [CharZero K] [IsAlgClosed K] [Finite σ] {P : Ideal (MvPolynomial σ K)} [P.IsPrime]
    (hP_hom : P.IsHomogeneous (homogeneousSubmodule σ K))
    (hht : P.height = 2) (hmult : hsMultiplicity P = 2) :
    ∃ x Q : MvPolynomial σ K,
      x ∈ linearForms σ K ∧ x ≠ 0 ∧ Q ∈ quadForms σ K ∧
      Irreducible (Ideal.Quotient.mk (Ideal.span ({x} : Set (MvPolynomial σ K))) Q) ∧
      P = Ideal.span ({x, Q} : Set (MvPolynomial σ K)) := by
  have : Fintype σ := Fintype.ofFinite σ
  have hPne : P ≠ ⊤ := Ideal.IsPrime.ne_top'
  obtain ⟨d, _, _, _, _, _, hdim⟩ := exists_homogeneous_noether_normalization hP_hom hPne
  have hd_eq : d + 2 = Fintype.card σ := height_two_noether_dim_eq hht hdim
  obtain ⟨x, hxP, hx_lin, hx0⟩ := exists_linearForm_mem_of_hsMultiplicity_eq_two hP_hom hht hmult
  set m := Fintype.card σ - 1
  have hcard : Fintype.card σ = m + 1 := by omega
  obtain ⟨Φ, hΦ0, hΦ_hom, hΦ_symm_hom⟩ := exists_homog_algEquiv_X_zero hcard hx_lin hx0
  let P₁ : Ideal (MvPolynomial (Fin (m + 1)) K) := P.comap Φ.toRingHom
  have hP₁_prime : P₁.IsPrime := Ideal.comap_isPrime Φ.toRingHom P
  have hX0_P₁ : (X (0 : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) K) ∈ P₁ := by
    change Φ (X 0) ∈ P
    rwa [hΦ0]
  have hP₁_hom : P₁.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) K) := by
    intro k p hp
    have hkey : (GradedRing.proj (homogeneousSubmodule (Fin (m + 1)) K) k p :
        MvPolynomial (Fin (m + 1)) K) = homogeneousComponent k p :=
      MvPolynomial.decomposition.decompose'_apply p k
    change (GradedRing.proj (homogeneousSubmodule (Fin (m + 1)) K) k p :
        MvPolynomial (Fin (m + 1)) K) ∈ P₁
    rw [hkey]
    change Φ (homogeneousComponent k p) ∈ P
    have hcomm : Φ (homogeneousComponent k p) = homogeneousComponent k (Φ p) := by
      conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
      rw [map_sum, map_sum, Finset.sum_eq_single k]
      · exact (homogeneousComponent_eq_self
          (hΦ_hom k _ (homogeneousComponent_isHomogeneous k p))).symm
      · intro j _ hjk
        ext s
        have h0 : (0 : MvPolynomial σ K).coeff s = 0 := rfl
        rw [coeff_homogeneousComponent, h0]
        split_ifs with hdeg
        · exact (hΦ_hom j _ (homogeneousComponent_isHomogeneous j p)).coeff_eq_zero
            (fun heq ↦ hjk (heq.symm.trans hdeg))
        · rfl
      · intro hk
        rw [Finset.mem_range] at hk
        rw [homogeneousComponent_eq_zero k p (by omega), map_zero, map_zero]
    rw [hcomm]
    have hproj : (GradedRing.proj (homogeneousSubmodule σ K) k (Φ p) : MvPolynomial σ K) ∈ P :=
      hP_hom k hp
    have hkey2 : (GradedRing.proj (homogeneousSubmodule σ K) k (Φ p) : MvPolynomial σ K) =
        homogeneousComponent k (Φ p) := MvPolynomial.decomposition.decompose'_apply (Φ p) k
    rwa [hkey2] at hproj
  let π₀ : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K :=
    MvPolynomial.aeval (Fin.cases 0 X)
  let ι₀ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (m + 1)) K :=
    MvPolynomial.rename Fin.succ
  have hπ₀_ι₀ : ∀ q, π₀ (ι₀ q) = q := by
    have hcomp : π₀.comp ι₀ = AlgHom.id K _ := MvPolynomial.algHom_ext fun j ↦ by
      simp [π₀, ι₀]
    exact AlgHom.congr_fun hcomp
  have hπ₀_surj : Function.Surjective π₀ := fun q ↦ ⟨ι₀ q, hπ₀_ι₀ q⟩
  have hπ₀_ker : RingHom.ker π₀.toRingHom =
      Ideal.span ({X 0} : Set (MvPolynomial (Fin (m + 1)) K)) := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hsub : f - ι₀ (π₀ f) ∈ Ideal.span ({X 0} : Set (MvPolynomial (Fin (m + 1)) K)) := by
        clear hf
        induction f using MvPolynomial.induction_on with
        | C a => simp [π₀, ι₀]
        | add p q hp hq =>
          have : p + q - ι₀ (π₀ (p + q)) = (p - ι₀ (π₀ p)) + (q - ι₀ (π₀ q)) := by
            simp only [map_add]; ring
          rw [this]
          exact Ideal.add_mem _ hp hq
        | mul_X p i hp =>
          have : p * X i - ι₀ (π₀ (p * X i)) =
              (p - ι₀ (π₀ p)) * X i + ι₀ (π₀ p) * (X i - ι₀ (π₀ (X i))) := by
            simp only [map_mul]; ring
          rw [this]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [π₀]
          · simp [π₀, ι₀]
      have h0 : π₀ f = 0 := hf
      rwa [h0, map_zero, sub_zero] at hsub
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change X 0 ∈ RingHom.ker π₀.toRingHom
      rw [RingHom.mem_ker]
      simp [π₀]
  have hπ₀_hom : ∀ (k : ℕ) (p : MvPolynomial (Fin (m + 1)) K),
      p.IsHomogeneous k → (π₀ p).IsHomogeneous k := fun k p hp ↦
    isHomogeneous_aeval_of_linear (fun i ↦ Fin.cases (isHomogeneous_zero _ _ 1)
      (fun j ↦ isHomogeneous_X K j) i) hp
  let P' : Ideal (MvPolynomial (Fin m) K) := P₁.map π₀.toRingHom
  have hP₁_comap : P'.comap π₀.toRingHom = P₁ := by
    dsimp only [P']
    rw [Ideal.comap_map_of_surjective' π₀.toRingHom hπ₀_surj, hπ₀_ker,
      sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem P₁).mpr hX0_P₁)]
  have hP'_prime : P'.IsPrime :=
    Ideal.map_isPrime_of_surjective (f := π₀.toRingHom) hπ₀_surj (I := P₁) (by
      rw [hπ₀_ker, Ideal.span_singleton_le_iff_mem]
      exact hX0_P₁)
  have hP'_hom : P'.IsHomogeneous (homogeneousSubmodule (Fin m) K) := by
    intro k q hq
    have hkey : (GradedRing.proj (homogeneousSubmodule (Fin m) K) k q : MvPolynomial (Fin m) K) =
        homogeneousComponent k q := MvPolynomial.decomposition.decompose'_apply q k
    change (GradedRing.proj (homogeneousSubmodule (Fin m) K) k q : MvPolynomial (Fin m) K) ∈ P'
    rw [hkey]
    have hιq : ι₀ q ∈ P₁ := by
      rw [← hP₁_comap, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπ₀_ι₀]
      exact hq
    have hcomp_P₁ : homogeneousComponent k (ι₀ q) ∈ P₁ := by
      have hproj : (GradedRing.proj (homogeneousSubmodule (Fin (m + 1)) K) k (ι₀ q) :
          MvPolynomial (Fin (m + 1)) K) ∈ P₁ := hP₁_hom k hιq
      have hkey2 : (GradedRing.proj (homogeneousSubmodule (Fin (m + 1)) K) k (ι₀ q) :
          MvPolynomial (Fin (m + 1)) K) = homogeneousComponent k (ι₀ q) :=
        MvPolynomial.decomposition.decompose'_apply (ι₀ q) k
      rwa [hkey2] at hproj
    have hcomm : π₀ (homogeneousComponent k (ι₀ q)) = homogeneousComponent k q := by
      have h1 : homogeneousComponent k (ι₀ q) = ι₀ (homogeneousComponent k q) :=
        (MvPolynomial.rename_homogeneousComponent (φ := Fin.succ) k q).symm
      rw [h1, hπ₀_ι₀]
    rw [← hcomm]
    exact Ideal.mem_map_of_mem _ hcomp_P₁
  let eQP₁ : (MvPolynomial (Fin (m + 1)) K ⧸ P₁) ≃ₐ[K] (MvPolynomial σ K ⧸ P) :=
    Ideal.quotientEquivAlg P₁ P Φ (by
      apply le_antisymm
      · intro y hy
        have h1 : Φ.symm y ∈ P₁ := by
          change Φ (Φ.symm y) ∈ P
          rwa [Φ.apply_symm_apply]
        have h2 := Ideal.mem_map_of_mem (f := Φ.toRingEquiv.toRingHom) h1
        simpa using h2
      · rw [Ideal.map_le_iff_le_comap]; exact le_rfl)
  let ψ : MvPolynomial (Fin (m + 1)) K →ₐ[K] MvPolynomial (Fin m) K ⧸ P' :=
    (Ideal.Quotient.mkₐ K P').comp π₀
  have hψ_surj : Function.Surjective ψ := (Ideal.Quotient.mkₐ_surjective K P').comp hπ₀_surj
  have hψ_ker : RingHom.ker ψ.toRingHom = P₁ := by
    ext f
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rw [← hP₁_comap, Ideal.mem_comap]
    rfl
  let eP₁P' : (MvPolynomial (Fin (m + 1)) K ⧸ P₁) ≃ₐ[K] (MvPolynomial (Fin m) K ⧸ P') :=
    (Ideal.quotientEquivAlgOfEq K hψ_ker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hψ_surj)
  have hhilb_eq : hilbSeries P' = hilbSeries P := by
    ext k
    rw [coeff_hilbSeries, coeff_hilbSeries]
    have h1 : Module.finrank K
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (m + 1)) K) P₁ k) =
        Module.finrank K
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P k) := by
      let f1 : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (m + 1)) K) P₁ k →ₗ[K]
          TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) P k :=
        (eQP₁.toLinearEquiv.toLinearMap.domRestrict _).codRestrict _ fun z ↦ by
          obtain ⟨q, hq, hqz⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp z.2
          refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨Φ q, hΦ_hom k q hq, ?_⟩
          rw [LinearMap.domRestrict_apply, ← hqz]
          rfl
      have hf1_bij : Function.Bijective f1 := ⟨fun a b h ↦
        Subtype.ext (eQP₁.injective (congrArg Subtype.val h)), fun ⟨z, hz⟩ ↦ by
          obtain ⟨q, hq, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
          refine ⟨⟨Ideal.Quotient.mk P₁ (Φ.symm q),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (hΦ_symm_hom k q hq)⟩, Subtype.ext ?_⟩
          change eQP₁ (Ideal.Quotient.mk P₁ (Φ.symm q)) = Ideal.Quotient.mk P q
          change Ideal.Quotient.mk P (Φ (Φ.symm q)) = Ideal.Quotient.mk P q
          rw [Φ.apply_symm_apply]⟩
      exact (LinearEquiv.ofBijective f1 hf1_bij).finrank_eq
    have h2 : Module.finrank K
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (m + 1)) K) P₁ k) =
        Module.finrank K
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin m) K) P' k) := by
      let f2 : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (m + 1)) K) P₁ k →ₗ[K]
          TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin m) K) P' k :=
        (eP₁P'.toLinearEquiv.toLinearMap.domRestrict _).codRestrict _ fun z ↦ by
          obtain ⟨q, hq, hqz⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp z.2
          refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨π₀ q, hπ₀_hom k q hq, ?_⟩
          rw [LinearMap.domRestrict_apply, ← hqz]
          rfl
      have hf2_bij : Function.Bijective f2 := ⟨fun a b h ↦
        Subtype.ext (eP₁P'.injective (congrArg Subtype.val h)), fun ⟨z, hz⟩ ↦ by
          obtain ⟨q, hq, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
          refine ⟨⟨Ideal.Quotient.mk P₁ (ι₀ q),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hq.rename_isHomogeneous⟩,
            Subtype.ext ?_⟩
          change eP₁P' (Ideal.Quotient.mk P₁ (ι₀ q)) = Ideal.Quotient.mk P' q
          change Ideal.Quotient.mk P' (π₀ (ι₀ q)) = Ideal.Quotient.mk P' q
          rw [hπ₀_ι₀]⟩
      exact (LinearEquiv.ofBijective f2 hf2_bij).finrank_eq
    rw [← h2, h1]
  have hmultP' : hsMultiplicity P' = 2 := by
    have hpoly : hsPoly P' = hsPoly P := by
      obtain ⟨_, ⟨N, hN⟩, _, _, _, _, _⟩ := hsPoly_structure_of_isHomogeneous P hP_hom hPne
      refine hsPoly_eq_of_eventually_eq (N := N) fun n hn ↦ ?_
      rw [← hN n hn, coeff_cumHilbSeries, coeff_cumHilbSeries]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := congrArg (PowerSeries.coeff k) hhilb_eq
      rwa [coeff_hilbSeries, coeff_hilbSeries] at hk
    have htop := factorial_mul_leadingCoeff_hsPoly hP_hom hPne
    rw [← hpoly, hmult] at htop
    exact hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq htop
  have hP'_ht : P'.height = 1 := by
    have hdimP' : ringKrullDim (MvPolynomial (Fin m) K ⧸ P') = d := by
      rw [← ringKrullDim_eq_of_ringEquiv eP₁P'.toRingEquiv,
        ringKrullDim_eq_of_ringEquiv eQP₁.toRingEquiv, hdim]
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P'
    rw [hdimP', MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    have hP'_fin : P'.height ≠ ⊤ := by
      intro htop
      rw [htop] at hsum
      have hbot : (⊤ : ℕ∞) + (d : ℕ∞) = ⊤ := top_add (d : ℕ∞)
      exact (WithBot.coe_injective.ne (ENat.natCast_ne_top m)).symm (by simpa [hbot] using hsum)
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp hP'_fin
    rw [← hh] at hsum ⊢
    have hsum' : h + d = m := by exact_mod_cast hsum
    exact_mod_cast (show h = 1 by omega)
  have hP'_princ : P'.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hP'_ht
  obtain ⟨Q', hQ'_gen⟩ := hP'_princ
  have hQ'_ne : Q' ≠ 0 := by
    intro h0
    have hbot : P' = ⊥ := by rw [hQ'_gen, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero]
    rw [hbot, Ideal.height_bot] at hP'_ht
    exact zero_ne_one hP'_ht
  have hQ'_prime : Prime Q' := by
    rw [← Ideal.span_singleton_prime hQ'_ne, ← Ideal.submodule_span_eq, ← hQ'_gen]
    exact hP'_prime
  have hQ'_irr : Irreducible Q' := hQ'_prime.irreducible
  have hQ'_hom : Q'.IsHomogeneous Q'.totalDegree := by
    set D := Q'.totalDegree
    set Q_top := homogeneousComponent D Q'
    have hQtop_ne : Q_top ≠ 0 := MvPolynomial.homogeneousComponent_totalDegree_ne_zero Q' hQ'_ne
    have hQtop_P' : Q_top ∈ P' := by
      have hQ'_in : Q' ∈ P' := by
        rw [hQ'_gen]; exact Submodule.subset_span (Set.mem_singleton Q')
      have hproj : (GradedRing.proj (homogeneousSubmodule (Fin m) K) D Q' :
          MvPolynomial (Fin m) K) ∈ P' := hP'_hom D hQ'_in
      have hkey : (GradedRing.proj (homogeneousSubmodule (Fin m) K) D Q' :
          MvPolynomial (Fin m) K) = Q_top := MvPolynomial.decomposition.decompose'_apply Q' D
      rwa [hkey] at hproj
    rw [hQ'_gen, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hQtop_P'
    obtain ⟨u, hu⟩ := hQtop_P'
    have hu_ne : u ≠ 0 := fun h0 ↦ hQtop_ne (by rw [hu, h0, mul_zero])
    exact (show (u * Q').IsHomogeneous D by
      rw [mul_comm, ← hu]; exact homogeneousComponent_isHomogeneous D Q').of_mul_right hu_ne
  set dQ := Q'.totalDegree
  have hdQ_pos : 1 ≤ dQ := by
    by_contra hdQ0
    have hdQ' : dQ = 0 := by omega
    have hQ'C : Q' = C (constantCoeff Q') :=
      (homogeneousComponent_eq_self (hdQ' ▸ hQ'_hom : Q'.IsHomogeneous 0)).symm.trans
        (homogeneousComponent_zero Q')
    have hc0 : constantCoeff Q' ≠ 0 := fun h0 ↦ hQ'_ne (by rw [hQ'C, h0, map_zero])
    exact hQ'_irr.not_isUnit (hQ'C ▸ hc0.isUnit.map MvPolynomial.C)
  have hdQ_eq : dQ = 2 := by
    have h1 := hsMultiplicity_span_singleton hQ'_hom hdQ_pos hQ'_ne
    rw [← Ideal.submodule_span_eq, ← hQ'_gen, hmultP'] at h1
    exact h1.symm
  have hQ'_quad : Q' ∈ quadForms (Fin m) K := by
    change Q'.IsHomogeneous 2
    rwa [← hdQ_eq]
  let Q : MvPolynomial σ K := Φ (ι₀ Q')
  have hQ_quad : Q ∈ quadForms σ K := hΦ_hom 2 _ hQ'_quad.rename_isHomogeneous
  let ρ : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin m) K := π₀.comp Φ.symm.toAlgHom
  have hρ_surj : Function.Surjective ρ := hπ₀_surj.comp Φ.symm.surjective
  have hρ_ker : RingHom.ker ρ.toRingHom = Ideal.span ({x} : Set (MvPolynomial σ K)) := by
    ext f
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ρ, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom]
    have hmem : π₀ (Φ.symm f) = 0 ↔ Φ.symm f ∈ RingHom.ker π₀.toRingHom := Iff.rfl
    rw [hmem, hπ₀_ker, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨Φ a, ?_⟩
      have h := congrArg Φ ha
      rwa [Φ.apply_symm_apply, map_mul, hΦ0] at h
    · rintro ⟨a, ha⟩
      refine ⟨Φ.symm a, ?_⟩
      have h := congrArg Φ.symm ha
      have h0 : Φ.symm x = X 0 := by rw [← hΦ0, Φ.symm_apply_apply]
      rwa [map_mul, h0] at h
  let eModX : (MvPolynomial σ K ⧸ Ideal.span ({x} : Set (MvPolynomial σ K))) ≃ₐ[K]
      MvPolynomial (Fin m) K :=
    (Ideal.quotientEquivAlgOfEq K hρ_ker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hρ_surj)
  have heModX_Q : eModX (Ideal.Quotient.mk (Ideal.span ({x} : Set (MvPolynomial σ K))) Q) = Q' := by
    change π₀ (Φ.symm (Φ (ι₀ Q'))) = Q'
    rw [Φ.symm_apply_apply, hπ₀_ι₀]
  have hQ_mod_irr : Irreducible (Ideal.Quotient.mk (Ideal.span ({x} : Set (MvPolynomial σ K))) Q) :=
    ⟨fun hu ↦ hQ'_irr.not_isUnit (heModX_Q ▸ hu.map eModX.toRingHom), fun a b hab ↦ by
      have hab' : Q' = eModX a * eModX b := by rw [← heModX_Q, hab, map_mul]
      rcases hQ'_irr.isUnit_or_isUnit hab' with ha | hb
      · exact Or.inl (by simpa using ha.map eModX.symm.toRingHom)
      · exact Or.inr (by simpa using hb.map eModX.symm.toRingHom)⟩
  have hP_eq : P = Ideal.span ({x, Q} : Set (MvPolynomial σ K)) := by
    apply le_antisymm
    · intro f hf
      have hf1 : Φ.symm f ∈ P₁ := by
        change Φ (Φ.symm f) ∈ P
        rwa [Φ.apply_symm_apply]
      have hρf : π₀ (Φ.symm f) ∈ P' := Ideal.mem_map_of_mem _ hf1
      rw [hQ'_gen, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hρf
      obtain ⟨r', hr'⟩ := hρf
      have hdiff : Φ.symm f - ι₀ Q' * ι₀ r' ∈ RingHom.ker π₀.toRingHom := by
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
          hπ₀_ι₀, hπ₀_ι₀, hr', sub_self]
      rw [hπ₀_ker, Ideal.mem_span_singleton] at hdiff
      obtain ⟨s', hs'⟩ := hdiff
      have hf_eq : f = x * Φ s' + Q * Φ (ι₀ r') := by
        have h := congrArg Φ
          (show Φ.symm f = X 0 * s' + ι₀ Q' * ι₀ r' by linear_combination hs')
        rw [Φ.apply_symm_apply, map_add, map_mul, map_mul, hΦ0] at h
        exact h
      rw [hf_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert x {Q})))
        (Ideal.mul_mem_right _ _
          (Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton Q))))
    · rw [Ideal.span_le]
      rintro y (rfl | rfl)
      · exact hxP
      · have hιQ : ι₀ Q' ∈ P₁ := by
          rw [← hP₁_comap, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hπ₀_ι₀,
            hQ'_gen]
          exact Submodule.subset_span (Set.mem_singleton Q')
        exact hιQ
  exact ⟨x, Q, hx_lin, hx0, hQ_quad, hQ_mod_irr, hP_eq⟩

end PrimeClassificationTheorems

end Papers.arxiv_2203_05532

end
