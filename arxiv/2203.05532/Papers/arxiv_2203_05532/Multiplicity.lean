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

public import Papers.arxiv_2203_05532.HilbertSeries

import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Hilbert–Samuel Multiplicity and Proposition 3.6 (`alg-geom.tex`)

Proves the fundamental structure theorem for Hilbert–Samuel polynomials and multiplicities of
homogeneous ideals in `MvPolynomial σ K`, and establishes **Proposition 3.6**
(, `alg-geom.tex:88-97`) of `arXiv:2203.05532`:

* `hsPoly_structure_of_isHomogeneous`: rationality of `hilbSeries I`, `deg (hsPoly I) = dim(S / I)`,
  positivity `1 ≤ hsMultiplicity I`, and the degree-`d` associativity formula over minimal primes.
* `not_hsMultiplicity_mono_literal`: counterexample to the literal unguarded statement of
  Proposition 3.6(1) (`I = (X 0) ≤ (X 0, X 1 ^ 4) = J` in `ℚ[X 0, X 1]` has `e(S/I) = 1 < 4 =
  e(S/J)`), together with the sharp equidimensional monotonicity
  `hsMultiplicity_anti_of_ringKrullDim_eq`.
* `hsMultiplicity_span_singleton`, `hsMultiplicity_ofList_of_isRegular`,
  `hsMultiplicity_pair_quadForms`, `hsMultiplicity_eq_sum_minimalPrimes_of_isRegular`, and
  `hsMultiplicity_of_isPrimary`: Parts (2)–(4) of Proposition 3.6 and `e(S/𝔮) = m(𝔭) · e(S/𝔭)`.
-/

public section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial

section HilbertSamuelStructure

/-- The finite set of minimal primes of `I` whose quotient has Krull dimension `d`. -/
noncomputable def topMinimalPrimes {σ K : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (d : ℕ) : Finset (Ideal (MvPolynomial σ K)) := by
  classical
  exact (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ K) I).toFinset.filter
    (fun p ↦ ringKrullDim (MvPolynomial σ K ⧸ p) = d)

private lemma mem_topMinimalPrimes {σ K : Type*} [Field K] [Finite σ]
    {I p : Ideal (MvPolynomial σ K)} {d : ℕ} :
    p ∈ topMinimalPrimes I d ↔
      p ∈ I.minimalPrimes ∧ ringKrullDim (MvPolynomial σ K ⧸ p) = d := by
  simp [topMinimalPrimes]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Fundamental Structure Theorem for Homogeneous Ideals**:
for every proper homogeneous ideal `I` in `S = MvPolynomial σ K` (`[Field K] [Fintype σ]`):
1. `hilbSeries I` is rational of the form `p * invOneSubPow ℚ r` (`p : ℚ[X]`),
2. `cumHilbSeries I` agrees eventually with `hsPoly I`,
3. `hsPoly I ≠ 0`, `deg (hsPoly I) = ringKrullDim (S ⧸ I)`,
   `(deg hsPoly I)! · leadingCoeff (hsPoly I) = hsMultiplicity I`, and `1 ≤ hsMultiplicity I`,
4. (Associativity formula) for every `d : ℕ` with `ringKrullDim (S ⧸ I) ≤ d`:
   `d! · (hsPoly I).coeff d = ∑ p ∈ topMinimalPrimes I d, primaryMultNat I p · hsMultiplicity p`. -/
theorem hsPoly_structure_of_isHomogeneous {σ K : Type*} [Field K] [Finite σ]
    (I : Ideal (MvPolynomial σ K)) (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hne : I ≠ ⊤) :
    (∃ (r : ℕ) (p : Polynomial ℚ),
      hilbSeries I = (p : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ r : PowerSeries ℚ)) ∧
    (∃ N : ℕ, ∀ n > N, PowerSeries.coeff n (cumHilbSeries I) = (hsPoly I).eval (n : ℚ)) ∧
    hsPoly I ≠ 0 ∧
    ((hsPoly I).natDegree : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ K ⧸ I) ∧
    (((hsPoly I).natDegree.factorial : ℚ) * (hsPoly I).leadingCoeff = (hsMultiplicity I : ℚ)) ∧
    1 ≤ hsMultiplicity I ∧
    ∀ d : ℕ, ringKrullDim (MvPolynomial σ K ⧸ I) ≤ d →
      (d.factorial : ℚ) * (hsPoly I).coeff d =
        ∑ p ∈ topMinimalPrimes I d, (primaryMultNat I p : ℚ) * (hsMultiplicity p : ℚ) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  induction I using WellFoundedGT.induction with
  | ind I ih =>
    by_cases hI_prime : I.IsPrime
    · -- Case 1: `I` is a homogeneous prime ideal.
      by_cases hallX : ∀ i : σ, X i ∈ I
      · -- Subcase 1a: `I` contains all variables, so `I = ker constantCoeff` and `S / I ≃ K`.
        have hI_eq : I = RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K)) := by
          apply le_antisymm (le_ker_constantCoeff_of_isHomogeneous hI hne)
          rw [← span_range_X_eq_ker_constantCoeff, Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          exact hallX i
        have hser : hilbSeries I =
            ((1 : Polynomial ℚ) : PowerSeries ℚ) *
              (PowerSeries.invOneSubPow ℚ 0 : PowerSeries ℚ) := by
          rw [PowerSeries.invOneSubPow_zero, Units.val_one, mul_one, Polynomial.coe_one]
          ext n
          rw [coeff_hilbSeries, PowerSeries.coeff_one]
          cases n with
          | zero =>
            simp only [↓reduceIte]
            have h1 : Module.finrank K
                (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I 0) = 1 := by
              have hpiece : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I 0 =
                  Submodule.span K {(1 : MvPolynomial σ K ⧸ I)} := by
                apply le_antisymm
                · intro z hz
                  obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
                  have hy0 : y.IsHomogeneous 0 := hy
                  rw [← homogeneousComponent_eq_self hy0, homogeneousComponent_zero]
                  change Ideal.Quotient.mkₐ K I (C (constantCoeff y)) ∈ _
                  have hsmul : C (constantCoeff y) =
                      (constantCoeff y) • (1 : MvPolynomial σ K) := by
                    rw [Algebra.smul_def, mul_one]; rfl
                  rw [hsmul, map_smul, map_one]
                  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
                · rw [Submodule.span_singleton_le_iff_mem]
                  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (isHomogeneous_one σ K)
              have h1ne : (1 : MvPolynomial σ K ⧸ I) ≠ 0 := fun h0 ↦
                hne ((Ideal.eq_top_iff_one I).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h0))
              rw [hpiece, finrank_span_singleton h1ne]
            exact_mod_cast h1
          | succ n =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_eq_zero]
            have hbot :
                TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I (n + 1) = ⊥ := by
              rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
              intro y hy
              have hy' : y.IsHomogeneous (n + 1) := hy
              rw [hI_eq, RingHom.mem_ker]
              exact hy'.constantCoeff_eq_zero (Nat.succ_ne_zero n)
            simp [hbot]
        obtain ⟨hhs_eq, hev⟩ := hsPoly_eq_hilbertPoly_of_hilbSeries_eq hser
        have hhs1 : hsPoly I = 1 := by
          rw [hhs_eq, Polynomial.hilbertPoly_succ]
          simp only [Polynomial.preHilbertPoly]
          rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero]
          simp
        have hdim0 : ringKrullDim (MvPolynomial σ K ⧸ I) = 0 := by
          rw [hI_eq]
          have hsurj : Function.Surjective (MvPolynomial.constantCoeff (σ := σ) (R := K)) :=
            fun c ↦ ⟨C c, by simp⟩
          let e := RingHom.quotientKerEquivOfSurjective hsurj
          rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_eq_zero_of_field]
        have hmult1 : hsMultiplicity I = 1 :=
          hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq (by simp [hhs1])
        refine ⟨⟨0, 1, hser⟩, ⟨(1 : Polynomial ℚ).natDegree, hev⟩, by simp [hhs1],
          by simp [hhs1, hdim0], by simp [hhs1, hmult1], by omega, fun d _ ↦ ?_⟩
        have htop_eq : topMinimalPrimes I d = if d = 0 then {I} else ∅ := by
          ext p
          rw [mem_topMinimalPrimes, Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff]
          split_ifs with hd
          · subst hd
            simp only [Finset.mem_singleton, Nat.cast_zero, and_iff_left_iff_imp]
            intro hp; subst hp; exact hdim0
          · simp only [Finset.notMem_empty, iff_false, not_and]
            rintro rfl
            rw [hdim0]
            exact_mod_cast Ne.symm hd
        rw [htop_eq, hhs1]
        split_ifs with hd
        · subst hd
          simp [primaryMultNat_eq_toNat, hmult1]
        · simp [Polynomial.coeff_one, hd]
      · -- Subcase 1b: `∃ i, X i ∉ I`. Pass to `J = I ⊔ (X i)`.
        push Not at hallX
        obtain ⟨i, hXi⟩ := hallX
        set J := I ⊔ Ideal.span ({X i} : Set (MvPolynomial σ K))
        have hI_lt_J : I < J := lt_of_le_of_ne le_sup_left fun heq ↦
          hXi (heq.symm ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
        have hJ_hom : J.IsHomogeneous (homogeneousSubmodule σ K) := by
          refine Ideal.IsHomogeneous.sup hI (Ideal.homogeneous_span _ _ fun y hy ↦ ?_)
          rcases Set.mem_singleton_iff.mp hy with rfl
          exact ⟨1, isHomogeneous_X K i⟩
        have hJ_ne_top : J ≠ ⊤ := by
          intro htop
          have hle : J ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := K)) :=
            sup_le (le_ker_constantCoeff_of_isHomogeneous hI hne)
              ((Ideal.span_singleton_le_iff_mem _).mpr (by simp))
          have h1 : (1 : MvPolynomial σ K) ∈ RingHom.ker MvPolynomial.constantCoeff :=
            hle (htop ▸ Submodule.mem_top)
          simp at h1
        obtain ⟨⟨rJ, pJ, hserJ⟩, _, hhsJ_ne, hdimJ, htopJ, hmultJ_pos, _⟩ :=
          ih J hI_lt_J hJ_hom hJ_ne_top
        have hhsJ_eq : hsPoly J = Polynomial.hilbertPoly pJ (rJ + 1) :=
          (hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserJ).1
        have hser_rel : hilbSeries J = hilbSeries I * (1 - PowerSeries.X) := by
          let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (homogeneousSubmodule σ K) I hI
          have hreg : IsLeftRegular (Ideal.Quotient.mk I (X i)) := fun x y hxy ↦
            mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hXi) hxy
          have hstep := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_span_singleton (S := ℚ)
            (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I)
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule σ K) I
              (isHomogeneous_X K i)) hreg
          have hdim_eq (n : ℕ) :
              Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
                (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I)
                (Ideal.span {Ideal.Quotient.mk I (X i)}) n) =
              Module.finrank K (TauCeti.GradedAlgebra.quotientPiece
                (homogeneousSubmodule σ K) J n) := by
            have hmap := TauCeti.GradedAlgebra.map_quotientPiece_quotientPiece
              (homogeneousSubmodule σ K) I (Ideal.span {X i}) n
            let e := (DoubleQuot.quotQuotEquivQuotSupₐ K I (Ideal.span {X i})).toLinearEquiv
            have hd := (e.finrank_map_eq _).symm.trans (congrArg
              (fun q : Submodule K (MvPolynomial σ K ⧸ J) ↦ Module.finrank K q) hmap)
            rw [Ideal.map_span, Set.image_singleton] at hd
            exact hd
          simp_rw [hdim_eq] at hstep
          rw [hilbSeries_eq_mk, hilbSeries_eq_mk]
          simpa [pow_one] using hstep
        have hserI : hilbSeries I =
            (pJ : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (rJ + 1) : PowerSeries ℚ) := by
          calc
            hilbSeries I = hilbSeries I * ((1 - PowerSeries.X) *
                (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ)) := by
              have hinv : (1 - PowerSeries.X : PowerSeries ℚ) *
                  (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) = 1 := by
                rw [mul_comm, ← pow_one (1 - PowerSeries.X),
                  ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℚ 1]
                exact (PowerSeries.invOneSubPow ℚ 1).val_inv
              rw [hinv, mul_one]
            _ = hilbSeries J * (PowerSeries.invOneSubPow ℚ 1 : PowerSeries ℚ) := by
              rw [← mul_assoc, hser_rel]
            _ = (pJ : PowerSeries ℚ) *
                  (PowerSeries.invOneSubPow ℚ (rJ + 1) : PowerSeries ℚ) := by
              rw [hserJ, mul_assoc, ← Units.val_mul, ← PowerSeries.invOneSubPow_add]
        obtain ⟨hhsI_eq, hevI⟩ := hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserI
        have hne_hpJ : Polynomial.hilbertPoly pJ (rJ + 1) ≠ 0 := hhsJ_eq ▸ hhsJ_ne
        obtain ⟨hne_hpI, hdeg_step, htop_step⟩ := hilbertPoly_succ_deg_and_top hne_hpJ
        have hhsI_ne : hsPoly I ≠ 0 := hhsI_eq ▸ hne_hpI
        have hdegI_eq : (hsPoly I).natDegree = (hsPoly J).natDegree + 1 := by
          rw [hhsI_eq, hhsJ_eq, hdeg_step]
        have hdimI : ((hsPoly I).natDegree : WithBot ℕ∞) =
            ringKrullDim (MvPolynomial σ K ⧸ I) := by
          rw [← ringKrullDim_quotient_sup_X_add_one hI hXi, ← hdimJ, hdegI_eq]
          norm_cast
        have htopI_eq : ((hsPoly I).natDegree.factorial : ℚ) * (hsPoly I).leadingCoeff =
            (hsMultiplicity J : ℚ) := by
          rw [hhsI_eq, htop_step, ← hhsJ_eq, htopJ]
        have hmultI_eq : hsMultiplicity I = hsMultiplicity J :=
          hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq htopI_eq
        refine ⟨⟨rJ + 1, pJ, hserI⟩, ⟨pJ.natDegree, hevI⟩, hhsI_ne, hdimI,
          by rw [hmultI_eq, htopI_eq], hmultI_eq ▸ hmultJ_pos, fun d hd ↦ ?_⟩
        have htop_eq : topMinimalPrimes I d =
            if (hsPoly I).natDegree = d then {I} else ∅ := by
          ext p
          rw [mem_topMinimalPrimes, Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff]
          split_ifs with heqd
          · subst heqd
            simp only [Finset.mem_singleton, and_iff_left_iff_imp]
            intro hp; subst hp; exact hdimI.symm
          · simp only [Finset.notMem_empty, iff_false, not_and]
            rintro rfl
            rw [← hdimI]
            exact_mod_cast heqd
        rw [htop_eq]
        split_ifs with heqd
        · subst heqd
          simp only [Finset.sum_singleton, primaryMultNat_eq_toNat, primaryMultiplicity_self,
            ENat.toNat_one, Nat.cast_one, one_mul]
          rw [← Polynomial.leadingCoeff, hmultI_eq, htopI_eq]
        · have hlt : (hsPoly I).natDegree < d := by
            have hle : (hsPoly I).natDegree ≤ d := by
              rw [← hdimI] at hd
              exact_mod_cast hd
            exact lt_of_le_of_ne hle heqd
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · -- Case 2: `I` is not prime. Choose a maximal homogeneous colon `P = I.colon {g}`.
      let S_col : Set (Ideal (MvPolynomial σ K)) :=
        {Q | ∃ (dg : ℕ) (g : MvPolynomial σ K), g.IsHomogeneous dg ∧ g ∉ I ∧ Q = I.colon {g}}
      have hS_ne : S_col.Nonempty := ⟨I.colon {1}, 0, 1, isHomogeneous_one σ K,
        mt (Ideal.eq_top_iff_one I).mpr hne, rfl⟩
      obtain ⟨P, hPS, hP_max⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S_col hS_ne
      obtain ⟨dg, g, hg_hom, hg_not_I, rfl⟩ := hPS
      set P := I.colon ({g} : Set (MvPolynomial σ K))
      set J := I ⊔ Ideal.span ({g} : Set (MvPolynomial σ K))
      have hP_hom : P.IsHomogeneous (homogeneousSubmodule σ K) :=
        isHomogeneous_colon_singleton hI hg_hom
      have hP_ne_top : P ≠ ⊤ := by
        intro htop
        have h1 : (1 : MvPolynomial σ K) ∈ P := htop ▸ Submodule.mem_top
        rw [Submodule.mem_colon_singleton, one_smul] at h1
        exact hg_not_I h1
      have hP_prime : P.IsPrime := by
        refine hP_hom.isPrime_of_homogeneous_mem_or_mem hP_ne_top ?_
        rintro a b ⟨da, ha⟩ ⟨db, hb⟩ hab
        by_contra! hnot
        rcases hnot with ⟨haP, hbP⟩
        have hbg_not_I : b * g ∉ I := by
          intro hmem
          apply hbP
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact hmem
        have hbg_hom : (b * g).IsHomogeneous (db + dg) := hb.mul hg_hom
        have hQ_mem : I.colon ({b * g} : Set (MvPolynomial σ K)) ∈ S_col :=
          ⟨db + dg, b * g, hbg_hom, hbg_not_I, rfl⟩
        have hP_le : P ≤ I.colon ({b * g} : Set (MvPolynomial σ K)) := by
          intro r hr
          rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
          have h1 : r * (b * g) = b * (r * g) := by ring
          rw [h1]
          exact I.mul_mem_left b hr
        have hP_eq : P = I.colon ({b * g} : Set (MvPolynomial σ K)) :=
          (lt_or_eq_of_le hP_le).resolve_left (hP_max _ hQ_mem)
        apply haP
        rw [hP_eq, Submodule.mem_colon_singleton, smul_eq_mul, ← mul_assoc]
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hab
        exact hab
      have hI_le_P : I ≤ P := fun x hx ↦ by
        rw [Submodule.mem_colon_singleton, smul_eq_mul]
        exact I.mul_mem_right g hx
      have hI_lt_P : I < P := lt_of_le_of_ne hI_le_P fun heq ↦ hI_prime (heq ▸ hP_prime)
      have hI_lt_J : I < J := lt_of_le_of_ne le_sup_left fun heq ↦
        hg_not_I (heq.symm ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self g))
      have hJ_hom : J.IsHomogeneous (homogeneousSubmodule σ K) := by
        refine Ideal.IsHomogeneous.sup hI (Ideal.homogeneous_span _ _ fun y hy ↦ ?_)
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact ⟨dg, hg_hom⟩
      obtain ⟨⟨rP, pP, hserP⟩, _, hhsP_ne, hdimP, htopP, hmultP_pos, hassocP⟩ :=
        ih P hI_lt_P hP_hom hP_ne_top
      have hhsP_eq : hsPoly P = Polynomial.hilbertPoly pP (rP + 1) :=
        (hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserP).1
      have hser_split : hilbSeries I = hilbSeries J + PowerSeries.X ^ dg * hilbSeries P :=
        hilbSeries_eq_add_X_pow_mul_colon hI hg_hom
      have hdim_split : ringKrullDim (MvPolynomial σ K ⧸ I) =
          max (ringKrullDim (MvPolynomial σ K ⧸ J)) (ringKrullDim (MvPolynomial σ K ⧸ P)) :=
        ringKrullDim_quotient_eq_sup_colon I g
      by_cases hJ_top : J = ⊤
      · -- Subcase 2a: `J = ⊤`, so `hilbSeries I = X^dg * hilbSeries P`.
        have hserI : hilbSeries I =
            ((Polynomial.X ^ dg * pP : Polynomial ℚ) : PowerSeries ℚ) *
              (PowerSeries.invOneSubPow ℚ rP : PowerSeries ℚ) := by
          rw [hser_split, hJ_top, hilbSeries_top, zero_add, hserP, ← mul_assoc]
          simp [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
        obtain ⟨hhsI_eq, hevI⟩ := hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserI
        obtain ⟨hneI, hdegI, htopI⟩ := hilbertPoly_X_pow_mul_deg_and_top dg (hhsP_eq ▸ hhsP_ne)
        rw [← hhsI_eq] at hneI hdegI htopI
        rw [← hhsP_eq] at hdegI htopI
        have hdimJ_bot : ringKrullDim (MvPolynomial σ K ⧸ J) = ⊥ := by
          rw [hJ_top]
          exact ringKrullDim_eq_bot_of_subsingleton
        have hdimI_eq_P : ringKrullDim (MvPolynomial σ K ⧸ I) =
            ringKrullDim (MvPolynomial σ K ⧸ P) := by
          rw [hdim_split, hdimJ_bot, max_eq_right bot_le]
        have hdimI : ((hsPoly I).natDegree : WithBot ℕ∞) =
            ringKrullDim (MvPolynomial σ K ⧸ I) := by
          rw [hdegI, hdimP, hdimI_eq_P]
        have hmultI_eq : hsMultiplicity I = hsMultiplicity P :=
          hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq (htopI.trans htopP)
        refine ⟨⟨rP, Polynomial.X ^ dg * pP, hserI⟩, ⟨(Polynomial.X ^ dg * pP).natDegree, hevI⟩,
          hneI, hdimI, by rw [hmultI_eq, htopI, htopP], hmultI_eq ▸ hmultP_pos, fun d hd ↦ ?_⟩
        have hcoeff_eq : (hsPoly I).coeff d = (hsPoly P).coeff d := by
          rw [hhsI_eq, hhsP_eq]
          apply hilbertPoly_X_pow_mul_coeff_eq_of_ge dg
          rw [← hhsP_eq]
          have hle : ((hsPoly P).natDegree : WithBot ℕ∞) ≤ d :=
            hdimP.trans_le (hdimI_eq_P ▸ hd)
          exact_mod_cast hle
        rw [hcoeff_eq, hassocP d (hdimI_eq_P ▸ hd)]
        have htop_eq : topMinimalPrimes I d = topMinimalPrimes P d := by
          ext q
          simp only [mem_topMinimalPrimes, Ideal.minimalPrimes_eq_subsingleton_self,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨hq_min, hq_dim⟩
            have : q.IsPrime := hq_min.1.1
            have hPq : P ≤ q := fun r hr ↦ by
              have hnot_g : g ∉ q := fun hgq ↦ by
                have hJq : J ≤ q :=
                  sup_le hq_min.1.2 ((Ideal.span_singleton_le_iff_mem q).mpr hgq)
                exact hq_min.1.1.ne_top (top_unique (hJ_top ▸ hJq))
              rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
              exact (hq_min.1.1.mem_or_mem (hq_min.1.2 hr)).resolve_right hnot_g
            have hEq : q = P := by
              by_contra hne_qP
              have hlt := TauCeti.ringKrullDim_quotient_add_one_le_of_lt
                (lt_of_le_of_ne hPq (Ne.symm hne_qP))
              rw [hq_dim, ← hdimP] at hlt
              have hle : (hsPoly P).natDegree ≤ d := by
                have h1 : ((hsPoly P).natDegree : WithBot ℕ∞) ≤ d :=
                  hdimP.trans_le (hdimI_eq_P ▸ hd)
                exact_mod_cast h1
              have hlt' : d + 1 ≤ (hsPoly P).natDegree := by exact_mod_cast hlt
              omega
            exact ⟨hEq, hq_dim⟩
          · rintro ⟨rfl, hP_dim⟩
            refine ⟨⟨⟨hP_prime, hI_le_P⟩, fun Q ⟨hQp, hIQ⟩ _ ↦ ?_⟩, hP_dim⟩
            have hnot_g : g ∉ Q := fun hgQ ↦
              hQp.ne_top (top_unique (hJ_top ▸
                sup_le hIQ ((Ideal.span_singleton_le_iff_mem Q).mpr hgQ)))
            intro r hr
            rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr
            exact (hQp.mem_or_mem (hIQ hr)).resolve_right hnot_g
        rw [htop_eq]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqp : q.IsPrime := (mem_topMinimalPrimes.mp hq).1.1.1
        congr 1
        rw [primaryMultNat_eq_toNat, primaryMultNat_eq_toNat,
          primaryMultiplicity_eq_add_colon_sup I q g]
        have hnotJ : ¬ J ≤ q := fun hJq ↦ hqp.ne_top (top_unique (hJ_top ▸ hJq))
        rw [primaryMultiplicity_eq_zero_of_not_le hnotJ, add_zero]
      · -- Subcase 2b: `J ≠ ⊤`. Apply IH to both `J` and `P`.
        obtain ⟨⟨rJ, pJ, hserJ⟩, _, hhsJ_ne, hdimJ, htopJ, hmultJ_pos, hassocJ⟩ :=
          ih J hI_lt_J hJ_hom hJ_top
        have hhsJ_eq : hsPoly J = Polynomial.hilbertPoly pJ (rJ + 1) :=
          (hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserJ).1
        set rM : ℕ := max rJ rP
        let pJ' : Polynomial ℚ := pJ * (1 - Polynomial.X) ^ (rM - rJ)
        let pP' : Polynomial ℚ := Polynomial.X ^ dg * pP * (1 - Polynomial.X) ^ (rM - rP)
        have hserJ' : hilbSeries J =
            (pJ' : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ rM : PowerSeries ℚ) := by
          have hr : rJ + (rM - rJ) = rM := Nat.add_sub_of_le (le_max_left _ _)
          have hpow_inv : (1 - PowerSeries.X : PowerSeries ℚ) ^ (rM - rJ) *
              (PowerSeries.invOneSubPow ℚ rM : PowerSeries ℚ) =
              (PowerSeries.invOneSubPow ℚ rJ : PowerSeries ℚ) := by
            rw [← PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ rJ
              (rM - rJ), hr]
          rw [hserJ]
          dsimp only [pJ']
          rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
            Polynomial.coe_X, mul_assoc, hpow_inv]
        have hserP' : PowerSeries.X ^ dg * hilbSeries P =
            (pP' : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ rM : PowerSeries ℚ) := by
          have hr : rP + (rM - rP) = rM := Nat.add_sub_of_le (le_max_right _ _)
          have hpow_inv : (1 - PowerSeries.X : PowerSeries ℚ) ^ (rM - rP) *
              (PowerSeries.invOneSubPow ℚ rM : PowerSeries ℚ) =
              (PowerSeries.invOneSubPow ℚ rP : PowerSeries ℚ) := by
            rw [← PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ rP
              (rM - rP), hr]
          rw [hserP]
          dsimp only [pP']
          rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow,
            Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, mul_assoc, mul_assoc,
            hpow_inv]
        have hserI : hilbSeries I =
            ((pJ' + pP' : Polynomial ℚ) : PowerSeries ℚ) *
              (PowerSeries.invOneSubPow ℚ rM : PowerSeries ℚ) := by
          rw [hser_split, hserJ', hserP', Polynomial.coe_add, add_mul]
        obtain ⟨hhsI_eq, hevI⟩ := hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserI
        have hhp_J : Polynomial.hilbertPoly pJ' (rM + 1) = hsPoly J := by
          have hr : rJ + 1 + (rM - rJ) = rM + 1 := by omega
          rw [← hr, Polynomial.hilbertPoly_mul_one_sub_pow_add, ← hhsJ_eq]
        have hhp_P : Polynomial.hilbertPoly pP' (rM + 1) =
            Polynomial.hilbertPoly (Polynomial.X ^ dg * pP) (rP + 1) := by
          have hr : rP + 1 + (rM - rP) = rM + 1 := by omega
          rw [← hr, Polynomial.hilbertPoly_mul_one_sub_pow_add]
        have hhsI_add : hsPoly I = hsPoly J +
            Polynomial.hilbertPoly (Polynomial.X ^ dg * pP) (rP + 1) := by
          rw [hhsI_eq, Polynomial.hilbertPoly_add_left, hhp_J, hhp_P]
        set Q_shift := Polynomial.hilbertPoly (Polynomial.X ^ dg * pP) (rP + 1)
        obtain ⟨_, hQ_deg, _⟩ := hilbertPoly_X_pow_mul_deg_and_top dg (hhsP_eq ▸ hhsP_ne)
        rw [← hhsP_eq] at hQ_deg
        set dM : ℕ := max (hsPoly J).natDegree (hsPoly P).natDegree
        have hdeg_le : (hsPoly I).natDegree ≤ dM := by
          rw [hhsI_add]
          exact (Polynomial.natDegree_add_le _ _).trans (by rw [hQ_deg])
        have hcoeff_Q_eq : Q_shift.coeff dM = (hsPoly P).coeff dM := by
          rw [hhsP_eq]
          exact hilbertPoly_X_pow_mul_coeff_eq_of_ge dg (hhsP_eq ▸ le_max_right _ _)
        set e_top : ℕ :=
          (if (hsPoly J).natDegree = dM then hsMultiplicity J else 0) +
            (if (hsPoly P).natDegree = dM then hsMultiplicity P else 0)
        have hcoeff_top : (dM.factorial : ℚ) * (hsPoly I).coeff dM = (e_top : ℚ) := by
          rw [hhsI_add, Polynomial.coeff_add, hcoeff_Q_eq, mul_add]
          dsimp only [e_top]
          rw [Nat.cast_add]
          congr 1
          · split_ifs with h
            · rw [← h, ← Polynomial.leadingCoeff, htopJ]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (le_max_left _ _) h),
                mul_zero, Nat.cast_zero]
          · split_ifs with h
            · rw [← h, ← Polynomial.leadingCoeff, htopP]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (le_max_right _ _) h),
                mul_zero, Nat.cast_zero]
        have he_pos : 1 ≤ e_top := by
          dsimp only [e_top]
          rcases max_choice (hsPoly J).natDegree (hsPoly P).natDegree with h | h
          · simp [dM, h]; omega
          · simp [dM, h]; omega
        have hcoeff_ne0 : (hsPoly I).coeff dM ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hcoeff_top
          have : e_top = 0 := by exact_mod_cast hcoeff_top.symm
          omega
        have hdegI_eq : (hsPoly I).natDegree = dM :=
          le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne0)
        have hhsI_ne : hsPoly I ≠ 0 := fun h0 ↦ hcoeff_ne0 (by simp [h0])
        have hdimI : ((hsPoly I).natDegree : WithBot ℕ∞) =
            ringKrullDim (MvPolynomial σ K ⧸ I) := by
          rw [hdegI_eq, hdim_split, ← hdimJ, ← hdimP]
          dsimp only [dM]
          rcases le_total (hsPoly J).natDegree (hsPoly P).natDegree with h | h
          · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
          · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
        have hmultI_eq : hsMultiplicity I = e_top :=
          hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq
            (by rw [Polynomial.leadingCoeff, hdegI_eq, hcoeff_top])
        refine ⟨⟨rM, pJ' + pP', hserI⟩, ⟨(pJ' + pP').natDegree, hevI⟩, hhsI_ne, hdimI,
          by rw [Polynomial.leadingCoeff, hdegI_eq, hcoeff_top, hmultI_eq],
          hmultI_eq ▸ he_pos, fun d hd ↦ ?_⟩
        have hdJ : ringKrullDim (MvPolynomial σ K ⧸ J) ≤ d :=
          (hdim_split ▸ le_max_left _ _).trans hd
        have hdP : ringKrullDim (MvPolynomial σ K ⧸ P) ≤ d :=
          (hdim_split ▸ le_max_right _ _).trans hd
        have hcoeff_d : (d.factorial : ℚ) * (hsPoly I).coeff d =
            (d.factorial : ℚ) * (hsPoly J).coeff d + (d.factorial : ℚ) * (hsPoly P).coeff d := by
          rw [hhsI_add, Polynomial.coeff_add, mul_add]
          congr 2
          rw [hhsP_eq]
          apply hilbertPoly_X_pow_mul_coeff_eq_of_ge dg
          rw [← hhsP_eq]
          have hle : ((hsPoly P).natDegree : WithBot ℕ∞) ≤ d := hdimP.trans_le hdP
          exact_mod_cast hle
        rw [hcoeff_d, hassocJ d hdJ, hassocP d hdP]
        have hsubJ : topMinimalPrimes J d ⊆ topMinimalPrimes I d := by
          intro q hq
          rw [mem_topMinimalPrimes] at hq ⊢
          refine ⟨⟨⟨hq.1.1.1, le_sup_left.trans hq.1.1.2⟩, fun Q ⟨hQp, hIQ⟩ hQq ↦ ?_⟩, hq.2⟩
          by_contra hnot
          have hlt := TauCeti.ringKrullDim_quotient_add_one_le_of_lt
            (lt_of_le_of_ne hQq fun h ↦ hnot h.ge)
          have hle := (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIQ)).trans
            hd
          rw [hq.2] at hlt
          have hlt' : d + 1 ≤ d := by exact_mod_cast hlt.trans hle
          omega
        have hsubP : topMinimalPrimes P d ⊆ topMinimalPrimes I d := by
          intro q hq
          rw [mem_topMinimalPrimes] at hq ⊢
          refine ⟨⟨⟨hq.1.1.1, hI_le_P.trans hq.1.1.2⟩, fun Q ⟨hQp, hIQ⟩ hQq ↦ ?_⟩, hq.2⟩
          by_contra hnot
          have hlt := TauCeti.ringKrullDim_quotient_add_one_le_of_lt
            (lt_of_le_of_ne hQq fun h ↦ hnot h.ge)
          have hle := (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hIQ)).trans
            hd
          rw [hq.2] at hlt
          have hlt' : d + 1 ≤ d := by exact_mod_cast hlt.trans hle
          omega
        have hsum_J : ∑ q ∈ topMinimalPrimes J d,
          (primaryMultNat J q : ℚ) * (hsMultiplicity q : ℚ) =
            ∑ q ∈ topMinimalPrimes I d, (primaryMultNat J q : ℚ) * (hsMultiplicity q : ℚ) := by
          refine Finset.sum_subset hsubJ fun q hqI hqJ ↦ ?_
          rw [mem_topMinimalPrimes] at hqI hqJ
          have hqp : q.IsPrime := hqI.1.1.1
          have hnot : ¬ J ≤ q := by
            intro hJq
            apply hqJ
            refine ⟨⟨⟨hqp, hJq⟩, fun Q ⟨hQp, hJQ⟩ hQq ↦ ?_⟩, hqI.2⟩
            exact hqI.1.2 ⟨hQp, le_sup_left.trans hJQ⟩ hQq
          rw [primaryMultNat_eq_toNat, primaryMultiplicity_eq_zero_of_not_le hnot]
          simp
        have hsum_P : ∑ q ∈ topMinimalPrimes P d,
          (primaryMultNat P q : ℚ) * (hsMultiplicity q : ℚ) =
            ∑ q ∈ topMinimalPrimes I d, (primaryMultNat P q : ℚ) * (hsMultiplicity q : ℚ) := by
          refine Finset.sum_subset hsubP fun q hqI hqP ↦ ?_
          rw [mem_topMinimalPrimes] at hqI hqP
          have hqp : q.IsPrime := hqI.1.1.1
          have hnot : ¬ P ≤ q := by
            intro hPq
            apply hqP
            refine ⟨⟨⟨hqp, hPq⟩, fun Q ⟨hQp, hPQ⟩ hQq ↦ ?_⟩, hqI.2⟩
            exact hqI.1.2 ⟨hQp, hI_le_P.trans hPQ⟩ hQq
          rw [primaryMultNat_eq_toNat, primaryMultiplicity_eq_zero_of_not_le hnot]
          simp
        rw [hsum_J, hsum_P, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq_min := (mem_topMinimalPrimes.mp hq).1
        have hqp : q.IsPrime := hq_min.1.1
        have hlt_top := (one_le_and_lt_top_primaryMultiplicity hq_min).2
        have hadd := primaryMultiplicity_eq_add_colon_sup I q g
        have hP_lt : primaryMultiplicity P q ≠ ⊤ := fun htop ↦
          hlt_top.ne (by rw [hadd, htop, top_add])
        have hJ_lt : primaryMultiplicity J q ≠ ⊤ := fun htop ↦
          hlt_top.ne (by rw [hadd, htop, add_top])
        have hnat_add : primaryMultNat I q = primaryMultNat J q + primaryMultNat P q := by
          rw [primaryMultNat_eq_toNat, primaryMultNat_eq_toNat, primaryMultNat_eq_toNat, hadd,
            ENat.toNat_add hP_lt hJ_lt, add_comm]
        rw [hnat_add, Nat.cast_add, add_mul]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Every proper homogeneous ideal `I` in `MvPolynomial σ K` has `1 ≤ hsMultiplicity I`. -/
theorem one_le_hsMultiplicity {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hne : I ≠ ⊤) :
    1 ≤ hsMultiplicity I :=
  (hsPoly_structure_of_isHomogeneous I hI hne).2.2.2.2.2.1

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a proper homogeneous ideal `I`, `(hsPoly I).natDegree = ringKrullDim (S ⧸ I)`. -/
theorem natDegree_hsPoly_eq_ringKrullDim {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hne : I ≠ ⊤) :
    ((hsPoly I).natDegree : WithBot ℕ∞) = ringKrullDim (MvPolynomial σ K ⧸ I) :=
  (hsPoly_structure_of_isHomogeneous I hI hne).2.2.2.1

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a proper homogeneous ideal `I`, `(deg hsPoly I)! · leadingCoeff (hsPoly I) = e(S / I)`. -/
theorem factorial_mul_leadingCoeff_hsPoly {σ K : Type*} [Field K] [Finite σ]
    {I : Ideal (MvPolynomial σ K)} (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hne : I ≠ ⊤) :
    ((hsPoly I).natDegree.factorial : ℚ) * (hsPoly I).leadingCoeff = (hsMultiplicity I : ℚ) :=
  (hsPoly_structure_of_isHomogeneous I hI hne).2.2.2.2.1

end HilbertSamuelStructure

section Proposition36

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Proposition 3.6 (Part 1, sharp equidimensional monotonicity)**
(, `alg-geom.tex:88-91`):
if `I ≤ J` are proper homogeneous ideals in `S = MvPolynomial σ K` with the same Krull dimension
`ringKrullDim (S ⧸ J) = ringKrullDim (S ⧸ I)`, then `e(S / J) ≤ e(S / I)`. -/
theorem hsMultiplicity_anti_of_ringKrullDim_eq {σ K : Type*} [Field K] [Finite σ]
    {I J : Ideal (MvPolynomial σ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K))
    (hIJ : I ≤ J) (hJne : J ≠ ⊤)
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ J) = ringKrullDim (MvPolynomial σ K ⧸ I)) :
    hsMultiplicity J ≤ hsMultiplicity I := by
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top hJne hIJ
  obtain ⟨_, ⟨NI, hNI⟩, _, hdimI, htopI, _, _⟩ := hsPoly_structure_of_isHomogeneous I hI hIne
  obtain ⟨_, ⟨NJ, hNJ⟩, _, hdimJ, htopJ, _, _⟩ := hsPoly_structure_of_isHomogeneous J hJ hJne
  have hdeg_eq : (hsPoly J).natDegree = (hsPoly I).natDegree := by
    have h : ((hsPoly J).natDegree : WithBot ℕ∞) = ((hsPoly I).natDegree : WithBot ℕ∞) := by
      rw [hdimJ, hdim, hdimI]
    exact_mod_cast h
  set d := (hsPoly I).natDegree
  have hdeg_sub : (hsPoly I - hsPoly J).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp [d, hdeg_eq])
  have hev_nonneg : ∀ n > max NI NJ, 0 ≤ (hsPoly I - hsPoly J).eval (n : ℚ) := by
    intro n hn
    rw [Polynomial.eval_sub, sub_nonneg, ← hNI n (lt_of_le_of_lt (le_max_left _ _) hn),
      ← hNJ n (lt_of_le_of_lt (le_max_right _ _) hn), coeff_cumHilbSeries, coeff_cumHilbSeries]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let f : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I k →ₗ[K]
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) J k :=
      ((Ideal.Quotient.factorₐ K hIJ).toLinearMap.domRestrict _).codRestrict _ fun x ↦ by
        obtain ⟨y, hy, hyx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp x.2
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨y, hy, by
          rw [LinearMap.domRestrict_apply, ← hyx]; rfl⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
      exact ⟨⟨Ideal.Quotient.mk I y, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hy⟩,
        Subtype.ext rfl⟩
    exact_mod_cast LinearMap.finrank_le_finrank_of_surjective hf_surj
  have hcoeff := coeff_nonneg_of_eventually_eval_nonneg hdeg_sub ⟨max NI NJ, hev_nonneg⟩
  rw [Polynomial.coeff_sub, sub_nonneg] at hcoeff
  have hmul : ((d.factorial : ℚ) * (hsPoly J).coeff d) ≤
      (d.factorial : ℚ) * (hsPoly I).coeff d :=
    mul_le_mul_of_nonneg_left hcoeff (by positivity)
  have hJ_val : (d.factorial : ℚ) * (hsPoly J).coeff d = (hsMultiplicity J : ℚ) := by
    rw [← hdeg_eq, ← Polynomial.leadingCoeff, htopJ]
  have hI_val : (d.factorial : ℚ) * (hsPoly I).coeff d = (hsMultiplicity I : ℚ) := by
    rw [← Polynomial.leadingCoeff, htopI]
  rw [hJ_val, hI_val] at hmul
  exact_mod_cast hmul

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Proposition 3.6 (Part 3: Hilbert–Samuel multiplicity of a homogeneous regular sequence)**
(, `alg-geom.tex:93-94`):
if `fs` is a list of homogeneous polynomials of positive degrees `d_1, ..., d_m ≥ 1` forming a
regular sequence in `S = MvPolynomial σ K`, then `e(S / (F_1, ..., F_m)) = ∏ d_i`. -/
theorem hsMultiplicity_ofList_of_isRegular {σ K : Type*} [Field K] [Finite σ]
    (fs : List (MvPolynomial σ K × ℕ))
    (hhom : ∀ p ∈ fs, p.1 ∈ homogeneousSubmodule σ K p.2 ∧ 1 ≤ p.2)
    (hreg : IsRingRegularSequence (MvPolynomial σ K) (fs.map Prod.fst)) :
    hsMultiplicity (Ideal.ofList (fs.map Prod.fst)) = (fs.map Prod.snd).prod := by
  have : Fintype σ := Fintype.ofFinite σ
  have hser := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℚ)
    (homogeneousSubmodule σ K) fs (fun p hp ↦ (hhom p hp).1) hreg.toIsWeaklyRegular
  have hbase : PowerSeries.mk (fun n ↦ (Module.finrank K (homogeneousSubmodule σ K n) : ℚ)) =
      (PowerSeries.invOneSubPow ℚ (Fintype.card σ) : PowerSeries ℚ) :=
    mk_finrank_homogeneousSubmodule_eq_invOneSubPow σ K
  rw [hbase] at hser
  let polyFactor (d : ℕ) : Polynomial ℚ := ∑ j ∈ Finset.range d, Polynomial.X ^ j
  have hfac (d : ℕ) : (1 - Polynomial.X : Polynomial ℚ) * polyFactor d = 1 - Polynomial.X ^ d := by
    dsimp only [polyFactor]
    rw [mul_comm]
    exact geom_sum_mul_neg Polynomial.X d
  let Q : Polynomial ℚ := (fs.map (fun p ↦ polyFactor p.2)).prod
  let P_num : Polynomial ℚ := (1 - Polynomial.X) ^ fs.length * Q
  have hP_coe : (P_num : PowerSeries ℚ) =
      (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℚ))).prod := by
    have haux : ∀ l : List (MvPolynomial σ K × ℕ),
        (((1 - Polynomial.X) ^ l.length * (l.map (fun p ↦ polyFactor p.2)).prod : Polynomial ℚ) :
          PowerSeries ℚ) =
        (l.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℚ))).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
        have hmul : (1 - Polynomial.X) * (1 - Polynomial.X) ^ l.length *
              (polyFactor a.2 * (l.map (fun p ↦ polyFactor p.2)).prod) =
            ((1 - Polynomial.X) * polyFactor a.2) *
              ((1 - Polynomial.X) ^ l.length * (l.map (fun p ↦ polyFactor p.2)).prod) := by ring
        rw [hmul, hfac a.2, Polynomial.coe_mul, ih, Polynomial.coe_sub, Polynomial.coe_one,
          Polynomial.coe_pow, Polynomial.coe_X]
    exact haux fs
  have hserI : hilbSeries (Ideal.ofList (fs.map Prod.fst)) =
      (P_num : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (Fintype.card σ) : PowerSeries ℚ) := by
    rw [hilbSeries_eq_mk, hser, hP_coe, mul_comm]
  obtain ⟨hhs_eq, _⟩ := hsPoly_eq_hilbertPoly_of_hilbSeries_eq hserI
  have hQ_eval1 : Q.eval 1 = ((fs.map Prod.snd).prod : ℚ) := by
    have haux : ∀ l : List (MvPolynomial σ K × ℕ),
        (l.map (fun p ↦ polyFactor p.2)).prod.eval 1 = ((l.map Prod.snd).prod : ℚ) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Nat.cast_mul, ih]
        congr 1
        simp [polyFactor]
    exact haux fs
  have hprod_pos : 0 < (fs.map Prod.snd).prod := by
    have haux : ∀ l : List (MvPolynomial σ K × ℕ),
        (∀ p ∈ l, 1 ≤ p.2) → 0 < (l.map Prod.snd).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        have ha : 0 < a.2 := hl a (by simp)
        have hlt : 0 < (l.map Prod.snd).prod := ih fun p hp ↦ hl p (by simp [hp])
        exact Nat.mul_pos ha hlt
    exact haux fs fun p hp ↦ (hhom p hp).2
  have hQ_ne1 : Q.eval 1 ≠ 0 := by
    rw [hQ_eval1]
    exact_mod_cast hprod_pos.ne'
  have hI_ne_top : Ideal.ofList (fs.map Prod.fst) ≠ ⊤ := fun htop ↦
    hreg.top_ne_smul (by simp [htop])
  have hlen_le : fs.length ≤ Fintype.card σ := by
    obtain ⟨m, _, hIm⟩ := Ideal.exists_le_maximal _ hI_ne_top
    obtain ⟨p, hp_min, _⟩ := Ideal.exists_minimalPrimes_le hIm
    have hht := (associatedPrimes_eq_minimalPrimes_and_height_of_isWeaklyRegular
      hreg.toIsWeaklyRegular).2 p hp_min
    have hle_dim := Ideal.height_le_ringKrullDim_of_ne_top hp_min.1.1.ne_top
    rw [hht, List.length_map, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card] at hle_dim
    exact_mod_cast hle_dim
  have hP_ne : P_num ≠ 0 := by
    dsimp only [P_num]
    refine mul_ne_zero (pow_ne_zero _ ?_) (fun h0 ↦ hQ_ne1 (by simp [h0]))
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hP_factor : P_num =
      (Polynomial.X - Polynomial.C (1 : ℚ)) ^ fs.length *
        ((-1 : Polynomial ℚ) ^ fs.length * Q) := by
    dsimp only [P_num]
    rw [← mul_assoc, ← mul_pow]
    congr 2
    simp [sub_eq_add_neg, add_comm]
  have hrm : P_num.rootMultiplicity 1 = fs.length := by
    rw [hP_factor, Polynomial.rootMultiplicity_mul (hP_factor ▸ hP_ne),
      Polynomial.rootMultiplicity_X_sub_C_pow,
      Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hQ_ne1]), add_zero]
  have hrm_lt : P_num.rootMultiplicity 1 < Fintype.card σ + 1 := by omega
  obtain ⟨hdeg, _, q, hq1, _, htop⟩ := hilbertPoly_natDegree_and_top_coeff hP_ne hrm_lt
  have hq_eq : q = (-1 : Polynomial ℚ) ^ fs.length * Q := by
    have hmul : (Polynomial.X - Polynomial.C (1 : ℚ)) ^ fs.length * q =
        (Polynomial.X - Polynomial.C (1 : ℚ)) ^ fs.length *
          ((-1 : Polynomial ℚ) ^ fs.length * Q) := by
      calc
        (Polynomial.X - Polynomial.C (1 : ℚ)) ^ fs.length * q
            = (Polynomial.X - Polynomial.C (1 : ℚ)) ^ P_num.rootMultiplicity 1 * q := by rw [hrm]
        _ = P_num := hq1.symm
        _ = (Polynomial.X - Polynomial.C (1 : ℚ)) ^ fs.length *
              ((-1 : Polynomial ℚ) ^ fs.length * Q) := hP_factor
    exact mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 1)) hmul
  apply hsMultiplicity_eq_of_factorial_mul_leadingCoeff_eq
  rw [hhs_eq, Polynomial.leadingCoeff, hdeg, htop, hq_eq, hrm]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    ← mul_assoc, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow, one_mul, hQ_eval1]

/-- **Proposition 3.6 (Part 2: Hilbert–Samuel multiplicity of a principal homogeneous ideal)**
(, `alg-geom.tex:92`):
if `F ∈ homogeneousSubmodule σ K d` is a nonzero homogeneous polynomial of degree `d ≥ 1`, then
`e(S / (F)) = d`. -/
theorem hsMultiplicity_span_singleton {σ K : Type*} [Field K] [Finite σ]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F ∈ homogeneousSubmodule σ K d) (hd : 1 ≤ d)
    (hF0 : F ≠ 0) :
    hsMultiplicity (Ideal.span ({F} : Set (MvPolynomial σ K))) = d := by
  have hF_hom : F.IsHomogeneous d := hF
  have hproper : Ideal.span ({F} : Set (MvPolynomial σ K)) ≠ ⊤ := by
    intro htop
    have hle : Ideal.span ({F} : Set (MvPolynomial σ K)) ≤
        RingHom.ker MvPolynomial.constantCoeff :=
      (Ideal.span_singleton_le_iff_mem _).mpr (hF_hom.constantCoeff_eq_zero (by omega))
    have h1 : (1 : MvPolynomial σ K) ∈ RingHom.ker MvPolynomial.constantCoeff :=
      hle (htop ▸ Submodule.mem_top)
    simp at h1
  have hreg : IsRingRegularSequence (MvPolynomial σ K) [F] := by
    change RingTheory.Sequence.IsRegular (MvPolynomial σ K) [F]
    rw [TauCeti.isRegular_cons_iff_isRegular_quotient]
    refine ⟨IsSMulRegular.of_ne_zero hF0, ?_⟩
    simp only [List.map_nil]
    have : Nontrivial (MvPolynomial σ K ⧸ Ideal.span {F}) :=
      Ideal.Quotient.nontrivial_iff.mpr hproper
    exact RingTheory.Sequence.IsRegular.nil _ _
  have h := hsMultiplicity_ofList_of_isRegular [(F, d)]
    (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨hF, hd⟩)
    (by simpa using hreg)
  rw [List.map_cons, List.map_nil, Ideal.ofList_singleton] at h
  simpa using h

/-- Special case of Proposition 3.6(3): for coprime quadratic forms `Q₁, Q₂ ∈ S_2`,
`e(S / (Q₁, Q₂)) = 4` (`alg-geom.tex:121`). -/
theorem hsMultiplicity_pair_quadForms {σ K : Type*} [Field K] [Finite σ]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hcop : IsRelPrime Q₁ Q₂) :
    hsMultiplicity (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial σ K))) = 4 := by
  have hreg := coprime_quadForms_isRegular hQ₁ hQ₂ hcop
  have h := hsMultiplicity_ofList_of_isRegular [(Q₁, 2), (Q₂, 2)]
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨hQ₁, by omega⟩
      · exact ⟨hQ₂, by omega⟩)
    (by simpa using hreg)
  rw [List.map_cons, List.map_cons, List.map_nil, ofList_pair_eq_span] at h
  simpa using h

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Case-1 counterexample to the literal unguarded statement of Proposition 3.6(1)**
(`alg-geom.tex:91`):
in `ℚ[X 0, X 1]`, the homogeneous ideals `I = (X 0)` and `J = (X 0, X 1 ^ 4)` satisfy `I ≤ J`,
yet `e(S / I) = 1 < 4 = e(S / J)` because `dim(S / J) = 0 < 1 = dim(S / I)`. -/
theorem not_hsMultiplicity_mono_literal :
    ∃ (I J : Ideal (MvPolynomial (Fin 2) ℚ)),
      I.IsHomogeneous (homogeneousSubmodule (Fin 2) ℚ) ∧
      J.IsHomogeneous (homogeneousSubmodule (Fin 2) ℚ) ∧
      I ≤ J ∧ J ≠ ⊤ ∧ hsMultiplicity I < hsMultiplicity J := by
  let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0}
  let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0, X 1 ^ 4}
  have hI_hom : I.IsHomogeneous (homogeneousSubmodule (Fin 2) ℚ) :=
    Ideal.homogeneous_span _ _ fun y hy ↦ by
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact ⟨1, isHomogeneous_X ℚ 0⟩
  have hJ_hom : J.IsHomogeneous (homogeneousSubmodule (Fin 2) ℚ) :=
    Ideal.homogeneous_span _ _ fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact ⟨1, isHomogeneous_X ℚ 0⟩
      · exact ⟨4, (isHomogeneous_X ℚ 1).pow 4⟩
  have hIJ : I ≤ J := Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
  have hJne : J ≠ ⊤ := by
    intro htop
    have hle : J ≤ RingHom.ker MvPolynomial.constantCoeff := by
      rw [Ideal.span_le]
      rintro y (rfl | rfl) <;> simp
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ RingHom.ker MvPolynomial.constantCoeff :=
      hle (htop ▸ Submodule.mem_top)
    simp at h1
  have hmultI : hsMultiplicity I = 1 :=
    hsMultiplicity_span_singleton (isHomogeneous_X ℚ 0) le_rfl (MvPolynomial.X_ne_zero 0)
  have hregJ : IsRingRegularSequence (MvPolynomial (Fin 2) ℚ) [X 0, X 1 ^ 4] := by
    change RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ) [X 0, X 1 ^ 4]
    rw [TauCeti.isRegular_cons_iff_isRegular_quotient]
    refine ⟨IsSMulRegular.of_ne_zero (MvPolynomial.X_ne_zero 0), ?_⟩
    simp only [List.map_cons, List.map_nil]
    rw [TauCeti.isRegular_cons_iff_isRegular_quotient]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : X 1 ^ 4 * (a - b) ∈ Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) ℚ)) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, mul_sub, sub_eq_zero]
        exact hxy
      rw [Ideal.mem_span_singleton] at hmem
      have hX0_prime : Prime (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms (isHomogeneous_X ℚ 0) (MvPolynomial.X_ne_zero 0))
      have hnot_dvd : ¬ (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ X 1 ^ 4 := by
        intro hdvd
        have h1 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ X 1 := hX0_prime.dvd_of_dvd_pow hdvd
        obtain ⟨q, hq⟩ := h1
        have hev := congrArg (MvPolynomial.eval ![0, 1]) hq
        simp at hev
      have hdvd : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ a - b :=
        (hX0_prime.dvd_or_dvd hmem).resolve_left hnot_dvd
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        at hdvd
      exact hdvd
    · simp only [List.map_nil]
      have hproper' : Ideal.span ({Ideal.Quotient.mk I (X 1 ^ 4)} :
          Set (MvPolynomial (Fin 2) ℚ ⧸ I)) ≠ ⊤ := by
        intro htop
        apply hJne
        rw [Ideal.eq_top_iff_one] at htop ⊢
        have hmap : Ideal.span ({Ideal.Quotient.mk I (X 1 ^ 4)} :
              Set (MvPolynomial (Fin 2) ℚ ⧸ I)) =
            (Ideal.span ({X 1 ^ 4} : Set (MvPolynomial (Fin 2) ℚ))).map (Ideal.Quotient.mk I) := by
          rw [Ideal.map_span, Set.image_singleton]
        rw [hmap] at htop
        have hcomap : (1 : MvPolynomial (Fin 2) ℚ) ∈
            ((Ideal.span ({X 1 ^ 4} : Set _)).map (Ideal.Quotient.mk I)).comap
              (Ideal.Quotient.mk I) := Ideal.mem_comap.mpr htop
        rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
          sup_comm] at hcomap
        dsimp only [I] at hcomap
        rw [← Ideal.span_union, Set.singleton_union] at hcomap
        exact hcomap
      have : Nontrivial ((MvPolynomial (Fin 2) ℚ ⧸ I) ⧸
          Ideal.span ({Ideal.Quotient.mk I (X 1 ^ 4)} : Set (MvPolynomial (Fin 2) ℚ ⧸ I))) :=
        Ideal.Quotient.nontrivial_iff.mpr hproper'
      exact RingTheory.Sequence.IsRegular.nil _ _
  have hmultJ : hsMultiplicity J = 4 := by
    let fs : List (MvPolynomial (Fin 2) ℚ × ℕ) := [(X 0, 1), (X 1 ^ 4, 4)]
    have h := hsMultiplicity_ofList_of_isRegular fs
      (by
        intro p hp
        simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨isHomogeneous_X ℚ 0, le_rfl⟩
        · exact ⟨(isHomogeneous_X ℚ 1).pow 4, by omega⟩)
      (by simpa [fs] using hregJ)
    have hI_eq : Ideal.ofList (fs.map Prod.fst) = J := by
      dsimp only [fs, J]
      rw [List.map_cons, List.map_cons, List.map_nil, ofList_pair_eq_span]
    rw [hI_eq] at h
    simpa [fs] using h
  exact ⟨I, J, hI_hom, hJ_hom, hIJ, hJne, by omega⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Proposition 3.6 (Part 4: Associativity formula for a homogeneous regular sequence)**
(, `alg-geom.tex:94-95`):
if `fs` is a homogeneous regular sequence in `S = MvPolynomial σ K` and
`I = Ideal.ofList (fs.map Prod.fst)`, then
`e(S / I) = ∑_{p ∈ I.minimalPrimes} m(p) · e(S / p)`. -/
theorem hsMultiplicity_eq_sum_minimalPrimes_of_isRegular {σ K : Type*} [Field K] [Finite σ]
    (fs : List (MvPolynomial σ K × ℕ))
    (hhom : ∀ p ∈ fs, p.1 ∈ homogeneousSubmodule σ K p.2)
    (hreg : IsRingRegularSequence (MvPolynomial σ K) (fs.map Prod.fst)) :
    let I := Ideal.ofList (fs.map Prod.fst)
    hsMultiplicity I =
      ∑ p ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ K) I).toFinset,
        primaryMultNat I p * hsMultiplicity p := by
  classical
  let I := Ideal.ofList (fs.map Prod.fst)
  change hsMultiplicity I =
    ∑ p ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ K) I).toFinset,
      primaryMultNat I p * hsMultiplicity p
  have hI_hom : I.IsHomogeneous (homogeneousSubmodule σ K) :=
    TauCeti.GradedAlgebra.isHomogeneous_ofList (homogeneousSubmodule σ K) hhom
  have hI_ne_top : I ≠ ⊤ := fun htop ↦ hreg.top_ne_smul (by simp [I, htop])
  obtain ⟨_, _, _, hdimI, htopI, _, hassoc⟩ := hsPoly_structure_of_isHomogeneous I hI_hom hI_ne_top
  set d := (hsPoly I).natDegree
  have hht := (associatedPrimes_eq_minimalPrimes_and_height_of_isWeaklyRegular
    hreg.toIsWeaklyRegular).2
  have hdim_p : ∀ p ∈ I.minimalPrimes, ringKrullDim (MvPolynomial σ K ⧸ p) = d := by
    intro p hp
    have : p.IsPrime := hp.1.1
    have hsum_all : ∀ q ∈ I.minimalPrimes,
        ringKrullDim (MvPolynomial σ K ⧸ q) = ringKrullDim (MvPolynomial σ K ⧸ p) := by
      intro q hq
      have : q.IsPrime := hq.1.1
      have hfq := Ideal.height_add_ringKrullDim_quotient_of_finiteType K q
      have hfp := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
      rw [hht q hq] at hfq
      rw [hht p hp] at hfp
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ringKrullDim (MvPolynomial σ K) = N := by
        rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
          ringKrullDim_eq_zero_of_field, zero_add]
        exact ⟨Nat.card σ, rfl⟩
      obtain ⟨dq, hdq⟩ : ∃ dq : ℕ, ringKrullDim (MvPolynomial σ K ⧸ q) = dq :=
        ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg K _⟩
      obtain ⟨dp, hdp⟩ : ∃ dp : ℕ, ringKrullDim (MvPolynomial σ K ⧸ p) = dp :=
        ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg K _⟩
      rw [hN, hdq] at hfq
      rw [hN, hdp] at hfp
      have hfq' : (fs.map Prod.fst).length + dq = N := by exact_mod_cast hfq
      have hfp' : (fs.map Prod.fst).length + dp = N := by exact_mod_cast hfp
      rw [hdq, hdp]
      exact_mod_cast (show dq = dp by omega)
    have hI_eq_p : ringKrullDim (MvPolynomial σ K ⧸ I) = ringKrullDim (MvPolynomial σ K ⧸ p) := by
      rw [ringKrullDim_quotient_eq_iSup_minimalPrimes]
      apply le_antisymm
      · exact iSup₂_le fun q hq ↦ (hsum_all q hq).le
      · exact le_iSup₂ (f := fun q (_ : q ∈ I.minimalPrimes) ↦
          ringKrullDim (MvPolynomial σ K ⧸ q)) p hp
    rw [← hI_eq_p, ← hdimI]
  have htop_eq : topMinimalPrimes I d =
      (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ K) I).toFinset := by
    ext p
    simp only [mem_topMinimalPrimes, Set.Finite.mem_toFinset, and_iff_left_iff_imp]
    exact hdim_p p
  have hq_eq := hassoc d hdimI.ge
  rw [htop_eq, ← Polynomial.leadingCoeff, htopI] at hq_eq
  exact_mod_cast hq_eq

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- For a homogeneous primary ideal `q` with prime radical `p = q.radical` in `MvPolynomial σ K`,
`e(S / q) = m(p) · e(S / p)` (`alg-geom.tex:161`). -/
theorem hsMultiplicity_of_isPrimary {σ K : Type*} [Field K] [Finite σ]
    {q : Ideal (MvPolynomial σ K)} (hq_hom : q.IsHomogeneous (homogeneousSubmodule σ K))
    (hq_prim : q.IsPrimary) :
    hsMultiplicity q = primaryMultNat q q.radical * hsMultiplicity q.radical := by
  have hq_ne_top : q ≠ ⊤ := hq_prim.1
  have hp_prime : q.radical.IsPrime := Ideal.isPrime_radical hq_prim
  have hmin : q.minimalPrimes = {q.radical} := by
    rw [← Ideal.radical_minimalPrimes, Ideal.minimalPrimes_eq_subsingleton_self]
  obtain ⟨_, _, _, hdimq, htopq, _, hassoc⟩ := hsPoly_structure_of_isHomogeneous q hq_hom hq_ne_top
  set d := (hsPoly q).natDegree
  have hdim_rad : ringKrullDim (MvPolynomial σ K ⧸ q.radical) = d := by
    have h1 : ringKrullDim (MvPolynomial σ K ⧸ q) =
        ringKrullDim (MvPolynomial σ K ⧸ q.radical) := by
      rw [ringKrullDim_quotient_eq_iSup_minimalPrimes, hmin]
      simp
    rw [← h1, ← hdimq]
  have htop_eq : topMinimalPrimes q d = {q.radical} := by
    ext p
    rw [mem_topMinimalPrimes, hmin, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨And.left, fun h ↦ ⟨h, h ▸ hdim_rad⟩⟩
  have hq_eq := hassoc d hdimq.ge
  rw [htop_eq, Finset.sum_singleton, ← Polynomial.leadingCoeff, htopq] at hq_eq
  exact_mod_cast hq_eq

end Proposition36

end Papers.arxiv_2203_05532
