module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07961.Besicovitch

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Blömer's Lemma, Joint Transitivity, and RIT Soundness (`arXiv:2202.07961`)

This module formalizes Blömer's radical irreducibility lemma (`conp.tex:87`), joint transitivity of
the Galois group (`lem:jtrans`), and soundness of finite-field evaluation (`th:RIT-soundess`) from
Section 3 of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity Testing for Radical
Expressions"* (`arXiv:2202.07961`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Polynomial NumberField
open scoped IntermediateField NumberField

namespace Papers.arxiv_2202_07961

/-! ### 3. Blömer's Lemma 4.6 (`conp.tex:87`) -/

/-- **Blömer Lemma 4.6** (`conp.tex:87`): if `a₁, ..., a_k > 0` are pairwise coprime and
`X ^ d_i - a_i` is irreducible over `ℚ` for each `i`, then `X ^ d_i - a_i` remains irreducible over
`L_{i-1} = ℚ(a₁^(1/d₁), ..., a_{i-1}^(1/d_{i-1})) ⊆ ℝ`. -/
theorem irreducible_X_pow_sub_over_prev_realRadicalField {k : ℕ} {d a : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 < a i)
    (hcop : Pairwise fun i j => Nat.Coprime (a i) (a j))
    (hirr : ∀ i, Irreducible (Polynomial.X ^ d i - Polynomial.C (a i : ℚ)))
    (i : Fin k) :
    let Lprev : IntermediateField ℚ ℝ :=
      IntermediateField.adjoin ℚ
        (Set.range fun j : Fin i.val => realRadical (d ⟨j.val, lt_trans j.isLt i.isLt⟩)
          (a ⟨j.val, lt_trans j.isLt i.isLt⟩))
    Irreducible (Polynomial.X ^ d i - Polynomial.C (a i : Lprev) : Polynomial Lprev) := by
  intro Lprev
  refine irreducible_X_pow_sub_C_real_subfield Lprev (a := (a i : Lprev))
    (by change (0 : ℝ) < (a i : ℝ); exact Nat.cast_pos.mpr (ha i)) (hd i) ?_
  intro p hp hp_dvd x hx
  have hnotQ : ∀ w : ℚ, w ^ p ≠ (a i : ℚ) :=
    pow_ne_of_irreducible_X_pow_sub_C (hirr i) hp_dvd hp.ne_one
  let S : Finset ℕ := (Finset.univ : Finset (Fin i.val)).biUnion
    fun j => (a ⟨j.val, lt_trans j.isLt i.isLt⟩).primeFactors
  let r := S.card
  let eS : Fin r ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q : Fin r → ℕ := fun u => (eS u).1
  have hq_prime : ∀ u, (q u).Prime := fun u => by
    have hmem := (eS u).2
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨j, _, hj⟩
    exact Nat.prime_of_mem_primeFactors hj
  have hq_inj : Function.Injective q := fun u v huv => eS.injective (Subtype.ext huv)
  have hq_ndvd : ∀ u, ¬ q u ∣ a i := by
    intro u hdiv
    have hmem := (eS u).2
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨j, _, hj⟩
    have hj_dvd : q u ∣ a ⟨j.val, lt_trans j.isLt i.isLt⟩ := Nat.dvd_of_mem_primeFactors hj
    have hne : (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin k) ≠ i := by
      intro heq; have := congrArg Fin.val heq; exact j.isLt.ne this
    have hgcd := hcop hne
    exact (hq_prime u).not_dvd_one (hgcd.gcd_eq_one ▸ Nat.dvd_gcd hj_dvd hdiv)
  let D : ℕ := (Finset.univ : Finset (Fin i.val)).lcm fun j => d ⟨j.val, lt_trans j.isLt i.isLt⟩
  have hD_pos : 0 < D := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    exact (hd _).ne' hj
  have : Fact p.Prime := ⟨hp⟩
  let e₀ : ℕ := multiplicity p D
  have hpe_dvd : p ^ e₀ ∣ D := pow_multiplicity_dvd p D
  let M : ℕ := D / p ^ e₀
  have hD_eq : p ^ e₀ * M = D := Nat.mul_div_cancel' hpe_dvd
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0, mul_zero] at hD_eq
    exact hD_pos.ne hD_eq
  have hp_ndvd_M : ¬ p ∣ M := by
    intro hdvd
    have h1 : p ^ (e₀ + 1) ∣ D := by
      rcases hdvd with ⟨t, ht⟩
      exact ⟨t, by rw [← hD_eq, ht, pow_succ]; ring⟩
    have hle := (multiplicity_dvd_iff_le hD_pos.ne').mp h1
    omega
  let Ep : IntermediateField ℚ ℝ := primePowRadicalField q p (fun _ => e₀)
  let E : IntermediateField ℚ ℝ :=
    IntermediateField.adjoin ℚ (Set.range fun u : Fin r => realRadical D (q u))
  have hEp_le_E : Ep ≤ E := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨u, rfl⟩
    have hpow : (realRadical D (q u)) ^ M = realRadical (p ^ e₀) (q u) := by
      rw [realRadical_eq_rpow, realRadical_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      rw [← hD_eq, Nat.cast_mul, mul_inv, mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne'), mul_one]
    change realRadical (p ^ e₀) (q u) ∈ E
    rw [← hpow]
    exact E.pow_mem (IntermediateField.subset_adjoin ℚ _ ⟨u, rfl⟩) M
  have hLprev_le_E : Lprev ≤ E := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, rfl⟩
    let j' : Fin k := ⟨j.val, lt_trans j.isLt i.isLt⟩
    have hdj_dvd : d j' ∣ D := Finset.dvd_lcm (Finset.mem_univ j)
    rcases hdj_dvd with ⟨t, ht⟩
    have hprod_aj : (a j' : ℝ) = ∏ u : Fin r, (q u : ℝ) ^ (a j').factorization (q u) := by
      have hfac : (a j').factorization.prod (fun s k => s ^ k) = a j' :=
        Nat.prod_factorization_pow_eq_self (ha j').ne'
      have hcast : (a j' : ℝ) =
          ∏ s ∈ (a j').primeFactors, (s : ℝ) ^ (a j').factorization s := by
        conv_lhs => rw [← hfac]
        rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
        refine Finset.prod_congr rfl fun s _ => by push_cast; rfl
      rw [hcast]
      have hsub : (a j').primeFactors ⊆ S := fun s hs =>
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hs⟩
      rw [Finset.prod_subset hsub (fun s _ hs => by
        have h0 : (a j').factorization s = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        rw [h0, pow_zero])]
      rw [← Finset.prod_coe_sort S]
      exact (Equiv.prod_comp eS (fun s : S => ((s : ℕ) : ℝ) ^ (a j').factorization s)).symm
    have hrad_eq : realRadical (d j') (a j') =
        ∏ u : Fin r, (realRadical D (q u)) ^ (t * (a j').factorization (q u)) := by
      have hposL : 0 ≤ realRadical (d j') (a j') := realRadical_nonneg _ _
      have hposR : 0 ≤ ∏ u : Fin r, (realRadical D (q u)) ^ (t * (a j').factorization (q u)) :=
        Finset.prod_nonneg fun u _ => pow_nonneg (realRadical_nonneg _ _) _
      refine (pow_left_inj₀ hposL hposR (hd j').ne').mp ?_
      rw [realRadical_pow (hd j'), hprod_aj, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [← pow_mul, mul_comm (t * _), ← mul_assoc, ← ht, pow_mul,
        realRadical_pow hD_pos]
    change realRadical (d j') (a j') ∈ E
    rw [hrad_eq]
    exact E.prod_mem fun u _ =>
      E.pow_mem (show realRadical D (q u) ∈ E from IntermediateField.subset_adjoin ℚ _ ⟨u, rfl⟩)
        (t * (a j').factorization (q u))
  have hfin_Ep : FiniteDimensional ℚ Ep := by
    refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
    rcases hy with ⟨u, rfl⟩
    refine ⟨Polynomial.X ^ (p ^ e₀) - Polynomial.C (q u : ℚ),
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero e₀ hp.ne_zero), ?_⟩
    simp [realRadical_pow (pow_pos hp.pos e₀)]
  have hfin_E : FiniteDimensional ℚ E := by
    refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
    rcases hy with ⟨u, rfl⟩
    refine ⟨Polynomial.X ^ D - Polynomial.C (q u : ℚ),
      Polynomial.monic_X_pow_sub_C _ hD_pos.ne', ?_⟩
    simp [realRadical_pow hD_pos]
  let inc : Ep →ₐ[ℚ] E := IntermediateField.inclusion hEp_le_E
  let _ : Algebra Ep E := inc.toAlgebra
  have : IsScalarTower ℚ Ep E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional Ep E := Module.Finite.of_restrictScalars_finite ℚ Ep E
  have hdeg_dvd_real : ∀ (K : IntermediateField Ep ℝ) (α : ℝ), 0 < α → α ^ M ∈ K →
      Module.finrank K K⟮α⟯ ∣ M := by
    intro K α hα hαM
    have hα_int : IsIntegral K α :=
      ⟨Polynomial.X ^ M - Polynomial.C ⟨α ^ M, hαM⟩, Polynomial.monic_X_pow_sub_C _ hM_pos.ne',
        by simp [IntermediateField.algebraMap_apply]⟩
    set f := minpoly K α
    have hf_mon : f.Monic := minpoly.monic hα_int
    have hf_dvd : f ∣ Polynomial.X ^ M - Polynomial.C ⟨α ^ M, hαM⟩ :=
      minpoly.dvd K α (by simp [IntermediateField.algebraMap_apply])
    let emb : K →+* ℂ := Complex.ofRealHom.comp K.subtype
    let fC := f.map emb
    have hfC_mon : fC.Monic := hf_mon.map emb
    have hfC_splits : fC.Splits := IsAlgClosed.splits fC
    have hfC_roots_norm : ∀ z ∈ fC.roots, ‖z‖ = α := by
      intro z hz
      have hz_f : fC.eval z = 0 := (Polynomial.mem_roots hfC_mon.ne_zero).mp hz
      rcases hf_dvd with ⟨q₀, hq₀⟩
      have hm := congrArg (Polynomial.map emb) hq₀
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_mul] at hm
      have hzm : z ^ M = ((α : ℂ) ^ M) := by
        have h1 := congrArg (Polynomial.eval z) hm
        have hcoe : emb ⟨α ^ M, hαM⟩ = ((α ^ M : ℝ) : ℂ) := rfl
        rw [hcoe] at h1
        have h2 : z ^ M - ((α ^ M : ℝ) : ℂ) = 0 := by
          simpa [fC, hz_f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_mul] using h1
        simpa [Complex.ofReal_pow] using sub_eq_zero.mp h2
      have hnpow : ‖z‖ ^ M = α ^ M := by
        rw [← norm_pow, hzm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα.le]
      exact (pow_left_inj₀ (norm_nonneg z) hα.le hM_pos.ne').mp hnpow
    have hf0_norm : |(f.coeff 0 : ℝ)| = α ^ f.natDegree := by
      have hcoeff : fC.coeff 0 = (-1 : ℂ) ^ fC.natDegree * fC.roots.prod := by
        have hfacC := Polynomial.Splits.eq_prod_roots hfC_splits
        rw [hfC_mon.leadingCoeff, map_one, one_mul] at hfacC
        have h0 := congrArg (Polynomial.eval 0) hfacC
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
          Multiset.map_map] at h0
        simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C] at h0
        have hprod : (fC.roots.map fun z => (0 : ℂ) - z).prod =
            (-1 : ℂ) ^ fC.roots.card * fC.roots.prod := by
          have : (fC.roots.map fun z => (0 : ℂ) - z) = fC.roots.map fun z => (-1 : ℂ) * z := by
            congr 1; ext z; ring
          rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
            Multiset.map_id']
        rw [Polynomial.Splits.natDegree_eq_card_roots hfC_splits]
        exact h0.trans hprod
      have hnorm0 : ‖fC.coeff 0‖ = α ^ f.natDegree := by
        rw [hcoeff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_multiset_prod_complex]
        have hmap_const : fC.roots.map norm = Multiset.replicate fC.roots.card α := by
          rw [Multiset.eq_replicate]
          exact ⟨by simp, fun z hz => by
            rcases Multiset.mem_map.mp hz with ⟨w, hw, rfl⟩
            exact hfC_roots_norm w hw⟩
        rw [hmap_const, Multiset.prod_replicate,
          ← Polynomial.Splits.natDegree_eq_card_roots hfC_splits, hf_mon.natDegree_map emb]
      have hfC0 : fC.coeff 0 = (((f.coeff 0 : K) : ℝ) : ℂ) := by
        rw [Polynomial.coeff_map]; rfl
      rw [hfC0, Complex.norm_real, Real.norm_eq_abs] at hnorm0
      exact hnorm0
    have hαk_mem : α ^ f.natDegree ∈ K := by
      rcases abs_cases (f.coeff 0 : ℝ) with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · rw [← hf0_norm, hpos]; exact (f.coeff 0).2
      · rw [← hf0_norm, hneg]; exact K.neg_mem (f.coeff 0).2
    let g := Nat.gcd f.natDegree M
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hM_pos
    have hbez : (g : ℤ) =
        (f.natDegree : ℤ) * Nat.gcdA f.natDegree M + (M : ℤ) * Nat.gcdB f.natDegree M :=
      Nat.gcd_eq_gcd_ab f.natDegree M
    have hαg_eq : ((α ^ f.natDegree : ℝ) ^ Nat.gcdA f.natDegree M) *
        ((α ^ M : ℝ) ^ Nat.gcdB f.natDegree M) = α ^ g := by
      rw [← zpow_natCast α f.natDegree, ← zpow_natCast α M, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ hα.ne', ← hbez, zpow_natCast]
    have hαg_mem : α ^ g ∈ K := by
      rw [← hαg_eq]
      exact K.mul_mem (K.toSubfield.zpow_mem hαk_mem _) (K.toSubfield.zpow_mem hαM _)
    have hf_le_g : f.natDegree ≤ g := by
      have hd : f ∣ Polynomial.X ^ g - Polynomial.C ⟨α ^ g, hαg_mem⟩ :=
        minpoly.dvd K α (by simp [IntermediateField.algebraMap_apply])
      exact (Polynomial.natDegree_le_of_dvd hd
        (Polynomial.monic_X_pow_sub_C _ hg_pos.ne').ne_zero).trans_eq
        (Polynomial.natDegree_X_pow_sub_C _)
    have hg_le_f : g ≤ f.natDegree :=
      Nat.gcd_le_left M (minpoly.natDegree_pos hα_int)
    have hfg : f.natDegree = g := le_antisymm hf_le_g hg_le_f
    rw [IntermediateField.adjoin.finrank hα_int, hfg]
    exact Nat.gcd_dvd_right f.natDegree M
  have hfin_dvd : Module.finrank Ep E ∣ M ^ r := by
    let En (n : ℕ) (hn : n ≤ r) : IntermediateField Ep ℝ :=
      IntermediateField.adjoin Ep
        (Set.range fun u : Fin n => realRadical D (q ⟨u.val, lt_of_lt_of_le u.isLt hn⟩))
    suffices hstep : ∀ n (hn : n ≤ r), Module.finrank Ep (En n hn) ∣ M ^ n by
      have hEn_mem : ∀ z : ℝ, z ∈ En r le_rfl ↔ z ∈ E := by
        intro z
        have h1 : (En r le_rfl).restrictScalars ℚ = E := by
          rw [adjoin_restrictScalars_eq]
          apply le_antisymm
          · refine IntermediateField.adjoin_le_iff.mpr ?_
            rintro w (hw | ⟨u, rfl⟩)
            · exact hEp_le_E hw
            · exact IntermediateField.subset_adjoin ℚ _ ⟨u, rfl⟩
          · refine IntermediateField.adjoin_le_iff.mpr ?_
            rintro _ ⟨u, rfl⟩
            exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨u, rfl⟩)
        exact SetLike.ext_iff.mp h1 z
      have eEq : En r le_rfl ≃ₐ[Ep] E :=
        { toFun := fun x => ⟨x.1, (hEn_mem x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (hEn_mem x.1).mpr x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      rw [← LinearEquiv.finrank_eq eEq.toLinearEquiv]
      exact hstep r le_rfl
    intro n
    induction n with
    | zero =>
        intro hn
        have hbot : En 0 hn = ⊥ := by
          dsimp only [En]
          rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
        rw [hbot, IntermediateField.finrank_bot, pow_zero]
    | succ n ihn =>
        intro hn
        have hn' : n ≤ r := Nat.le_of_succ_le hn
        let F0 : IntermediateField Ep ℝ := En n hn'
        let F1 : IntermediateField Ep ℝ := En (n + 1) hn
        let α := realRadical D (q ⟨n, hn⟩)
        have hF0_le_F1 : F0 ≤ F1 := by
          refine IntermediateField.adjoin_le_iff.mpr ?_
          rintro _ ⟨u, rfl⟩
          exact IntermediateField.subset_adjoin Ep _ ⟨u.castSucc, rfl⟩
        have hF1_mem : ∀ z : ℝ, z ∈ F1 ↔ z ∈ F0⟮α⟯ := by
          intro z
          have hEq : F1.restrictScalars ℚ = (F0⟮α⟯.restrictScalars Ep).restrictScalars ℚ := by
            dsimp only [F1, F0, En]
            have h1 : (F0⟮α⟯.restrictScalars Ep).restrictScalars ℚ =
                (IntermediateField.adjoin ℚ (((F0.restrictScalars ℚ : IntermediateField ℚ ℝ) :
                  Set ℝ) ∪ {α})) := by
              change ((F0⟮α⟯).restrictScalars ℚ) = _
              rw [← adjoin_restrictScalars_eq (F0.restrictScalars ℚ) {α}]
              ext w; rfl
            rw [adjoin_restrictScalars_eq, h1, adjoin_restrictScalars_eq,
              ← adjoin_restrictScalars_eq (IntermediateField.adjoin ℚ _) {α},
              IntermediateField.adjoin_adjoin_left, Set.union_assoc]
            congr 2
            ext w
            simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨u, rfl⟩
              refine Fin.lastCases (Or.inr rfl) (fun v => Or.inl ⟨v, rfl⟩) u
            · rintro (⟨v, rfl⟩ | rfl)
              · exact ⟨v.castSucc, rfl⟩
              · exact ⟨Fin.last n, rfl⟩
          exact SetLike.ext_iff.mp hEq z
        have hαM : α ^ M ∈ F0 := by
          have hpow : α ^ M = realRadical (p ^ e₀) (q ⟨n, hn⟩) := by
            dsimp only [α]
            rw [realRadical_eq_rpow, realRadical_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 1
            rw [← hD_eq, Nat.cast_mul, mul_inv, mul_assoc,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM_pos.ne'), mul_one]
          rw [hpow]
          exact IntermediateField.algebraMap_mem F0
            (⟨realRadical (p ^ e₀) (q ⟨n, hn⟩),
              IntermediateField.subset_adjoin ℚ _ ⟨⟨n, hn⟩, rfl⟩⟩ : Ep)
        have : FiniteDimensional Ep F0 := by
          have hleE : F0.restrictScalars ℚ ≤ E := by
            intro z hz
            have hz' : z ∈ IntermediateField.adjoin ℚ ((Ep : Set ℝ) ∪ Set.range fun u : Fin n =>
                realRadical D (q ⟨u.val, lt_of_lt_of_le u.isLt hn'⟩)) := by
              rw [← adjoin_restrictScalars_eq Ep _]; exact hz
            exact (IntermediateField.adjoin_le_iff.mpr (by
              rintro w (hw | ⟨u, rfl⟩)
              · exact hEp_le_E hw
              · exact IntermediateField.subset_adjoin ℚ _
                  ⟨⟨u.val, lt_of_lt_of_le u.isLt hn'⟩, rfl⟩)) hz'
          let f : F0 →ₐ[Ep] E :=
            { toFun := fun x => ⟨x.1, hleE x.2⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl
              map_zero' := rfl
              map_add' := fun _ _ => rfl
              commutes' := fun _ => rfl }
          exact Module.Finite.of_injective f.toLinearMap f.injective
        have : FiniteDimensional F0 F0⟮α⟯ :=
          IntermediateField.adjoin.finiteDimensional
            ⟨Polynomial.X ^ M - Polynomial.C ⟨α ^ M, hαM⟩,
              Polynomial.monic_X_pow_sub_C _ hM_pos.ne',
              by simp [IntermediateField.algebraMap_apply]⟩
        have eStep : F1 ≃ₐ[Ep] F0⟮α⟯ :=
          { toFun := fun x => ⟨x.1, (hF1_mem x.1).mp x.2⟩
            invFun := fun x => ⟨x.1, (hF1_mem x.1).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl
            map_add' := fun _ _ => rfl
            commutes' := fun _ => rfl }
        have : Module.Free Ep F0 := Module.Free.of_divisionRing Ep F0
        have : Module.Free F0 F0⟮α⟯ := Module.Free.of_divisionRing F0 F0⟮α⟯
        change Module.finrank Ep F1 ∣ M ^ (n + 1)
        rw [LinearEquiv.finrank_eq eStep.toLinearEquiv, ← Module.finrank_mul_finrank Ep F0 F0⟮α⟯,
          pow_succ]
        exact mul_dvd_mul (ihn hn') (hdeg_dvd_real F0 α (realRadical_pos _ (hq_prime _).pos) hαM)
  have hcop_deg : Nat.Coprime (Module.finrank Ep E) p := by
    have hcopM : Nat.Coprime (M ^ r) p :=
      (hp.coprime_iff_not_dvd.mpr hp_ndvd_M).symm.pow_left r
    exact hcopM.coprime_dvd_left hfin_dvd
  let xE : E := ⟨(x : ℝ), hLprev_le_E x.2⟩
  have hxE_pow : xE ^ p = algebraMap Ep E (a i : Ep) := by
    apply Subtype.ext
    have := congrArg (fun w : Lprev => (w : ℝ)) hx
    simpa [xE] using this
  have hnorm_eq := congrArg (Algebra.norm Ep) hxE_pow
  rw [map_pow, Algebra.norm_algebraMap] at hnorm_eq
  let N := Module.finrank Ep E
  let u : ℤ := Nat.gcdA N p
  let v : ℤ := Nat.gcdB N p
  have hbez : (1 : ℤ) = (N : ℤ) * u + (p : ℤ) * v := by
    have h1 := Nat.gcd_eq_gcd_ab N p
    rw [hcop_deg.gcd_eq_one, Nat.cast_one] at h1
    exact h1
  let zEp : Ep := (Algebra.norm Ep xE) ^ u * (a i : Ep) ^ v
  have hzEp_pow : (zEp : ℝ) ^ p = (a i : ℝ) := by
    have h1 : zEp ^ p = (a i : Ep) := by
      have ha_ne : (a i : Ep) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).ne'
      have hnx_ne : Algebra.norm Ep xE ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hnorm_eq
        exact pow_ne_zero N ha_ne hnorm_eq.symm
      dsimp only [zEp]
      rw [mul_pow, ← zpow_natCast ((Algebra.norm Ep xE) ^ u) p, ← zpow_mul, mul_comm u p,
        zpow_mul, zpow_natCast, hnorm_eq, ← zpow_natCast (a i : Ep) N, ← zpow_mul,
        ← zpow_natCast ((a i : Ep) ^ v) p, ← zpow_mul, mul_comm v p,
        ← zpow_add₀ ha_ne, ← hbez, zpow_one]
    have := congrArg (fun w : Ep => (w : ℝ)) h1
    simpa using this
  have hbes := besicovitch_prime_power_radicals hq_prime hq_inj hp (fun _ => e₀)
    (fun _ => 0) (a i : ℚ) (Nat.cast_pos.mpr (ha i))
    (fun u => ⟨by simpa using hq_ndvd u, by simp [(hq_prime u).ne_one]⟩)
    ⟨zEp, by simpa using hzEp_pow⟩
  rcases hbes.2 with ⟨w, hw⟩
  exact hnotQ w hw

/-! ### 4. Joint transitivity (`lem:jtrans`) and soundness (`th:RIT-soundess`) -/

/-- **Lemma `lem:jtrans` (`conp.tex`)**: for pairwise coprime positive radicands `a₁, ..., a_k`
with `X ^ d_i - a_i` irreducible over `ℚ`, the Galois group `Gal(K/ℚ)` of the splitting field
`K = radicalSplittingField d a` acts transitively on the set of tuples
`{(α₁, ..., α_k) ∈ K^k | ∀ i, α_i ^ d_i = a_i}`. -/
theorem jointly_transitive_galois {k : ℕ} {d a : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 < a i)
    (hcop : Pairwise fun i j => Nat.Coprime (a i) (a j))
    (hirr : ∀ i, Irreducible (Polynomial.X ^ d i - Polynomial.C (a i : ℚ)))
    {α β : Fin k → radicalSplittingField d a}
    (hα : ∀ i, (α i) ^ d i = (a i : radicalSplittingField d a))
    (hβ : ∀ i, (β i) ^ d i = (a i : radicalSplittingField d a)) :
    ∃ σ : radicalSplittingField d a ≃ₐ[ℚ] radicalSplittingField d a,
      ∀ i, σ (α i) = β i := by
  let K := radicalSplittingField d a
  have := radicalSplittingField_isGalois (a := a) hd
  have hfrom_gen : ∀ γ : Fin k → K, (∀ i, (γ i) ^ d i = (a i : K)) →
      ∃ σ : K ≃ₐ[ℚ] K, ∀ i, σ (radicalGen d a i) = γ i := by
    intro γ hγ
    let L : (m : ℕ) → m ≤ k → IntermediateField ℚ ℝ := fun m hm =>
      IntermediateField.adjoin ℚ
        (Set.range fun j : Fin m => realRadical (d ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
          (a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩))
    have hind : ∀ (m : ℕ) (hm : m ≤ k),
        ∃ ψ : L m hm →ₐ[ℚ] K, ∀ j : Fin m,
          ψ ⟨realRadical (d ⟨j.val, lt_of_lt_of_le j.isLt hm⟩)
              (a ⟨j.val, lt_of_lt_of_le j.isLt hm⟩),
            IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩ =
          γ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
      intro m
      induction m with
      | zero =>
          intro hm
          have hbot : L 0 hm = ⊥ := by simp [L]
          let ψ0 : L 0 hm →ₐ[ℚ] K :=
            (Algebra.ofId ℚ K).comp ((IntermediateField.botEquiv ℚ ℝ).toAlgHom.comp
              (IntermediateField.equivOfEq hbot).toAlgHom)
          exact ⟨ψ0, fun j => Fin.elim0 j⟩
      | succ m ihm =>
          intro hm
          obtain ⟨ψ, hψ⟩ := ihm (Nat.le_of_succ_le hm)
          let idx : Fin k := ⟨m, hm⟩
          let r_m : ℝ := realRadical (d idx) (a idx)
          let Lm := L m (Nat.le_of_succ_le hm)
          let Lm1 := L (m + 1) hm
          have hLm1_eq : Lm1 = Lm⟮r_m⟯.restrictScalars ℚ := by
            dsimp only [Lm1, Lm, L]
            rw [IntermediateField.adjoin_adjoin_left]
            congr 1
            ext w
            simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
            constructor
            · rintro ⟨j, rfl⟩
              refine Fin.lastCases (Or.inr rfl) (fun u => Or.inl ⟨u, rfl⟩) j
            · rintro (⟨u, rfl⟩ | rfl)
              · exact ⟨u.castSucc, rfl⟩
              · exact ⟨Fin.last m, rfl⟩
          have hr_int : IsIntegral Lm r_m := by
            refine ⟨Polynomial.X ^ d idx - Polynomial.C (a idx : Lm),
              Polynomial.monic_X_pow_sub_C _ (hd idx).ne', ?_⟩
            simp [r_m, realRadical_pow (hd idx)]
          have hirr_m :
              Irreducible (Polynomial.X ^ d idx - Polynomial.C (a idx : Lm) : Polynomial Lm) :=
            irreducible_X_pow_sub_over_prev_realRadicalField hd ha hcop hirr idx
          let _ : Algebra Lm K := ψ.toAlgebra
          have : IsScalarTower ℚ Lm K := IsScalarTower.of_algebraMap_eq fun q => by
            change algebraMap ℚ K q = ψ (algebraMap ℚ Lm q)
            exact (ψ.commutes q).symm
          let pb := IntermediateField.adjoin.powerBasis hr_int
          have hroot_γ : Polynomial.aeval (γ idx) (minpoly Lm pb.gen) = 0 := by
            have hmin_pb : minpoly Lm pb.gen = Polynomial.X ^ d idx - Polynomial.C (a idx : Lm) :=
              (minpoly.eq_of_irreducible_of_monic hirr_m
                (by
                  simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
                  apply Subtype.ext
                  change (pb.gen : ℝ) ^ d idx - (a idx : ℝ) = 0
                  have hgen : (pb.gen : ℝ) = r_m := by
                    simp [pb, IntermediateField.adjoin.powerBasis_gen]
                  rw [hgen, realRadical_pow (hd idx), sub_self])
                (Polynomial.monic_X_pow_sub_C _ (hd idx).ne')).symm
            rw [hmin_pb]
            simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
            have hcast : algebraMap Lm K (a idx : Lm) = (a idx : K) := map_natCast ψ (a idx)
            rw [hcast, hγ idx, sub_self]
          let ψext : Lm⟮r_m⟯ →ₐ[Lm] K := pb.lift (γ idx) hroot_γ
          let ψ1 : Lm1 →ₐ[ℚ] K :=
            (ψext.restrictScalars ℚ).comp (IntermediateField.equivOfEq hLm1_eq).toAlgHom
          refine ⟨ψ1, fun j => ?_⟩
          refine Fin.lastCases ?_ (fun u => ?_) j
          · change ψext pb.gen = γ idx
            exact pb.lift_gen _ _
          · let x : Lm := ⟨realRadical (d ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hm)⟩)
                (a ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_succ_le hm)⟩),
              IntermediateField.subset_adjoin ℚ _ ⟨u, rfl⟩⟩
            have hcomm : ψext (algebraMap Lm Lm⟮r_m⟯ x) = ψ x := ψext.commutes x
            exact hcomm.trans (hψ u)
    obtain ⟨ψk, hψk⟩ := hind k le_rfl
    let embR : ℝ →ₐ[ℚ] ℂ := { Complex.ofRealHom with commutes' := fun _ => by simp }
    let emb : L k le_rfl →ₐ[ℚ] K :=
      { toFun := fun x =>
          ⟨((x : ℝ) : ℂ), by
            have hx := x.2
            have him : ((x : ℝ) : ℂ) ∈ IntermediateField.map embR (L k le_rfl) :=
              ⟨(x : ℝ), hx, rfl⟩
            have hle : IntermediateField.map embR (L k le_rfl) ≤ K := by
              rw [IntermediateField.adjoin_map]
              refine IntermediateField.adjoin_le_iff.mpr ?_
              rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
              exact radicalComplex_mem_radicalSplittingField d a j
            exact hle him⟩
        map_one' := rfl
        map_mul' := fun _ _ => Subtype.ext (Complex.ofReal_mul _ _)
        map_zero' := rfl
        map_add' := fun _ _ => Subtype.ext (Complex.ofReal_add _ _)
        commutes' := fun q => Subtype.ext (by simp) }
    let σhom : K →ₐ[ℚ] K :=
      (emb.equivFieldRange.symm.trans ψk.equivFieldRange).liftNormal K
    let σ : K ≃ₐ[ℚ] K := AlgEquiv.ofBijective σhom (AlgHom.normal_bijective ℚ K K σhom)
    refine ⟨σ, fun i => ?_⟩
    let xi : L k le_rfl := ⟨realRadical (d i) (a i), IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
    have hemb_xi : emb xi = radicalGen d a i := rfl
    have happly := AlgHom.liftNormal_equivFieldRange_apply emb ψk xi
    have hψxi : ψk xi = γ i := hψk i
    simpa [σ, σhom, hemb_xi, hψxi] using happly
  obtain ⟨σ₁, hσ₁⟩ := hfrom_gen α hα
  obtain ⟨σ₂, hσ₂⟩ := hfrom_gen β hβ
  refine ⟨σ₁.symm.trans σ₂, fun i => ?_⟩
  simp only [AlgEquiv.trans_apply]
  rw [← hσ₁ i, σ₁.symm_apply_apply, hσ₂ i]

/-- **Lemma `th:RIT-soundess` (`conp.tex`)**: let `p` be a prime that splits completely in the
splitting field `K = radicalSplittingField d a` of pairwise coprime positive radicals with
irreducible minimal polynomials `X ^ d_i - a_i`, and let `ᾱ : Fin k → ZMod p` satisfy
`(ᾱ i) ^ d_i = a_i` in `ZMod p`. Then for every `f ∈ ℤ[x₁, ..., x_k]`:
1. If `f(a₁^(1/d₁), ..., a_k^(1/d_k)) = 0` in `ℝ`, then `f̄(ᾱ₁, ..., ᾱ_k) = 0` in `ZMod p`.
2. If `f̄(ᾱ₁, ..., ᾱ_k) = 0` in `ZMod p`, then `(p : ℤ) ∣ Algebra.norm ℤ α_int`, where
   `α_int ∈ 𝓞 K` is `f` evaluated at `(radicalGen d a)`. -/
theorem rit_soundness {k : ℕ} {d a : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) (ha : ∀ i, 0 < a i)
    (hcop : Pairwise fun i j => Nat.Coprime (a i) (a j))
    (hirr : ∀ i, Irreducible (Polynomial.X ^ d i - Polynomial.C (a i : ℚ)))
    {p : ℕ}
    (hsplit :
      let _ := radicalSplittingField_numberField (a := a) hd
      SplitsCompletelyIn (radicalSplittingField d a) p)
    {αbar : Fin k → ZMod p}
    (hαbar : ∀ i, (αbar i) ^ d i = (a i : ZMod p))
    (f : MvPolynomial (Fin k) ℤ) :
    let _ := radicalSplittingField_numberField (a := a) hd
    let rInt : Fin k → 𝓞 (radicalSplittingField d a) :=
      fun i => ⟨radicalGen d a i, isIntegral_radicalGen (hd i)⟩
    let αInt : 𝓞 (radicalSplittingField d a) := MvPolynomial.eval₂ (Int.castRingHom _) rInt f
    (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => realRadical (d i) (a i)) f = 0 →
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) αbar f = 0) ∧
    (MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) αbar f = 0 →
      (p : ℤ) ∣ Algebra.norm ℤ αInt) := by
  classical
  let _ := radicalSplittingField_numberField (a := a) hd
  have := radicalSplittingField_isGalois (a := a) hd
  let K := radicalSplittingField d a
  let rInt : Fin k → 𝓞 K := fun i => ⟨radicalGen d a i, isIntegral_radicalGen (hd i)⟩
  let αInt : 𝓞 K := MvPolynomial.eval₂ (Int.castRingHom (𝓞 K)) rInt f
  have hp : p.Prime := hsplit.1
  have : Fact p.Prime := ⟨hp⟩
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (Ideal.span {(p : ℤ)})
      (fun x hx => by
        rw [RingHom.mem_ker] at hx
        have h0 : x = 0 := FaithfulSMul.algebraMap_injective ℤ (𝓞 K) (by simpa using hx)
        rw [h0]; exact Ideal.zero_mem _)
  have hQ_over : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQ_under.symm⟩
  have : Q.IsPrime := hQ_prime
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ_over
  have hbij := Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank Q hsplit.2
  let eRes : ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* 𝓞 K ⧸ Q := RingEquiv.ofBijective _ hbij
  let eZMod : ZMod p ≃+* 𝓞 K ⧸ Q := (Int.quotientSpanNatEquivZMod p).symm.trans eRes
  let π : 𝓞 K →+* ZMod p := eZMod.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hπ_ker : ∀ x : 𝓞 K, π x = 0 ↔ x ∈ Q := by
    intro x
    simp only [π, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hex_lift : ∀ i : Fin k, ∃ β : 𝓞 K, β ^ d i = (a i : 𝓞 K) ∧ π β = αbar i := by
    intro i
    let D := radicalLcm d
    have hD : 0 < D := radicalLcm_pos hd
    rcases dvd_radicalLcm d i with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hD.ne' hq
    have hq_mul : q * d i = D := by rw [mul_comm, ← hq]
    have hζ : IsPrimitiveRoot (zetaGen d a) D := isPrimitiveRoot_zetaGen hd
    have hζi : IsPrimitiveRoot ((zetaGen d a) ^ q) (d i) := by
      have h1 := hζ.pow_of_dvd hq0 (dvd_of_mul_right_eq (d i) hq_mul)
      have hdiv : D / q = d i := by
        rw [← hq_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq0)]
      rwa [hdiv] at h1
    let ζiInt : 𝓞 K := ⟨(zetaGen d a) ^ q, (isIntegral_zetaGen hd).pow q⟩
    have hfacK : (Polynomial.X ^ d i - Polynomial.C (a i : K) : Polynomial K) =
        ∏ j : Fin (d i),
          (Polynomial.X - Polynomial.C (radicalGen d a i * ((zetaGen d a) ^ q) ^ j.val)) :=
      X_pow_sub_C_eq_prod_of_isPrimitiveRoot (hd i) hζi (radicalGen_pow (hd i))
    have hfacO : (Polynomial.X ^ d i - Polynomial.C (a i : 𝓞 K) : Polynomial (𝓞 K)) =
        ∏ j : Fin (d i), (Polynomial.X - Polynomial.C (rInt i * ζiInt ^ j.val)) := by
      apply Polynomial.map_injective (algebraMap (𝓞 K) K) Subtype.val_injective
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        Polynomial.map_prod, map_natCast]
      refine hfacK.trans (Finset.prod_congr rfl fun j _ => ?_)
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      congr 2
    have hfacZMod := congrArg (Polynomial.map π) hfacO
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_prod, map_natCast] at hfacZMod
    have heval := congrArg (Polynomial.eval (αbar i)) hfacZMod
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod, hαbar i, sub_self] at heval
    have hprod0 : ∏ j : Fin (d i), (αbar i - π (rInt i * ζiInt ^ j.val)) = 0 := by
      refine (Finset.prod_congr rfl fun j _ => ?_).symm.trans heval.symm
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨j, _, hj⟩
    refine ⟨rInt i * ζiInt ^ j.val, ?_, ?_⟩
    · apply Subtype.ext
      change (radicalGen d a i * ((zetaGen d a) ^ q) ^ j.val) ^ d i = (a i : K)
      rw [mul_pow, ← pow_mul, mul_comm j.val (d i), pow_mul, hζi.pow_eq_one, one_pow, mul_one,
        radicalGen_pow (hd i)]
    · exact (sub_eq_zero.mp hj).symm
  choose βInt hβInt_pow hβInt_π using hex_lift
  have hβ_K : ∀ i : Fin k, ((βInt i : K)) ^ d i = (a i : K) := fun i => by
    have h1 := congrArg (algebraMap (𝓞 K) K) (hβInt_pow i)
    simpa [map_pow, map_natCast] using h1
  obtain ⟨σ, hσ⟩ := jointly_transitive_galois hd ha hcop hirr
    (fun i => radicalGen_pow (hd i)) hβ_K
  let σO : 𝓞 K →+* 𝓞 K := MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) σ
  let φ : 𝓞 K →+* ZMod p := π.comp σO
  have hφ_gen : ∀ i : Fin k, φ (rInt i) = αbar i := by
    intro i
    have hσO : σO (rInt i) = βInt i := by
      apply Subtype.ext
      change algebraMap (𝓞 K) K (σ • rInt i) = (βInt i : K)
      rw [NumberField.algebraMap_smul_eq_apply]
      exact hσ i
    change π (σO (rInt i)) = αbar i
    rw [hσO, hβInt_π i]
  have hφ_eval : φ αInt = MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) αbar f := by
    dsimp only [αInt]
    rw [MvPolynomial.hom_eval₂]
    have hcoeff : φ.comp (Int.castRingHom (𝓞 K)) = Int.castRingHom (ZMod p) := RingHom.ext_int _ _
    rw [hcoeff]
    congr 1
    funext i
    exact hφ_gen i
  refine ⟨?_, ?_⟩
  · intro hf0
    have hαInt0 : αInt = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      have hemb : ((αInt : K) : ℂ) =
          ((MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => realRadical (d i) (a i)) f : ℝ) : ℂ)
            := by
        let embKC : 𝓞 K →+* ℂ := (IntermediateField.val K).toRingHom.comp (algebraMap (𝓞 K) K)
        have hL : embKC αInt =
            MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => radicalComplex (d i) (a i)) f := by
          dsimp only [αInt]
          rw [MvPolynomial.hom_eval₂]
          have hc : embKC.comp (Int.castRingHom (𝓞 K)) = Int.castRingHom ℂ := RingHom.ext_int _ _
          rw [hc]
          rfl
        have hR : Complex.ofRealHom
            (MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => realRadical (d i) (a i)) f) =
            MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => radicalComplex (d i) (a i)) f := by
          rw [MvPolynomial.hom_eval₂]
          have hc : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ :=
            RingHom.ext_int _ _
          rw [hc]
          rfl
        exact hL.trans hR.symm
      change ((αInt : K) : ℂ) = 0
      rw [hemb, hf0, Complex.ofReal_zero]
    rw [← hφ_eval, hαInt0, map_zero]
  · intro hfbar0
    rw [← hφ_eval] at hfbar0
    have hmemQ : σO αInt ∈ Q := (hπ_ker (σO αInt)).mp hfbar0
    have hnorm_in_Q : algebraMap ℤ (𝓞 K) (Algebra.norm ℤ αInt) ∈ Q := by
      have hprod : algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) (Algebra.norm ℤ αInt)) =
          algebraMap (𝓞 K) K (∏ τ : Gal(K/ℚ), τ • αInt) := by
        rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 K) K,
          IsScalarTower.algebraMap_apply ℤ ℚ K,
          show algebraMap ℤ ℚ (Algebra.norm ℤ αInt) = Algebra.norm ℚ (αInt : K) from
            Algebra.coe_norm_int αInt,
          Algebra.norm_eq_prod_automorphisms, map_prod]
        refine Finset.prod_congr rfl fun τ _ => ?_
        exact (NumberField.algebraMap_smul_eq_apply τ αInt).symm
      have heqO : algebraMap ℤ (𝓞 K) (Algebra.norm ℤ αInt) = ∏ τ : Gal(K/ℚ), τ • αInt :=
        Subtype.val_injective hprod
      rw [heqO]
      have hsplit_prod := Finset.mul_prod_erase (Finset.univ : Finset Gal(K/ℚ))
        (fun τ => τ • αInt) (Finset.mem_univ σ)
      rw [← hsplit_prod]
      exact Q.mul_mem_right _ hmemQ
    have hmem_span : Algebra.norm ℤ αInt ∈ Ideal.span {(p : ℤ)} := by
      have hcom : Ideal.comap (algebraMap ℤ (𝓞 K)) Q = Ideal.span {(p : ℤ)} := hQ_over.over.symm
      rw [← hcom]
      exact hnorm_in_Q
    exact Ideal.mem_span_singleton.mp hmem_span

end Papers.arxiv_2202_07961

end
