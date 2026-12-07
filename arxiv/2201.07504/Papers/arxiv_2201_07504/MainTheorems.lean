module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2201_07504.Defs
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Int.ModEq

/-!
# Main Theorems: Subgroup Congruence Equivalences for Finite `p`-Groups

This module formalizes the two main structural theorems of Aivazidis and Loukaki:

- **Theorem I** (`theorem_I`): for a finite `p`-group `G` and any subgroup-closed class `X` of
  finite groups, the three congruence conditions `CondA`, `CondB`, and `CondC` are pairwise
  equivalent, proved via the cycle `condA_imp_condB`, `condB_imp_condC`, and `condC_imp_condA`.
- **Theorem II (forward direction)** (`theorem_II_forward`): if `G` satisfies `CondA` (equivalently
  `CondB` or `CondC`), then `G` satisfies both `CondB1` (every maximal normal `X`-subgroup is a
  maximal `X`-subgroup) and `CondB2` (the normal-subgroup level congruence up to `nsupX`).

The converse direction of Theorem II does not hold in general and is disproved separately.
All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Private Combinatorial and Subgroup Helpers -/

private lemma finite_subgroup {G : Type u} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

private lemma natCard_lt_natCard_of_lt {G : Type u} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) : Nat.card H < Nat.card K := by
  have hmul : H.relIndex K * Nat.card H = Nat.card K := by
    have := Subgroup.relIndex_mul_card (H := H) (K := K)
    rwa [inf_eq_left.mpr h.le] at this
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hne1 : H.relIndex K ≠ 1 := by
    intro h1
    rw [Subgroup.relIndex, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at h1
    exact h.not_ge h1
  have hri_pos : 0 < H.relIndex K := by
    by_contra h0
    have h0' : H.relIndex K = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hmul
    exact Nat.card_pos.ne' hmul.symm
  have hgt1 : 1 < H.relIndex K := Nat.lt_of_le_of_ne hri_pos (Ne.symm hne1)
  calc Nat.card H = 1 * Nat.card H := (one_mul _).symm
    _ < H.relIndex K * Nat.card H := Nat.mul_lt_mul_of_pos_right hgt1 hpos
    _ = Nat.card K := hmul

private lemma index_lt_of_lt {G : Type u} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) : K.index < H.index := by
  have hH := H.index_mul_card
  have hK := K.index_mul_card
  have hlt := natCard_lt_natCard_of_lt h
  have hKpos : 0 < K.index := by
    by_contra h0
    have h0' : K.index = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hK
    exact Nat.card_pos.ne' hK.symm
  have h1 : K.index * Nat.card H < H.index * Nat.card H := by
    calc K.index * Nat.card H < K.index * Nat.card K := Nat.mul_lt_mul_of_pos_left hlt hKpos
      _ = Nat.card G := hK
      _ = H.index * Nat.card H := hH.symm
  exact Nat.lt_of_mul_lt_mul_right h1

private lemma natCard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    Nat.card {a : α | P a} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private lemma sum_card_filter_eq_sum_card_filter {α : Type*}
    (A B : Finset α) (R : α → α → Prop) [DecidableRel R] :
    ∑ a ∈ A, (B.filter (fun b ↦ R a b)).card =
      ∑ b ∈ B, (A.filter (fun a ↦ R a b)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

private lemma sum_modEq_card {α : Type*} {p : ℕ} (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, f a ≡ 1 [MOD p]) :
    (∑ a ∈ s, f a) ≡ s.card [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa [add_comm] using h1.add h2

private lemma sum_intModEq {α : Type*} {p : ℤ} (s : Finset α) (f g : α → ℤ)
    (hfg : ∀ a ∈ s, f a ≡ g a [ZMOD p]) :
    (∑ a ∈ s, f a) ≡ (∑ a ∈ s, g a) [ZMOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hfg a (Finset.mem_insert_self a s)).add
      (ih (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)))

private lemma natCard_conj {G : Type u} [Group G] (H : Subgroup G) (g : G) :
    Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
  Nat.card_congr
    (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).symm.toEquiv

private lemma le_conj_of_normal {G : Type u} [Group G] {H K : Subgroup G} (hHN : H.Normal)
    (hHK : H ≤ K) (g : G) : H ≤ K.map (MulAut.conj g).toMonoidHom := by
  intro h hh
  refine ⟨g⁻¹ * h * g, hHK ?_, ?_⟩
  · simpa [inv_inv] using hHN.conj_mem h hh g⁻¹
  · change g * (g⁻¹ * h * g) * g⁻¹ = h
    group

private lemma conj_inv_conj {G : Type u} [Group G] (K : Subgroup G) (g : G) :
    (K.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = K := by
  rw [Subgroup.map_map]
  have hid : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext x
    change g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x
    group
  rw [hid, Subgroup.map_id]

private lemma isMaximalXSubgroup_conj {G : Type u} [Group G] [Finite G]
    {X : FiniteGroupClass.{u}} [IsSubgroupClosed X] {M : Subgroup G} (hM : IsMaximalXSubgroup X M)
    (g : G) :
    IsMaximalXSubgroup X (M.map (MulAut.conj g).toMonoidHom) := by
  rw [isMaximalXSubgroup_iff]
  refine ⟨hM.isXSubgroup.conj g, fun K hKX hle ↦ ?_⟩
  have hle' : M ≤ K.map (MulAut.conj g⁻¹).toMonoidHom := by
    have h1 := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hle
    rwa [conj_inv_conj] at h1
  have hEq : K.map (MulAut.conj g⁻¹).toMonoidHom = M :=
    hM.eq_of_le (hKX.conj g⁻¹) hle'
  have h2 := congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) hEq
  have h3 := conj_inv_conj K g⁻¹
  rw [inv_inv] at h3
  rwa [h3] at h2

private lemma not_normal_conj {G : Type u} [Group G] {M : Subgroup G} (hM : ¬ M.Normal) (g : G) :
    ¬ (M.map (MulAut.conj g).toMonoidHom).Normal := by
  intro hN
  apply hM
  refine ⟨fun x hx y ↦ ?_⟩
  have hx' : g * x * g⁻¹ ∈ M.map (MulAut.conj g).toMonoidHom := ⟨x, hx, rfl⟩
  have hconj := hN.conj_mem _ hx' (g * y * g⁻¹)
  rcases hconj with ⟨z, hzM, hzEq⟩
  change g * z * g⁻¹ = (g * y * g⁻¹) * (g * x * g⁻¹) * (g * y * g⁻¹)⁻¹ at hzEq
  have hzy : z = y * x * y⁻¹ := by
    have h1 : g⁻¹ * (g * z * g⁻¹) * g =
        g⁻¹ * ((g * y * g⁻¹) * (g * x * g⁻¹) * (g * y * g⁻¹)⁻¹) * g := by
      rw [hzEq]
    simpa [mul_assoc] using h1
  rwa [← hzy]

private lemma card_subgroups_between_eq {G : Type u} [Group G]
    {H M : Subgroup G} (hHM : H ≤ M) (n : ℕ) :
    Nat.card {K : Subgroup G | H ≤ K ∧ K ≤ M ∧ Nat.card K = n} =
      Nat.card {K' : Subgroup M | H.subgroupOf M ≤ K' ∧ Nat.card K' = n} := by
  refine Nat.card_congr
    { toFun := fun ⟨K, hHK, hKM, hKcard⟩ ↦
        ⟨K.subgroupOf M, Subgroup.comap_mono hHK, by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv, hKcard]⟩
      invFun := fun ⟨K', hHK', hK'card⟩ ↦
        ⟨K'.map M.subtype, by
          rw [← Subgroup.map_subgroupOf_eq_of_le hHM]
          exact Subgroup.map_mono hHK',
          by
            rintro _ ⟨x, -, rfl⟩
            exact x.2,
          by
            have eK' := (Subgroup.equivMapOfInjective K' M.subtype M.subtype_injective).symm.toEquiv
            rw [Nat.card_congr eK', hK'card]⟩
      left_inv := fun ⟨K, _, hKM, _⟩ ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le hKM)
      right_inv := fun ⟨K', _, _⟩ ↦
        Subtype.ext (Subgroup.comap_map_eq_self_of_injective M.subtype_injective K') }

private lemma card_subgroups_between_modEq_one {p k : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (hG : IsPGroup p G) {H M : Subgroup G} (hHM : H ≤ M)
    (hH : Nat.card H ≤ p ^ k) (hM : p ^ k ≤ Nat.card M) :
    Nat.card {K : Subgroup G | H ≤ K ∧ K ≤ M ∧ Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  rw [card_subgroups_between_eq hHM (p ^ k)]
  have hH' : Nat.card (H.subgroupOf M) ≤ p ^ k := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv]
  exact IsPGroup.card_subgroups_ge_card_eq_pow_modEq_one (hG.to_subgroup M)
    (H.subgroupOf M) hH' hM

/-! ### Theorem I: Equivalence of Conditions (A), (B), and (C) -/

/-- `(A) → (B)` in Theorem I: proved by strong induction on the index `H.index` via Möbius
inversion on the subgroup lattice of `G`. -/
theorem condA_imp_condB {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hA : CondA X p G) :
    CondB X p G := by
  classical
  have hp : p.Prime := Fact.out
  have hfinSub : Finite (Subgroup G) := finite_subgroup
  have hftSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  rw [condA_iff] at hA
  rw [condB_iff]
  intro H
  suffices hall : ∀ n : ℕ, ∀ K : Subgroup G, K.index = n → IsXSubgroup X K →
      bCount X K ≡ 1 [MOD p] from hall H.index H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hKn hKX
    by_cases hKmax : IsMaximalXSubgroup X K
    · rw [bCount_eq_one_of_maximal X hKmax]
    · let δ : Subgroup G → ℤ := fun L ↦ if IsMaximalXSubgroup X L then 1 else 0
      let b : Subgroup G → ℤ := fun L ↦ (bCount X L : ℤ)
      have hb_sum : ∀ L : Subgroup G, b L = ∑ M ∈ Finset.Ici L, δ M := by
        intro L
        change (bCount X L : ℤ) =
          ∑ M ∈ Finset.Ici L, (if IsMaximalXSubgroup X M then (1 : ℤ) else 0)
        rw [Finset.sum_boole, bCount_def, natCard_setOf_eq_card_filter]
        congr 2
        ext M
        simp [Finset.mem_Ici]
      have hinv : δ K = ∑ L ∈ Finset.Ici K, IncidenceAlgebra.mu ℤ K L * b L :=
        IncidenceAlgebra.moebius_inversion_top δ b hb_sum K
      have hδK : δ K = 0 := by simp [δ, hKmax]
      let g : Subgroup G → ℤ := fun L ↦
        if L = K then b K
        else if IsXSubgroup X L ∧ Nat.card L = p * Nat.card K then -1 else 0
      have hterm : ∀ L ∈ Finset.Ici K,
          IncidenceAlgebra.mu ℤ K L * b L ≡ g L [ZMOD (p : ℤ)] := by
        intro L hKL_mem
        have hKL : K ≤ L := Finset.mem_Ici.mp hKL_mem
        by_cases hEq : L = K
        · subst hEq
          simp [g]
        · have hlt : K < L := lt_of_le_of_ne hKL (Ne.symm hEq)
          obtain ⟨r, hr⟩ := (hG.to_subgroup L).index (K.subgroupOf L)
          have hLcard : Nat.card L = p ^ r * Nat.card K := by
            have hmul := (K.subgroupOf L).index_mul_card
            rw [hr, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL).toEquiv] at hmul
            exact hmul.symm
          have hr_ne0 : r ≠ 0 := by
            rintro rfl
            rw [pow_zero, one_mul] at hLcard
            exact (natCard_lt_natCard_of_lt hlt).ne hLcard.symm
          by_cases hr1 : r = 1
          · subst hr1
            rw [pow_one] at hLcard
            have hmu : IncidenceAlgebra.mu ℤ K L = -1 :=
              IsPGroup.mu_of_card_eq_prime_mul hKL hLcard
            rw [hmu, neg_one_mul]
            by_cases hLX : IsXSubgroup X L
            · have hgL : g L = -1 := by
                simp only [g, hEq, ↓reduceIte, hLX, hLcard, and_self]
              rw [hgL]
              have hLidx : L.index < n := hKn ▸ index_lt_of_lt hlt
              have hLb : bCount X L ≡ 1 [MOD p] := ih L.index hLidx L rfl hLX
              have hLbZ : b L ≡ 1 [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr hLb
              exact hLbZ.neg
            · have hgL : g L = 0 := by
                simp only [g, hEq, ↓reduceIte, hLX, false_and]
              have hLb0 : b L = 0 := by simp [b, bCount_eq_zero_of_not_isXSubgroup X hLX]
              rw [hgL, hLb0, neg_zero]
          · have hr2 : 2 ≤ r := by omega
            have hp2_le : p ^ 2 * Nat.card K ≤ Nat.card L := by
              rw [hLcard]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hr2)
            have hLne : Nat.card L ≠ p * Nat.card K := by
              intro hEq'
              have h1 : p ^ 2 ≤ p := by
                have h2 : p ^ 2 * Nat.card K ≤ p * Nat.card K := by omega
                exact Nat.le_of_mul_le_mul_right h2 Nat.card_pos
              have hp2 : 2 ≤ p := hp.two_le
              nlinarith
            have hgL : g L = 0 := by
              simp only [g, hEq, ↓reduceIte, hLne, and_false]
            rw [hgL]
            have hdvd : (p : ℤ) ∣ IncidenceAlgebra.mu ℤ K L :=
              hG.prime_dvd_mu_of_prime_sq_mul_le hKL hp2_le
            exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd _)
      have hsum_mod : (0 : ℤ) ≡ ∑ L ∈ Finset.Ici K, g L [ZMOD (p : ℤ)] := by
        rw [← hδK, hinv]
        exact sum_intModEq (Finset.Ici K) _ g hterm
      have hK_mem : K ∈ Finset.Ici K := Finset.mem_Ici.mpr le_rfl
      have hsum_eval : ∑ L ∈ Finset.Ici K, g L = b K - (aCount X p K : ℤ) := by
        rw [← Finset.add_sum_erase _ _ hK_mem]
        have hgK : g K = b K := by simp [g]
        rw [hgK, sub_eq_add_neg]
        congr 1
        have hstep : ∑ L ∈ (Finset.Ici K).erase K, g L =
            ∑ L ∈ (Finset.Ici K).erase K,
              if IsXSubgroup X L ∧ Nat.card L = p * Nat.card K then (-1 : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          have hne : L ≠ K := (Finset.mem_erase.mp hL).1
          simp only [g, hne, ↓reduceIte]
        rw [hstep]
        have hneg : ∀ L : Subgroup G,
            (if IsXSubgroup X L ∧ Nat.card L = p * Nat.card K then (-1 : ℤ) else 0) =
              -(if IsXSubgroup X L ∧ Nat.card L = p * Nat.card K then (1 : ℤ) else 0) := by
          intro L; split_ifs <;> ring
        simp_rw [hneg, Finset.sum_neg_distrib, Finset.sum_boole]
        congr 1
        rw [aCount_def, natCard_setOf_eq_card_filter]
        congr 2
        ext L
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ici, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hne, hle⟩, h1, h2⟩ ↦ ⟨lt_of_le_of_ne hle (Ne.symm hne), h1, h2⟩,
          fun ⟨hlt, h1, h2⟩ ↦ ⟨⟨hlt.ne', hlt.le⟩, h1, h2⟩⟩
      rw [hsum_eval] at hsum_mod
      have hbaZ : (bCount X K : ℤ) ≡ (aCount X p K : ℤ) [ZMOD (p : ℤ)] := by
        have h1 := hsum_mod.add_right (aCount X p K : ℤ)
        simpa [b] using h1.symm
      have hba : bCount X K ≡ aCount X p K [MOD p] := Int.natCast_modEq_iff.mp hbaZ
      have ha_ne : aCount X p K ≠ 0 := by
        rw [aCount_ne_zero_iff]
        have hex : ∃ M : Subgroup G, K < M ∧ IsXSubgroup X M := by
          by_contra hno
          push Not at hno
          exact hKmax ((isMaximalXSubgroup_iff_forall_lt X).mpr ⟨hKX, hno⟩)
        obtain ⟨M, hKM, hMX⟩ := hex
        obtain ⟨L, hKL, hLM, hLcard⟩ := hG.exists_lt_card_eq_prime_mul hKM
        exact ⟨L, hKL, hMX.mono hLM, hLcard⟩
      exact hba.trans (hA K hKX ha_ne)

/-- `(B) → (C)` in Theorem I: proved by double counting pairs `(K, M)` of `X`-subgroups of order
`p ^ k` inside maximal `X`-subgroups containing `H`. -/
theorem condB_imp_condC {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hB : CondB X p G) :
    CondC X p G := by
  classical
  have hfinSub : Finite (Subgroup G) := finite_subgroup
  have hftSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [condB_iff] at hB
  rw [condC_iff]
  intro H hHX k hHcard hsup
  let ℳ : Finset (Subgroup G) :=
    Finset.univ.filter (fun M ↦ H ≤ M ∧ IsMaximalXSubgroup X M)
  let 𝒦 : Finset (Subgroup G) :=
    Finset.univ.filter (fun K ↦ H ≤ K ∧ IsXSubgroup X K ∧ Nat.card K = p ^ k)
  have hℳ_card : ℳ.card = bCount X H := by
    rw [bCount_def, natCard_setOf_eq_card_filter]
  have h𝒦_card : 𝒦.card = cCount X p k H := by
    rw [cCount_def, natCard_setOf_eq_card_filter]
  have hdouble := sum_card_filter_eq_sum_card_filter 𝒦 ℳ (· ≤ ·)
  have hlhs : (∑ K ∈ 𝒦, (ℳ.filter (fun M ↦ K ≤ M)).card) ≡ 𝒦.card [MOD p] := by
    refine sum_modEq_card 𝒦 _ fun K hK ↦ ?_
    obtain ⟨_, hHK, hKX, _⟩ := Finset.mem_filter.mp hK
    have hfilt : ℳ.filter (fun M ↦ K ≤ M) =
        Finset.univ.filter (fun M ↦ K ≤ M ∧ IsMaximalXSubgroup X M) := by
      ext M
      simp only [ℳ, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, hMmax⟩, hKM⟩ ↦ ⟨hKM, hMmax⟩, fun ⟨hKM, hMmax⟩ ↦ ⟨⟨hHK.trans hKM, hMmax⟩, hKM⟩⟩
    rw [hfilt, ← natCard_setOf_eq_card_filter, ← bCount_def]
    exact hB K hKX
  have hrhs : (∑ M ∈ ℳ, (𝒦.filter (fun K ↦ K ≤ M)).card) ≡ ℳ.card [MOD p] := by
    refine sum_modEq_card ℳ _ fun M hM ↦ ?_
    obtain ⟨_, hHM, hMmax⟩ := Finset.mem_filter.mp hM
    have hfilt : 𝒦.filter (fun K ↦ K ≤ M) =
        Finset.univ.filter (fun K ↦ H ≤ K ∧ K ≤ M ∧ Nat.card K = p ^ k) := by
      ext K
      simp only [𝒦, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hHK, _, hKcard⟩, hKM⟩ ↦ ⟨hHK, hKM, hKcard⟩,
        fun ⟨hHK, hKM, hKcard⟩ ↦ ⟨⟨hHK, hMmax.isXSubgroup.mono hKM, hKcard⟩, hKM⟩⟩
    rw [hfilt, ← natCard_setOf_eq_card_filter]
    have hMcard : p ^ k ≤ Nat.card M := hsup.trans (supX_le_of_maximal X hHM hMmax)
    exact card_subgroups_between_modEq_one hG hHM hHcard hMcard
  rw [← h𝒦_card]
  exact (hlhs.symm.trans (hdouble ▸ hrhs)).trans (hℳ_card ▸ hB H hHX)

/-- `(C) → (A)` in Theorem I: every non-maximal `X`-subgroup `H` of order `p ^ m` satisfies
`p ^ (m + 1) ≤ supX X H` and `aCount X p H = cCount X p (m + 1) H`. -/
theorem condC_imp_condA {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) (hC : CondC X p G) :
    CondA X p G := by
  have hp : p.Prime := Fact.out
  rw [condC_iff] at hC
  rw [condA_iff]
  intro H hHX ha_ne
  have hnotmax : ¬ IsMaximalXSubgroup X H := fun hmax ↦
    ha_ne (remark_2_aCount_eq_zero_of_maximal X hmax)
  have hlt_sup : Nat.card H < supX X H :=
    lt_of_le_of_ne (card_le_supX X hHX)
      (fun hEq ↦ hnotmax ((supX_eq_card_iff_maximal X hHX).mp hEq.symm))
  obtain ⟨M, _, _, hMcard⟩ := exists_maximal_card_eq_supX X hHX
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (hG.to_subgroup M)
  have hmr : m < r := by
    have hpow : p ^ m < p ^ r := by rw [← hm, ← hr, hMcard]; exact hlt_sup
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow
  have hle1 : Nat.card H ≤ p ^ (m + 1) := by
    rw [hm]
    exact Nat.pow_le_pow_right hp.pos (Nat.le_succ m)
  have hle2 : p ^ (m + 1) ≤ supX X H := by
    rw [← hMcard, hr]
    exact Nat.pow_le_pow_right hp.pos hmr
  rw [remark_3_aCount_eq_cCount_succ X hm]
  exact hC H hHX (m + 1) hle1 hle2

/-- **Theorem I** (Aivazidis–Loukaki): for a finite `p`-group `G` and any subgroup-closed class `X`,
the congruence conditions `CondA`, `CondB`, and `CondC` are pairwise equivalent. -/
theorem theorem_I {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] :
    (CondA X p G ↔ CondB X p G) ∧
      (CondB X p G ↔ CondC X p G) ∧
      (CondC X p G ↔ CondA X p G) :=
  ⟨⟨condA_imp_condB hG X, fun hB ↦ condC_imp_condA hG X (condB_imp_condC hG X hB)⟩,
    ⟨condB_imp_condC hG X, fun hC ↦ condA_imp_condB hG X (condC_imp_condA hG X hC)⟩,
    ⟨condC_imp_condA hG X, fun hA ↦ condB_imp_condC hG X (condA_imp_condB hG X hA)⟩⟩

/-! ### Theorem II (Forward Direction): Conditions (1) and (2) -/

/-- Forward direction `(A) → (1)` of Theorem II: under `CondA`, every maximal normal `X`-subgroup
of `G` is also a maximal `X`-subgroup of `G`. -/
theorem condA_imp_condB1 {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hA : CondA X p G) :
    CondB1 X G := by
  have hp : p.Prime := Fact.out
  rw [condA_iff] at hA
  rw [condB1_iff]
  intro H hH
  let S : Set (Subgroup G) :=
    {K : Subgroup G | H < K ∧ IsXSubgroup X K ∧ Nat.card K = p * Nat.card H}
  have hS_conj : ∀ (g : G) (K : Subgroup G), K ∈ S → K.map (MulAut.conj g).toMonoidHom ∈ S := by
    intro g K ⟨hHK, hKX, hKcard⟩
    refine ⟨?_, hKX.conj g, by rw [natCard_conj, hKcard]⟩
    refine lt_of_le_of_ne (le_conj_of_normal hH.normal hHK.le g) ?_
    intro hEq
    have hcard : Nat.card H = p * Nat.card H :=
      calc Nat.card H = Nat.card (K.map (MulAut.conj g).toMonoidHom) :=
            congrArg (fun L : Subgroup G ↦ Nat.card L) hEq
        _ = Nat.card K := natCard_conj K g
        _ = p * Nat.card H := hKcard
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hS_non : ∀ K ∈ S, ¬ K.Normal := by
    intro K ⟨hHK, hKX, _⟩ hKN
    exact hHK.ne' (hH.eq_of_le hKN hKX hHK.le)
  have hdvd : p ∣ aCount X p H := by
    rw [aCount_def]
    exact hG.prime_dvd_card_nonnormal S hS_conj hS_non
  have ha0 : aCount X p H = 0 := by
    by_contra hne
    have hmod1 : aCount X p H ≡ 1 [MOD p] := hA H hH.isXSubgroup hne
    have hmod0 : aCount X p H ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have h01 : 0 ≡ 1 [MOD p] := hmod0.symm.trans hmod1
    have hp1 : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp h01.symm
    exact hp.not_dvd_one hp1
  rw [isMaximalXSubgroup_iff_forall_lt]
  refine ⟨hH.isXSubgroup, fun K hHK hKX ↦ ?_⟩
  obtain ⟨L, hHL, hLK, hLcard⟩ := hG.exists_lt_card_eq_prime_mul hHK
  have hne : aCount X p H ≠ 0 :=
    (aCount_ne_zero_iff X p H).mpr ⟨L, hHL, hKX.mono hLK, hLcard⟩
  exact hne ha0

/-- Forward direction `(B) → (2)` of Theorem II: under `CondB`, for every normal `X`-subgroup `H`
and every `k` with `|H| ≤ p ^ k ≤ nsupX X H`, we have `cCount X p k H ≡ 1 [MOD p]`. -/
theorem condB_imp_condB2 {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hB : CondB X p G) :
    CondB2 X p G := by
  classical
  have hfinSub : Finite (Subgroup G) := finite_subgroup
  have hftSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  have hA : CondA X p G := (theorem_I hG X).1.mpr hB
  have hB1 : CondB1 X G := condA_imp_condB1 hG X hA
  rw [condB_iff] at hB
  rw [condB1_iff] at hB1
  rw [condB2_iff]
  intro H hHN hHX k hHcard hnsup
  let ℳ : Finset (Subgroup G) :=
    Finset.univ.filter (fun M ↦ H ≤ M ∧ IsMaximalNormalXSubgroup X M ∧ Nat.card M = p ^ k)
  let 𝒦 : Finset (Subgroup G) :=
    Finset.univ.filter (fun K ↦ H ≤ K ∧ IsXSubgroup X K ∧ ¬ IsMaximalXSubgroup X K ∧
      Nat.card K = p ^ k)
  let ℒ : Finset (Subgroup G) :=
    Finset.univ.filter (fun L ↦ H ≤ L ∧ IsMaximalXSubgroup X L ∧ ¬ L.Normal ∧
      Nat.card L ≤ p ^ k)
  let ℒ₁ : Finset (Subgroup G) :=
    Finset.univ.filter (fun L ↦ H ≤ L ∧ IsMaximalXSubgroup X L ∧ ¬ L.Normal ∧
      Nat.card L = p ^ k)
  let 𝒯 : Finset (Subgroup G) :=
    Finset.univ.filter (fun T ↦ H ≤ T ∧ IsMaximalXSubgroup X T ∧ p ^ k < Nat.card T)
  have hdiv_ℒ : p ∣ ℒ.card := by
    rw [← natCard_setOf_eq_card_filter]
    refine hG.prime_dvd_card_nonnormal _ (fun g L hL ↦ ?_) (fun L hL ↦ hL.2.2.1)
    rcases hL with ⟨hHL, hLmax, hLnon, hLcard⟩
    exact ⟨le_conj_of_normal hHN hHL g, isMaximalXSubgroup_conj hLmax g,
      not_normal_conj hLnon g, by rwa [natCard_conj]⟩
  have hdiv_ℒ₁ : p ∣ ℒ₁.card := by
    rw [← natCard_setOf_eq_card_filter]
    refine hG.prime_dvd_card_nonnormal _ (fun g L hL ↦ ?_) (fun L hL ↦ hL.2.2.1)
    rcases hL with ⟨hHL, hLmax, hLnon, hLcard⟩
    exact ⟨le_conj_of_normal hHN hHL g, isMaximalXSubgroup_conj hLmax g,
      not_normal_conj hLnon g, by rwa [natCard_conj]⟩
  have hdisj_𝒦ℳ : Disjoint 𝒦 ℳ := by
    rw [Finset.disjoint_left]
    intro K hK hM
    exact (Finset.mem_filter.mp hK).2.2.2.1 (hB1 K (Finset.mem_filter.mp hM).2.2.1)
  have hdisj_𝒦ℳ_ℒ₁ : Disjoint (𝒦 ∪ ℳ) ℒ₁ := by
    rw [Finset.disjoint_left]
    intro K hK hL
    have hL' := Finset.mem_filter.mp hL
    rcases Finset.mem_union.mp hK with hK' | hM'
    · exact (Finset.mem_filter.mp hK').2.2.2.1 hL'.2.2.1
    · exact hL'.2.2.2.1 (Finset.mem_filter.mp hM').2.2.1.normal
  have hc_eq : cCount X p k H = 𝒦.card + ℳ.card + ℒ₁.card := by
    rw [cCount_def, natCard_setOf_eq_card_filter, ← Finset.card_union_of_disjoint hdisj_𝒦ℳ,
      ← Finset.card_union_of_disjoint hdisj_𝒦ℳ_ℒ₁]
    congr 1
    ext K
    simp only [𝒦, ℳ, ℒ₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hHK, hKX, hKcard⟩
      by_cases hKmax : IsMaximalXSubgroup X K
      · by_cases hKN : K.Normal
        · left; right
          refine ⟨hHK, (isMaximalNormalXSubgroup_iff X).mpr ⟨hKN, hKX, ?_⟩, hKcard⟩
          intro L _ hLX hKL
          exact hKmax.eq_of_le hLX hKL
        · right
          exact ⟨hHK, hKmax, hKN, hKcard⟩
      · left; left
        exact ⟨hHK, hKX, hKmax, hKcard⟩
    · rintro ((⟨hHK, hKX, _, hKcard⟩ | ⟨hHK, hMmax, hMcard⟩) | ⟨hHK, hLmax, _, hLcard⟩)
      · exact ⟨hHK, hKX, hKcard⟩
      · exact ⟨hHK, hMmax.isXSubgroup, hMcard⟩
      · exact ⟨hHK, hLmax.isXSubgroup, hLcard⟩
  have hdisj_ℒℳ : Disjoint ℒ ℳ := by
    rw [Finset.disjoint_left]
    intro L hL hM
    exact (Finset.mem_filter.mp hL).2.2.2.1 (Finset.mem_filter.mp hM).2.2.1.normal
  have hdisj_ℒℳ_𝒯 : Disjoint (ℒ ∪ ℳ) 𝒯 := by
    rw [Finset.disjoint_left]
    intro M hM hT
    have hTcard := (Finset.mem_filter.mp hT).2.2.2
    rcases Finset.mem_union.mp hM with hL | hM'
    · have hLcard := (Finset.mem_filter.mp hL).2.2.2.2
      omega
    · have hMcard := (Finset.mem_filter.mp hM').2.2.2
      omega
  have hb_eq : bCount X H = ℒ.card + ℳ.card + 𝒯.card := by
    rw [bCount_def, natCard_setOf_eq_card_filter, ← Finset.card_union_of_disjoint hdisj_ℒℳ,
      ← Finset.card_union_of_disjoint hdisj_ℒℳ_𝒯]
    congr 1
    ext M
    simp only [ℒ, ℳ, 𝒯, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hHM, hMmax⟩
      by_cases hgt : p ^ k < Nat.card M
      · right
        exact ⟨hHM, hMmax, hgt⟩
      · have hle : Nat.card M ≤ p ^ k := Nat.le_of_not_lt hgt
        by_cases hMN : M.Normal
        · left; right
          have hMnormMax : IsMaximalNormalXSubgroup X M :=
            (isMaximalNormalXSubgroup_iff X).mpr
              ⟨hMN, hMmax.isXSubgroup, fun L _ hLX hML ↦ hMmax.eq_of_le hLX hML⟩
          have hge : p ^ k ≤ Nat.card M :=
            hnsup.trans (nsupX_le_of_maximalNormal X hHM hMnormMax)
          exact ⟨hHM, hMnormMax, le_antisymm hle hge⟩
        · left; left
          exact ⟨hHM, hMmax, hMN, hle⟩
    · rintro ((⟨hHM, hMmax, _, _⟩ | ⟨hHM, hMnormMax, _⟩) | ⟨hHM, hMmax, _⟩)
      · exact ⟨hHM, hMmax⟩
      · exact ⟨hHM, hB1 M hMnormMax⟩
      · exact ⟨hHM, hMmax⟩
  have hdouble := sum_card_filter_eq_sum_card_filter 𝒦 𝒯 (· ≤ ·)
  have hlhs : (∑ K ∈ 𝒦, (𝒯.filter (fun T ↦ K ≤ T)).card) ≡ 𝒦.card [MOD p] := by
    refine sum_modEq_card 𝒦 _ fun K hK ↦ ?_
    obtain ⟨_, hHK, hKX, hKnonmax, hKcard⟩ := Finset.mem_filter.mp hK
    have hfilt : 𝒯.filter (fun T ↦ K ≤ T) =
        Finset.univ.filter (fun T ↦ K ≤ T ∧ IsMaximalXSubgroup X T) := by
      ext T
      simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hTmax, _⟩, hKT⟩
        exact ⟨hKT, hTmax⟩
      · rintro ⟨hKT, hTmax⟩
        refine ⟨⟨hHK.trans hKT, hTmax, ?_⟩, hKT⟩
        have hlt : K < T := lt_of_le_of_ne hKT fun hEq ↦ hKnonmax (hEq ▸ hTmax)
        rw [← hKcard]
        exact natCard_lt_natCard_of_lt hlt
    rw [hfilt, ← natCard_setOf_eq_card_filter, ← bCount_def]
    exact hB K hKX
  have hrhs : (∑ T ∈ 𝒯, (𝒦.filter (fun K ↦ K ≤ T)).card) ≡ 𝒯.card [MOD p] := by
    refine sum_modEq_card 𝒯 _ fun T hT ↦ ?_
    obtain ⟨_, hHT, hTmax, hTcard⟩ := Finset.mem_filter.mp hT
    have hfilt : 𝒦.filter (fun K ↦ K ≤ T) =
        Finset.univ.filter (fun K ↦ H ≤ K ∧ K ≤ T ∧ Nat.card K = p ^ k) := by
      ext K
      simp only [𝒦, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hHK, _, _, hKcard⟩, hKT⟩
        exact ⟨hHK, hKT, hKcard⟩
      · rintro ⟨hHK, hKT, hKcard⟩
        refine ⟨⟨hHK, hTmax.isXSubgroup.mono hKT, ?_, hKcard⟩, hKT⟩
        intro hKmax
        have hEq : T = K := hKmax.eq_of_le hTmax.isXSubgroup hKT
        rw [hEq, hKcard] at hTcard
        exact lt_irrefl _ hTcard
    rw [hfilt, ← natCard_setOf_eq_card_filter]
    exact card_subgroups_between_modEq_one hG hHT hHcard hTcard.le
  have huw : 𝒦.card ≡ 𝒯.card [MOD p] := hlhs.symm.trans (hdouble ▸ hrhs)
  have hℒ_mod : ℒ.card ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv_ℒ
  have hℒ₁_mod : ℒ₁.card ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv_ℒ₁
  have h1 : 𝒦.card + ℳ.card + ℒ₁.card ≡ 𝒯.card + ℳ.card + 0 [MOD p] :=
    (huw.add_right ℳ.card).add hℒ₁_mod
  have h2 : 𝒯.card + ℳ.card + 0 ≡ ℒ.card + ℳ.card + 𝒯.card [MOD p] := by
    have h3 : 0 + (ℳ.card + 𝒯.card) ≡ ℒ.card + (ℳ.card + 𝒯.card) [MOD p] :=
      hℒ_mod.symm.add_right (ℳ.card + 𝒯.card)
    simpa [add_comm, add_left_comm, add_assoc] using h3
  rw [hc_eq]
  exact (h1.trans h2).trans (hb_eq ▸ hB H hHX)

/-- **Theorem II (forward direction)** (Aivazidis–Loukaki): if a finite `p`-group `G` satisfies
`CondA` for a subgroup-closed class `X`, then `G` satisfies both `CondB1` and `CondB2`. -/
theorem theorem_II_forward {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hA : CondA X p G) :
    CondB1 X G ∧ CondB2 X p G :=
  ⟨condA_imp_condB1 hG X hA, condB_imp_condB2 hG X (condA_imp_condB hG X hA)⟩

/-- Forward direction of Theorem II starting from `CondB`. -/
theorem theorem_II_forward_of_condB {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hB : CondB X p G) :
    CondB1 X G ∧ CondB2 X p G :=
  theorem_II_forward hG X ((theorem_I hG X).1.mpr hB)

/-- Forward direction of Theorem II starting from `CondC`. -/
theorem theorem_II_forward_of_condC {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (X : FiniteGroupClass.{u}) [IsSubgroupClosed X] (hC : CondC X p G) :
    CondB1 X G ∧ CondB2 X p G :=
  theorem_II_forward hG X (condC_imp_condA hG X hC)

end Papers.arxiv_2201_07504
