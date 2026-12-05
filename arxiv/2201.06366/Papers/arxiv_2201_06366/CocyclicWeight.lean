module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2201_06366.Defs
import Papers.arxiv_2201_06366.CharacterIdempotents
import Papers.arxiv_2201_06366.CornerReduction
import Papers.arxiv_2201_06366.IdempotentAlgebra
import TauCeti.RingTheory.Idempotents.Primitive.Basic


/-!
# Minimum Hamming Weight Formulas for Cocyclic Ideals

Minimum Hamming weight formulas for cocyclic ideals $I_H = (\mathbb{F}G)e_H$ in semisimple
finite abelian group algebras $\mathbb{F}G$, reducing to the bottom subgroup ideal of the
cyclic quotient $G/H$ via the corner algebra isomorphism.

## Main declarations

- `idealWeight_cocyclicIdeal_top`: minimum weight $w(I_G) = |G|$ for the whole-group ideal.
- `idealWeight_cocyclicIdeal_bot_of_isCyclic`: minimum weight $w(I_\perp) = 2^{|\pi(|C|)|}$ for
  a finite cyclic group $C$.
- `idealWeight_cocyclicIdeal`: minimum weight $w(I_H) = 2^{|\pi([G : H])|} |H|$ for any cocyclic
  or whole-group subgroup $H \le G$.
- `idealWeight_cocyclicIdeal_of_isPGroup`: specialization $w(I_H) = 2|H|$ for cocyclic subgroups
  of finite abelian $p$-groups.

## Source correspondence

- Formalizes the minimum Hamming weight formulas for cocyclic ideals in
  `main.tex`: the whole-group case $w(I_G) = |G|$ and
  $p$-group case $w(I_H) = 2|H|$ (Section 3, citing Proposition 2.1 of Dutra–Ferraz–Milies
  `\cite{DFM}`), and the composite-group formula `Lemma \ref{reduction2}` in Section 4
  (generalizing Proposition 2.3(ii) of `\cite{DFM}`).
-/

public section

namespace Papers.arxiv_2201_06366

section MinimumWeight

/-- For the whole group $H = G$, the cocyclic ideal $I_G = (\mathbb{F}G)\widehat{G}$ has
minimum Hamming weight $|G|$. -/
theorem idealWeight_cocyclicIdeal_top (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (hG : (Nat.card G : F) ≠ 0) :
    idealWeight (cocyclicIdeal F G ⊤) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite (⊤ : Subgroup G)
  have hne : cocyclicIdeal F G ⊤ ≠ ⊥ := cocyclicIdeal_ne_bot F G ⊤ (Or.inr rfl) hG
  obtain ⟨x, hx, hx0, hwx⟩ := exists_wordWeight_eq_idealWeight hne
  rw [← hwx, wordWeight_eq_card_support]
  rw [cocyclicIdeal_def, cocyclicIdem_top] at hx
  have hmul : x * subgroupIdem F ⊤ = x :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_subgroupIdem F ⊤ (by simpa using hG))).mp hx
  have hconst : ∀ g₁ g₂ : G, x.coeff g₁ = x.coeff g₂ := fun g₁ g₂ ↦ by
    rw [← hmul, coeff_mul_subgroupIdem, coeff_mul_subgroupIdem]
    congr 1
    refine Fintype.sum_equiv
      { toFun t := ⟨t.1 * (g₁⁻¹ * g₂), Subgroup.mem_top _⟩
        invFun t := ⟨t.1 * (g₂⁻¹ * g₁), Subgroup.mem_top _⟩
        left_inv t := Subtype.ext (by group)
        right_inv t := Subtype.ext (by group) } _ _ fun t ↦ ?_
    change x.coeff (g₁ * (t : G)⁻¹) = x.coeff (g₂ * ((t : G) * (g₁⁻¹ * g₂))⁻¹)
    rw [show g₂ * ((t : G) * (g₁⁻¹ * g₂))⁻¹ = g₁ * (t : G)⁻¹ by group]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, x.coeff g₀ ≠ 0 := by
    by_contra! hall
    exact hx0 (MonoidAlgebra.ext (Finsupp.ext hall))
  rw [show x.coeff.support = Finset.univ from by
    ext g
    simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_univ, iff_true]
    rw [hconst g g₀]
    exact hg₀, Finset.card_univ, Nat.card_eq_fintype_card]

private lemma exists_card_le_support_of_subset {F C : Type*} [Field F] [CommGroup C] [Fintype C]
    [DecidableEq C] (x : MonoidAlgebra F C) (P : Finset ℕ) (hP_prime : ∀ p ∈ P, p.Prime)
    (hx : ∀ p ∈ P, ∀ g : C,
      ∑ u ∈ (Finset.univ : Finset C).filter (· ^ p = 1), x.coeff (g * u) = 0)
    (S : Finset ℕ) (hSP : S ⊆ P) (g₀ : C)
    (hg₀ : ∃ h₀ ∈ (S.sup fun p ↦ cocyclicPrimeLift C ⊥ {p}), x.coeff (g₀ * h₀) ≠ 0) :
    2 ^ S.card ≤ Nat.card {a : C //
      a ∈ x.coeff.support ∧ ∃ h ∈ (S.sup fun p ↦ cocyclicPrimeLift C ⊥ {p}), a = g₀ * h} := by
  classical
  induction S using Finset.induction_on generalizing g₀ with
  | empty =>
    rcases hg₀ with ⟨h₀, hh₀, hne⟩
    simp only [Finset.sup_empty, Subgroup.mem_bot] at hh₀
    subst hh₀
    rw [Finset.card_empty, pow_zero, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr
      ⟨⟨g₀ * 1, Finsupp.mem_support_iff.mpr hne, 1, by simp, rfl⟩⟩
  | insert p S hpS ih =>
    have hpP : p ∈ P := hSP (Finset.mem_insert_self p S)
    have hS_sub : S ⊆ P := (Finset.subset_insert p S).trans hSP
    set N_p := cocyclicPrimeLift C ⊥ {p}
    set H_S := S.sup fun q ↦ cocyclicPrimeLift C ⊥ {q}
    rcases hg₀ with ⟨h₀, hh₀, hne⟩
    rw [Finset.sup_insert] at hh₀
    obtain ⟨hp_mem, hp_in, hS_mem, hS_in, rfl⟩ := Subgroup.mem_sup.mp hh₀
    have hsum0 : ∑ u : N_p, x.coeff ((g₀ * hS_mem) * (u : C)) = 0 := by
      rw [← Finset.sum_subtype (Finset.univ.filter (· ^ p = 1)) (fun u ↦ by
        simp [N_p, mem_cocyclicPrimeLift_iff]) (fun u ↦ x.coeff ((g₀ * hS_mem) * u))]
      exact hx p hpP (g₀ * hS_mem)
    have hne_term : x.coeff ((g₀ * hS_mem) * hp_mem) ≠ 0 := by
      rw [show (g₀ * hS_mem) * hp_mem = g₀ * (hp_mem * hS_mem) by ac_rfl]
      exact hne
    have hex_other :
        ∃ hp' : N_p, hp'.1 ≠ hp_mem ∧ x.coeff ((g₀ * hS_mem) * hp'.1) ≠ 0 := by
      by_contra! hall
      apply hne_term
      rw [← Finset.sum_eq_single ⟨hp_mem, hp_in⟩
        (fun u _ hu ↦ hall u (fun heq ↦ hu (Subtype.ext heq)))
        (fun h ↦ False.elim (h (Finset.mem_univ _))), hsum0]
    obtain ⟨⟨hp', hp'_mem⟩, hp'_ne, hne'⟩ := hex_other
    let A₁ := x.coeff.support.filter (fun a ↦ ∃ h ∈ H_S, a = (g₀ * hp_mem) * h)
    let A₂ := x.coeff.support.filter (fun a ↦ ∃ h ∈ H_S, a = (g₀ * hp') * h)
    let B := x.coeff.support.filter (fun a ↦ ∃ h ∈ N_p ⊔ H_S, a = g₀ * h)
    have hA₁_sub : A₁ ⊆ B := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨ha_supp, h, hh, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨ha_supp, hp_mem * h, Subgroup.mul_mem_sup hp_in hh, by ac_rfl⟩
    have hA₂_sub : A₂ ⊆ B := fun a ha ↦ by
      rcases Finset.mem_filter.mp ha with ⟨ha_supp, h, hh, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨ha_supp, hp' * h, Subgroup.mul_mem_sup hp'_mem hh, by ac_rfl⟩
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      rcases Finset.mem_filter.mp ha₁ with ⟨_, y₁, hy₁, rfl⟩
      rcases Finset.mem_filter.mp ha₂ with ⟨_, y₂, hy₂, heq⟩
      have heq' : hp_mem * y₁ = hp' * y₂ := mul_left_cancel (by
        calc g₀ * (hp_mem * y₁) = (g₀ * hp_mem) * y₁ := (mul_assoc _ _ _).symm
          _ = (g₀ * hp') * y₂ := heq
          _ = g₀ * (hp' * y₂) := mul_assoc _ _ _)
      have hcomm_mem : hp_mem⁻¹ * hp' ∈ N_p ⊓ H_S := by
        refine Subgroup.mem_inf.mpr ⟨N_p.mul_mem (N_p.inv_mem hp_in) hp'_mem, ?_⟩
        rw [show hp_mem⁻¹ * hp' = y₁ * y₂⁻¹ from by
          calc hp_mem⁻¹ * hp' = hp_mem⁻¹ * (hp' * y₂) * y₂⁻¹ := by group
            _ = hp_mem⁻¹ * (hp_mem * y₁) * y₂⁻¹ := by rw [heq']
            _ = y₁ * y₂⁻¹ := by group]
        exact H_S.mul_mem hy₁ (H_S.inv_mem hy₂)
      have hinf_bot : N_p ⊓ H_S = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        obtain ⟨hw1, hw2⟩ := Subgroup.mem_inf.mp hw
        have hwp : w ^ p = 1 := by
          rw [mem_cocyclicPrimeLift_iff, Finset.prod_singleton, Subgroup.mem_bot] at hw1
          exact hw1
        set M : ℕ := ∏ q ∈ S, q
        have hle : H_S ≤ (powMonoidHom M : C →* C).ker := by
          refine Finset.sup_le fun q hqS w' hw' ↦ ?_
          rw [mem_cocyclicPrimeLift_iff, Finset.prod_singleton, Subgroup.mem_bot] at hw'
          rw [MonoidHom.mem_ker, powMonoidHom_apply]
          obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) hqS
          calc w' ^ (∏ r ∈ S, r) = w' ^ (q * k) := by rw [hk]
            _ = (w' ^ q) ^ k := pow_mul _ _ _
            _ = 1 ^ k := by rw [hw']
            _ = 1 := one_pow _
        have hwM : w ^ M = 1 := MonoidHom.mem_ker.mp (hle hw2)
        have hcop : Nat.Coprime p M := Nat.Coprime.prod_right fun q hqS ↦
          (Nat.coprime_primes (hP_prime p hpP) (hP_prime q (hS_sub hqS))).mpr
            (fun hpq ↦ hpS (hpq ▸ hqS))
        have hord_dvd :=
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hwp) (orderOf_dvd_of_pow_eq_one hwM)
        rwa [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hord_dvd
      rw [hinf_bot, Subgroup.mem_bot] at hcomm_mem
      exact hp'_ne (eq_of_inv_mul_eq_one hcomm_mem).symm
    have h1 : 2 ^ S.card ≤ A₁.card := by
      refine (ih hS_sub (g₀ * hp_mem) ⟨hS_mem, hS_in, by
        rw [show (g₀ * hp_mem) * hS_mem = g₀ * (hp_mem * hS_mem) by ac_rfl]
        exact hne⟩).trans_eq ?_
      rw [← Fintype.card_coe A₁, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [A₁])
    have h2 : 2 ^ S.card ≤ A₂.card := by
      refine (ih hS_sub (g₀ * hp') ⟨hS_mem, hS_in, by
        rw [show (g₀ * hp') * hS_mem = (g₀ * hS_mem) * hp' by ac_rfl]
        exact hne'⟩).trans_eq ?_
      rw [← Fintype.card_coe A₂, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [A₂])
    have hB_card : B.card = Nat.card {a : C //
        a ∈ x.coeff.support ∧ ∃ h ∈ N_p ⊔ H_S, a = g₀ * h} := by
      rw [← Fintype.card_coe B, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [B])
    rw [Finset.sup_insert, ← hB_card]
    calc 2 ^ (insert p S).card
        = 2 ^ S.card + 2 ^ S.card := by
          rw [Finset.card_insert_of_notMem hpS, pow_succ, mul_two]
      _ ≤ A₁.card + A₂.card := Nat.add_le_add h1 h2
      _ = (A₁ ∪ A₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ B.card := Finset.card_le_card (Finset.union_subset hA₁_sub hA₂_sub)

/-- For a finite cyclic group $C$ with $|C| \ne 0$ in $\mathbb{F}$, the bottom cocyclic ideal
$I_\perp = (\mathbb{F}C)e_\perp$ has minimum Hamming weight $2^{|\pi(|C|)|}$. -/
theorem idealWeight_cocyclicIdeal_bot_of_isCyclic (F C : Type*) [Field F] [CommGroup C]
    [Fintype C] [hcyc : IsCyclic C] (hC : (Nat.card C : F) ≠ 0) :
    idealWeight (cocyclicIdeal F C ⊥) = 2 ^ (Nat.card C).primeFactors.card := by
  classical
  have hbot_or_top : IsCocyclic (⊥ : Subgroup C) ∨ (⊥ : Subgroup C) = ⊤ := by
    by_cases htop : (⊥ : Subgroup C) = ⊤
    · exact Or.inr htop
    · let N : Subgroup C := ⊥
      exact Or.inl (isCocyclic_iff_of_comm.mpr ⟨htop,
        isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)⟩)
  set P : Finset ℕ := (Nat.card C).primeFactors
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hidx : (⊥ : Subgroup C).index = Nat.card C := Subgroup.index_bot
  apply le_antisymm
  · have hg_ex : ∀ p : ℕ, ∃ g : C, p ∈ P → orderOf g = p := fun p ↦ by
      by_cases hpP : p ∈ P
      · have _ : Fact p.Prime := ⟨hP_prime p hpP⟩
        have hdvd : p ∣ Fintype.card C :=
          Nat.card_eq_fintype_card (α := C) ▸ Nat.dvd_of_mem_primeFactors hpP
        obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
        exact ⟨g, fun _ ↦ hg⟩
      · exact ⟨1, fun h ↦ False.elim (hpP h)⟩
    choose g hg_ord using hg_ex
    let α : MonoidAlgebra F C := ∏ p ∈ P, (1 - MonoidAlgebra.single (g p) (1 : F))
    have hα_exp : α = ∑ T ∈ P.powerset,
        (-1 : F) ^ T.card • MonoidAlgebra.single (∏ p ∈ T, g p) 1 := by
      simp_rw [α, sub_eq_add_neg, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hneg : (-1 : MonoidAlgebra F C) = algebraMap F (MonoidAlgebra F C) (-1) := by
        rw [map_neg, map_one]
      rw [Finset.prod_neg, MonoidAlgebra.prod_single, Finset.prod_const_one, hneg, ← map_pow,
        ← Algebra.smul_def]
    have hprod_inj : Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, g p) P.powerset := by
      intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      ext p₀
      by_cases hp₀ : p₀ ∈ P
      · set M : ℕ := ∏ q ∈ P.erase p₀, q
        have hp₀_prime : p₀.Prime := hP_prime p₀ hp₀
        have hnot_dvd : ¬ p₀ ∣ M := (hp₀_prime.coprime_iff_not_dvd).mp
          (Nat.Coprime.prod_right fun q hq ↦
            (Nat.coprime_primes hp₀_prime (hP_prime q (Finset.mem_of_mem_erase hq))).mpr
              (fun hpq ↦ Finset.notMem_erase p₀ P (hpq ▸ hq)))
        have hpow_T : ∀ T ⊆ P,
            (∏ p ∈ T, g p) ^ M = if p₀ ∈ T then (g p₀) ^ M else 1 := fun T hTP ↦ by
          have hpow_prod : ∀ S : Finset ℕ, (∏ p ∈ S, g p) ^ M = ∏ p ∈ S, (g p) ^ M := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, mul_pow, ih, Finset.prod_insert ha]
          have hprod_eval : (∏ p ∈ T, g p ^ M) = if p₀ ∈ T then g p₀ ^ M else 1 := by
            rw [← Finset.prod_ite_eq' T p₀ (fun p ↦ g p ^ M)]
            refine Finset.prod_congr rfl fun p hpT ↦ ?_
            split_ifs with hpp₀
            · subst hpp₀; rfl
            · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℕ ↦ r)
                (Finset.mem_erase.mpr ⟨hpp₀, hTP hpT⟩)
              have hgp_ord : (g p) ^ p = 1 := by
                calc (g p) ^ p = (g p) ^ orderOf (g p) := by rw [hg_ord p (hTP hpT)]
                  _ = 1 := pow_orderOf_eq_one (g p)
              calc (g p) ^ (∏ r ∈ P.erase p₀, r) = (g p) ^ (p * k) := by rw [hk]
                _ = ((g p) ^ p) ^ k := pow_mul _ _ _
                _ = 1 ^ k := by rw [hgp_ord]
                _ = 1 := one_pow _
          rw [hpow_prod T, hprod_eval]
        have hpow12 := congrArg (· ^ M) heq
        rw [hpow_T T₁ hT₁, hpow_T T₂ hT₂] at hpow12
        have hgp₀_ne : (g p₀) ^ M ≠ 1 := by
          rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one, hg_ord p₀ hp₀]
          exact hnot_dvd
        by_cases h1 : p₀ ∈ T₁ <;> by_cases h2 : p₀ ∈ T₂ <;> simp_all
      · exact ⟨fun h ↦ False.elim (hp₀ (hT₁ h)), fun h ↦ False.elim (hp₀ (hT₂ h))⟩
    have hsupp_α :
        α.coeff.support = P.powerset.image (fun T : Finset ℕ ↦ ∏ p ∈ T, g p) := by
      rw [hα_exp]
      ext x
      rw [Finset.mem_image, Finsupp.mem_support_iff, MonoidAlgebra.coeff_sum, Finset.sum_apply']
      have hsingle_eval : ∀ T : Finset ℕ,
          ((-1 : F) ^ T.card • MonoidAlgebra.single (∏ p ∈ T, g p) (1 : F)).coeff x =
          if (∏ p ∈ T, g p) = x then (-1 : F) ^ T.card else 0 := fun T ↦ by
        simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> simp
      simp_rw [hsingle_eval]
      refine ⟨fun hx ↦ ?_, fun ⟨T, hT, hx⟩ ↦ ?_⟩
      · by_contra! hnot
        exact hx (Finset.sum_eq_zero fun T hT ↦ by simp [hnot T hT])
      · rw [← hx]
        have hsum_eq : (∑ T' ∈ P.powerset,
            if ∏ p ∈ T', g p = ∏ p ∈ T, g p then (-1 : F) ^ T'.card else 0) =
            ∑ T' ∈ P.powerset, if T' = T then (-1 : F) ^ T'.card else 0 := by
          refine Finset.sum_congr rfl fun T' hT' ↦ ?_
          by_cases h1 : ∏ p ∈ T', g p = ∏ p ∈ T, g p
          · simp [hprod_inj hT' hT h1]
          · have h2 : T' ≠ T := fun heq ↦ h1 (heq ▸ rfl)
            simp [h1, h2]
        rw [hsum_eq, Finset.sum_ite_eq']
        simp [hT]
    have hwt_α : wordWeight α = 2 ^ P.card := by
      rw [wordWeight_eq_card_support, hsupp_α, Finset.card_image_of_injOn hprod_inj,
        Finset.card_powerset]
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      rw [h0, wordWeight_zero] at hwt_α
      exact (pow_pos (by norm_num : 0 < 2) P.card).ne' hwt_α.symm
    have hbot_idem : subgroupIdem F (⊥ : Subgroup C) = 1 := by
      ext g
      rw [subgroupIdem_coeff, MonoidAlgebra.one_def]
      change (if g ∈ (⊥ : Subgroup C) then (Nat.card (⊥ : Subgroup C) : F)⁻¹ else 0) =
        (Finsupp.single (1 : C) (1 : F)) g
      rw [Finsupp.single_apply, Subgroup.mem_bot]
      by_cases hg : g = 1
      · subst hg; simp
      · simp [hg, Ne.symm hg]
    have hα_mem : α ∈ cocyclicIdeal F C ⊥ := by
      rw [cocyclicIdeal_def, TauCeti.mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_cocyclicIdem F C ⊥ hbot_or_top hC), cocyclicIdem_def, hidx,
        Finset.mul_sum]
      have hterm : ∀ T ∈ P.powerset,
          α * ((-1 : F) ^ T.card • subgroupIdem F (cocyclicPrimeLift C ⊥ T)) =
          if T = ∅ then α else 0 := by
        intro T hT
        by_cases hT0 : T = ∅
        · subst hT0; simp [cocyclicPrimeLift_empty, hbot_idem]
        · obtain ⟨p₀, hp₀T⟩ := Finset.nonempty_iff_ne_empty.mpr hT0
          have hp₀P : p₀ ∈ P := Finset.mem_powerset.mp hT hp₀T
          have hgp₀_mem : g p₀ ∈ cocyclicPrimeLift C ⊥ T := by
            rw [mem_cocyclicPrimeLift_iff, Subgroup.mem_bot]
            obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) hp₀T
            have hgp_ord : (g p₀) ^ p₀ = 1 := by
              calc (g p₀) ^ p₀ = (g p₀) ^ orderOf (g p₀) := by rw [hg_ord p₀ hp₀P]
                _ = 1 := pow_orderOf_eq_one (g p₀)
            calc (g p₀) ^ (∏ r ∈ T, r) = (g p₀) ^ (p₀ * k) := by rw [hk]
              _ = ((g p₀) ^ p₀) ^ k := pow_mul _ _ _
              _ = 1 ^ k := by rw [hgp_ord]
              _ = 1 := one_pow _
          obtain ⟨β, hβ⟩ := Finset.dvd_prod_of_mem
            (fun p ↦ 1 - MonoidAlgebra.single (g p) (1 : F)) hp₀P
          have hmul0 : α * subgroupIdem F (cocyclicPrimeLift C ⊥ T) = 0 := by
            change (∏ p ∈ P, (1 - MonoidAlgebra.single (g p) (1 : F))) *
              subgroupIdem F (cocyclicPrimeLift C ⊥ T) = 0
            rw [hβ, mul_comm _ β, mul_assoc, sub_mul, one_mul,
              single_mul_subgroupIdem_of_mem F hgp₀_mem, sub_self, mul_zero]
          simp [hmul0, hT0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp
    exact (idealWeight_le hα_mem hα_ne).trans_eq hwt_α
  · have hne : cocyclicIdeal F C ⊥ ≠ ⊥ := cocyclicIdeal_ne_bot F C ⊥ hbot_or_top hC
    obtain ⟨x, hx, hx0, hwx⟩ := exists_wordWeight_eq_idealWeight hne
    rw [← hwx, wordWeight_eq_card_support]
    have hx_mul : x * cocyclicIdem F C ⊥ = x :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_cocyclicIdem F C ⊥ hbot_or_top hC)).mp (cocyclicIdeal_def F C ⊥ ▸ hx)
    have hx_ortho : ∀ p ∈ P, ∀ g : C,
        ∑ u ∈ (Finset.univ : Finset C).filter (· ^ p = 1), x.coeff (g * u) = 0 := by
      intro p hpP g
      let _ := Fintype.ofFinite (cocyclicPrimeLift C ⊥ {p})
      have hp_idx : {p} ⊆ (⊥ : Subgroup C).index.primeFactors := by
        rw [hidx]; exact Finset.singleton_subset_iff.mpr hpP
      have hmul0 : x * subgroupIdem F (cocyclicPrimeLift C ⊥ {p}) = 0 := by
        calc x * subgroupIdem F (cocyclicPrimeLift C ⊥ {p})
            = (x * cocyclicIdem F C ⊥) * subgroupIdem F (cocyclicPrimeLift C ⊥ {p}) := by
                rw [hx_mul]
          _ = x * (cocyclicIdem F C ⊥ * subgroupIdem F (cocyclicPrimeLift C ⊥ {p})) :=
                mul_assoc _ _ _
          _ = 0 := by
                rw [cocyclicIdem_mul_subgroupIdem_primeLift F C ⊥ hbot_or_top {p} hp_idx hC]
                simp
      have hcoeff0 : (x * subgroupIdem F (cocyclicPrimeLift C ⊥ {p})).coeff g = 0 := by
        rw [hmul0]; simp
      rw [coeff_mul_subgroupIdem] at hcoeff0
      have hmul_inv := congrArg ((Nat.card (cocyclicPrimeLift C ⊥ {p}) : F) * ·) hcoeff0
      rw [← mul_assoc, mul_inv_cancel₀ (natCard_subgroup_ne_zero F _ hC), one_mul,
        mul_zero] at hmul_inv
      have hsum_inv : ∑ u ∈ (Finset.univ : Finset C).filter (· ^ p = 1),
          x.coeff (g * u⁻¹) = 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ^ p = 1)) (fun u ↦ by
          simp [mem_cocyclicPrimeLift_iff]) (fun u ↦ x.coeff (g * u⁻¹))] at hmul_inv
        exact hmul_inv
      refine (Finset.sum_bij (fun u _ ↦ u⁻¹)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [inv_pow] using (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h ↦ inv_inj.mp h)
        (fun u hu ↦ ⟨u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [inv_pow] using (Finset.mem_filter.mp hu).2⟩, inv_inv u⟩)
        (fun _ _ ↦ by rw [inv_inv])).trans hsum_inv
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : C, g₀ ∈ x.coeff.support :=
      Finsupp.support_nonempty_iff.mpr (fun h ↦ hx0 (by ext g; exact DFunLike.congr_fun h g))
    have hcard_le := exists_card_le_support_of_subset x P hP_prime hx_ortho P
      (Finset.Subset.refl P) g₀ ⟨1, (P.sup fun p ↦ cocyclicPrimeLift C ⊥ {p}).one_mem, by
        simpa using Finsupp.mem_support_iff.mp hg₀⟩
    have hsub_le : Nat.card {a : C // a ∈ x.coeff.support ∧
        ∃ h ∈ (P.sup fun p ↦ cocyclicPrimeLift C ⊥ {p}), a = g₀ * h} ≤
        x.coeff.support.card := by
      rw [← Fintype.card_coe x.coeff.support, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective
        (fun a : {a : C // a ∈ x.coeff.support ∧
          ∃ h ∈ (P.sup fun p ↦ cocyclicPrimeLift C ⊥ {p}), a = g₀ * h} ↦
          (⟨a.1, a.2.1⟩ : x.coeff.support))
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : x.coeff.support → C) h))
    exact hcard_le.trans hsub_le

/-- Minimum Hamming weight formula for cocyclic ideals: for $H \le G$ with $G/H$ cyclic (or
$H = G$) and $|G| \ne 0$ in $\mathbb{F}$,
$w(I_H) = 2^{|\pi([G : H])|} |H|$. -/
theorem idealWeight_cocyclicIdeal (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H ∨ H = ⊤) (hG : (Nat.card G : F) ≠ 0) :
    idealWeight (cocyclicIdeal F G H) = 2 ^ H.index.primeFactors.card * Nat.card H := by
  classical
  have := Fintype.ofFinite (G ⧸ H)
  have hH_ne : (Nat.card H : F) ≠ 0 := natCard_subgroup_ne_zero F H hG
  have hQ_ne : (Nat.card (G ⧸ H) : F) ≠ 0 := natCard_quotient_ne_zero F H hG
  have _ : IsCyclic (G ⧸ H) := by
    rcases hH with hC | rfl
    · exact hC.isCyclic_quotient
    · have := QuotientGroup.subsingleton_quotient_top (G := G)
      exact isCyclic_of_subsingleton
  rw [idealWeight_quotientIdealOfCornerIdeal F G H hH_ne (cocyclicIdeal F G H)
      (cocyclicIdeal_mul_subgroupIdem_of_le le_rfl hH_ne),
    quotientIdealOfCornerIdeal_cocyclicIdeal_self F G H hH_ne,
    idealWeight_cocyclicIdeal_bot_of_isCyclic F (G ⧸ H) hQ_ne,
    Subgroup.index_eq_card, mul_comm]

/-- Minimum Hamming weight of a cocyclic ideal $I_H$ ($H < G$ cocyclic) in a finite abelian
$p$-group algebra is $2|H|$. -/
theorem idealWeight_cocyclicIdeal_of_isPGroup (p : ℕ) (hp : p.Prime) (F G : Type*) [Field F]
    [CommGroup G] [Fintype G] (hGp : IsPGroup p G) (H : Subgroup G) (hH : IsCocyclic H)
    (hG : (Nat.card G : F) ≠ 0) :
    idealWeight (cocyclicIdeal F G H) = 2 * Nat.card H := by
  rw [idealWeight_cocyclicIdeal F G H (Or.inl hH) hG]
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card.mp (hGp.to_quotient H)).imp fun k hk ↦ by
    rwa [← Subgroup.index_eq_card] at hk
  rcases k with - | r
  · rw [pow_zero] at hk
    exact False.elim (hH.ne_top (Subgroup.index_eq_one.mp hk))
  rw [hk, Nat.primeFactors_prime_pow (Nat.succ_ne_zero r) hp, Finset.card_singleton, pow_one]

end MinimumWeight

end Papers.arxiv_2201_06366
