module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu,
   "Finite groups with large Chermak-Delgado lattices", arXiv:2209.00705,
   https://arxiv.org/abs/2209.00705v1, DOI: https://doi.org/10.1017/S0004972722000806. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Order.FrobeniusCount
import Papers.arxiv_2209_00705.Preliminaries
import Papers.arxiv_2209_00705.Quaternion
import TauCeti.GroupTheory.Commutator

/-!
# Classification of Finite Groups with Large Chermak–Delgado Lattices

Main classification theorem determining all finite groups $G$ whose Chermak–Delgado lattice
$\mathcal{CD}(G)$ satisfies $\lvert \mathcal{CD}(G) \rvert = \lvert L(G) \rvert - k$ for
$k = 1, 2$ inside the subgroup lattice $L(G) = \mathrm{Sub}(G)$, together with domain-authentic
positive and negative separation witnesses:

1. **Codimension $1$ (`Papers.arxiv_2209_00705.natCard_eq_sub_one_iff`)**:
   $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 1$ if and only if
   $G \cong C_p$ for some prime $p$ or $G \cong Q_8$ (`QuaternionGroup 2`).
2. **Codimension $2$ (`Papers.arxiv_2209_00705.natCard_eq_sub_two_iff`)**:
   $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$ if and only if
   $G \cong C_{p^2}$ for some prime $p$.
3. **Domain-authentic separation witnesses (`section Witnesses`)**:
   - Positive codimension-$1$ abelian witness: `Multiplicative (ZMod 3)`.
   - Positive codimension-$1$ non-abelian witness: `QuaternionGroup 2` ($Q_8$).
   - Positive codimension-$2$ witness: `Multiplicative (ZMod 9)`.
   - Negative non-$p$-group witness: `Equiv.Perm (Fin 3)` ($S_3$, exhibiting $\ge 4$
     non-Chermak–Delgado subgroups and verifying codimension $\notin \{1, 2\}$ independently).
   - Negative non-abelian $2$-group witness: `QuaternionGroup 4` ($Q_{16}$).

## Main declarations

* `Papers.arxiv_2209_00705.natCard_eq_sub_one_iff`,
  `Papers.arxiv_2209_00705.natCard_eq_sub_two_iff`.
* `Papers.arxiv_2209_00705.natCard_multiplicative_zmod_three_witness`,
  `Papers.arxiv_2209_00705.natCard_quaternion_two_witness`,
  `Papers.arxiv_2209_00705.natCard_multiplicative_zmod_nine_witness`,
  `Papers.arxiv_2209_00705.natCard_perm_fin_three_witness`,
  `Papers.arxiv_2209_00705.natCard_quaternion_four_witness`.

## Source correspondence

* `main.tex`:
  * Section 1 (`lines 82–88`, Theorem 1.1(a)–(b)):
    `Papers.arxiv_2209_00705.natCard_eq_sub_one_iff`,
    `Papers.arxiv_2209_00705.natCard_eq_sub_two_iff`.
  * Section 1 (`line 112`, Open problem for $k \ge 3$): documented in `README.md` as an open
    research problem outside formalizable paper claims.
  * Section 2 (`lines 144–210`, proof of Theorem 1.1):
    `Papers.arxiv_2209_00705.natCard_eq_sub_one_iff`,
    `Papers.arxiv_2209_00705.natCard_eq_sub_two_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00705

/-! ### 1. Private Helpers for Subgroup Counting, Order-$p$ Subgroups, and Sylow Analysis -/

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : Nat.card H < Nat.card G := by
  have hidx0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : H.index ≠ 1 := fun h1 ↦ hH.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
    _ < Nat.card H * H.index := Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card G := H.card_mul_index

private lemma nontrivial_of_one_lt_natCard_center {G : Type*} [Group G] [Finite G]
    (hZ : 1 < Nat.card (Subgroup.center G)) : Nontrivial G := by
  have hle : Nat.card (Subgroup.center G) ≤ Nat.card G :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  exact Finite.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le hZ hle)

private lemma chermakDelgadoMeasure_center {G : Type*} [Group G] :
    (Subgroup.center G).chermakDelgadoMeasure = Nat.card G * Nat.card (Subgroup.center G) := by
  have hcent : Subgroup.centralizer ((Subgroup.center G : Subgroup G) : Set G) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr Set.Subset.rfl
  rw [Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top, mul_comm]

private lemma not_isChermakDelgado_of_card_eq_prime_ne_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hZ : Nat.card (Subgroup.center G) = p)
    (hmax : Group.maxChermakDelgadoMeasure G = Nat.card G * p)
    {H : Subgroup G} (hH : Nat.card H = p) (hne : H ≠ Subgroup.center G) :
    ¬ H.IsChermakDelgado := by
  have hnot_le : ¬ H ≤ Subgroup.center G := fun hle ↦
    hne (Subgroup.eq_of_le_of_card_ge hle (by rw [hH, hZ]))
  have hcent_ne_top : Subgroup.centralizer (H : Set G) ≠ ⊤ := fun htop ↦
    hnot_le (SetLike.coe_subset_coe.mp (Subgroup.centralizer_eq_top_iff_subset.mp htop))
  have hcent_lt : Nat.card ↥(Subgroup.centralizer (H : Set G)) < Nat.card G :=
    natCard_lt_of_lt_top (lt_of_le_of_ne le_top hcent_ne_top)
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_def, hH, hmax]
  have hlt : p * Nat.card ↥(Subgroup.centralizer (H : Set G)) < p * Nat.card G :=
    Nat.mul_lt_mul_of_pos_left hcent_lt hp.pos
  rw [mul_comm (Nat.card G) p]
  exact hlt.ne

private lemma exists_other_not_isChermakDelgado_of_bot {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    (hbot : ¬ (⊥ : Subgroup G).IsChermakDelgado) :
    ∃ H₀ : Subgroup G, ∀ H : Subgroup G, ¬ H.IsChermakDelgado → H ≠ ⊥ → H = H₀ := by
  obtain ⟨H₁, H₂, _, hiff⟩ := exists_two_not_isChermakDelgado_of_sub_two hCD
  rcases (hiff ⊥).mp hbot with rfl | rfl
  · refine ⟨H₂, fun H hH hne ↦ ((hiff H).mp hH).resolve_left hne⟩
  · refine ⟨H₁, fun H hH hne ↦ ((hiff H).mp hH).resolve_right hne⟩

private lemma mulEquiv_zmod_prime_sq_of_at_most_two_order_prime {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G) (hZ : Nat.card (Subgroup.center G) = p)
    (hH₀ : ∃ H₀ : Subgroup G, ∀ H : Subgroup G, Nat.card H = p → H = Subgroup.center G ∨ H = H₀) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) := by
  classical
  have hnt : Nontrivial G := nontrivial_of_one_lt_natCard_center (by rw [hZ]; exact hp.one_lt)
  obtain ⟨H₀, hH₀⟩ := hH₀
  let f : {H : Subgroup G // Nat.card H = p} → Bool :=
    fun H ↦ if H.1 = Subgroup.center G then true else false
  have hfinj : Function.Injective f := by
    intro A B hab
    by_cases hA : A.1 = Subgroup.center G <;> by_cases hB : B.1 = Subgroup.center G
    · exact Subtype.ext (hA.trans hB.symm)
    · simp [f, hA, hB] at hab
    · simp [f, hA, hB] at hab
    · exact Subtype.ext
        (((hH₀ A.1 A.2).resolve_left hA).trans ((hH₀ B.1 B.2).resolve_left hB).symm)
  have hcard_le : Nat.card {H : Subgroup G // Nat.card H = p} ≤ 2 := by
    calc Nat.card {H : Subgroup G // Nat.card H = p} ≤ Nat.card Bool :=
          Nat.card_le_card_of_injective f hfinj
      _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  have hcard_pos : 1 ≤ Nat.card {H : Subgroup G // Nat.card H = p} := by
    have : Nonempty {H : Subgroup G // Nat.card H = p} := ⟨⟨Subgroup.center G, hZ⟩⟩
    exact Nat.card_pos
  have hdvdG : p ∣ Nat.card G := hZ ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  have hmod : Nat.card {H : Subgroup G // Nat.card H = p} ≡ 1 [MOD p] :=
    Group.natCard_subgroup_eq_prime_modEq_one hp hdvdG
  have hcard_eq_one : Nat.card {H : Subgroup G // Nat.card H = p} = 1 := by
    have hp_dvd_sub : p ∣ Nat.card {H : Subgroup G // Nat.card H = p} - 1 :=
      (Nat.modEq_iff_dvd' hcard_pos).mp hmod.symm
    have hlt2 : Nat.card {H : Subgroup G // Nat.card H = p} ≠ 2 := fun h2 ↦ by
      rw [h2] at hp_dvd_sub
      have := hp.two_le
      have := Nat.le_of_dvd (by decide) hp_dvd_sub
      omega
    omega
  have huniq : ∃! H : Subgroup G, Nat.card H = p := by
    obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard_eq_one
    exact ⟨Subgroup.center G, hZ, fun H hH ↦ congrArg Subtype.val (hsub.elim ⟨H, hH⟩ ⟨_, hZ⟩)⟩
  rcases (existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow
      hp hP).mp huniq with hcyc | ⟨n, hn, ⟨e⟩⟩
  · have : IsCyclic G := hcyc
    have hCD1 : Nat.card (ChermakDelgado G) = 1 := natCard_eq_one_of_isMulCommutative
    have hadd := natCard_eq_sub_iff_add.mp hCD
    have hsub : Nat.card (Subgroup G) = 2 + 1 := by omega
    exact nonempty_mulEquiv_multiplicative_zmod_prime_pow_of_isCyclic hcyc hp hP hsub
  · exfalso
    have hCDQ := (natCard_eq_natCard_subgroup_sub_congr e).mp hCD
    exact natCard_chermakDelgado_ne_sub_two hn hCDQ

private lemma factorization_eq_two_primes {N p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hN : N = p ^ n * q ^ m) :
    N.factorization p = n ∧ N.factorization q = m ∧
      ∀ r : ℕ, r ≠ p → r ≠ q → N.factorization r = 0 := by
  have hp_ne : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have hq_ne : q ^ m ≠ 0 := pow_ne_zero m hq.ne_zero
  have hfac : N.factorization = Finsupp.single p n + Finsupp.single q m := by
    rw [hN, Nat.factorization_mul hp_ne hq_ne, hp.factorization_pow, hq.factorization_pow]
  refine ⟨?_, ?_, fun r hrp hrq ↦ ?_⟩
  · rw [hfac, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq, add_zero]
  · rw [hfac, Finsupp.add_apply, Finsupp.single_eq_of_ne hpq.symm, Finsupp.single_eq_same,
      zero_add]
  · rw [hfac, Finsupp.add_apply, Finsupp.single_eq_of_ne hrp, Finsupp.single_eq_of_ne hrq,
      zero_add]

private lemma sylow_center_map_measure_data {G : Type*} [Group G] [Finite G]
    {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ n * q ^ m) (P : Sylow p G) (hPc : Nat.card (Subgroup.center P) = p) :
    Nat.card P = p ^ n ∧
    Nat.card ((Subgroup.center P).map (P : Subgroup G).subtype) = p ∧
    (P : Subgroup G) ≤ Subgroup.centralizer
      (((Subgroup.center P).map (P : Subgroup G).subtype : Subgroup G) : Set G) ∧
    ((Subgroup.center P).map (P : Subgroup G).subtype).chermakDelgadoMeasure.factorization p =
      n + 1 ∧
    ((Subgroup.center P).map (P : Subgroup G).subtype).chermakDelgadoMeasure.factorization q ≤ m ∧
    p ^ (n + 1) ∣ (P : Subgroup G).chermakDelgadoMeasure := by
  have : Fact p.Prime := ⟨hp⟩
  let ZP := (Subgroup.center P).map (P : Subgroup G).subtype
  obtain ⟨hGp, hGq, _⟩ := factorization_eq_two_primes hp hq hpq hG
  have hP_card : Nat.card P = p ^ n := by rw [P.card_eq_multiplicity, hGp]
  have hZP_card : Nat.card ZP = p := by
    have heq := Nat.card_congr
      ((Subgroup.center P).equivMapOfInjective (P : Subgroup G).subtype
        (P : Subgroup G).subtype_injective).toEquiv
    exact heq.symm.trans hPc
  have hP_le_CZP : (P : Subgroup G) ≤ Subgroup.centralizer (ZP : Set G) := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨⟨y, hyP⟩, hyZ, rfl⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hyZ ⟨x, hx⟩).symm
  let CZP := Subgroup.centralizer (ZP : Set G)
  have hCZP_ne : Nat.card CZP ≠ 0 := Nat.card_pos.ne'
  have hG_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hCZP_fac_le : (Nat.card CZP).factorization ≤ (Nat.card G).factorization :=
    (Nat.factorization_le_iff_dvd hCZP_ne hG_ne).mpr (Subgroup.card_subgroup_dvd_card CZP)
  have hP_dvd_CZP : p ^ n ∣ Nat.card CZP := by
    calc p ^ n = Nat.card P := hP_card.symm
      _ ∣ Nat.card CZP := Subgroup.card_dvd_of_le hP_le_CZP
  have hCZP_fac_p : (Nat.card CZP).factorization p = n :=
    le_antisymm (hGp ▸ hCZP_fac_le p) ((hp.pow_dvd_iff_le_factorization hCZP_ne).mp hP_dvd_CZP)
  have hZP_m : ZP.chermakDelgadoMeasure = p * Nat.card CZP := by
    rw [Subgroup.chermakDelgadoMeasure_def, hZP_card]
  have hZP_fac : ZP.chermakDelgadoMeasure.factorization =
      Finsupp.single p 1 + (Nat.card CZP).factorization := by
    rw [hZP_m, Nat.factorization_mul hp.ne_zero hCZP_ne, hp.factorization]
  have hZP_fac_p : ZP.chermakDelgadoMeasure.factorization p = n + 1 := by
    rw [hZP_fac, Finsupp.add_apply, Finsupp.single_eq_same, hCZP_fac_p, add_comm]
  have hZP_fac_q : ZP.chermakDelgadoMeasure.factorization q ≤ m := by
    rw [hZP_fac, Finsupp.add_apply, Finsupp.single_eq_of_ne hpq.symm, zero_add]
    exact hGq ▸ hCZP_fac_le q
  have hZP_le_CP : ZP ≤ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
    intro y hy
    refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
    exact (Subgroup.mem_centralizer_iff.mp (hP_le_CZP hx) y hy).symm
  have hP_dvd_m : p ^ (n + 1) ∣ (P : Subgroup G).chermakDelgadoMeasure := by
    rw [Subgroup.chermakDelgadoMeasure_def, pow_succ]
    calc p ^ n * p = Nat.card ↥(P : Subgroup G) * Nat.card ZP := by
          rw [hP_card, hZP_card]
      _ ∣ Nat.card ↥(P : Subgroup G) *
            Nat.card ↥(Subgroup.centralizer ((P : Subgroup G) : Set G)) :=
          mul_dvd_mul_left _ (Subgroup.card_dvd_of_le hZP_le_CP)
  exact ⟨hP_card, hZP_card, hP_le_CZP, hZP_fac_p, hZP_fac_q, hP_dvd_m⟩

private lemma sylow_center_measure_pairwise_ne {G : Type*} [Group G] [Finite G]
    {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ n * q ^ m) (P : Sylow p G) (Q : Sylow q G)
    (hPc : Nat.card (Subgroup.center P) = p) (hQc : Nat.card (Subgroup.center Q) = q) :
    let ZP := (Subgroup.center P).map (P : Subgroup G).subtype
    let ZQ := (Subgroup.center Q).map (Q : Subgroup G).subtype
    (⊥ : Subgroup G).chermakDelgadoMeasure ≠ ZP.chermakDelgadoMeasure ∧
    (⊥ : Subgroup G).chermakDelgadoMeasure ≠ ZQ.chermakDelgadoMeasure ∧
    ZP.chermakDelgadoMeasure ≠ ZQ.chermakDelgadoMeasure := by
  intro ZP ZQ
  obtain ⟨hGp, hGq, _⟩ := factorization_eq_two_primes hp hq hpq hG
  obtain ⟨_, _, _, hZP_p, _, _⟩ := sylow_center_map_measure_data hp hq hpq hG P hPc
  obtain ⟨_, _, _, _, hZQ_p, _⟩ :=
    sylow_center_map_measure_data hq hp hpq.symm (mul_comm (p ^ n) (q ^ m) ▸ hG) Q hQc
  obtain ⟨_, _, _, hZQ_q, _, _⟩ :=
    sylow_center_map_measure_data hq hp hpq.symm (mul_comm (p ^ n) (q ^ m) ▸ hG) Q hQc
  have hbot_p : (⊥ : Subgroup G).chermakDelgadoMeasure.factorization p = n := by
    rw [Subgroup.chermakDelgadoMeasure_bot, hGp]
  have hbot_q : (⊥ : Subgroup G).chermakDelgadoMeasure.factorization q = m := by
    rw [Subgroup.chermakDelgadoMeasure_bot, hGq]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have := congrArg (fun k ↦ Nat.factorization k p) heq
    rw [hbot_p, hZP_p] at this
    omega
  · have := congrArg (fun k ↦ Nat.factorization k q) heq
    rw [hbot_q, hZQ_q] at this
    omega
  · have := congrArg (fun k ↦ Nat.factorization k p) heq
    have hle : ZQ.chermakDelgadoMeasure.factorization p ≤ n := hZQ_p
    rw [hZP_p] at this
    omega

private lemma chermakDelgadoMeasure_eq_three_cases_mem {G : Type*} [Group G] [Finite G]
    (hrange : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3)
    {A B C : Subgroup G} (hAB : A.chermakDelgadoMeasure ≠ B.chermakDelgadoMeasure)
    (hAC : A.chermakDelgadoMeasure ≠ C.chermakDelgadoMeasure)
    (hBC : B.chermakDelgadoMeasure ≠ C.chermakDelgadoMeasure) (H : Subgroup G) :
    H.chermakDelgadoMeasure = A.chermakDelgadoMeasure ∨
      H.chermakDelgadoMeasure = B.chermakDelgadoMeasure ∨
      H.chermakDelgadoMeasure = C.chermakDelgadoMeasure := by
  classical
  let g : Fin 3 → Set.range (Subgroup.chermakDelgadoMeasure (G := G))
    | 0 => ⟨A.chermakDelgadoMeasure, A, rfl⟩
    | 1 => ⟨B.chermakDelgadoMeasure, B, rfl⟩
    | 2 => ⟨C.chermakDelgadoMeasure, C, rfl⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  let instFin : Fintype (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    Fintype.ofFinite _
  have hgbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hrange]⟩
  obtain ⟨i, hi⟩ := hgbij.2 ⟨H.chermakDelgadoMeasure, H, rfl⟩
  have hval := (congrArg Subtype.val hi).symm
  fin_cases i
  · exact Or.inl hval
  · exact Or.inr (Or.inl hval)
  · exact Or.inr (Or.inr hval)

private lemma eq_or_eq_of_two_not_isChermakDelgado {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    {A B : Subgroup G} (hAB : A ≠ B) (hA : ¬ A.IsChermakDelgado) (hB : ¬ B.IsChermakDelgado)
    {H : Subgroup G} (hH : ¬ H.IsChermakDelgado) : H = A ∨ H = B := by
  obtain ⟨H₁, H₂, _, hiff⟩ := exists_two_not_isChermakDelgado_of_sub_two hCD
  rcases (hiff A).mp hA with rfl | rfl <;> rcases (hiff B).mp hB with rfl | rfl
  · exact absurd rfl hAB
  · exact (hiff H).mp hH
  · exact ((hiff H).mp hH).symm
  · exact absurd rfl hAB

private lemma false_of_measure_top_eq_center_sylow {G : Type*} [Group G] [Finite G]
    {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hm : 1 ≤ m) (hG : Nat.card G = p ^ n * q ^ m)
    (P : Sylow p G) (Q : Sylow q G)
    (hPc : Nat.card (Subgroup.center P) = p) (hQc : Nat.card (Subgroup.center Q) = q)
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    (hrange : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3)
    (hZ_ne : Subgroup.center G ≠ ⊥)
    (htop_eq : (⊤ : Subgroup G).chermakDelgadoMeasure =
      ((Subgroup.center P).map (P : Subgroup G).subtype).chermakDelgadoMeasure) :
    False := by
  let ZP := (Subgroup.center P).map (P : Subgroup G).subtype
  let ZQ := (Subgroup.center Q).map (Q : Subgroup G).subtype
  obtain ⟨_, hGq, _⟩ := factorization_eq_two_primes hp hq hpq hG
  obtain ⟨hP_card, hZP_card, _, _, _, _⟩ := sylow_center_map_measure_data hp hq hpq hG P hPc
  obtain ⟨hQ_card, hZQ_card, _, hZQ_q, hZQ_p, hQ_dvd⟩ :=
    sylow_center_map_measure_data hq hp hpq.symm (mul_comm (p ^ n) (q ^ m) ▸ hG) Q hQc
  obtain ⟨hbot_ne_ZP, hbot_ne_ZQ, hZP_ne_ZQ⟩ :=
    sylow_center_measure_pairwise_ne hp hq hpq hG P Q hPc hQc
  have hZ_card : Nat.card (Subgroup.center G) = p := by
    have hm_top : Nat.card G * Nat.card (Subgroup.center G) =
        p * Nat.card ↥(Subgroup.centralizer (ZP : Set G)) := by
      rw [← Subgroup.chermakDelgadoMeasure_top, htop_eq, Subgroup.chermakDelgadoMeasure_def,
        hZP_card]
    have hdvd_mul : Nat.card G * Nat.card (Subgroup.center G) ∣ Nat.card G * p := by
      rw [hm_top, mul_comm (Nat.card G) p]
      exact mul_dvd_mul_left p (Subgroup.card_subgroup_dvd_card _)
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hdvd_mul) with
      h1 | hp_eq
    · exact absurd (Subgroup.card_eq_one.mp h1) hZ_ne
    · exact hp_eq
  have hZP_ne_top : ZP ≠ ⊤ := by
    intro htop
    have hcard_eq : p = p ^ n * q ^ m := by
      calc p = Nat.card ZP := hZP_card.symm
        _ = Nat.card (⊤ : Subgroup G) := by rw [htop]
        _ = p ^ n * q ^ m := by rw [Subgroup.card_top, hG]
    have hqdvd : q ∣ p :=
      (dvd_pow_self q (by omega : m ≠ 0)).trans ⟨p ^ n, by rw [mul_comm, ← hcard_eq]⟩
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd).symm
  have hCD_pair : ZP.IsChermakDelgado ∧ (⊤ : Subgroup G).IsChermakDelgado :=
    isChermakDelgado_of_ne_of_chermakDelgadoMeasure_eq_of_range_eq_three
      hCD hrange hZP_ne_top htop_eq.symm
  have hmax : Group.maxChermakDelgadoMeasure G = (⊤ : Subgroup G).chermakDelgadoMeasure :=
    (Subgroup.isChermakDelgado_iff.mp hCD_pair.2).symm
  have hmax_q : (Group.maxChermakDelgadoMeasure G).factorization q = m := by
    rw [hmax, Subgroup.chermakDelgadoMeasure_top, hZ_card,
      Nat.factorization_mul Nat.card_pos.ne' hp.ne_zero, Finsupp.add_apply, hGq,
      hp.factorization, Finsupp.single_eq_of_ne hpq.symm, add_zero]
  have hbot_not : ¬ (⊥ : Subgroup G).IsChermakDelgado := by
    rw [Subgroup.isChermakDelgado_iff, hmax, Subgroup.chermakDelgadoMeasure_bot,
      Subgroup.chermakDelgadoMeasure_top, hZ_card]
    exact (lt_mul_of_one_lt_right Nat.card_pos hp.one_lt).ne
  have hZQ_not : ¬ ZQ.IsChermakDelgado := by
    rw [Subgroup.isChermakDelgado_iff]
    intro heq
    have := congrArg (fun k ↦ Nat.factorization k q) heq
    rw [hZQ_q, hmax_q] at this
    omega
  have hbot_ne_ZQ_sub : (⊥ : Subgroup G) ≠ ZQ := fun heq ↦ by
    have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
    rw [Subgroup.card_bot, hZQ_card] at hcard
    exact hq.ne_one hcard.symm
  have hQ_not : ¬ (Q : Subgroup G).IsChermakDelgado := by
    have hQ_fac_q : m + 1 ≤ (Q : Subgroup G).chermakDelgadoMeasure.factorization q :=
      (hq.pow_dvd_iff_le_factorization (Subgroup.chermakDelgadoMeasure_pos _).ne').mp hQ_dvd
    rcases chermakDelgadoMeasure_eq_three_cases_mem hrange hbot_ne_ZP hbot_ne_ZQ hZP_ne_ZQ
        (Q : Subgroup G) with h | h | h
    · rw [Subgroup.isChermakDelgado_iff, h]
      exact fun heq ↦ hbot_not (Subgroup.isChermakDelgado_iff.mpr heq)
    · exfalso
      have hfq := congrArg (fun k ↦ Nat.factorization k q) (h.trans htop_eq.symm)
      rw [← hmax, hmax_q] at hfq
      omega
    · rw [Subgroup.isChermakDelgado_iff, h]
      exact fun heq ↦ hZQ_not (Subgroup.isChermakDelgado_iff.mpr heq)
  have hQ_eq_ZQ : (Q : Subgroup G) = ZQ := by
    rcases eq_or_eq_of_two_not_isChermakDelgado hCD hbot_ne_ZQ_sub hbot_not hZQ_not hQ_not with
      hbot | hZQ
    · exfalso
      have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) hbot
      rw [Subgroup.card_bot] at hcard
      change Nat.card Q = 1 at hcard
      rw [hQ_card] at hcard
      have := hq.one_lt
      have hle : q ≤ q ^ m := Nat.le_self_pow (by omega) q
      omega
    · exact hZQ
  have hQ_card_q : Nat.card (Q : Subgroup G) = q := hQ_eq_ZQ ▸ hZQ_card
  have hQ_comm : IsMulCommutative (Q : Subgroup G) := by
    have : Fact q.Prime := ⟨hq⟩
    have hcyc : IsCyclic (Q : Subgroup G) := isCyclic_of_prime_card hQ_card_q
    exact hcyc.isMulCommutative
  have hnil : Group.IsNilpotent G := by
    refine Group.isNilpotent_of_center_le_imp_isChermakDelgado fun H hZH ↦ ?_
    by_contra hnot
    rcases eq_or_eq_of_two_not_isChermakDelgado hCD hbot_ne_ZQ_sub hbot_not hZQ_not hnot with
      rfl | rfl
    · have hdvd : p ∣ 1 := by
        simpa only [hZ_card, Subgroup.card_bot] using Subgroup.card_dvd_of_le hZH
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
    · have hdvd : p ∣ q := by
        rw [← hZ_card, ← hZQ_card]
        exact Subgroup.card_dvd_of_le hZH
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)
  have hP_norm : (P : Subgroup G).Normal :=
    (Group.isPClosed_iff_forall_sylow_normal hp).mp
      (Group.isNilpotent_iff_forall_isPClosed.mp hnil p hp) P
  have hQ_norm : (Q : Subgroup G).Normal :=
    (Group.isPClosed_iff_forall_sylow_normal hq).mp
      (Group.isNilpotent_iff_forall_isPClosed.mp hnil q hq) Q
  have hcop : Nat.Coprime (p ^ n) (q ^ m) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow n m
  have hPQ_inf : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
    have hdvd1 : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ p ^ n :=
      hP_card ▸ Subgroup.card_dvd_of_le inf_le_left
    have hdvd2 : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ∣ q ^ m :=
      hQ_card ▸ Subgroup.card_dvd_of_le inf_le_right
    exact Subgroup.card_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hdvd1 hdvd2)
  have hP_le_CQ : (P : Subgroup G) ≤ Subgroup.centralizer ((Q : Subgroup G) : Set G) :=
    TauCeti.le_centralizer_of_le_normalizer_of_inf_eq_bot
      Subgroup.le_normalizer_of_normal Subgroup.le_normalizer_of_normal hPQ_inf
  have hQ_le_CQ : (Q : Subgroup G) ≤ Subgroup.centralizer ((Q : Subgroup G) : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr hQ_comm
  have hPQ_top : (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ := by
    have hdvd1 : p ^ n ∣ Nat.card ↥((P : Subgroup G) ⊔ (Q : Subgroup G)) :=
      hP_card ▸ Subgroup.card_dvd_of_le le_sup_left
    have hdvd2 : q ^ m ∣ Nat.card ↥((P : Subgroup G) ⊔ (Q : Subgroup G)) :=
      hQ_card ▸ Subgroup.card_dvd_of_le le_sup_right
    have hdvd_G : Nat.card G ∣ Nat.card ↥((P : Subgroup G) ⊔ (Q : Subgroup G)) :=
      hG ▸ hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    exact Subgroup.eq_top_of_le_card _ (Nat.le_of_dvd Nat.card_pos hdvd_G)
  have hCQ_top : Subgroup.centralizer ((Q : Subgroup G) : Set G) = ⊤ :=
    top_le_iff.mp (hPQ_top ▸ sup_le hP_le_CQ hQ_le_CQ)
  have hQ_le_Z : (Q : Subgroup G) ≤ Subgroup.center G :=
    SetLike.coe_subset_coe.mp (Subgroup.centralizer_eq_top_iff_subset.mp hCQ_top)
  have hqdvd : q ∣ p := by
    simpa only [hQ_card_q, hZ_card] using Subgroup.card_dvd_of_le hQ_le_Z
  exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd)

private lemma case_three_measure_isPGroup {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    (hrange3 : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3)
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p G)
    (hZ_cases : Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 2) :
    ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) := by
  by_cases hcomm : IsMulCommutative G
  · have hCD1 : Nat.card (ChermakDelgado G) = 1 :=
      natCard_eq_one_of_isMulCommutative
    have hadd := natCard_eq_sub_iff_add.mp hCD
    exact ⟨p, hp,
      nonempty_mulEquiv_multiplicative_zmod_prime_sq_of_card_subgroups_eq_three
        hcomm hp hP (by omega)⟩
  · have hZ_ne_top : Subgroup.center G ≠ ⊤ := fun htop ↦
      hcomm (Subgroup.center_eq_top_iff.mp htop)
    have hm_eq : (Subgroup.center G).chermakDelgadoMeasure =
        (⊤ : Subgroup G).chermakDelgadoMeasure := by
      rw [chermakDelgadoMeasure_center, Subgroup.chermakDelgadoMeasure_top]
    have hCD_pair : (Subgroup.center G).IsChermakDelgado ∧ (⊤ : Subgroup G).IsChermakDelgado :=
      isChermakDelgado_of_ne_of_chermakDelgadoMeasure_eq_of_range_eq_three
        hCD hrange3 hZ_ne_top hm_eq
    have hmax : Group.maxChermakDelgadoMeasure G = Nat.card G * Nat.card (Subgroup.center G) := by
      rw [← Subgroup.isChermakDelgado_iff.mp hCD_pair.2, Subgroup.chermakDelgadoMeasure_top]
    have hZ_gt_one : 1 < Nat.card (Subgroup.center G) := by
      rcases hZ_cases with hZ1 | hZ2
      · rw [hZ1]; exact hp.one_lt
      · rw [hZ2]
        calc 1 < p := hp.one_lt
          _ ≤ p ^ 2 := Nat.le_self_pow (by decide) p
    have hbot_not : ¬ (⊥ : Subgroup G).IsChermakDelgado := by
      rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_bot, hmax]
      exact (lt_mul_of_one_lt_right Nat.card_pos hZ_gt_one).ne
    obtain ⟨H₀, hH₀⟩ := exists_other_not_isChermakDelgado_of_bot hCD hbot_not
    rcases hZ_cases with hZ1 | hZ2
    · refine ⟨p, hp, mulEquiv_zmod_prime_sq_of_at_most_two_order_prime hCD hp hP hZ1 ⟨H₀, ?_⟩⟩
      intro H hH
      by_cases hHc : H = Subgroup.center G
      · exact Or.inl hHc
      · right
        have hnot := not_isChermakDelgado_of_card_eq_prime_ne_center
          hp hZ1 (hZ1 ▸ hmax) hH hHc
        have hne_bot : H ≠ ⊥ := fun hbot ↦ by
          rw [hbot, Subgroup.card_bot] at hH
          exact hp.ne_one hH.symm
        exact hH₀ H hnot hne_bot
    · exfalso
      have hnt : Nontrivial G := nontrivial_of_one_lt_natCard_center hZ_gt_one
      have hall_eq : ∀ H : Subgroup G, Nat.card H = p → H = H₀ := by
        intro H hH
        have hle_G : Nat.card ↥(Subgroup.centralizer (H : Set G)) ≤ Nat.card G :=
          Nat.card_le_card_of_injective _ Subtype.val_injective
        have hm_lt : H.chermakDelgadoMeasure < Group.maxChermakDelgadoMeasure G := by
          rw [Subgroup.chermakDelgadoMeasure_def, hH, hmax, hZ2, mul_comm (Nat.card G)]
          have hp_lt_sq : p < p ^ 2 := by
            simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 2)
          calc p * Nat.card ↥(Subgroup.centralizer (H : Set G))
              ≤ p * Nat.card G := Nat.mul_le_mul_left p hle_G
            _ < p ^ 2 * Nat.card G := Nat.mul_lt_mul_of_pos_right hp_lt_sq Nat.card_pos
        have hne_bot : H ≠ ⊥ := fun hbot ↦ by
          rw [hbot, Subgroup.card_bot] at hH
          exact hp.ne_one hH.symm
        exact hH₀ H (by rw [Subgroup.isChermakDelgado_iff]; exact hm_lt.ne) hne_bot
      have hdvdG : p ∣ Nat.card G :=
        (dvd_pow_self p (by decide : 2 ≠ 0)).trans
          (hZ2 ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G))
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hdvdG
      have hzx_card : Nat.card (Subgroup.zpowers x) = p := by
        rw [Nat.card_zpowers, hx]
      have huniq : ∃! H : Subgroup G, Nat.card H = p :=
        ⟨Subgroup.zpowers x, hzx_card, fun H hH ↦
          (hall_eq H hH).trans (hall_eq _ hzx_card).symm⟩
      rcases (existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow
          hp hP).mp huniq with hcyc | ⟨n, hn, ⟨e⟩⟩
      · exact hcomm hcyc.isMulCommutative
      · have hCDQ := (natCard_eq_natCard_subgroup_sub_congr e).mp hCD
        exact natCard_chermakDelgado_ne_sub_two hn hCDQ

private lemma false_of_three_measure_two_primes {G : Type*} [Group G] [Finite G]
    (hCD : Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2)
    (hrange3 : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 3)
    {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hG : Nat.card G = p ^ n * q ^ m)
    (hPc : ∀ P : Sylow p G, Nat.card (Subgroup.center P) = p)
    (hQc : ∀ Q : Sylow q G, Nat.card (Subgroup.center Q) = q) :
    False := by
  classical
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  let Q : Sylow q G := Classical.arbitrary (Sylow q G)
  let ZP := (Subgroup.center P).map (P : Subgroup G).subtype
  let ZQ := (Subgroup.center Q).map (Q : Subgroup G).subtype
  obtain ⟨hGp, hGq, _⟩ := factorization_eq_two_primes hp hq hpq hG
  obtain ⟨hP_card, hZP_card, hP_le_CZP, hZP_p, hZP_q, hP_dvd⟩ :=
    sylow_center_map_measure_data hp hq hpq hG P (hPc P)
  obtain ⟨hQ_card, hZQ_card, hQ_le_CZQ, hZQ_q, hZQ_p, hQ_dvd⟩ :=
    sylow_center_map_measure_data hq hp hpq.symm (mul_comm (p ^ n) (q ^ m) ▸ hG) Q (hQc Q)
  obtain ⟨hbot_ne_ZP, hbot_ne_ZQ, hZP_ne_ZQ⟩ :=
    sylow_center_measure_pairwise_ne hp hq hpq hG P Q (hPc P) (hQc Q)
  have hbot_p : (⊥ : Subgroup G).chermakDelgadoMeasure.factorization p = n := by
    rw [Subgroup.chermakDelgadoMeasure_bot, hGp]
  have hbot_q : (⊥ : Subgroup G).chermakDelgadoMeasure.factorization q = m := by
    rw [Subgroup.chermakDelgadoMeasure_bot, hGq]
  by_cases hZ_bot : Subgroup.center G = ⊥
  · have hm_bot_top : (⊥ : Subgroup G).chermakDelgadoMeasure =
        (⊤ : Subgroup G).chermakDelgadoMeasure := by
      rw [Subgroup.chermakDelgadoMeasure_bot, Subgroup.chermakDelgadoMeasure_top, hZ_bot,
        Subgroup.card_bot, mul_one]
    have hbot_ne_top : (⊥ : Subgroup G) ≠ ⊤ := by
      intro hbot
      have h1 := congrArg (fun H : Subgroup G ↦ Nat.card H) hbot
      rw [Subgroup.card_bot, Subgroup.card_top, hG] at h1
      have hple : p ≤ p ^ n := Nat.le_self_pow (by omega) p
      have hqpos : 1 ≤ q ^ m := Nat.one_le_pow m q hq.pos
      have hlt : 1 < p ^ n * q ^ m := by nlinarith [hp.one_lt]
      omega
    have hCD_pair : (⊥ : Subgroup G).IsChermakDelgado ∧ (⊤ : Subgroup G).IsChermakDelgado :=
      isChermakDelgado_of_ne_of_chermakDelgadoMeasure_eq_of_range_eq_three
        hCD hrange3 hbot_ne_top hm_bot_top
    have hmax : Group.maxChermakDelgadoMeasure G = Nat.card G := by
      rw [← Subgroup.isChermakDelgado_iff.mp hCD_pair.1, Subgroup.chermakDelgadoMeasure_bot]
    have hZP_not : ¬ ZP.IsChermakDelgado := by
      rw [Subgroup.isChermakDelgado_iff, hmax, ← Subgroup.chermakDelgadoMeasure_bot]
      exact hbot_ne_ZP.symm
    have hZQ_not : ¬ ZQ.IsChermakDelgado := by
      rw [Subgroup.isChermakDelgado_iff, hmax, ← Subgroup.chermakDelgadoMeasure_bot]
      exact hbot_ne_ZQ.symm
    have hZP_ne_ZQ_sub : ZP ≠ ZQ := fun heq ↦ by
      have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) heq
      rw [hZP_card, hZQ_card] at hcard
      exact hpq hcard
    have hP_not : ¬ (P : Subgroup G).IsChermakDelgado := by
      have hP_fac_p : n + 1 ≤ (P : Subgroup G).chermakDelgadoMeasure.factorization p :=
        (hp.pow_dvd_iff_le_factorization (Subgroup.chermakDelgadoMeasure_pos _).ne').mp hP_dvd
      rcases chermakDelgadoMeasure_eq_three_cases_mem hrange3 hbot_ne_ZP hbot_ne_ZQ
          hZP_ne_ZQ (P : Subgroup G) with h | h | h
      · exfalso
        have hfp := congrArg (fun k ↦ Nat.factorization k p) h
        rw [hbot_p] at hfp
        omega
      · rw [Subgroup.isChermakDelgado_iff, h]
        exact fun heq ↦ hZP_not (Subgroup.isChermakDelgado_iff.mpr heq)
      · exfalso
        have hfp := congrArg (fun k ↦ Nat.factorization k p) h
        rw [hfp] at hP_fac_p
        omega
    have hQ_not : ¬ (Q : Subgroup G).IsChermakDelgado := by
      have hQ_fac_q : m + 1 ≤ (Q : Subgroup G).chermakDelgadoMeasure.factorization q :=
        (hq.pow_dvd_iff_le_factorization (Subgroup.chermakDelgadoMeasure_pos _).ne').mp hQ_dvd
      rcases chermakDelgadoMeasure_eq_three_cases_mem hrange3 hbot_ne_ZP hbot_ne_ZQ
          hZP_ne_ZQ (Q : Subgroup G) with h | h | h
      · exfalso
        have hfq := congrArg (fun k ↦ Nat.factorization k q) h
        rw [hbot_q] at hfq
        omega
      · exfalso
        have hfq := congrArg (fun k ↦ Nat.factorization k q) h
        rw [hfq] at hQ_fac_q
        omega
      · rw [Subgroup.isChermakDelgado_iff, h]
        exact fun heq ↦ hZQ_not (Subgroup.isChermakDelgado_iff.mpr heq)
    have hP_eq_ZP : (P : Subgroup G) = ZP := by
      rcases eq_or_eq_of_two_not_isChermakDelgado hCD hZP_ne_ZQ_sub hZP_not hZQ_not hP_not with
        hZP | hZQ
      · exact hZP
      · exfalso
        have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) hZQ
        change Nat.card P = Nat.card ZQ at hcard
        rw [hP_card, hZQ_card] at hcard
        have hpdvd : p ∣ q := hcard ▸ dvd_pow_self p (by omega)
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpdvd)
    have hQ_eq_ZQ : (Q : Subgroup G) = ZQ := by
      rcases eq_or_eq_of_two_not_isChermakDelgado hCD hZP_ne_ZQ_sub hZP_not hZQ_not hQ_not with
        hZP | hZQ
      · exfalso
        have hcard := congrArg (fun H : Subgroup G ↦ Nat.card H) hZP
        change Nat.card Q = Nat.card ZP at hcard
        rw [hQ_card, hZP_card] at hcard
        have hqdvd : q ∣ p := hcard ▸ dvd_pow_self q (by omega)
        exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd)
      · exact hZQ
    have hpn_eq : p ^ n = p := by rw [← hP_card, hP_eq_ZP, hZP_card]
    have hqm_eq : q ^ m = q := by rw [← hQ_card, hQ_eq_ZQ, hZQ_card]
    have hG_pq : Nat.card G = p * q := by rw [hG, hpn_eq, hqm_eq]
    have hZP_lt : ZP.chermakDelgadoMeasure < p * q := by
      rw [← hG_pq, ← hmax]
      exact lt_of_le_of_ne (Group.chermakDelgadoMeasure_le_max ZP)
        (by simpa only [Subgroup.isChermakDelgado_iff] using hZP_not)
    have hZQ_lt : ZQ.chermakDelgadoMeasure < p * q := by
      rw [← hG_pq, ← hmax]
      exact lt_of_le_of_ne (Group.chermakDelgadoMeasure_le_max ZQ)
        (by simpa only [Subgroup.isChermakDelgado_iff] using hZQ_not)
    have hp2_le : p * p ≤ ZP.chermakDelgadoMeasure := by
      rw [Subgroup.chermakDelgadoMeasure_def, hZP_card]
      exact Nat.mul_le_mul_left p
        (Nat.le_of_dvd Nat.card_pos (hpn_eq ▸ hP_card ▸ Subgroup.card_dvd_of_le hP_le_CZP))
    have hq2_le : q * q ≤ ZQ.chermakDelgadoMeasure := by
      rw [Subgroup.chermakDelgadoMeasure_def, hZQ_card]
      exact Nat.mul_le_mul_left q
        (Nat.le_of_dvd Nat.card_pos (hqm_eq ▸ hQ_card ▸ Subgroup.card_dvd_of_le hQ_le_CZQ))
    have hp_lt_q : p < q := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hp2_le hZP_lt)
    have hq_lt_p : q < p := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hq2_le hZQ_lt)
    omega
  · have hZ_gt_one : 1 < Nat.card (Subgroup.center G) := by
      have : Nontrivial (Subgroup.center G) := (Subgroup.nontrivial_iff_ne_bot _).mpr hZ_bot
      exact Finite.one_lt_card
    have hbot_lt_top : (⊥ : Subgroup G).chermakDelgadoMeasure <
        (⊤ : Subgroup G).chermakDelgadoMeasure := by
      rw [Subgroup.chermakDelgadoMeasure_bot, Subgroup.chermakDelgadoMeasure_top]
      exact lt_mul_of_one_lt_right Nat.card_pos hZ_gt_one
    rcases chermakDelgadoMeasure_eq_three_cases_mem hrange3 hbot_ne_ZP hbot_ne_ZQ hZP_ne_ZQ
        (⊤ : Subgroup G) with h | h | h
    · exact absurd h hbot_lt_top.ne'
    · exact false_of_measure_top_eq_center_sylow hp hq hpq hm hG P Q
        (hPc P) (hQc Q) hCD hrange3 hZ_bot h
    · exact false_of_measure_top_eq_center_sylow hq hp hpq.symm hn
        (mul_comm (p ^ n) (q ^ m) ▸ hG) Q P (hQc Q) (hPc P) hCD hrange3 hZ_bot h

/-! ### 2. Main Classification Theorems -/

/-- Characterization of finite groups whose Chermak–Delgado lattice misses exactly one subgroup:
for any finite group $G$, $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 1$ if
and only if $G \cong C_p$ for some prime $p$ or $G \cong Q_8$ (`QuaternionGroup 2`). -/
theorem natCard_eq_sub_one_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 1 ↔
      (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
        Nonempty (G ≃* QuaternionGroup 2) := by
  constructor
  · intro hCD
    have hrange : Nat.card (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) = 2 :=
      natCard_range_chermakDelgadoMeasure_eq_two_of_sub_one hCD
    obtain ⟨p, hp, hP, hZ, hmax, hbot_not⟩ :=
      isPGroup_and_natCard_center_eq_of_range_chermakDelgadoMeasure_eq_two hrange
    have hnt : Nontrivial G := nontrivial_of_one_lt_natCard_center (by rw [hZ]; exact hp.one_lt)
    obtain ⟨H₀, _, huniq_not⟩ :=
      natCard_eq_sub_one_iff_existsUnique_not_isChermakDelgado.mp hCD
    have hbot_eq : (⊥ : Subgroup G) = H₀ := huniq_not ⊥ hbot_not
    have huniq_p : ∃! H : Subgroup G, Nat.card H = p := by
      refine ⟨Subgroup.center G, hZ, fun H hH ↦ ?_⟩
      by_contra hne
      have hnot := not_isChermakDelgado_of_card_eq_prime_ne_center hp hZ hmax hH hne
      have hH_bot : H = ⊥ := (huniq_not H hnot).trans hbot_eq.symm
      rw [hH_bot, Subgroup.card_bot] at hH
      exact hp.ne_one hH.symm
    rcases (existsUnique_subgroup_card_eq_prime_iff_isCyclic_or_quaternion_two_pow
        hp hP).mp huniq_p with hcyc | ⟨n, hn, ⟨e⟩⟩
    · left
      have : IsCyclic G := hcyc
      have hCD1 : Nat.card (ChermakDelgado G) = 1 := natCard_eq_one_of_isMulCommutative
      have hadd := natCard_eq_sub_iff_add.mp hCD
      have hsub : Nat.card (Subgroup G) = 1 + 1 := by omega
      have heqv := nonempty_mulEquiv_multiplicative_zmod_prime_pow_of_isCyclic hcyc hp hP hsub
      rw [pow_one] at heqv
      exact ⟨p, hp, heqv⟩
    · right
      have hn3 : n = 3 :=
        (natCard_chermakDelgado_eq_sub_one_iff hn).mp
          ((natCard_eq_natCard_subgroup_sub_congr e).mp hCD)
      subst hn3
      exact ⟨e⟩
  · rintro (⟨p, hp, ⟨e⟩⟩ | he)
    · have : NeZero p := ⟨hp.ne_zero⟩
      exact (natCard_eq_natCard_subgroup_sub_congr e).mpr
        (natCard_eq_sub_one_of_multiplicative_zmod_prime hp)
    · obtain ⟨e⟩ := he
      exact (natCard_eq_natCard_subgroup_sub_congr e).mpr
        ((natCard_chermakDelgado_eq_sub_one_iff (n := 3) (by decide)).mpr rfl)

/-- Characterization of finite groups whose Chermak–Delgado lattice misses exactly two subgroups:
for any finite group $G$, $\lvert \mathcal{CD}(G) \rvert = \lvert \mathrm{Sub}(G) \rvert - 2$ if
and only if $G \cong C_{p^2}$ for some prime $p$. -/
theorem natCard_eq_sub_two_iff {G : Type*} [Group G] [Finite G] :
    Nat.card (ChermakDelgado G) = Nat.card (Subgroup G) - 2 ↔
      ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) := by
  constructor
  · intro hCD
    rcases natCard_range_chermakDelgadoMeasure_eq_two_or_three_of_sub_two hCD with
      hrange2 | hrange3
    · obtain ⟨p, hp, hP, hZ, hmax, hbot_not⟩ :=
        isPGroup_and_natCard_center_eq_of_range_chermakDelgadoMeasure_eq_two hrange2
      obtain ⟨H₀, hH₀⟩ := exists_other_not_isChermakDelgado_of_bot hCD hbot_not
      refine ⟨p, hp, mulEquiv_zmod_prime_sq_of_at_most_two_order_prime hCD hp hP hZ ⟨H₀, ?_⟩⟩
      intro H hH
      by_cases hHc : H = Subgroup.center G
      · exact Or.inl hHc
      · right
        have hnot := not_isChermakDelgado_of_card_eq_prime_ne_center hp hZ hmax hH hHc
        have hne_bot : H ≠ ⊥ := fun hbot ↦ by
          rw [hbot, Subgroup.card_bot] at hH
          exact hp.ne_one hH.symm
        exact hH₀ H hnot hne_bot
    · rcases range_chermakDelgadoMeasure_eq_three_cases hrange3 with
        ⟨p, hp, hP, hZ_cases⟩ | ⟨p, q, hp, hq, hpq, ⟨n, m, hn, hm, hG⟩, hPc, hQc⟩
      · exact case_three_measure_isPGroup hCD hrange3 hp hP hZ_cases
      · exact False.elim (false_of_three_measure_two_primes hCD hrange3 hp hq hpq hn hm hG hPc hQc)
  · rintro ⟨p, hp, ⟨e⟩⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    exact (natCard_eq_natCard_subgroup_sub_congr e).mpr
      (natCard_eq_sub_two_of_multiplicative_zmod_prime_sq hp)

/-! ### 3. Domain-Authentic Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma zpowers_ne_zpowers_of_not_comm {G : Type*} [Group G] {x y : G}
    (hne : x * y ≠ y * x) : Subgroup.zpowers x ≠ Subgroup.zpowers y := by
  intro heq
  have hy : y ∈ Subgroup.zpowers x := heq ▸ Subgroup.mem_zpowers y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact hne (hk ▸ (Commute.zpow_right (Commute.refl x) k).eq)

private lemma not_isChermakDelgado_zpowers_swap_perm_fin_three
    {i j : Fin 3} (hij : i ≠ j) :
    ¬ (Subgroup.zpowers (Equiv.swap i j)).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_perm_fin_three_iff]
  intro heq
  have hmem : Equiv.swap i j ∈ alternatingGroup (Fin 3) :=
    heq ▸ Subgroup.mem_zpowers (Equiv.swap i j)
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hij] at hmem
  exact absurd hmem (by decide)

/-- Positive codimension-$1$ abelian witness: the cyclic prime-order group
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ satisfies
$\lvert \mathcal{CD}(C_3) \rvert = \lvert \mathrm{Sub}(C_3) \rvert - 1$ and
$\lvert \mathcal{CD}(C_3) \rvert \neq \lvert \mathrm{Sub}(C_3) \rvert - 2$. -/
theorem natCard_multiplicative_zmod_three_witness :
    Nat.card (ChermakDelgado (Multiplicative (ZMod 3))) =
      Nat.card (Subgroup (Multiplicative (ZMod 3))) - 1 ∧
    Nat.card (ChermakDelgado (Multiplicative (ZMod 3))) ≠
      Nat.card (Subgroup (Multiplicative (ZMod 3))) - 2 := by
  have h1 := natCard_eq_sub_one_of_multiplicative_zmod_prime (p := 3) (by decide)
  refine ⟨h1, fun h2 ↦ ?_⟩
  have ha1 := natCard_eq_sub_iff_add.mp h1
  have ha2 := natCard_eq_sub_iff_add.mp h2
  omega

/-- Positive codimension-$1$ non-abelian witness: the quaternion group $Q_8$
(`QuaternionGroup 2`) is non-abelian and satisfies
$\lvert \mathcal{CD}(Q_8) \rvert = \lvert \mathrm{Sub}(Q_8) \rvert - 1$ and
$\lvert \mathcal{CD}(Q_8) \rvert \neq \lvert \mathrm{Sub}(Q_8) \rvert - 2$. -/
theorem natCard_quaternion_two_witness :
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
    Nat.card (ChermakDelgado (QuaternionGroup 2)) =
      Nat.card (Subgroup (QuaternionGroup 2)) - 1 ∧
    Nat.card (ChermakDelgado (QuaternionGroup 2)) ≠
      Nat.card (Subgroup (QuaternionGroup 2)) - 2 := by
  refine ⟨fun hcomm ↦ ?_,
    (natCard_chermakDelgado_eq_sub_one_iff (n := 3) (by decide)).mpr rfl,
    natCard_chermakDelgado_ne_sub_two (n := 3) (by decide)⟩
  have h := hcomm.is_comm.comm (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
  revert h
  decide

/-- Positive codimension-$2$ witness: the cyclic prime-square group
$\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$ satisfies
$\lvert \mathcal{CD}(C_9) \rvert = \lvert \mathrm{Sub}(C_9) \rvert - 2$ and
$\lvert \mathcal{CD}(C_9) \rvert \neq \lvert \mathrm{Sub}(C_9) \rvert - 1$. -/
theorem natCard_multiplicative_zmod_nine_witness :
    Nat.card (ChermakDelgado (Multiplicative (ZMod 9))) =
      Nat.card (Subgroup (Multiplicative (ZMod 9))) - 2 ∧
    Nat.card (ChermakDelgado (Multiplicative (ZMod 9))) ≠
      Nat.card (Subgroup (Multiplicative (ZMod 9))) - 1 := by
  have h2 : Nat.card (ChermakDelgado (Multiplicative (ZMod 9))) =
      Nat.card (Subgroup (Multiplicative (ZMod 9))) - 2 :=
    natCard_eq_sub_two_of_multiplicative_zmod_prime_sq (p := 3) (by decide)
  refine ⟨h2, fun h1 ↦ ?_⟩
  have ha1 := natCard_eq_sub_iff_add.mp h1
  have ha2 := natCard_eq_sub_iff_add.mp h2
  omega

/-- Negative non-$p$-group witness: $\mathrm{Sym}(\mathrm{Fin}\, 3)$ possesses at least $4$
distinct non-Chermak–Delgado subgroups ($\bot$, $\top$, $\langle (0\;1) \rangle$, and
$\langle (0\;2) \rangle$), so independently
$\lvert \mathcal{CD}(S_3) \rvert \neq \lvert \mathrm{Sub}(S_3) \rvert - 1$ and
$\lvert \mathcal{CD}(S_3) \rvert \neq \lvert \mathrm{Sub}(S_3) \rvert - 2$. -/
theorem natCard_perm_fin_three_witness :
    4 ≤ Nat.card {H : Subgroup (Equiv.Perm (Fin 3)) // ¬ H.IsChermakDelgado} ∧
    Nat.card (ChermakDelgado (Equiv.Perm (Fin 3))) ≠
      Nat.card (Subgroup (Equiv.Perm (Fin 3))) - 1 ∧
    Nat.card (ChermakDelgado (Equiv.Perm (Fin 3))) ≠
      Nat.card (Subgroup (Equiv.Perm (Fin 3))) - 2 := by
  let H₀ : Subgroup (Equiv.Perm (Fin 3)) := ⊥
  let H₁ : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  let H₂ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let H₃ : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
  have hord2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide : Equiv.swap (0 : Fin 3) 1 ^ 2 = 1)
      (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1)
  have hord3 : orderOf (Equiv.swap (0 : Fin 3) 2) = 2 :=
    orderOf_eq_prime (by decide : Equiv.swap (0 : Fin 3) 2 ^ 2 = 1)
      (by decide : Equiv.swap (0 : Fin 3) 2 ≠ 1)
  let f : Fin 4 → {H : Subgroup (Equiv.Perm (Fin 3)) // ¬ H.IsChermakDelgado}
    | 0 => ⟨H₀, Subgroup.not_isChermakDelgado_bot_perm_fin_three⟩
    | 1 => ⟨H₁, Subgroup.not_isChermakDelgado_top_perm_fin_three⟩
    | 2 => ⟨H₂, not_isChermakDelgado_zpowers_swap_perm_fin_three (by decide)⟩
    | 3 => ⟨H₃, not_isChermakDelgado_zpowers_swap_perm_fin_three (by decide)⟩
  let c : Fin 4 → ℕ
    | 0 => 1 | 1 => 6 | 2 => 2 | 3 => 2
  have hcf : ∀ i : Fin 4, Nat.card (f i).1 = c i := fun i ↦ by
    fin_cases i
    · exact Subgroup.card_bot
    · rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]; rfl
    · rw [Nat.card_zpowers, hord2]
    · rw [Nat.card_zpowers, hord3]
  have h23 : H₂ ≠ H₃ := zpowers_ne_zpowers_of_not_comm (by decide)
  have hfinj : Function.Injective f := by
    intro i j hij
    have hsub : (f i).1 = (f j).1 := congrArg Subtype.val hij
    have hcard : Nat.card (f i).1 = Nat.card (f j).1 :=
      congrArg (fun S : Subgroup _ ↦ Nat.card S) hsub
    rw [hcf i, hcf j] at hcard
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hcard (by decide) | exact absurd hsub h23 |
        exact absurd hsub.symm h23
  have h4 : 4 ≤ Nat.card {H : Subgroup (Equiv.Perm (Fin 3)) // ¬ H.IsChermakDelgado} := by
    calc 4 = Nat.card (Fin 4) := (Nat.card_fin 4).symm
      _ ≤ Nat.card {H : Subgroup (Equiv.Perm (Fin 3)) // ¬ H.IsChermakDelgado} :=
          Nat.card_le_card_of_injective f hfinj
  refine ⟨h4, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have := natCard_eq_sub_iff_natCard_not_isChermakDelgado.mp h1
    omega
  · have := natCard_eq_sub_iff_natCard_not_isChermakDelgado.mp h2
    omega

/-- Negative non-abelian $2$-group witness: the generalized quaternion group $Q_{16}$
(`QuaternionGroup 4`) is non-abelian and satisfies
$\lvert \mathcal{CD}(Q_{16}) \rvert \neq \lvert \mathrm{Sub}(Q_{16}) \rvert - 1$ and
$\lvert \mathcal{CD}(Q_{16}) \rvert \neq \lvert \mathrm{Sub}(Q_{16}) \rvert - 2$. -/
theorem natCard_quaternion_four_witness :
    ¬ IsMulCommutative (QuaternionGroup 4) ∧
    Nat.card (ChermakDelgado (QuaternionGroup 4)) ≠
      Nat.card (Subgroup (QuaternionGroup 4)) - 1 ∧
    Nat.card (ChermakDelgado (QuaternionGroup 4)) ≠
      Nat.card (Subgroup (QuaternionGroup 4)) - 2 := by
  refine ⟨fun hcomm ↦ ?_, fun h1 ↦ ?_,
    natCard_chermakDelgado_ne_sub_two (n := 4) (by decide)⟩
  · have h := hcomm.is_comm.comm (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
    revert h
    decide
  · have h4 : 4 = 3 :=
      (natCard_chermakDelgado_eq_sub_one_iff (n := 4) (by decide)).mp h1
    omega

end Witnesses

end Papers.arxiv_2209_00705

end
