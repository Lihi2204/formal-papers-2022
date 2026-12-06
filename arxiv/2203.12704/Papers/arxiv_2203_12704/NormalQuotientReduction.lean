module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12704.Defs

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.RepresentationTheory.CharacterTable.Kernel
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Normal Quotient Reductions and Character Extensions

This module formalizes character inflation from normal quotients $G / N$, the derived-subgroup
quotient reduction ($N \le G'$), and Lemmas 2.3 and 2.4 of `arXiv:2203.12704` for minimal normal
subgroups disjoint from $G'$.

## Main declarations

* `Papers.arxiv_2203_12704.charDeg_eq_one_of_isMulCommutative` and
  `Papers.arxiv_2203_12704.isMulCommutative_of_forall_charDeg_eq_one`: characterization of
  finite abelian groups via linear irreducible characters.
* `Papers.arxiv_2203_12704.inflateChar`: inflation of complex characters from $G / N$ to $G$.
* `Papers.arxiv_2203_12704.acdSubfieldPPrime_quotient_le_of_le_commutator`: for a finite group
  $G$ of odd order and $N \trianglelefteq G$ with $N \le G'$, $\mathrm{acd}_{k,p'}(G) \le 3$
  implies $\mathrm{acd}_{k,p'}(G/N) \le \mathrm{acd}_{k,p'}(G)$.
* `Papers.arxiv_2203_12704.exists_linearChar_extension_of_disjoint_commutator` and
  `Papers.arxiv_2203_12704.mul_linearChar_bij_lyingOver`: Lemma 2.3 of `arXiv:2203.12704`.
* `Papers.arxiv_2203_12704.acdSubfieldPPrime_quotient_le_of_isAtom_disjoint_commutator`: Lemma 2.4
  of `arXiv:2203.12704`.

## Source correspondence

* Section 2, Lemma 2.3 (`\label{lem2.3}` in `arXiv:2203.12704`, lines 154–157):
  `exists_linearChar_extension_of_disjoint_commutator`, `mul_linearChar_bij_lyingOver`.
* Section 2, Lemma 2.4 (`\label{lem2.4}` in `arXiv:2203.12704`, lines 161–177):
  `acdSubfieldPPrime_quotient_le_of_isAtom_disjoint_commutator`.
* Section 5 (lines 560, 568): `acdSubfieldPPrime_quotient_le_of_le_commutator`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12704

open scoped commutatorElement

private theorem isIrreducible_of_same_subrepresentation {G H : Type*} [Group G] [Group H]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hirr : ρ.IsIrreducible)
    {ρ' : Representation ℂ H V}
    (h1 : ∀ W : Subrepresentation ρ', ∃ W₀ : Subrepresentation ρ, W₀.toSubmodule = W.toSubmodule) :
    ρ'.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ') := by
    refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    have hsub : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hbot_top : (⊥ : Subrepresentation ρ) = ⊤ := Subrepresentation.ext hsub
    obtain ⟨W₁, W₂, hne⟩ := (inferInstance : Nontrivial (Subrepresentation ρ)).exists_pair_ne
    rcases hirr.eq_bot_or_eq_top W₁ with rfl | rfl <;>
      rcases hirr.eq_bot_or_eq_top W₂ with rfl | rfl <;>
      simp_all
  exact @IsSimpleOrder.mk (Subrepresentation ρ') _ _ this fun W ↦ by
    obtain ⟨W₀, hW₀⟩ := h1 W
    rcases hirr.eq_bot_or_eq_top W₀ with hbot | htop
    · left
      apply Subrepresentation.ext
      rw [← hW₀, Subrepresentation.ext_iff.mp hbot]
      rfl
    · right
      apply Subrepresentation.ext
      rw [← hW₀, Subrepresentation.ext_iff.mp htop]
      rfl

/-! ### Sum of squares of character degrees and abelian groups -/

section DegreeSquares

/-- Every complex irreducible character of a finite commutative group has degree $1$. -/
theorem charDeg_eq_one_of_isMulCommutative {G : Type*} [Group G] [Finite G] [IsMulCommutative G]
    {χ : G → ℂ} (hχ : χ ∈ irrSet G) :
    charDeg χ = 1 := by
  classical
  have hsum := sum_charDeg_sq_eq_card G
  have hconj : Nat.card (ConjClasses G) = Nat.card G := by
    have hinj : Function.Injective (ConjClasses.mk : G → ConjClasses G) := by
      intro a b hab
      rw [ConjClasses.mk_eq_mk_iff_isConj] at hab
      rcases hab with ⟨c, hc⟩
      have hc' : (c : G) * a = b * (c : G) := hc
      rw [mul_comm' (c : G) a] at hc'
      exact mul_right_cancel hc'
    exact le_antisymm (Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective)
      (Nat.card_le_card_of_injective _ hinj)
  have hcard : (irrSet G).card = Nat.card G := by
    rw [card_irrSet_eq_card_conjClasses, hconj]
  have hge1 : ∀ ψ ∈ irrSet G, 1 ≤ charDeg ψ ^ 2 := fun ψ hψ ↦ by
    have hp := charDeg_pos (mem_irrSet_iff.mp hψ)
    nlinarith
  have hle_sum : ∀ ψ ∈ irrSet G, charDeg ψ ^ 2 ≤ 1 := by
    intro ψ hψ
    have h2 : ∑ η ∈ (irrSet G).erase ψ, 1 ≤ ∑ η ∈ (irrSet G).erase ψ, charDeg η ^ 2 :=
      Finset.sum_le_sum fun η hη ↦ hge1 η (Finset.mem_of_mem_erase hη)
    have hsplit : ∑ η ∈ irrSet G, charDeg η ^ 2 =
        charDeg ψ ^ 2 + ∑ η ∈ (irrSet G).erase ψ, charDeg η ^ 2 :=
      (Finset.add_sum_erase _ _ hψ).symm
    have herase_card : ((irrSet G).erase ψ).card + 1 = (irrSet G).card :=
      Finset.card_erase_add_one hψ
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  have hsq1 : charDeg χ ^ 2 = 1 := Nat.le_antisymm (hle_sum χ hχ) (hge1 χ hχ)
  have hpos := charDeg_pos (mem_irrSet_iff.mp hχ)
  nlinarith

/-- A finite group whose complex irreducible characters all have degree $1$ is commutative. -/
theorem isMulCommutative_of_forall_charDeg_eq_one {G : Type*} [Group G] [Finite G]
    (h : ∀ χ ∈ irrSet G, charDeg χ = 1) :
    IsMulCommutative G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hsum := sum_charDeg_sq_eq_card G
  have hsum1 : ∑ χ ∈ irrSet G, charDeg χ ^ 2 = (irrSet G).card := by
    have : ∑ χ ∈ irrSet G, charDeg χ ^ 2 = ∑ _ ∈ irrSet G, 1 :=
      Finset.sum_congr rfl fun χ hχ ↦ by simp [h χ hχ]
    simpa using this
  have hcard : Fintype.card G = Fintype.card (ConjClasses G) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← card_irrSet_eq_card_conjClasses, ← hsum1, hsum]
  have hbij : Function.Bijective (ConjClasses.mk : G → ConjClasses G) :=
    (Fintype.bijective_iff_surjective_and_card ConjClasses.mk).mpr
      ⟨ConjClasses.mk_surjective, hcard⟩
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  have hmk : (ConjClasses.mk (a * b) : ConjClasses G) = ConjClasses.mk (b * a) := by
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    let ub : Gˣ := ⟨b, b⁻¹, mul_inv_cancel b, inv_mul_cancel b⟩
    exact ⟨ub, by simp [ub, SemiconjBy, mul_assoc]⟩
  exact hbij.1 hmk

end DegreeSquares

/-! ### Inflation of characters from normal quotients -/

section Inflation

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

/-- Inflation of a character $\chi : G / N \to \mathbb{C}$ to $G$. -/
@[expose]
def inflateChar (χ : (G ⧸ N) → ℂ) : G → ℂ :=
  fun g ↦ χ (QuotientGroup.mk g)

omit [N.Normal] in
/-- Definitional expansion of `inflateChar`. -/
theorem inflateChar_def (χ : (G ⧸ N) → ℂ) :
    inflateChar N χ = fun g ↦ χ (QuotientGroup.mk g) :=
  rfl

omit [N.Normal] in
/-- Pointwise evaluation of `inflateChar`. -/
@[simp]
theorem inflateChar_apply (χ : (G ⧸ N) → ℂ) (g : G) :
    inflateChar N χ g = χ (QuotientGroup.mk g) :=
  rfl

/-- Inflation preserves membership in `TauCeti.irreducibleCharacters ℂ`. -/
theorem inflateChar_mem_irreducibleCharacters {χ : (G ⧸ N) → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ (G ⧸ N)) :
    inflateChar N χ ∈ TauCeti.irreducibleCharacters ℂ G := by
  rcases TauCeti.mem_irreducibleCharacters_iff.mp hχ with ⟨n, ρ, hirr, rfl⟩
  let ρ' : Representation ℂ G (Fin n → ℂ) := ρ.comp (QuotientGroup.mk' N)
  have hirr' : ρ'.IsIrreducible :=
    isIrreducible_of_same_subrepresentation hirr fun W ↦
      ⟨{ toSubmodule := W.toSubmodule
         apply_mem_toSubmodule := fun q v hv ↦ by
           obtain ⟨g, rfl⟩ := @QuotientGroup.mk_surjective G _ N q
           exact W.apply_mem_toSubmodule g hv }, rfl⟩
  exact TauCeti.mem_irreducibleCharacters_iff.mpr ⟨n, ρ', hirr', rfl⟩

/-- Inflation preserves character degree. -/
@[simp]
theorem charDeg_inflateChar (χ : (G ⧸ N) → ℂ) :
    charDeg (inflateChar N χ) = charDeg χ := by
  simp [charDeg_def, inflateChar_apply, QuotientGroup.mk_one]

omit [N.Normal] in
/-- Inflation is injective. -/
theorem inflateChar_injective : Function.Injective (inflateChar N) := by
  intro χ₁ χ₂ h
  ext q
  obtain ⟨g, rfl⟩ := @QuotientGroup.mk_surjective G _ N q
  exact congrFun h g

/-- An irreducible character of a finite group $G$ is inflated from $G / N$ if and only if
$N$ lies in its character kernel ($\chi(n) = \chi(1)$ for all $n \in N$). -/
theorem mem_range_inflateChar_iff [Finite G] {ψ : G → ℂ}
    (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ G) :
    (∃ χ ∈ TauCeti.irreducibleCharacters ℂ (G ⧸ N), inflateChar N χ = ψ) ↔
      ∀ n ∈ N, ψ n = (charDeg ψ : ℂ) := by
  constructor
  · rintro ⟨χ, -, rfl⟩ n hn
    rw [natCast_charDeg hψ]
    simp [inflateChar_apply, (QuotientGroup.eq_one_iff n).mpr hn, QuotientGroup.mk_one]
  · intro hker
    rcases TauCeti.mem_irreducibleCharacters_iff.mp hψ with ⟨n, ρ, hirr, rfl⟩
    have hN_ker : N ≤ ρ.ker := by
      intro x hx
      rw [Representation.mem_ker_iff_char_eq ρ (isOfFinOrder_of_finite x)]
      have hx' := hker x hx
      rw [natCast_charDeg (TauCeti.mem_irreducibleCharacters_iff.mpr ⟨n, ρ, hirr, rfl⟩),
        Representation.char_one] at hx'
      exact hx'.trans (Representation.char_one ρ).symm
    let ρbar : Representation ℂ (G ⧸ N) (Fin n → ℂ) :=
      QuotientGroup.lift N ρ hN_ker
    have hirr_bar : ρbar.IsIrreducible :=
      isIrreducible_of_same_subrepresentation hirr fun W ↦
        ⟨{ toSubmodule := W.toSubmodule
           apply_mem_toSubmodule := fun g v hv ↦
             W.apply_mem_toSubmodule (QuotientGroup.mk g) hv }, rfl⟩
    refine ⟨ρbar.character, TauCeti.mem_irreducibleCharacters_iff.mpr ⟨n, ρbar, hirr_bar, rfl⟩, ?_⟩
    ext g
    rfl

/-- Inflation maps `irrSubfieldPPrime k p (G ⧸ N)` bijectively onto the characters in
`irrSubfieldPPrime k p G` whose kernel contains $N$. -/
theorem inflateChar_mem_irrSubfieldPPrime_iff [Finite G] (k : Subfield ℂ) (p : ℕ)
    {χ : (G ⧸ N) → ℂ} :
    inflateChar N χ ∈ irrSubfieldPPrime k p G ↔ χ ∈ irrSubfieldPPrime k p (G ⧸ N) := by
  simp only [mem_irrSubfieldPPrime_iff, charDeg_inflateChar]
  refine ⟨fun ⟨hirr, hk, hp⟩ ↦ ⟨?_, fun q ↦ ?_, hp⟩,
    fun ⟨hirr, hk, hp⟩ ↦ ⟨inflateChar_mem_irreducibleCharacters N hirr, fun g ↦ hk _, hp⟩⟩
  · have hker : ∀ n ∈ N, inflateChar N χ n = (charDeg (inflateChar N χ) : ℂ) := fun n hn ↦ by
      rw [natCast_charDeg hirr]
      simp [inflateChar_apply, (QuotientGroup.eq_one_iff n).mpr hn, QuotientGroup.mk_one]
    obtain ⟨χ', hχ', heq⟩ := (mem_range_inflateChar_iff N hirr).mpr hker
    exact inflateChar_injective N heq ▸ hχ'
  · obtain ⟨g, rfl⟩ := @QuotientGroup.mk_surjective G _ N q
    exact hk g

end Inflation

/-! ### Derived-subgroup quotient reduction -/

section DerivedReduction

/-- If $G$ is a finite group of odd order, $p$ is prime, $N \trianglelefteq G$ satisfies $N \le G'$,
and $\mathrm{acd}_{k,p'}(G) \le 3$, then $\mathrm{acd}_{k,p'}(G / N) \le \mathrm{acd}_{k,p'}(G)$. -/
theorem acdSubfieldPPrime_quotient_le_of_le_commutator {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (k : Subfield ℂ) {p : ℕ} (hp : p.Prime)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (havg : acdSubfieldPPrime k p G ≤ 3) :
    acdSubfieldPPrime k p (G ⧸ N) ≤ acdSubfieldPPrime k p G := by
  classical
  let infSet : Finset (G → ℂ) := (irrSubfieldPPrime k p (G ⧸ N)).image (inflateChar N)
  have hsub : infSet ⊆ irrSubfieldPPrime k p G := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨χ, hχ, rfl⟩
    exact (inflateChar_mem_irrSubfieldPPrime_iff N k p).mpr hχ
  have hnonempty : infSet.Nonempty :=
    (irrSubfieldPPrime_nonempty k hp).image (inflateChar N)
  have hge3 : ∀ ψ ∈ irrSubfieldPPrime k p G \ infSet, (3 : ℝ) ≤ charDeg ψ := by
    intro ψ hψ
    rw [Finset.mem_sdiff, mem_irrSubfieldPPrime_iff] at hψ
    obtain ⟨⟨hψ_irr, hψ_k, hψ_p⟩, hnot_inf⟩ := hψ
    have hnl : charDeg ψ ≠ 1 := by
      intro hdeg1
      obtain ⟨φ, hφ⟩ := (charDeg_eq_one_iff_exists_mulHom hψ_irr).mp hdeg1
      have hN_ker : N ≤ φ.ker := hN.trans (Group.Abelianization.commutator_le_ker φ)
      have hker : ∀ n ∈ N, ψ n = (charDeg ψ : ℂ) := fun n hn ↦ by
        rw [hφ n, MonoidHom.mem_ker.mp (hN_ker hn), Units.val_one, hdeg1, Nat.cast_one]
      obtain ⟨χ, hχ_irr, rfl⟩ := (mem_range_inflateChar_iff N hψ_irr).mpr hker
      have hχ_mem : χ ∈ irrSubfieldPPrime k p (G ⧸ N) :=
        (inflateChar_mem_irrSubfieldPPrime_iff N k p).mp
          (mem_irrSubfieldPPrime_iff.mpr ⟨hψ_irr, hψ_k, hψ_p⟩)
      exact hnot_inf (Finset.mem_image.mpr ⟨χ, hχ_mem, rfl⟩)
    exact_mod_cast three_le_charDeg_of_odd_natCard hodd hψ_irr hnl
  have hle := sum_div_card_le_of_subset hsub hnonempty (fun ψ ↦ (charDeg ψ : ℝ)) hge3 havg
  have hcard_eq : infSet.card = (irrSubfieldPPrime k p (G ⧸ N)).card :=
    Finset.card_image_of_injective _ (inflateChar_injective N)
  have hsum_eq : ∑ ψ ∈ infSet, (charDeg ψ : ℝ) =
      ∑ χ ∈ irrSubfieldPPrime k p (G ⧸ N), (charDeg χ : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ inflateChar_injective N hab)]
    simp
  simpa only [acdSubfieldPPrime_def, hcard_eq, hsum_eq] using hle

end DerivedReduction

/-! ### Lemma 2.3 and Lemma 2.4 -/

section DisjointCommutator

/-- Every homomorphism from a subgroup $S$ of a finite commutative group $Q$ into
$\mathbb{C}^\times$ extends to a homomorphism $Q \to^* \mathbb{C}^\times$. -/
private theorem exists_mulHom_units_extension_of_commGroup {Q : Type*} [CommGroup Q] [Finite Q]
    (S : Subgroup Q) (f : S →* ℂˣ) :
    ∃ F : Q →* ℂˣ, ∀ s : S, F s = f s := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  suffices h : ∀ (n : ℕ) (T : Subgroup Q) (g : T →* ℂˣ),
      Nat.card (Q ⧸ T) = n → ∃ F : Q →* ℂˣ, ∀ t : T, F t = g t by
    exact h _ S f rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T g hn
    by_cases hT : T = ⊤
    · refine ⟨{ toFun := fun q ↦ g ⟨q, hT ▸ trivial⟩
                map_one' := g.map_one
                map_mul' := fun a b ↦ g.map_mul ⟨a, hT ▸ trivial⟩ ⟨b, hT ▸ trivial⟩ }, fun _ ↦ rfl⟩
    · have hex_not_mem : ∃ q : Q, q ∉ T := by
        by_contra hall
        push Not at hall
        exact hT (eq_top_iff.mpr fun q _ ↦ hall q)
      obtain ⟨q, hq⟩ := hex_not_mem
      let qbar : Q ⧸ T := QuotientGroup.mk q
      let m := orderOf qbar
      have hm_pos : 0 < m := orderOf_pos qbar
      have hm_ne_one : m ≠ 1 := by
        intro hm1
        have hqbar1 : qbar = 1 := orderOf_eq_one_iff.mp hm1
        exact hq ((QuotientGroup.eq_one_iff q).mp hqbar1)
      have hqm_mem : q ^ m ∈ T := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
        exact pow_orderOf_eq_one qbar
      -- Pick an `m`-th root `z : ℂˣ` of `g ⟨q ^ m, hqm_mem⟩` in the algebraically closed field `ℂ`.
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ
        (Polynomial.X ^ m - Polynomial.C (g ⟨q ^ m, hqm_mem⟩ : ℂ))
        (by
          rw [Polynomial.degree_X_pow_sub_C hm_pos]
          exact_mod_cast (by omega : m ≠ 0))
      have hwm : w ^ m = (g ⟨q ^ m, hqm_mem⟩ : ℂ) := by
        simpa [sub_eq_zero] using hw
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0, zero_pow (by omega)] at hwm
        exact Units.ne_zero _ hwm.symm
      let z : ℂˣ := Units.mk0 w hw_ne
      have hzm : z ^ m = g ⟨q ^ m, hqm_mem⟩ := Units.ext (by simpa [z] using hwm)
      -- Extend `g` to `T' := T ⊔ Subgroup.zpowers q`.
      let T' : Subgroup Q := T ⊔ Subgroup.zpowers q
      have hmem_T' : ∀ x : Q, x ∈ T' ↔ ∃ (t : T) (r : ℤ), (t : Q) * q ^ r = x := by
        intro x
        constructor
        · intro hx
          change x ∈ T ⊔ Subgroup.zpowers q at hx
          rw [Subgroup.sup_eq_closure] at hx
          refine Subgroup.closure_induction ?_ ⟨1, 0, by simp⟩ ?_ ?_ hx
          · rintro y (hy | hy)
            · exact ⟨⟨y, hy⟩, 0, by simp⟩
            · obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
              exact ⟨1, r, by simp⟩
          · rintro _ _ - - ⟨t₁, r₁, rfl⟩ ⟨t₂, r₂, rfl⟩
            refine ⟨t₁ * t₂, r₁ + r₂, ?_⟩
            rw [Subgroup.coe_mul, zpow_add]
            ac_rfl
          · rintro _ - ⟨t, r, rfl⟩
            refine ⟨t⁻¹, -r, ?_⟩
            rw [InvMemClass.coe_inv, zpow_neg, mul_inv_rev, mul_comm]
        · rintro ⟨t, r, rfl⟩
          exact T'.mul_mem ((le_sup_left : T ≤ T') t.2)
            ((le_sup_right : Subgroup.zpowers q ≤ T') (Subgroup.mem_zpowers_iff.mpr ⟨r, rfl⟩))
      have hwell : ∀ (t₁ t₂ : T) (r₁ r₂ : ℤ),
          (t₁ : Q) * q ^ r₁ = (t₂ : Q) * q ^ r₂ → g t₁ * z ^ r₁ = g t₂ * z ^ r₂ := by
        intro t₁ t₂ r₁ r₂ heq
        have hqr : q ^ (r₁ - r₂) ∈ T := by
          have heq' : q ^ (r₁ - r₂) = (t₁⁻¹ * t₂ : T) := by
            rw [zpow_sub, Subgroup.coe_mul, InvMemClass.coe_inv]
            calc
              q ^ r₁ * (q ^ r₂)⁻¹ = (t₁ : Q)⁻¹ * ((t₁ : Q) * q ^ r₁) * (q ^ r₂)⁻¹ := by group
              _ = (t₁ : Q)⁻¹ * ((t₂ : Q) * q ^ r₂) * (q ^ r₂)⁻¹ := by rw [heq]
              _ = (t₁ : Q)⁻¹ * (t₂ : Q) := by group
          rw [heq']
          exact (t₁⁻¹ * t₂).2
        have hqbar_pow : qbar ^ (r₁ - r₂) = 1 := by
          rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]
          exact hqr
        have hdvd : (m : ℤ) ∣ (r₁ - r₂) := orderOf_dvd_iff_zpow_eq_one.mpr hqbar_pow
        obtain ⟨k, hk⟩ := hdvd
        have hr1 : r₁ = r₂ + (m : ℤ) * k := by omega
        have ht2 : t₂ = t₁ * ⟨q ^ m, hqm_mem⟩ ^ k := by
          apply Subtype.ext
          rw [Subgroup.coe_mul, Subgroup.coe_zpow]
          calc
            (t₂ : Q) = ((t₂ : Q) * q ^ r₂) * (q ^ r₂)⁻¹ := by group
            _ = ((t₁ : Q) * q ^ r₁) * (q ^ r₂)⁻¹ := by rw [← heq]
            _ = (t₁ : Q) * (q ^ (r₂ + (m : ℤ) * k) * (q ^ r₂)⁻¹) := by rw [hr1]; group
            _ = (t₁ : Q) * (q ^ m) ^ k := by
              rw [zpow_add, zpow_mul, zpow_natCast]
              group
        rw [ht2, hr1, map_mul, map_zpow, zpow_add, zpow_mul, zpow_natCast, hzm]
        ac_rfl
      let g' : T' →* ℂˣ :=
        { toFun := fun x ↦ g (Classical.choose ((hmem_T' x.1).mp x.2)) *
            z ^ (Classical.choose (Classical.choose_spec ((hmem_T' x.1).mp x.2)))
          map_one' := by
            have hspec :=
              Classical.choose_spec (Classical.choose_spec ((hmem_T' (1 : T').1).mp (1 : T').2))
            have h0 := hwell _ 1 _ 0 (hspec.trans (by simp))
            simpa using h0
          map_mul' := fun a b ↦ by
            let ta := Classical.choose ((hmem_T' a.1).mp a.2)
            let ra := Classical.choose (Classical.choose_spec ((hmem_T' a.1).mp a.2))
            have ha : (ta : Q) * q ^ ra = a.1 :=
              Classical.choose_spec (Classical.choose_spec ((hmem_T' a.1).mp a.2))
            let tb := Classical.choose ((hmem_T' b.1).mp b.2)
            let rb := Classical.choose (Classical.choose_spec ((hmem_T' b.1).mp b.2))
            have hb : (tb : Q) * q ^ rb = b.1 :=
              Classical.choose_spec (Classical.choose_spec ((hmem_T' b.1).mp b.2))
            let tab := Classical.choose ((hmem_T' (a * b).1).mp (a * b).2)
            let rab := Classical.choose (Classical.choose_spec ((hmem_T' (a * b).1).mp (a * b).2))
            have hab : (tab : Q) * q ^ rab = (a * b).1 :=
              Classical.choose_spec (Classical.choose_spec ((hmem_T' (a * b).1).mp (a * b).2))
            have heq : (tab : Q) * q ^ rab = ((ta * tb : T) : Q) * q ^ (ra + rb) := by
              rw [hab, Subgroup.coe_mul, zpow_add, Subgroup.coe_mul]
              calc
                (a : Q) * (b : Q) = ((ta : Q) * q ^ ra) * ((tb : Q) * q ^ rb) := by rw [ha, hb]
                _ = (ta : Q) * (tb : Q) * (q ^ ra * q ^ rb) := by ac_rfl
            have hres := hwell tab (ta * tb) rab (ra + rb) heq
            calc
              g tab * z ^ rab = g (ta * tb) * z ^ (ra + rb) := hres
              _ = (g ta * z ^ ra) * (g tb * z ^ rb) := by
                rw [map_mul, zpow_add]
                ac_rfl }
      have hg'_ext : ∀ t : T, g' ⟨t, (le_sup_left : T ≤ T') t.2⟩ = g t := by
        intro t
        have hspec := Classical.choose_spec (Classical.choose_spec
          ((hmem_T' (⟨t, (le_sup_left : T ≤ T') t.2⟩ : T').1).mp ((le_sup_left : T ≤ T') t.2)))
        have hres := hwell _ t _ 0 (hspec.trans (by simp))
        dsimp only [g', MonoidHom.coe_mk, OneHom.coe_mk]
        simpa using hres
      -- Strict index drop: `Nat.card (Q ⧸ T') < Nat.card (Q ⧸ T)`.
      have hT_le_T' : T ≤ T' := le_sup_left
      have hT_ne_T' : T ≠ T' := by
        intro heq
        exact hq (heq ▸ (le_sup_right : Subgroup.zpowers q ≤ T') (Subgroup.mem_zpowers q))
      have hcard_lt : Nat.card (Q ⧸ T') < Nat.card (Q ⧸ T) := by
        have h1 : Nat.card T * Nat.card (Q ⧸ T) = Nat.card Q := by
          rw [← Subgroup.index_eq_card]
          exact T.card_mul_index
        have h2 : Nat.card T' * Nat.card (Q ⧸ T') = Nat.card Q := by
          rw [← Subgroup.index_eq_card]
          exact T'.card_mul_index
        have hT_lt_T' : Nat.card T < Nat.card T' :=
          Subgroup.card_lt_of_lt (lt_of_le_of_ne hT_le_T' hT_ne_T')
        have hpos1 : 0 < Nat.card (Q ⧸ T') := Nat.card_pos
        nlinarith
      obtain ⟨F, hF⟩ := ih (Nat.card (Q ⧸ T')) (hn ▸ hcard_lt) T' g' rfl
      exact ⟨F, fun t ↦ (hF ⟨t, (le_sup_left : T ≤ T') t.2⟩).trans (hg'_ext t)⟩

/-- **Lemma 2.3 (extension part)** of `arXiv:2203.12704`: if $K \trianglelefteq G$ satisfies
$K \cap G' = 1$, then every linear character $\varphi : K \to^* \mathbb{C}^\times$ extends to a
linear character $\tilde{\varphi} : G \to^* \mathbb{C}^\times$. -/
theorem exists_linearChar_extension_of_disjoint_commutator {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (hdisj : K ⊓ commutator G = ⊥) (φ : K →* ℂˣ) :
    ∃ φExt : G →* ℂˣ, ∀ x : K, φExt x = φ x := by
  classical
  let L : Subgroup G := K ⊔ commutator G
  have hmem_L : ∀ g : G, g ∈ L ↔ ∃ (x : K) (c : commutator G), (x : G) * (c : G) = g := by
    intro g
    constructor
    · intro hg
      change g ∈ K ⊔ commutator G at hg
      rw [Subgroup.sup_eq_closure] at hg
      refine Subgroup.closure_induction ?_ ⟨1, 1, by simp⟩ ?_ ?_ hg
      · rintro y (hy | hy)
        · exact ⟨⟨y, hy⟩, 1, by simp⟩
        · exact ⟨1, ⟨y, hy⟩, by simp⟩
      · rintro _ _ - - ⟨x₁, c₁, rfl⟩ ⟨x₂, c₂, rfl⟩
        have hconj_mem : (x₂ : G)⁻¹ * (c₁ : G) * (x₂ : G) ∈ commutator G := by
          have hnorm : (commutator G).Normal := inferInstance
          simpa [mul_assoc] using hnorm.conj_mem (c₁ : G) c₁.2 (x₂ : G)⁻¹
        refine ⟨x₁ * x₂, ⟨(x₂ : G)⁻¹ * (c₁ : G) * (x₂ : G), hconj_mem⟩ * c₂, ?_⟩
        rw [Subgroup.coe_mul, Subgroup.coe_mul]
        dsimp
        group
      · rintro _ - ⟨x, c, rfl⟩
        have hconj_mem : (x : G) * (c : G)⁻¹ * (x : G)⁻¹ ∈ commutator G := by
          have hnorm : (commutator G).Normal := inferInstance
          simpa [mul_assoc] using hnorm.conj_mem (c : G)⁻¹ ((commutator G).inv_mem c.2) (x : G)
        refine ⟨x⁻¹, ⟨(x : G) * (c : G)⁻¹ * (x : G)⁻¹, hconj_mem⟩, ?_⟩
        rw [InvMemClass.coe_inv]
        dsimp
        group
    · rintro ⟨x, c, rfl⟩
      exact L.mul_mem ((le_sup_left : K ≤ L) x.2) ((le_sup_right : commutator G ≤ L) c.2)
  have huniq : ∀ (x₁ x₂ : K) (c₁ c₂ : commutator G),
      (x₁ : G) * (c₁ : G) = (x₂ : G) * (c₂ : G) → x₁ = x₂ := by
    intro x₁ x₂ c₁ c₂ heq
    have hmem_both : (x₂⁻¹ * x₁ : K).1 ∈ K ⊓ commutator G := by
      refine ⟨(x₂⁻¹ * x₁).2, ?_⟩
      have hcomm_eq : (x₂⁻¹ * x₁ : K).1 = (c₂ * c₁⁻¹ : commutator G).1 := by
        rw [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_mul, InvMemClass.coe_inv]
        calc
          (x₂ : G)⁻¹ * (x₁ : G) = (x₂ : G)⁻¹ * ((x₁ : G) * (c₁ : G)) * (c₁ : G)⁻¹ := by group
          _ = (x₂ : G)⁻¹ * ((x₂ : G) * (c₂ : G)) * (c₁ : G)⁻¹ := by rw [heq]
          _ = (c₂ : G) * (c₁ : G)⁻¹ := by group
      rw [hcomm_eq]
      exact (c₂ * c₁⁻¹).2
    rw [hdisj, Subgroup.mem_bot] at hmem_both
    have hmul1 : x₂⁻¹ * x₁ = 1 := Subtype.ext hmem_both
    exact (inv_mul_eq_one.mp hmul1).symm
  -- Build a homomorphism `ψ : L →* ℂˣ` sending `x * c` to `φ x`.
  let ψ : L →* ℂˣ :=
    { toFun := fun u ↦ φ (Classical.choose ((hmem_L u.1).mp u.2))
      map_one' := by
        have hspec :=
          Classical.choose_spec (Classical.choose_spec ((hmem_L (1 : L).1).mp (1 : L).2))
        have hx1 : Classical.choose ((hmem_L (1 : L).1).mp (1 : L).2) = 1 :=
          huniq _ 1 _ 1 (hspec.trans (by simp))
        rw [hx1, map_one]
      map_mul' := fun a b ↦ by
        let xa := Classical.choose ((hmem_L a.1).mp a.2)
        let ca := Classical.choose (Classical.choose_spec ((hmem_L a.1).mp a.2))
        have ha : (xa : G) * (ca : G) = a.1 :=
          Classical.choose_spec (Classical.choose_spec ((hmem_L a.1).mp a.2))
        let xb := Classical.choose ((hmem_L b.1).mp b.2)
        let cb := Classical.choose (Classical.choose_spec ((hmem_L b.1).mp b.2))
        have hb : (xb : G) * (cb : G) = b.1 :=
          Classical.choose_spec (Classical.choose_spec ((hmem_L b.1).mp b.2))
        let xab := Classical.choose ((hmem_L (a * b).1).mp (a * b).2)
        let cab := Classical.choose (Classical.choose_spec ((hmem_L (a * b).1).mp (a * b).2))
        have hab : (xab : G) * (cab : G) = (a * b).1 :=
          Classical.choose_spec (Classical.choose_spec ((hmem_L (a * b).1).mp (a * b).2))
        have hconj_mem : (xb : G)⁻¹ * (ca : G) * (xb : G) ∈ commutator G := by
          have hnorm : (commutator G).Normal := inferInstance
          simpa [mul_assoc] using hnorm.conj_mem (ca : G) ca.2 (xb : G)⁻¹
        let c' : commutator G := ⟨(xb : G)⁻¹ * (ca : G) * (xb : G), hconj_mem⟩
        have heq :
            (xab : G) * (cab : G) = ((xa * xb : K) : G) * ((c' * cb : commutator G) : G) := by
          rw [hab, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul]
          dsimp [c']
          calc
            (a : G) * (b : G) = ((xa : G) * (ca : G)) * ((xb : G) * (cb : G)) := by rw [ha, hb]
            _ = (xa : G) * (xb : G) * ((xb : G)⁻¹ * (ca : G) * (xb : G) * (cb : G)) := by group
        have hxab : xab = xa * xb := huniq xab (xa * xb) cab (c' * cb) heq
        change φ xab = φ xa * φ xb
        rw [hxab, map_mul] }
  have hψ_K : ∀ x : K, ψ ⟨x, (le_sup_left : K ≤ L) x.2⟩ = φ x := by
    intro x
    have hspec := Classical.choose_spec (Classical.choose_spec
      ((hmem_L (⟨x, (le_sup_left : K ≤ L) x.2⟩ : L).1).mp ((le_sup_left : K ≤ L) x.2)))
    have hx : Classical.choose ((hmem_L (⟨x, (le_sup_left : K ≤ L) x.2⟩ : L).1).mp
        ((le_sup_left : K ≤ L) x.2)) = x :=
      huniq _ x _ 1 (hspec.trans (by simp))
    change φ _ = φ x
    rw [hx]
  have hψ_comm : ∀ c : commutator G, ψ ⟨c, (le_sup_right : commutator G ≤ L) c.2⟩ = 1 := by
    intro c
    have hspec := Classical.choose_spec (Classical.choose_spec
      ((hmem_L (⟨c, (le_sup_right : commutator G ≤ L) c.2⟩ : L).1).mp
        ((le_sup_right : commutator G ≤ L) c.2)))
    have hx : Classical.choose ((hmem_L (⟨c, (le_sup_right : commutator G ≤ L) c.2⟩ : L).1).mp
        ((le_sup_right : commutator G ≤ L) c.2)) = 1 :=
      huniq _ 1 _ c (hspec.trans (by simp))
    change φ _ = 1
    rw [hx, map_one]
  -- Descend `ψ` to the image `S` of `L` in the finite abelian group `Group.Abelianization G`.
  let π : G →* Group.Abelianization G := Group.Abelianization.of
  let S : Subgroup (Group.Abelianization G) := L.map π
  let fS : S →* ℂˣ :=
    { toFun := fun s ↦ ψ ⟨Classical.choose (Subgroup.mem_map.mp s.2),
        (Classical.choose_spec (Subgroup.mem_map.mp s.2)).1⟩
      map_one' := by
        have hspec := (Classical.choose_spec (Subgroup.mem_map.mp (1 : S).2)).2
        have hcomm : Classical.choose (Subgroup.mem_map.mp (1 : S).2) ∈ commutator G :=
          (QuotientGroup.eq_one_iff _).mp hspec
        exact hψ_comm ⟨_, hcomm⟩
      map_mul' := fun a b ↦ by
        let la := Classical.choose (Subgroup.mem_map.mp a.2)
        have hla_L : la ∈ L := (Classical.choose_spec (Subgroup.mem_map.mp a.2)).1
        have hla_π : π la = a.1 := (Classical.choose_spec (Subgroup.mem_map.mp a.2)).2
        let lb := Classical.choose (Subgroup.mem_map.mp b.2)
        have hlb_L : lb ∈ L := (Classical.choose_spec (Subgroup.mem_map.mp b.2)).1
        have hlb_π : π lb = b.1 := (Classical.choose_spec (Subgroup.mem_map.mp b.2)).2
        let lab := Classical.choose (Subgroup.mem_map.mp (a * b).2)
        have hlab_L : lab ∈ L := (Classical.choose_spec (Subgroup.mem_map.mp (a * b).2)).1
        have hlab_π : π lab = (a * b).1 :=
          (Classical.choose_spec (Subgroup.mem_map.mp (a * b).2)).2
        have hdiff_comm : lab * (la * lb)⁻¹ ∈ commutator G := by
          rw [← QuotientGroup.eq_one_iff]
          change π (lab * (la * lb)⁻¹) = 1
          rw [map_mul, map_inv, map_mul, hlab_π, hla_π, hlb_π, Subgroup.coe_mul]
          exact mul_inv_cancel _
        let uab : L := ⟨lab, hlab_L⟩
        let uab' : L := ⟨la, hla_L⟩ * ⟨lb, hlb_L⟩
        let cdiff : commutator G := ⟨lab * (la * lb)⁻¹, hdiff_comm⟩
        have hrel : uab = ⟨cdiff, (le_sup_right : commutator G ≤ L) cdiff.2⟩ * uab' := by
          apply Subtype.ext
          dsimp [uab, uab', cdiff]
          exact (inv_mul_cancel_right lab (la * lb)).symm
        change ψ uab = ψ ⟨la, hla_L⟩ * ψ ⟨lb, hlb_L⟩
        rw [hrel, map_mul, hψ_comm cdiff, one_mul, map_mul] }
  let _ : Finite (Group.Abelianization G) := Quotient.finite _
  obtain ⟨F, hF⟩ := exists_mulHom_units_extension_of_commGroup S fS
  refine ⟨F.comp π, fun x ↦ ?_⟩
  have hxS : π x ∈ S := Subgroup.mem_map.mpr ⟨x, (le_sup_left : K ≤ L) x.2, rfl⟩
  have hspec := Classical.choose_spec (Subgroup.mem_map.mp hxS)
  have hdiff_comm : Classical.choose (Subgroup.mem_map.mp hxS) * (x : G)⁻¹ ∈ commutator G := by
    rw [← QuotientGroup.eq_one_iff]
    change π (Classical.choose (Subgroup.mem_map.mp hxS) * (x : G)⁻¹) = 1
    rw [map_mul, map_inv, hspec.2]
    exact mul_inv_cancel _
  let cdiffx : commutator G := ⟨Classical.choose (Subgroup.mem_map.mp hxS) * (x : G)⁻¹, hdiff_comm⟩
  have hrel : (⟨Classical.choose (Subgroup.mem_map.mp hxS), hspec.1⟩ : L) =
      ⟨cdiffx, (le_sup_right : commutator G ≤ L) cdiffx.2⟩ * ⟨x, (le_sup_left : K ≤ L) x.2⟩ := by
    apply Subtype.ext
    dsimp [cdiffx]
    exact (inv_mul_cancel_right _ (x : G)).symm
  calc
    (F.comp π) x = F (⟨π x, hxS⟩ : S) := rfl
    _ = fS ⟨π x, hxS⟩ := hF ⟨π x, hxS⟩
    _ = ψ ⟨Classical.choose (Subgroup.mem_map.mp hxS), hspec.1⟩ := rfl
    _ = ψ ⟨cdiffx, (le_sup_right : commutator G ≤ L) cdiffx.2⟩ *
        ψ ⟨x, (le_sup_left : K ≤ L) x.2⟩ := by
      rw [hrel, map_mul]
    _ = φ x := by rw [hψ_comm cdiffx, one_mul, hψ_K]

/-- Multiplying a complex representation by a linear character
$\tilde{\varphi} : G \to^* \mathbb{C}^\times$ preserves irreducibility, character degree, and
yields the product character. -/
theorem mul_linearChar_mem_irreducibleCharacters {G : Type*} [Group G]
    (φExt : G →* ℂˣ) {ψ : G → ℂ} (hψ : ψ ∈ TauCeti.irreducibleCharacters ℂ G) :
    (fun g ↦ ψ g * (φExt g : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ G := by
  rcases TauCeti.mem_irreducibleCharacters_iff.mp hψ with ⟨n, ρ, hirr, rfl⟩
  let ρ' : Representation ℂ G (Fin n → ℂ) :=
    { toFun := fun g ↦ (φExt g : ℂ) • ρ g
      map_one' := by simp
      map_mul' := fun g h ↦ by
        ext v i
        simp [map_mul, mul_left_comm, mul_assoc] }
  have hirr' : ρ'.IsIrreducible :=
    isIrreducible_of_same_subrepresentation hirr fun W ↦
      ⟨{ toSubmodule := W.toSubmodule
         apply_mem_toSubmodule := fun g v hv ↦ by
           have hmem := W.apply_mem_toSubmodule g hv
           have hsmul : ((φExt g : ℂ)⁻¹) • (ρ' g v) ∈ W.toSubmodule :=
             W.toSubmodule.smul_mem _ hmem
           simpa [ρ', smul_smul, inv_mul_cancel₀ (Units.ne_zero _)] using hsmul }, rfl⟩
  refine TauCeti.mem_irreducibleCharacters_iff.mpr ⟨n, ρ', hirr', ?_⟩
  ext g
  simp [ρ', Representation.character, mul_comm]

/-- **Lemma 2.3 (bijection part)** of `arXiv:2203.12704`: if $K \trianglelefteq G$ satisfies
$K \cap G' = 1$ and $\varphi \in \mathrm{Irr}(K)$ extends to
$\tilde{\varphi} : G \to^* \mathbb{C}^\times$, then
$\chi \mapsto \mathrm{inf}_{G/K}^G(\chi)\,\tilde{\varphi}$ is a degree-preserving bijection from
$\mathrm{Irr}(G / K)$ onto
$\{\psi \in \mathrm{Irr}(G) \mid \forall x \in K,\, \psi(x) = \psi(1)\varphi(x)\}$. -/
theorem mul_linearChar_bij_lyingOver {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (φ : K → ℂ)
    (φExt : G →* ℂˣ) (hφExt : ∀ x : K, (φExt x : ℂ) = φ x) :
    Set.BijOn (fun χ g ↦ inflateChar K χ g * (φExt g : ℂ))
      (irrSet (G ⧸ K) : Set ((G ⧸ K) → ℂ))
      {ψ ∈ (irrSet G : Set (G → ℂ)) | ∀ x : K, ψ x = (charDeg ψ : ℂ) * φ x} := by
  refine ⟨?_, ?_, ?_⟩
  · intro χ hχ
    have hχ_irr := mem_irrSet_iff.mp hχ
    have hinf_irr := inflateChar_mem_irreducibleCharacters K hχ_irr
    have hprod_irr := mul_linearChar_mem_irreducibleCharacters φExt hinf_irr
    refine ⟨mem_irrSet_iff.mpr hprod_irr, fun x ↦ ?_⟩
    have hdeg_eq : (charDeg (fun g ↦ inflateChar K χ g * (φExt g : ℂ)) : ℂ) = (charDeg χ : ℂ) := by
      rw [natCast_charDeg hprod_irr, natCast_charDeg hχ_irr]
      simp [inflateChar, QuotientGroup.mk_one]
    dsimp only
    rw [hdeg_eq, hφExt x]
    simp only [inflateChar, (QuotientGroup.eq_one_iff (x : G)).mpr x.2]
    rw [natCast_charDeg hχ_irr]
  · intro χ₁ _ χ₂ _ heq
    apply inflateChar_injective K
    ext g
    have hg := congrFun heq g
    exact mul_right_cancel₀ (Units.ne_zero (φExt g)) hg
  · rintro ψ ⟨hψ, hlie⟩
    have hψ_irr := mem_irrSet_iff.mp hψ
    let φInv : G →* ℂˣ :=
      { toFun := fun g ↦ (φExt g)⁻¹
        map_one' := by simp
        map_mul' := fun g h ↦ by simp [mul_comm] }
    have htwist_irr : (fun g ↦ ψ g * (φInv g : ℂ)) ∈ TauCeti.irreducibleCharacters ℂ G :=
      mul_linearChar_mem_irreducibleCharacters φInv hψ_irr
    have hdeg_twist : (charDeg (fun g ↦ ψ g * (φInv g : ℂ)) : ℂ) = (charDeg ψ : ℂ) := by
      rw [natCast_charDeg htwist_irr, natCast_charDeg hψ_irr]
      simp [φInv]
    have hker : ∀ x ∈ K, (fun g ↦ ψ g * (φInv g : ℂ)) x =
        (charDeg (fun g ↦ ψ g * (φInv g : ℂ)) : ℂ) := by
      intro x hx
      rw [hdeg_twist]
      have hx' := hlie ⟨x, hx⟩
      have hφx : (φExt x : ℂ) = φ ⟨x, hx⟩ := hφExt ⟨x, hx⟩
      dsimp only [φInv, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hx', ← hφx, Units.val_inv_eq_inv_val, mul_assoc,
        mul_inv_cancel₀ (Units.ne_zero (φExt x)), mul_one]
    obtain ⟨χ, hχ_irr, hχ_eq⟩ := (mem_range_inflateChar_iff K htwist_irr).mpr hker
    refine ⟨χ, mem_irrSet_iff.mpr hχ_irr, ?_⟩
    ext g
    have hg := congrFun hχ_eq g
    dsimp only [φInv, MonoidHom.coe_mk, OneHom.coe_mk] at hg
    dsimp only
    rw [hg, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **Lemma 2.4** of `arXiv:2203.12704`: let $k \le \mathbb{C}$ be a subfield, $G$ a finite
group of odd order, $p$ a prime, and $K$ a minimal normal subgroup of $G$ such that $G' \cap K = 1$.
If $\mathrm{acd}_{k,p'}(G) \le 3$, then $\mathrm{acd}_{k,p'}(G / K) \le \mathrm{acd}_{k,p'}(G)$. -/
theorem acdSubfieldPPrime_quotient_le_of_isAtom_disjoint_commutator {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (k : Subfield ℂ) {p : ℕ} (hp : p.Prime)
    (K : Subgroup G) [K.Normal] (hK_ne : K ≠ ⊥)
    (hK_min : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hdisj : commutator G ⊓ K = ⊥)
    (havg : acdSubfieldPPrime k p G ≤ 3) :
    acdSubfieldPPrime k p (G ⧸ K) ≤ acdSubfieldPPrime k p G := by
  classical
  have hdisj' : K ⊓ commutator G = ⊥ := by rwa [inf_comm] at hdisj
  -- Since `K` is normal and `K ⊓ commutator G = ⊥`, `K` is central and cyclic of prime order `q`.
  have hK_central : ∀ x ∈ K, ∀ g : G, x * g = g * x := by
    intro x hx g
    have hcomm : x * g * x⁻¹ * g⁻¹ ∈ K ⊓ commutator G := by
      refine ⟨?_, ?_⟩
      · have hnorm : K.Normal := inferInstance
        have h1 : g * x⁻¹ * g⁻¹ ∈ K := hnorm.conj_mem x⁻¹ (K.inv_mem hx) g
        simpa [mul_assoc] using K.mul_mem hx h1
      · exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g)
    rw [hdisj', Subgroup.mem_bot] at hcomm
    calc
      x * g = (x * g * x⁻¹ * g⁻¹) * (g * x) := by group
      _ = g * x := by rw [hcomm, one_mul]
  have hK_nt : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK_ne
  obtain ⟨x₀, hx₀_ne⟩ := exists_ne (1 : K)
  let q := orderOf x₀
  have hq_pos : 0 < q := orderOf_pos x₀
  have hq_ge2 : 2 ≤ q := by
    have h1 : q ≠ 0 := hq_pos.ne'
    have h2 : q ≠ 1 := orderOf_eq_one_iff.not.mpr hx₀_ne
    omega
  have hq_prime : q.Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨hq_ge2, ?_⟩
    intro d hd_lt hd_dvd
    by_contra hd_ne1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
    have hord_pow : orderOf (x₀ ^ d) = q / d := orderOf_pow_of_dvd hd_pos.ne' hd_dvd
    let M : Subgroup G := (Subgroup.zpowers (x₀ ^ d)).map K.subtype
    have hM_norm : M.Normal :=
      { conj_mem := fun m hm g ↦ by
          rcases Subgroup.mem_map.mp hm with ⟨y, hy, rfl⟩
          have heq : g * (y : G) * g⁻¹ = (y : G) := by
            rw [← hK_central (y : G) y.2 g]
            group
          change g * (y : G) * g⁻¹ ∈ M
          rw [heq]
          exact Subgroup.mem_map.mpr ⟨y, hy, rfl⟩ }
    have hM_le : M ≤ K := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    rcases hK_min M hM_norm hM_le with hbot | htop
    · have hmemM : ((x₀ ^ d : K) : G) ∈ M :=
        Subgroup.mem_map.mpr ⟨x₀ ^ d, Subgroup.mem_zpowers _, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmemM
      have hpow1 : x₀ ^ d = 1 := Subtype.ext hmemM
      exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt (orderOf_dvd_of_pow_eq_one hpow1)
    · have hx₀M : (x₀ : G) ∈ M := by
        rw [htop]
        exact x₀.2
      rcases Subgroup.mem_map.mp hx₀M with ⟨y, hy, hy_eq⟩
      have hx₀_eq : x₀ = y := Subtype.ext hy_eq.symm
      rw [hx₀_eq] at hx₀_ne
      have hdvd_ord : orderOf y ∣ orderOf (x₀ ^ d) := orderOf_dvd_of_mem_zpowers hy
      rw [← hx₀_eq, hord_pow] at hdvd_ord
      have hq_le : q ≤ q / d := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hq_pos hd_dvd)
        hd_pos) hdvd_ord
      have hlt' : q / d < q := Nat.div_lt_self hq_pos (by omega)
      omega
  have hK_zpow : Subgroup.zpowers x₀ = ⊤ := by
    let M : Subgroup G := (Subgroup.zpowers x₀).map K.subtype
    have hM_norm : M.Normal :=
      { conj_mem := fun m hm g ↦ by
          rcases Subgroup.mem_map.mp hm with ⟨y, hy, rfl⟩
          have heq : g * (y : G) * g⁻¹ = (y : G) := by
            rw [← hK_central (y : G) y.2 g]
            group
          change g * (y : G) * g⁻¹ ∈ M
          rw [heq]
          exact Subgroup.mem_map.mpr ⟨y, hy, rfl⟩ }
    have hM_le : M ≤ K := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    rcases hK_min M hM_norm hM_le with hbot | htop
    · have hmemM : (x₀ : G) ∈ M := Subgroup.mem_map.mpr ⟨x₀, Subgroup.mem_zpowers _, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmemM
      exact absurd (Subtype.ext hmemM) hx₀_ne
    · rw [eq_top_iff]
      intro y _
      have hyM : (y : G) ∈ M := by
        rw [htop]
        exact y.2
      rcases Subgroup.mem_map.mp hyM with ⟨z, hz, hz_eq⟩
      exact Subtype.ext hz_eq.symm ▸ hz
  -- Every character in `irrSet G` lies over a unique `φ ∈ irrSet K` (since `K` is central).
  have hex_lying : ∀ ψ ∈ irrSet G, ∃! φ ∈ irrSet K, ∀ x : K, ψ x = (charDeg ψ : ℂ) * φ x := by
    intro ψ hψ
    have hψ_irr := mem_irrSet_iff.mp hψ
    rcases TauCeti.mem_irreducibleCharacters_iff.mp hψ_irr with ⟨n, ρ, hirr, rfl⟩
    have hdeg_eq : (charDeg ρ.character : ℂ) = n := by
      rw [natCast_charDeg (TauCeti.mem_irreducibleCharacters_iff.mpr ⟨n, ρ, hirr, rfl⟩),
        Representation.char_one, Module.finrank_fin_fun]
    -- Since `K ≤ center G`, `ρ x₀` commutes with `ρ g` for all `g : G`; by Schur's lemma it is
    -- a scalar.
    have hcomm_x₀ : ∀ g : G, ρ g * ρ x₀ = ρ x₀ * ρ g := fun g ↦ by
      rw [← map_mul, ← map_mul, hK_central x₀.1 x₀.2 g]
    have hn_pos : 0 < n := by
      have hp := Representation.IsIrreducible.finrank_pos hirr
      simpa using hp
    have h_exists_eigen : ∃ μ : ℂ, ∃ v : Fin n → ℂ, v ≠ 0 ∧ ρ x₀ v = μ • v := by
      have : Nonempty (Fin n) := ⟨Fin.mk 0 hn_pos⟩
      obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue (ρ x₀)
      obtain ⟨v₀, hv₀_eig⟩ := hμ_eig.exists_hasEigenvector
      exact ⟨μ, v₀, hv₀_eig.2, hv₀_eig.apply_eq_smul⟩
    obtain ⟨μ, v₀, hv₀_ne, hv₀_eig⟩ := h_exists_eigen
    let eigSpace : Submodule ℂ (Fin n → ℂ) :=
      { carrier := {v | ρ x₀ v = μ • v}
        add_mem' := fun {a b} ha hb ↦ by
          change ρ x₀ (a + b) = μ • (a + b)
          rw [map_add, ha, hb, smul_add]
        zero_mem' := by simp
        smul_mem' := fun c {a} ha ↦ by
          change ρ x₀ (c • a) = μ • (c • a)
          rw [map_smul, ha, smul_comm] }
    let heig_sub : Subrepresentation ρ :=
      { toSubmodule := eigSpace
        apply_mem_toSubmodule := fun g v hv ↦ by
          change ρ x₀ (ρ g v) = μ • (ρ g v)
          have h1 : ρ x₀ (ρ g v) = (ρ x₀ * ρ g) v := rfl
          have h2 : (ρ g * ρ x₀) v = ρ g (ρ x₀ v) := rfl
          rw [h1, ← hcomm_x₀ g, h2, hv, map_smul] }
    have heig_top : eigSpace = ⊤ := by
      rcases hirr.eq_bot_or_eq_top heig_sub with hbot | htop
      · exfalso
        have hv₀_mem : v₀ ∈ heig_sub.toSubmodule := hv₀_eig
        rw [hbot] at hv₀_mem
        exact hv₀_ne hv₀_mem
      · exact Subrepresentation.ext_iff.mp htop
    have hρ_x₀ : ρ x₀ = μ • 1 := by
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      have hv : v ∈ eigSpace := by
        rw [heig_top]
        trivial
      have hv_eq : ρ x₀ v = μ • v := hv
      simpa using congrFun hv_eq i
    have hμ_pow : μ ^ q = 1 := by
      have h1 : (ρ x₀) ^ q = 1 := by
        rw [← map_pow]
        change ρ ((x₀ ^ orderOf x₀ : K) : G) = 1
        rw [pow_orderOf_eq_one, Subgroup.coe_one, map_one]
      rw [hρ_x₀, smul_pow, one_pow] at h1
      simpa using congrFun (LinearMap.congr_fun h1 (fun _ ↦ 1)) (Fin.mk 0 hn_pos)
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hq_prime.ne_zero] at hμ_pow
      exact zero_ne_one hμ_pow
    let uμ : ℂˣ := Units.mk0 μ hμ_ne
    have huμ_pow : uμ ^ q = 1 := Units.ext (by simpa [uμ] using hμ_pow)
    have hex_pow : ∀ x : K, ∃ m : ℕ, x₀ ^ m = x := by
      intro x
      have hx_zpow : x ∈ Subgroup.zpowers x₀ := by
        rw [hK_zpow]
        trivial
      obtain ⟨z, rfl⟩ := hx_zpow
      dsimp only
      have hpos_ord : (0 : ℤ) < (orderOf x₀ : ℤ) := Nat.cast_pos.mpr (orderOf_pos x₀)
      refine ⟨(z % (orderOf x₀ : ℤ)).toNat, ?_⟩
      have hnonneg : 0 ≤ z % (orderOf x₀ : ℤ) := Int.emod_nonneg z (by omega)
      have hz_eq : x₀ ^ z =
          x₀ ^ (z % (orderOf x₀ : ℤ) + (orderOf x₀ : ℤ) * (z / (orderOf x₀ : ℤ))) := by
        rw [Int.emod_add_mul_ediv]
      rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one,
        ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
    have huμ_pow_eq : ∀ m₁ m₂ : ℕ, x₀ ^ m₁ = x₀ ^ m₂ → uμ ^ m₁ = uμ ^ m₂ := by
      intro m₁ m₂ hm
      rw [pow_eq_pow_iff_modEq] at hm
      rw [pow_eq_pow_iff_modEq]
      have hord_dvd : orderOf uμ ∣ orderOf x₀ := orderOf_dvd_of_pow_eq_one huμ_pow
      exact hm.of_dvd hord_dvd
    let φ₀ : K →* ℂˣ :=
      { toFun := fun x ↦ uμ ^ Classical.choose (hex_pow x)
        map_one' := huμ_pow_eq _ 0
          ((Classical.choose_spec (hex_pow 1)).trans (pow_zero x₀).symm)
        map_mul' := fun a b ↦ by
          rw [← pow_add]
          apply huμ_pow_eq
          rw [pow_add, Classical.choose_spec (hex_pow a),
            Classical.choose_spec (hex_pow b), Classical.choose_spec (hex_pow (a * b))] }
    let φ : K → ℂ := fun x ↦ (φ₀ x : ℂ)
    have hφ_irr : φ ∈ irrSet K := by
      rw [mem_irrSet_iff]
      have hchar : (Representation.ofLinearCharacter φ₀).character = φ :=
        funext fun x ↦ Representation.char_ofLinearCharacter φ₀ x
      exact hchar ▸ TauCeti.character_mem_irreducibleCharacters _
    have hφ_x₀ : φ x₀ = μ := by
      have hm1 := huμ_pow_eq _ 1 ((Classical.choose_spec (hex_pow x₀)).trans (pow_one x₀).symm)
      change ((uμ ^ Classical.choose (hex_pow x₀) : ℂˣ) : ℂ) = μ
      rw [Units.val_pow_eq_pow_val]
      simpa [uμ] using congrArg Units.val hm1
    have hlie : ∀ x : K, ρ.character x = (charDeg ρ.character : ℂ) * φ x := by
      intro x
      obtain ⟨m, rfl⟩ := hex_pow x
      have hρ_m : ρ ((x₀ ^ m : K) : G) = (μ ^ m) • 1 := by
        rw [Subgroup.coe_pow, map_pow, hρ_x₀, smul_pow, one_pow]
      have hφ_m : φ (x₀ ^ m) = μ ^ m := by
        change ((φ₀ (x₀ ^ m) : ℂˣ) : ℂ) = μ ^ m
        rw [map_pow, Units.val_pow_eq_pow_val]
        exact congrArg (· ^ m) hφ_x₀
      rw [hdeg_eq, hφ_m, Representation.character, hρ_m, map_smul, LinearMap.trace_one,
        Module.finrank_fin_fun, smul_eq_mul, mul_comm]
    refine ⟨φ, ⟨hφ_irr, hlie⟩, ?_⟩
    rintro φ' ⟨-, hlie'⟩
    ext x
    have h1 := hlie x
    have h2 := hlie' x
    have hdeg_ne : (charDeg ρ.character : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (charDeg_pos hψ_irr).ne'
    exact mul_left_cancel₀ hdeg_ne (h2.symm.trans h1)
  -- Partition `irrSubfieldPPrime k p G` by the unique `φ ∈ irrSet K` that each character lies over.
  let lieSet (φ : K → ℂ) : Finset (G → ℂ) :=
    (irrSubfieldPPrime k p G).filter fun ψ ↦ ∀ x : K, ψ x = (charDeg ψ : ℂ) * φ x
  -- Whenever `lieSet φ` contains a linear character `ψ₀`, `ψ₀` is a `k`-valued extension of `φ`
  -- to `G`, so `lieSet φ` is in degree-preserving bijection with `irrSubfieldPPrime k p (G ⧸ K)`.
  have hfiber_linear : ∀ φ ∈ irrSet K, (∃ ψ₀ ∈ lieSet φ, charDeg ψ₀ = 1) →
      (lieSet φ).card = (irrSubfieldPPrime k p (G ⧸ K)).card ∧
        ∑ ψ ∈ lieSet φ, (charDeg ψ : ℝ) =
          ∑ χ ∈ irrSubfieldPPrime k p (G ⧸ K), (charDeg χ : ℝ) := by
    rintro φ _ ⟨ψ₀, hψ₀_mem, hψ₀_deg1⟩
    rw [Finset.mem_filter, mem_irrSubfieldPPrime_iff] at hψ₀_mem
    obtain ⟨⟨hψ₀_irr, hψ₀_k, -⟩, hψ₀_lie⟩ := hψ₀_mem
    obtain ⟨φExt, hφExt⟩ := (charDeg_eq_one_iff_exists_mulHom hψ₀_irr).mp hψ₀_deg1
    have hφExt_K : ∀ x : K, (φExt x : ℂ) = φ x := fun x ↦ by
      have hx := hψ₀_lie x
      rw [hφExt x, hψ₀_deg1, Nat.cast_one, one_mul] at hx
      exact hx
    have hφExt_k : ∀ g : G, (φExt g : ℂ) ∈ k := fun g ↦ hφExt g ▸ hψ₀_k g
    have hbij := mul_linearChar_bij_lyingOver K φ φExt hφExt_K
    let f : ((G ⧸ K) → ℂ) → (G → ℂ) := fun χ g ↦ inflateChar K χ g * (φExt g : ℂ)
    have hf_maps : ∀ χ ∈ irrSubfieldPPrime k p (G ⧸ K), f χ ∈ lieSet φ := by
      intro χ hχ
      rw [mem_irrSubfieldPPrime_iff] at hχ
      obtain ⟨hmem_set, hlie⟩ := hbij.mapsTo (mem_irrSet_iff.mpr hχ.1)
      have hdeg_eq : charDeg (f χ) = charDeg χ := by
        have hc1 := natCast_charDeg (mem_irrSet_iff.mp hmem_set)
        have hc2 := natCast_charDeg hχ.1
        have hc : (charDeg (f χ) : ℂ) = (charDeg χ : ℂ) := by
          rw [hc1, hc2]
          simp [inflateChar, QuotientGroup.mk_one]
        exact Nat.cast_injective hc
      rw [Finset.mem_filter, mem_irrSubfieldPPrime_iff]
      refine ⟨⟨mem_irrSet_iff.mp hmem_set, fun g ↦ k.mul_mem (hχ.2.1 _) (hφExt_k g),
        hdeg_eq ▸ hχ.2.2⟩, hlie⟩
    have hf_inj : Set.InjOn f (irrSubfieldPPrime k p (G ⧸ K) : Set ((G ⧸ K) → ℂ)) :=
      fun χ₁ h₁ χ₂ h₂ heq ↦ hbij.injOn
        (mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp h₁).1)
        (mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp h₂).1) heq
    have hf_surj : Set.SurjOn f (irrSubfieldPPrime k p (G ⧸ K) : Set ((G ⧸ K) → ℂ))
        (lieSet φ : Set (G → ℂ)) := by
      intro ψ hψ
      rw [Finset.mem_coe, Finset.mem_filter, mem_irrSubfieldPPrime_iff] at hψ
      obtain ⟨⟨hψ_irr, hψ_k, hψ_p⟩, hψ_lie⟩ := hψ
      obtain ⟨χ, hχ_set, rfl⟩ := hbij.surjOn ⟨mem_irrSet_iff.mpr hψ_irr, hψ_lie⟩
      have hdeg_eq : charDeg (f χ) = charDeg χ := by
        have hc1 := natCast_charDeg hψ_irr
        have hc2 := natCast_charDeg (mem_irrSet_iff.mp hχ_set)
        have hc : (charDeg (f χ) : ℂ) = (charDeg χ : ℂ) := by
          rw [hc1, hc2]
          simp [inflateChar, QuotientGroup.mk_one]
        exact Nat.cast_injective hc
      have hχ_k : ∀ q : G ⧸ K, χ q ∈ k := by
        intro q
        obtain ⟨g, rfl⟩ := @QuotientGroup.mk_surjective G _ K q
        have hmul_k : inflateChar K χ g * (φExt g : ℂ) ∈ k := hψ_k g
        have hinv_k : ((φExt g : ℂ))⁻¹ ∈ k := k.inv_mem (hφExt_k g)
        have heq : χ (QuotientGroup.mk g) =
            (inflateChar K χ g * (φExt g : ℂ)) * ((φExt g : ℂ))⁻¹ := by
          change χ (QuotientGroup.mk g) =
            (χ (QuotientGroup.mk g) * (φExt g : ℂ)) * ((φExt g : ℂ))⁻¹
          rw [mul_assoc, mul_inv_cancel₀ (Units.ne_zero (φExt g)), mul_one]
        rw [heq]
        exact k.mul_mem hmul_k hinv_k
      refine ⟨χ, mem_irrSubfieldPPrime_iff.mpr ⟨mem_irrSet_iff.mp hχ_set, hχ_k,
        hdeg_eq ▸ hψ_p⟩, rfl⟩
    have himage_eq : (irrSubfieldPPrime k p (G ⧸ K)).image f = lieSet φ :=
      Finset.coe_injective (by
        rw [Finset.coe_image]
        exact Set.BijOn.image_eq ⟨hf_maps, hf_inj, hf_surj⟩)
    have hdeg_f : ∀ χ ∈ irrSubfieldPPrime k p (G ⧸ K), (charDeg (f χ) : ℝ) = (charDeg χ : ℝ) := by
      intro χ hχ
      rw [mem_irrSubfieldPPrime_iff] at hχ
      have hmem_set := (hbij.mapsTo (mem_irrSet_iff.mpr hχ.1)).1
      have hc1 := natCast_charDeg (mem_irrSet_iff.mp hmem_set)
      have hc2 := natCast_charDeg hχ.1
      have hc : (charDeg (f χ) : ℂ) = (charDeg χ : ℂ) := by
        rw [hc1, hc2]
        simp [inflateChar, QuotientGroup.mk_one]
      exact_mod_cast (Nat.cast_injective hc : charDeg (f χ) = charDeg χ)
    refine ⟨?_, ?_⟩
    · rw [← himage_eq, Finset.card_image_of_injOn hf_inj]
    · rw [← himage_eq, Finset.sum_image hf_inj]
      exact Finset.sum_congr rfl hdeg_f
  -- Let `L := {φ ∈ irrSet K | ∃ ψ₀ ∈ lieSet φ, charDeg ψ₀ = 1}` and `S := L.biUnion lieSet`.
  let L : Finset (K → ℂ) := (irrSet K).filter fun φ ↦ ∃ ψ₀ ∈ lieSet φ, charDeg ψ₀ = 1
  have h1_mem_L : (fun _ : K ↦ (1 : ℂ)) ∈ L := by
    rw [Finset.mem_filter]
    refine ⟨one_mem_irrSet, fun _ ↦ (1 : ℂ), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨one_mem_irrSubfieldPPrime k hp, fun x ↦ ?_⟩
      have hdeg1 : charDeg (fun _ : G ↦ (1 : ℂ)) = 1 := by
        rw [charDeg_def]
        simp
      simp [hdeg1]
    · rw [charDeg_def]
      simp
  have hL_nonempty : L.Nonempty := ⟨_, h1_mem_L⟩
  let S : Finset (G → ℂ) := L.biUnion lieSet
  have hS_sub : S ⊆ irrSubfieldPPrime k p G := by
    intro ψ hψ
    rcases Finset.mem_biUnion.mp hψ with ⟨φ, -, hψ_lie⟩
    exact (Finset.mem_filter.mp hψ_lie).1
  have hS_nonempty : S.Nonempty :=
    ⟨fun _ ↦ 1, Finset.mem_biUnion.mpr ⟨_, h1_mem_L, by
      rw [Finset.mem_filter]
      refine ⟨one_mem_irrSubfieldPPrime k hp, fun x ↦ ?_⟩
      have hdeg1 : charDeg (fun _ : G ↦ (1 : ℂ)) = 1 := by
        rw [charDeg_def]
        simp
      simp [hdeg1]⟩⟩
  have hdisj_fibers : Set.PairwiseDisjoint (L : Set (K → ℂ)) lieSet := by
    intro φ₁ hφ₁ φ₂ hφ₂ hne
    change Disjoint (lieSet φ₁) (lieSet φ₂)
    rw [Finset.disjoint_left]
    intro ψ hψ₁ hψ₂
    have hψ_irr : ψ ∈ irrSet G :=
      mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp (Finset.mem_filter.mp hψ₁).1).1
    have hl1 := (Finset.mem_filter.mp hψ₁).2
    have hl2 := (Finset.mem_filter.mp hψ₂).2
    exact hne ((hex_lying ψ hψ_irr).unique ⟨(Finset.mem_filter.mp hφ₁).1, hl1⟩
      ⟨(Finset.mem_filter.mp hφ₂).1, hl2⟩)
  have hS_card : S.card = L.card * (irrSubfieldPPrime k p (G ⧸ K)).card := by
    rw [Finset.card_biUnion hdisj_fibers]
    have hcongr : ∀ φ ∈ L, (lieSet φ).card = (irrSubfieldPPrime k p (G ⧸ K)).card := fun φ hφ ↦
      (hfiber_linear φ (Finset.mem_filter.mp hφ).1 (Finset.mem_filter.mp hφ).2).1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hS_sum : ∑ ψ ∈ S, (charDeg ψ : ℝ) =
      (L.card : ℝ) * ∑ χ ∈ irrSubfieldPPrime k p (G ⧸ K), (charDeg χ : ℝ) := by
    rw [Finset.sum_biUnion hdisj_fibers]
    have hcongr : ∀ φ ∈ L, ∑ ψ ∈ lieSet φ, (charDeg ψ : ℝ) =
        ∑ χ ∈ irrSubfieldPPrime k p (G ⧸ K), (charDeg χ : ℝ) := fun φ hφ ↦
      (hfiber_linear φ (Finset.mem_filter.mp hφ).1 (Finset.mem_filter.mp hφ).2).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  -- Every character in `irrSubfieldPPrime k p G \ S` is nonlinear, hence has degree `≥ 3`.
  have hge3 : ∀ ψ ∈ irrSubfieldPPrime k p G \ S, (3 : ℝ) ≤ charDeg ψ := by
    intro ψ hψ
    rw [Finset.mem_sdiff] at hψ
    obtain ⟨hψ_mem, hψ_notS⟩ := hψ
    have hψ_irr : ψ ∈ irrSet G :=
      mem_irrSet_iff.mpr (mem_irrSubfieldPPrime_iff.mp hψ_mem).1
    obtain ⟨φ, ⟨hφ_irr, hφ_lie⟩, -⟩ := hex_lying ψ hψ_irr
    have hnl : charDeg ψ ≠ 1 := by
      intro hdeg1
      apply hψ_notS
      rw [Finset.mem_biUnion]
      refine ⟨φ, Finset.mem_filter.mpr ⟨hφ_irr, ψ, Finset.mem_filter.mpr ⟨hψ_mem, hφ_lie⟩, hdeg1⟩,
        Finset.mem_filter.mpr ⟨hψ_mem, hφ_lie⟩⟩
    exact_mod_cast three_le_charDeg_of_odd_natCard hodd (mem_irrSet_iff.mp hψ_irr) hnl
  have hle := sum_div_card_le_of_subset hS_sub hS_nonempty (fun ψ ↦ (charDeg ψ : ℝ)) hge3 havg
  have hL_ne : (L.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_nonempty.card_pos.ne'
  rw [acdSubfieldPPrime_def, acdSubfieldPPrime_def]
  rw [hS_card, hS_sum, Nat.cast_mul, mul_div_mul_left _ _ hL_ne] at hle
  exact hle

end DisjointCommutator

end Papers.arxiv_2203_12704

end
