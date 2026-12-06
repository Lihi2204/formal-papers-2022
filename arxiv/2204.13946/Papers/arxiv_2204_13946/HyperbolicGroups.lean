module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13946.HyperbolicPE
public import PaperLib.GroupTheory.Equations.RingReduction
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank

import PaperLib.GroupTheory.Index.FiniteIndexRigidity

/-!
# Hyperbolic Groups with First Betti Number at Least Two (Section 7.2)

Formalizes Section 7.2 of Ciobanu–Garreta (arXiv:2204.13946,
`main__1_.tex`), establishing the undecidability of the Diophantine
$\mathcal{DP}(G, \mathrm{ab})$ for every word-hyperbolic group $G$ with abelianisation of
torsion-free rank at least $2$ (`not_isDecidableDPAb_of_isWordHyperbolicGroup`), together with
all intermediate structural lemmas and faithfulness / errata witnesses.

## Main declarations

- **Primitivity vs. abelian-primitivity** (`\label{rmk:ap&p}`):
  `IsAbelianPrimitive.not_isOfFinOrder`, `IsAbelianPrimitive.isPrimitive_zpow`,
  `IsAbelianPrimitive.isPrimitive_pow`, `counterexample_primitive_not_isAbelianPrimitive`.
- **Osin's centralizer theorem & uniform finite subgroup bound**
  (`\label{l: centralizers_in_hyp_groups}`, `\label{eq:finite}`):
  `centralizer_isVirtuallyCyclic_of_isWordHyperbolic`,
  `centralizer_eq_zpowers_sup_finite_of_isAbelianPrimitive`,
  `erratum_primitive_centralizer_not_zpowers_sup_finite`,
  `exists_finite_subgroup_card_le_of_isWordHyperbolic`.
- **Infinite-order generating sets** (`\label{lem:basis_hyp}`):
  `exists_generators_not_isOfFinOrder_of_isNonElementaryWordHyperbolic`,
  `erratum_wordHyperbolic_no_infiniteOrder_gens_zmod_two`,
  `erratum_wordHyperbolic_no_infiniteOrder_gens_dihedral_zero`.
- **Uniform PE-definability & Theorem B** (`\label{l: condition_2_for_hyperbolic}`,
  `\label{thm:hyp}`):
  `exists_peFormula_condition_two_of_isWordHyperbolic`,
  `isPEDefinableIn_condition_two_of_isWordHyperbolic`,
  `exists_dual_hom_int_of_rank_ge_two`,
  `isPEInterpretableRing_int_of_isWordHyperbolic`,
  `not_isDecidableDPAb_of_isWordHyperbolicGroup`,
  `not_isDecidableDPAb_freeGroup_fin_two`.

## Source correspondence

- `main__1_.tex`:
  - `\label{rmk:ap&p}`: `IsAbelianPrimitive.not_isOfFinOrder`,
    `IsAbelianPrimitive.isPrimitive_zpow`, `IsAbelianPrimitive.isPrimitive_pow`,
    `counterexample_primitive_not_isAbelianPrimitive`.
  - `\label{l: centralizers_in_hyp_groups}`: `centralizer_isVirtuallyCyclic_of_isWordHyperbolic`,
    `centralizer_eq_zpowers_sup_finite_of_isAbelianPrimitive`,
    `erratum_primitive_centralizer_not_zpowers_sup_finite`.
  - `\label{lem:basis_hyp}`: `exists_generators_not_isOfFinOrder_of_isNonElementaryWordHyperbolic`,
    `erratum_wordHyperbolic_no_infiniteOrder_gens_zmod_two`,
    `erratum_wordHyperbolic_no_infiniteOrder_gens_dihedral_zero`.
  - `\label{eq:finite}`: `exists_finite_subgroup_card_le_of_isWordHyperbolic`.
  - `\label{l: condition_2_for_hyperbolic}`: `exists_peFormula_condition_two_of_isWordHyperbolic`,
    `isPEDefinableIn_condition_two_of_isWordHyperbolic`.
  - `\label{thm:hyp}`: `isPEInterpretableRing_int_of_isWordHyperbolic`,
    `not_isDecidableDPAb_of_isWordHyperbolicGroup`, `not_isDecidableDPAb_freeGroup_fin_two`.
-/

@[expose] public section

namespace Papers.arxiv_2204_13946

/-! ### Primitivity vs. Abelian-Primitivity (`\label{rmk:ap&p}`) -/

/-- Every abelian-primitive element `s : G` is primitive: if `h ^ k = s` for `h : G` and `k : ℤ`,
then `k = 1 ∨ k = -1` (`\label{rmk:ap&p}`). -/
theorem IsAbelianPrimitive.isPrimitive_zpow {G : Type*} [Group G] {s : G}
    (hs : IsAbelianPrimitive s) (h : G) (k : ℤ) (hk : h ^ k = s) : k = 1 ∨ k = -1 := by
  obtain ⟨φ, hφ⟩ := (isAbelianPrimitive_iff_exists_hom_int s).mp hs
  have h1 : k * Multiplicative.toAdd (φ h) = 1 := by
    have hpow := congrArg φ hk
    rw [map_zpow, hφ] at hpow
    simpa [toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd hpow
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1

/-- Natural-power specialization of primitivity for abelian-primitive elements (`\label{rmk:ap&p}`):
if `h ^ k = s` (`k : ℕ`), then `k = 1`. -/
theorem IsAbelianPrimitive.isPrimitive_pow {G : Type*} [Group G] {s : G}
    (hs : IsAbelianPrimitive s) (h : G) (k : ℕ) (hk : h ^ k = s) : k = 1 := by
  have hk' : h ^ (k : ℤ) = s := by simpa using hk
  rcases hs.isPrimitive_zpow h (k : ℤ) hk' with h1 | hm1 <;> omega

namespace HyperbolicGroups

open Papers.arxiv_2204_13946.HyperbolicPE

section RemarkApAndP

/-- **Sharpness Counterexample (`\label{rmk:ap&p}`)**: in the word-hyperbolic group
`Multiplicative ℤ × Multiplicative (ZMod 2)`, `Group.primitiveNonSplitElement = (2, 1)` has
infinite order and is primitive (`h ^ k = g → k = 1 ∨ k = -1`), yet is not abelian-primitive. -/
theorem counterexample_primitive_not_isAbelianPrimitive :
    let G := Multiplicative ℤ × Multiplicative (ZMod 2)
    let g : G := Group.primitiveNonSplitElement
    TauCeti.IsWordHyperbolicGroup G ∧
      ¬ IsOfFinOrder g ∧
      (∀ (h : G) (k : ℤ), h ^ k = g → k = 1 ∨ k = -1) ∧
      ¬ IsAbelianPrimitive g := by
  obtain ⟨hhyp, hinf, hprim, _, _, hno_hom⟩ :=
    Group.counterexample_primitive_centralizer_not_zpowers_sup_finite
  refine ⟨hhyp, hinf, hprim, fun hap ↦ hno_hom ?_⟩
  exact (isAbelianPrimitive_iff_exists_hom_int Group.primitiveNonSplitElement).mp hap

end RemarkApAndP

/-! ### Centralizers, Infinite-Order Generating Sets, and Finite Subgroup Bounds
(`\label{l: centralizers_in_hyp_groups}`, `\label{lem:basis_hyp}`, `\label{eq:finite}`) -/

section HyperbolicPreliminaries

/-- **Osin's Centralizer Theorem, Part 1 (`\label{l: centralizers_in_hyp_groups}`)**: in any
word-hyperbolic group `G`, the centralizer `C_G(g)` of an infinite-order element `g : G` is
virtually cyclic. -/
theorem centralizer_isVirtuallyCyclic_of_isWordHyperbolic {G : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) {g : G} (hg : ¬ IsOfFinOrder g) :
    Group.IsVirtuallyCyclic (Subgroup.centralizer ({g} : Set G)) :=
  hG.isVirtuallyCyclic_centralizer hg

/-- **Repaired Osin's Centralizer Theorem, Part 2 (`\label{l: centralizers_in_hyp_groups}`)**: if
`G` is word-hyperbolic and `g : G` is abelian-primitive, then `C_G(g) = ⟨g⟩ ⊔ T ≅ ℤ × T` for a
finite subgroup `T ≤ G` commuting elementwise with `g` and intersecting `⟨g⟩` trivially. -/
theorem centralizer_eq_zpowers_sup_finite_of_isAbelianPrimitive {G : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) {g : G} (hg : IsAbelianPrimitive g) :
    ∃ T : Subgroup G,
      Finite T ∧
      (∀ t ∈ T, Commute g t) ∧
      Subgroup.zpowers g ⊓ T = ⊥ ∧
      Subgroup.centralizer ({g} : Set G) = Subgroup.zpowers g ⊔ T ∧
      Nonempty (Subgroup.centralizer ({g} : Set G) ≃* Multiplicative ℤ × T) :=
  hG.centralizer_eq_zpowers_sup_finite_of_exists_hom_int g
    ((isAbelianPrimitive_iff_exists_hom_int g).mp hg)

/-- **Erratum Witness for `\label{l: centralizers_in_hyp_groups}` Part 2**: primitivity alone in
a word-hyperbolic group does not imply `C_G(g) = ⟨g⟩ ⊔ T` for a finite subgroup `T`, as
witnessed by `Group.primitiveNonSplitElement` in `Multiplicative ℤ × Multiplicative (ZMod 2)`. -/
theorem erratum_primitive_centralizer_not_zpowers_sup_finite :
    let G := Multiplicative ℤ × Multiplicative (ZMod 2)
    let g : G := Group.primitiveNonSplitElement
    TauCeti.IsWordHyperbolicGroup G ∧
      ¬ IsOfFinOrder g ∧
      (∀ (h : G) (k : ℤ), h ^ k = g → k = 1 ∨ k = -1) ∧
      (∀ (h : G) (k : ℕ), h ^ k = g → k = 1) ∧
      (∀ T : Subgroup G, Finite T →
        Subgroup.centralizer ({g} : Set G) ≠ Subgroup.zpowers g ⊔ T) :=
  let h := Group.counterexample_primitive_centralizer_not_zpowers_sup_finite
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **Repaired Infinite-Order Generating Set Lemma (`\label{lem:basis_hyp}`)**: every
non-elementary word-hyperbolic group `G` admits a finite generating family
`P : Group.Generators G (Fin d)` consisting entirely of infinite-order elements. -/
theorem exists_generators_not_isOfFinOrder_of_isNonElementaryWordHyperbolic {G : Type*} [Group G]
    (hG : Group.IsNonElementaryWordHyperbolic G) :
    ∃ (d : ℕ) (P : Group.Generators G (Fin d)), ∀ i : Fin d, ¬ IsOfFinOrder (P.val i) :=
  hG.exists_generators_not_isOfFinOrder

/-- **Erratum Witness 1 for `\label{lem:basis_hyp}`**: the finite word-hyperbolic group
`Multiplicative (ZMod 2)` admits no generating set of infinite-order elements. -/
theorem erratum_wordHyperbolic_no_infiniteOrder_gens_zmod_two :
    let G := Multiplicative (ZMod 2)
    TauCeti.IsWordHyperbolicGroup G ∧
      ¬ Group.IsNonElementaryWordHyperbolic G ∧
      (∀ S : Set G, Subgroup.closure S = ⊤ → ∃ s ∈ S, IsOfFinOrder s) ∧
      ¬ ∃ (d : ℕ) (P : Group.Generators G (Fin d)), ∀ i : Fin d, ¬ IsOfFinOrder (P.val i) :=
  Group.counterexample_wordHyperbolic_no_infiniteOrder_gens_zmod_two

/-- **Erratum Witness 2 for `\label{lem:basis_hyp}`**: the infinite two-ended word-hyperbolic
group `DihedralGroup 0` admits no generating set of infinite-order elements. -/
theorem erratum_wordHyperbolic_no_infiniteOrder_gens_dihedral_zero :
    let G := DihedralGroup 0
    TauCeti.IsWordHyperbolicGroup G ∧
      Infinite G ∧
      ¬ Group.IsNonElementaryWordHyperbolic G ∧
      (∀ S : Set G, Subgroup.closure S = ⊤ → ∃ s ∈ S, IsOfFinOrder s) ∧
      ¬ ∃ (d : ℕ) (P : Group.Generators G (Fin d)), ∀ i : Fin d, ¬ IsOfFinOrder (P.val i) :=
  Group.counterexample_wordHyperbolic_no_infiniteOrder_gens_dihedral_zero

/-- **Uniform Finite Subgroup Cardinality Bound (`\label{eq:finite}`, Bridson–Haefliger
III.$\Gamma$.3.2)**: every word-hyperbolic group `G` admits a uniform bound `M ≥ 1` on `Nat.card F`
over all finite subgroups `F ≤ G`. -/
theorem exists_finite_subgroup_card_le_of_isWordHyperbolic {G : Type*} [Group G]
    (hG : TauCeti.IsWordHyperbolicGroup G) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ F : Subgroup G, Finite F → Nat.card F ≤ M :=
  hG.exists_card_le_of_finite

end HyperbolicPreliminaries

/-! ### Uniform PE-Definability of Parameterized Coset Families
(`\label{l: condition_2_for_hyperbolic}`) -/

section ConditionTwo

private lemma peDefinable_ker_of_hom {G ι : Type*} [Group G] [Finite ι] [Primcodable ι]
    (hG : TauCeti.IsWordHyperbolicGroup G) (P : Group.Generators G ι)
    (s : G) (φ : G →* Multiplicative ℤ) (hφ : φ s = Multiplicative.ofAdd 1) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 1 {a : Fin 1 → G | a 0 ∈ φ.ker} := by
  have hrel := isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic hG P s φ hφ
  have hone := isPEDefinableIn_singleton P (abelianPredSpec G) (1 : G)
  have h1 : Set.IsPEDefinableIn P (abelianPredSpec G) (1 + 1)
      {b : Fin 2 → G | φ (b 0) = φ (b 1)} := hrel
  have h2 : Set.IsPEDefinableIn P (abelianPredSpec G) (1 + 1)
      {b : Fin 2 → G | b 1 = (1 : G)} := isPEDefinableIn_preimage_fin hone (fun _ ↦ 1)
  refine (isPEDefinableIn_exists_tail (h1.inter h2)).congr ?_
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MonoidHom.mem_ker]
  constructor
  · rintro ⟨b, hrel_b, hb1⟩
    have hb1' : b 0 = 1 := hb1
    have hrel_b' : φ (a 0) = φ (b 0) := hrel_b
    rw [hb1', map_one] at hrel_b'
    exact hrel_b'
  · intro ha
    refine ⟨fun _ ↦ 1, ?_, rfl⟩
    change φ (a 0) = φ 1
    rw [ha, map_one]

private lemma exists_peFormula_ker_pair {G ι : Type*} [Group G] [Finite ι] [Primcodable ι]
    (hG : TauCeti.IsWordHyperbolicGroup G) (P : Group.Generators G ι)
    (s₁ s₂ : G) (φ₁ φ₂ : G →* Multiplicative ℤ)
    (h11 : φ₁ s₁ = Multiplicative.ofAdd 1) (h22 : φ₂ s₂ = Multiplicative.ofAdd 1) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 1 {a : Fin 1 → G | a 0 ∈ φ₁.ker ⊓ φ₂.ker} := by
  have hk1 := peDefinable_ker_of_hom hG P s₁ φ₁ h11
  have hk2 := peDefinable_ker_of_hom hG P s₂ φ₂ h22
  exact (hk1.inter hk2).congr (by ext a; simp [Subgroup.mem_inf])

private lemma centralizer_element_mul_decomposition {G : Type*} [Group G] (g : G)
    (T : Subgroup G) (hcomm : ∀ t ∈ T, Commute g t)
    (hsup : Subgroup.centralizer ({g} : Set G) = Subgroup.zpowers g ⊔ T)
    {z : G} (hz : z ∈ Subgroup.centralizer ({g} : Set G)) :
    ∃ (m : ℤ) (t : G), t ∈ T ∧ z = g ^ m * t ∧ Commute (g ^ m) t := by
  have hz' : z ∈ Subgroup.zpowers g ⊔ T := hsup ▸ hz
  rw [Subgroup.sup_eq_closure] at hz'
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz'
  · rintro u (⟨m, rfl⟩ | huT)
    · exact ⟨m, 1, T.one_mem, (mul_one _).symm, Commute.one_right _⟩
    · exact ⟨0, u, huT, by simp, by simp [Commute, SemiconjBy]⟩
  · exact ⟨0, 1, T.one_mem, by simp, Commute.one_right _⟩
  · rintro _ _ _ _ ⟨m₁, t₁, ht₁, rfl, hcm₁⟩ ⟨m₂, t₂, ht₂, rfl, hcm₂⟩
    have hcm₁' : Commute t₁ (g ^ m₂) := (hcomm t₁ ht₁).symm.zpow_right m₂
    refine ⟨m₁ + m₂, t₁ * t₂, T.mul_mem ht₁ ht₂, ?_, ?_⟩
    · calc (g ^ m₁ * t₁) * (g ^ m₂ * t₂)
          = g ^ m₁ * (t₁ * g ^ m₂) * t₂ := by group
        _ = g ^ m₁ * (g ^ m₂ * t₁) * t₂ := by rw [hcm₁'.eq]
        _ = g ^ (m₁ + m₂) * (t₁ * t₂) := by rw [zpow_add]; group
    · exact (hcomm (t₁ * t₂) (T.mul_mem ht₁ ht₂)).zpow_left (m₁ + m₂)
  · rintro _ _ ⟨m, t, ht, rfl, hcm⟩
    refine ⟨-m, t⁻¹, T.inv_mem ht, ?_, (hcomm t⁻¹ (T.inv_mem ht)).zpow_left (-m)⟩
    calc (g ^ m * t)⁻¹ = t⁻¹ * (g ^ m)⁻¹ := mul_inv_rev _ _
      _ = t⁻¹ * g ^ (-m) := by rw [zpow_neg]
      _ = g ^ (-m) * t⁻¹ := ((hcomm t⁻¹ (T.inv_mem ht)).zpow_left (-m)).symm.eq

private lemma zpow_conj_coset_eq_of_normal {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    {a b : G} (hab : a⁻¹ * b ∈ K) (t : ℤ) :
    ((a ^ t)⁻¹ * b ^ t) ∈ K := by
  have hmk : (QuotientGroup.mk a : G ⧸ K) = QuotientGroup.mk b :=
    QuotientGroup.eq.mpr hab
  have hmk_pow : (QuotientGroup.mk (a ^ t) : G ⧸ K) = QuotientGroup.mk (b ^ t) := by
    rw [QuotientGroup.mk_zpow, hmk, ← QuotientGroup.mk_zpow]
  exact QuotientGroup.eq.mp hmk_pow

/-- **Uniform PE-Definability of Parameterized Coset Families
(`\label{l: condition_2_for_hyperbolic}`)**: in any word-hyperbolic group `G`, given
independent abelian-primitive retractions `(s₁, φ₁)` and `(s₂, φ₂)` with `φ₁ s₁ = 1`, `φ₁ s₂ = 0`,
`φ₂ s₁ = 0`, `φ₂ s₂ = 1` (additive notation), there is a single positive-existential formula `Φ`
with free variables `0` (for `g ∈ φ₁.ker`) and `1` (for `x : G`) that uniformly PE-defines
`{(s₁ * s₂ ^ |g|_{s₂}) ^ t | t ∈ ℤ} * K_{s₁, s₂}` in `(G, P, abelianPredSpec G)` across all
`g ∈ φ₁.ker`. -/
theorem exists_peFormula_condition_two_of_isWordHyperbolic {G ι : Type*} [Group G] [Finite ι]
    [Primcodable ι] (hG : TauCeti.IsWordHyperbolicGroup G) (P : Group.Generators G ι)
    (s₁ s₂ : G) (φ₁ φ₂ : G →* Multiplicative ℤ)
    (h11 : φ₁ s₁ = Multiplicative.ofAdd 1) (h12 : φ₁ s₂ = 1)
    (h22 : φ₂ s₂ = Multiplicative.ofAdd 1) :
    ∃ Φ : GroupEqFormula ι, ∀ g ∈ φ₁.ker, ∀ x : G,
      (∃ t : ℤ, ∃ k ∈ φ₁.ker ⊓ φ₂.ker,
        x = (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k) ↔
      ∃ σ : ℕ → G, σ 0 = g ∧ σ 1 = x ∧ Φ.Satisfies P (abelianPredSpec G) σ := by
  classical
  obtain ⟨M, hM_pos, hM_bound⟩ := hG.exists_card_le_of_finite
  let N : ℕ := Nat.factorial M
  have hN_pos : 0 < N := Nat.factorial_pos M
  let K : Subgroup G := φ₁.ker ⊓ φ₂.ker
  have hK_norm : K.Normal := inferInstance
  obtain ⟨Φ_K, hΦ_K⟩ := exists_peFormula_ker_pair hG P s₁ s₂ φ₁ φ₂ h11 h22
  let Φ_K' : GroupEqFormula ι := Φ_K.renameVars (· + 3)
  let ws₁ : GroupEqWord ι := wordOfElem P s₁
  let sgWord : GroupEqWord ι := ws₁ * FreeGroup.of (.inr 0)
  let commEq : GroupEqWord ι :=
    FreeGroup.of (.inr 2) * sgWord * (FreeGroup.of (.inr 2))⁻¹ * sgWord⁻¹
  let mainEq : ℕ → GroupEqWord ι := fun i ↦
    FreeGroup.of (.inr 1) * (sgWord ^ i * FreeGroup.of (.inr 2) ^ N * FreeGroup.of (.inr 3))⁻¹
  let Φ : GroupEqFormula ι := (List.finRange N).flatMap fun i : Fin N ↦
    Φ_K'.map fun c ↦ ⟨mainEq i.1 :: commEq :: c.eqs, c.atoms⟩
  have hsg_eval (σ : ℕ → G) : GroupEqWord.eval P σ sgWord = s₁ * σ 0 := by
    simp [sgWord, ws₁, eval_wordOfElem]
  have hcomm_eval (σ : ℕ → G) :
      GroupEqWord.eval P σ commEq = 1 ↔ σ 2 * (s₁ * σ 0) = (s₁ * σ 0) * σ 2 := by
    simp only [commEq, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
      hsg_eval]
    constructor
    · intro h
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h)
    · intro h
      rw [h, mul_assoc (s₁ * σ 0), mul_inv_cancel, mul_one, mul_inv_cancel]
  have heval_main (σ : ℕ → G) (i : ℕ) :
      GroupEqWord.eval P σ (mainEq i) = 1 ↔ σ 1 = (s₁ * σ 0) ^ i * σ 2 ^ N * σ 3 := by
    simp only [mainEq, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    have hpow_sg : GroupEqWord.eval P σ (sgWord ^ i) = (s₁ * σ 0) ^ i := by
      rw [GroupEqWord.eval_def, map_pow, ← GroupEqWord.eval_def, hsg_eval]
    have hpow_2 : GroupEqWord.eval P σ (FreeGroup.of (.inr 2) ^ N) = σ 2 ^ N := by
      rw [GroupEqWord.eval_def, map_pow, ← GroupEqWord.eval_def, GroupEqWord.eval_of_inr]
    rw [hpow_sg, hpow_2]
    exact mul_inv_eq_one
  refine ⟨Φ, fun g hg x ↦ ?_⟩
  have hcoset_eq (t : ℤ) :
      ((s₁ * g) ^ t)⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t ∈ K := by
    refine zpow_conj_coset_eq_of_normal K ?_ t
    have hmem : (s₁ * g)⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) =
        g⁻¹ * s₂ ^ Multiplicative.toAdd (φ₂ g) := by group
    rw [hmem]
    refine ⟨?_, ?_⟩
    · change φ₁ (g⁻¹ * s₂ ^ Multiplicative.toAdd (φ₂ g)) = 1
      rw [map_mul, map_inv, map_zpow, h12, one_zpow, mul_one, MonoidHom.mem_ker.mp hg, inv_one]
    · change φ₂ (g⁻¹ * s₂ ^ Multiplicative.toAdd (φ₂ g)) = 1
      rw [map_mul, map_inv, map_zpow, h22, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd,
        inv_mul_cancel]
  constructor
  · rintro ⟨t, k', hk', rfl⟩
    let k : G := ((s₁ * g) ^ t)⁻¹ * ((s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k')
    have hk : k ∈ K := by
      have hmul : k = (((s₁ * g) ^ t)⁻¹ * (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t) * k' := by
        simp [k, mul_assoc]
      rw [hmul]
      exact K.mul_mem (hcoset_eq t) hk'
    have hx_eq : (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t * k' = (s₁ * g) ^ t * k := by
      simp [k]
    have hnn : 0 ≤ t % (N : ℤ) := Int.emod_nonneg t (by omega)
    have hlt : (t % (N : ℤ)).toNat < N :=
      (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos t (by omega))
    let i : Fin N := ⟨(t % (N : ℤ)).toNat, hlt⟩
    let q : ℤ := t / (N : ℤ)
    have ht_split : (s₁ * g) ^ t = (s₁ * g) ^ i.1 * ((s₁ * g) ^ q) ^ N := by
      have hti : t = (i.1 : ℤ) + q * (N : ℤ) := by
        have h := Int.mul_ediv_add_emod t (N : ℤ)
        have hmod : ((i.1 : ℕ) : ℤ) = t % (N : ℤ) := Int.toNat_of_nonneg hnn
        dsimp only [q]
        linarith
      rw [hti, zpow_add, zpow_natCast, zpow_mul, zpow_natCast]
    have hk_sat : ∃ σ_K : ℕ → G, σ_K 0 = k ∧ Φ_K.Satisfies P (abelianPredSpec G) σ_K := by
      have hk_pred : (fun _ : Fin 1 ↦ k) ∈ {a : Fin 1 → G | a 0 ∈ K} := hk
      obtain ⟨σ_K, hσ_K, hsat⟩ := (hΦ_K (fun _ ↦ k)).mp hk_pred
      exact ⟨σ_K, by simpa using hσ_K 0, hsat⟩
    obtain ⟨σ_K, hσ_K0, c, hc_mem, hc_sat⟩ := hk_sat
    let σ : ℕ → G := fun v ↦ match v with
      | 0 => g
      | 1 => (s₁ * g) ^ t * k
      | 2 => (s₁ * g) ^ q
      | v + 3 => σ_K v
    refine ⟨σ, rfl, hx_eq.symm, ⟨⟨mainEq i.1 :: commEq :: (c.renameVars (· + 3)).eqs,
      (c.renameVars (· + 3)).atoms⟩, ?_, ?_, ?_⟩⟩
    · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨c.renameVars (· + 3),
          List.mem_map.mpr ⟨c, hc_mem, rfl⟩, rfl⟩⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · rw [heval_main]
        change (s₁ * g) ^ t * k = (s₁ * g) ^ i.1 * ((s₁ * g) ^ q) ^ N * σ_K 0
        rw [hσ_K0, ht_split]
      · rcases List.mem_cons.mp hw' with rfl | hw''
        · rw [hcomm_eval]
          change (s₁ * g) ^ q * (s₁ * g) = (s₁ * g) * (s₁ * g) ^ q
          exact (Commute.zpow_self (s₁ * g) q).eq
        · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw''
          simpa [GroupEqWord.eval_renameVars, Function.comp_def, σ] using hc_sat.1 w₀ hw₀
    · intro at' hat
      obtain ⟨at₀, hat₀, rfl⟩ := List.mem_map.mp hat
      simpa [GroupRelAtom.satisfies_renameVars, Function.comp_def, σ] using hc_sat.2 at₀ hat₀
  · rintro ⟨σ, hσ0, hσ1, c', hc', heqs, hatoms⟩
    rw [List.mem_flatMap] at hc'
    obtain ⟨i, _, hc''⟩ := hc'
    rw [List.mem_map] at hc''
    obtain ⟨c_ren, hc_ren, rfl⟩ := hc''
    dsimp only [Φ_K', GroupEqFormula.renameVars_def] at hc_ren
    rw [List.mem_map] at hc_ren
    obtain ⟨c, hc_mem, rfl⟩ := hc_ren
    have hx_eq : x = (s₁ * g) ^ i.1 * σ 2 ^ N * σ 3 := by
      have h1 := (heval_main σ i.1).mp (heqs _ List.mem_cons_self)
      rwa [hσ0, hσ1] at h1
    have hcomm2 : σ 2 ∈ Subgroup.centralizer ({s₁ * g} : Set G) := by
      have h1 := (hcomm_eval σ).mp (heqs _ (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [hσ0] at h1
      exact Subgroup.mem_centralizer_iff.mpr fun u hu ↦ by
        rw [Set.mem_singleton_iff] at hu; subst hu; exact h1.symm
    have hK_w3 : σ 3 ∈ K := by
      have hsat_c : GroupEqClause.Satisfies P (abelianPredSpec G) c (σ ∘ (· + 3)) := by
        refine ⟨fun w hw ↦ ?_, fun at₀ hat₀ ↦ ?_⟩
        · have hw' := heqs (GroupEqWord.renameVars (· + 3) w)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hw, rfl⟩)))
          simpa [GroupEqWord.eval_renameVars] using hw'
        · have hat' := hatoms (GroupRelAtom.renameVars (· + 3) at₀)
            (List.mem_map.mpr ⟨at₀, hat₀, rfl⟩)
          simpa [GroupRelAtom.satisfies_renameVars] using hat'
      have hpred : (fun _ : Fin 1 ↦ σ 3) ∈ {a : Fin 1 → G | a 0 ∈ K} :=
        (hΦ_K (fun _ ↦ σ 3)).mpr ⟨σ ∘ (· + 3), fun j ↦ by fin_cases j; rfl, c, hc_mem, hsat_c⟩
      exact hpred
    have hφ_sg : φ₁ (s₁ * g) = Multiplicative.ofAdd 1 := by
      rw [map_mul, h11, MonoidHom.mem_ker.mp hg, mul_one]
    obtain ⟨T, hT_fin, hT_comm, _, hC_sup, _⟩ :=
      hG.centralizer_eq_zpowers_sup_finite_of_exists_hom_int (s₁ * g) ⟨φ₁, hφ_sg⟩
    obtain ⟨m, u, huT, hσ2_eq, hcm⟩ :=
      centralizer_element_mul_decomposition (s₁ * g) T hT_comm hC_sup hcomm2
    have hcard_dvd : Nat.card T ∣ N := by
      have hle : Nat.card T ≤ M := hM_bound T hT_fin
      have _ : Finite T := hT_fin
      exact Nat.dvd_factorial Nat.card_pos hle
    have huN : u ^ N = 1 := by
      obtain ⟨q, hq⟩ := hcard_dvd
      have hu_card : (⟨u, huT⟩ : T) ^ Nat.card T = 1 := pow_card_eq_one'
      have hu_coe : u ^ Nat.card T = 1 := by
        simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val hu_card
      rw [hq, pow_mul, hu_coe, one_pow]
    have hσ2N : σ 2 ^ N = (s₁ * g) ^ ((m : ℤ) * N) := by
      rw [hσ2_eq, hcm.mul_pow, huN, mul_one, ← zpow_natCast, ← zpow_mul]
    let t : ℤ := (i.1 : ℤ) + m * (N : ℤ)
    have hxg_t : x = (s₁ * g) ^ t * σ 3 := by
      rw [hx_eq, hσ2N, ← zpow_natCast (s₁ * g) i.1, ← zpow_add]
    let k : G := ((s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t)⁻¹ * ((s₁ * g) ^ t * σ 3)
    have hk_mem : k ∈ K := by
      have hinv_coset : ((s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t)⁻¹ * (s₁ * g) ^ t ∈ K := by
        have h1 := K.inv_mem (hcoset_eq t)
        simpa [mul_inv_rev] using h1
      have hmul : k =
          (((s₁ * s₂ ^ Multiplicative.toAdd (φ₂ g)) ^ t)⁻¹ * (s₁ * g) ^ t) * σ 3 := by
        simp [k, mul_assoc]
      rw [hmul]
      exact K.mul_mem hinv_coset hK_w3
    refine ⟨t, k, hk_mem, ?_⟩
    rw [hxg_t]
    simp [k]

/-- Binary PE-definability wrapper for `exists_peFormula_condition_two_of_isWordHyperbolic`
(`\label{l: condition_2_for_hyperbolic}`). -/
theorem isPEDefinableIn_condition_two_of_isWordHyperbolic {G ι : Type*} [Group G]
    [Finite ι] [Primcodable ι] (hG : TauCeti.IsWordHyperbolicGroup G) (P : Group.Generators G ι)
    (s₁ s₂ : G) (φ₁ φ₂ : G →* Multiplicative ℤ)
    (h11 : φ₁ s₁ = Multiplicative.ofAdd 1) (h12 : φ₁ s₂ = 1)
    (h22 : φ₂ s₂ = Multiplicative.ofAdd 1) :
    Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {b : Fin 2 → G | b 0 ∈ φ₁.ker ∧ ∃ t : ℤ, ∃ k ∈ φ₁.ker ⊓ φ₂.ker,
        b 1 = (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ (b 0))) ^ t * k} := by
  obtain ⟨Φ, hΦ⟩ := exists_peFormula_condition_two_of_isWordHyperbolic hG P s₁ s₂ φ₁ φ₂
    h11 h12 h22
  have hPhi_def : Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {b : Fin 2 → G | ∃ σ : ℕ → G, σ 0 = b 0 ∧ σ 1 = b 1 ∧
        Φ.Satisfies P (abelianPredSpec G) σ} := by
    refine ⟨Φ, fun b ↦ ?_⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, h0, h1, hsat⟩
      refine ⟨σ, fun i ↦ ?_, hsat⟩
      fin_cases i <;> [exact h0; exact h1]
    · rintro ⟨σ, hσ, hsat⟩
      exact ⟨σ, by simpa using hσ 0, by simpa using hσ 1, hsat⟩
  have hker_def : Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {b : Fin 2 → G | b 0 ∈ φ₁.ker} :=
    isPEDefinableIn_preimage_fin (peDefinable_ker_of_hom hG P s₁ φ₁ h11) (fun _ ↦ 0)
  refine (hker_def.inter hPhi_def).congr ?_
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hb0, hex⟩
    exact ⟨hb0, (hΦ (b 0) hb0 (b 1)).mpr hex⟩
  · rintro ⟨hb0, hex⟩
    exact ⟨hb0, (hΦ (b 0) hb0 (b 1)).mp hex⟩

end ConditionTwo

/-! ### Undecidability of $\mathcal{DP}(G, \mathrm{ab})$ for Hyperbolic Groups with $b_1(G) \ge 2$
(`\label{thm:hyp}`) -/

section TheoremB

/-- Given a finitely generated group `G` whose abelianisation has rational torsion-free rank at
least `2`, there exist elements `s₁, s₂ : G` and homomorphisms `φ₁, φ₂ : G →* Multiplicative ℤ`
forming a dual pair (`φ₁ s₁ = 1`, `φ₁ s₂ = 0`, `φ₂ s₁ = 0`, `φ₂ s₂ = 1` additively). -/
theorem exists_dual_hom_int_of_rank_ge_two {G : Type*} [Group G] [Group.FG G]
    (hrank : 2 ≤ PaperLib.Group.mulTorsionFreeRank (Group.Abelianization G)) :
    ∃ (s₁ s₂ : G) (φ₁ φ₂ : G →* Multiplicative ℤ),
      φ₁ s₁ = Multiplicative.ofAdd 1 ∧ φ₁ s₂ = 1 ∧
      φ₂ s₁ = 1 ∧ φ₂ s₂ = Multiplicative.ofAdd 1 := by
  have _ : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  obtain ⟨T, _, _, ⟨e⟩⟩ :=
    PaperLib.Group.exists_mulEquiv_pi_int_prod_finite (Group.Abelianization G)
  let r := PaperLib.Group.mulTorsionFreeRank (Group.Abelianization G)
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let p₀ : (Fin r → Multiplicative ℤ) × T :=
    (Pi.mulSingle i₀ (Multiplicative.ofAdd 1), 1)
  let p₁ : (Fin r → Multiplicative ℤ) × T :=
    (Pi.mulSingle i₁ (Multiplicative.ofAdd 1), 1)
  obtain ⟨s₁, hs₁⟩ := QuotientGroup.mk'_surjective _ (e.symm p₀)
  obtain ⟨s₂, hs₂⟩ := QuotientGroup.mk'_surjective _ (e.symm p₁)
  let φ₁ : G →* Multiplicative ℤ :=
    ((Pi.evalMonoidHom (fun _ : Fin r ↦ Multiplicative ℤ) i₀).comp
      (MonoidHom.fst (Fin r → Multiplicative ℤ) T)).comp
      (e.toMonoidHom.comp Group.Abelianization.of)
  let φ₂ : G →* Multiplicative ℤ :=
    ((Pi.evalMonoidHom (fun _ : Fin r ↦ Multiplicative ℤ) i₁).comp
      (MonoidHom.fst (Fin r → Multiplicative ℤ) T)).comp
      (e.toMonoidHom.comp Group.Abelianization.of)
  refine ⟨s₁, s₂, φ₁, φ₂, ?_, ?_, ?_, ?_⟩
  · change (e (QuotientGroup.mk' (commutator G) s₁)).1 i₀ = Multiplicative.ofAdd 1
    rw [hs₁, e.apply_symm_apply]
    simp [p₀]
  · change (e (QuotientGroup.mk' (commutator G) s₂)).1 i₀ = 1
    rw [hs₂, e.apply_symm_apply]
    simp [p₁, hne]
  · change (e (QuotientGroup.mk' (commutator G) s₁)).1 i₁ = 1
    rw [hs₁, e.apply_symm_apply]
    simp [p₀, hne.symm]
  · change (e (QuotientGroup.mk' (commutator G) s₂)).1 i₁ = Multiplicative.ofAdd 1
    rw [hs₂, e.apply_symm_apply]
    simp [p₁]

/-- **PE-Interpretation of `ℤ` in Word-Hyperbolic Groups with `b₁(G) ≥ 2`**: every word-hyperbolic
group `G` with `2 ≤ PaperLib.Group.mulTorsionFreeRank (Abelianization G)` PE-interprets `(ℤ, [])`
in `(G, P, abelianPredSpec G)`. -/
theorem isPEInterpretableRing_int_of_isWordHyperbolic {G ι : Type*} [Group G] [Finite ι]
    [Primcodable ι] (hG : TauCeti.IsWordHyperbolicGroup G)
    (hrank : 2 ≤ PaperLib.Group.mulTorsionFreeRank (Group.Abelianization G))
    (P : Group.Generators G ι) :
    IsPEInterpretableRing ℤ [] P (abelianPredSpec G) := by
  have _ : Group.FG G := hG.1
  obtain ⟨s₁, s₂, φ₁, φ₂, h11, h12, h21, h22⟩ := exists_dual_hom_int_of_rank_ge_two hrank
  have hRs1 : Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {a : Fin 2 → G | φ₁ (a 0) = φ₁ (a 1)} :=
    isPEDefinableIn_rel_eq_hom_of_isWordHyperbolic hG P s₁ φ₁ h11
  have hRs12 : Set.IsPEDefinableIn P (abelianPredSpec G) 2
      {a : Fin 2 → G | φ₁ (a 0) = φ₂ (a 1)} :=
    isPEDefinableIn_rel_cross_hom_of_isWordHyperbolic hG P s₁ s₂ φ₁ φ₂ h11 h12 h21 h22
  have hcond2 := isPEDefinableIn_condition_two_of_isWordHyperbolic hG P s₁ s₂ φ₁ φ₂
    h11 h12 h22
  refine IsPEInterpretableRing.of_dimOne ℤ [] P (abelianPredSpec G) Set.univ
    (fun a ↦ Multiplicative.toAdd (φ₁ a.1)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    refine ⟨⟨s₁ ^ n, trivial⟩, ?_⟩
    simp [map_zpow, h11, toAdd_zpow]
  · exact (isPEDefinableIn_univ P (abelianPredSpec G) 1).congr (by ext a; simp)
  · have hmul3 : Set.IsPEDefinableIn P (abelianPredSpec G) (3 + 1)
        {b : Fin 4 → G | b 0 * b 1 = b 3} :=
      isPEDefinableIn_preimage_fin (isPEDefinableIn_mul_rel P (abelianPredSpec G)) ![0, 1, 3]
    have heq3 : Set.IsPEDefinableIn P (abelianPredSpec G) (3 + 1)
        {b : Fin 4 → G | φ₁ (b 3) = φ₁ (b 2)} :=
      isPEDefinableIn_preimage_fin hRs1 ![3, 2]
    refine (isPEDefinableIn_exists_tail (hmul3.inter heq3)).congr ?_
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, exists_const]
    constructor
    · rintro ⟨b, hbmul, hbeq⟩
      have hbmul' : a 0 * a 1 = b 0 := hbmul
      have hbeq' : φ₁ (b 0) = φ₁ (a 2) := hbeq
      have hmul_phi : φ₁ (a 0) * φ₁ (a 1) = φ₁ (a 2) := by
        rw [← map_mul, hbmul', hbeq']
      simpa [toAdd_mul] using congrArg Multiplicative.toAdd hmul_phi
    · intro hadd
      refine ⟨fun _ ↦ a 0 * a 1, rfl, ?_⟩
      change φ₁ (a 0 * a 1) = φ₁ (a 2)
      apply Multiplicative.toAdd.injective
      rw [map_mul, toAdd_mul]
      exact hadd
  · have hc0 : Set.IsPEDefinableIn P (abelianPredSpec G) (4 + 1)
        {d : Fin 5 → G | d 3 ∈ φ₁.ker ∧ ∃ t : ℤ, ∃ k ∈ φ₁.ker ⊓ φ₂.ker,
          d 4 = (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ (d 3))) ^ t * k} :=
      isPEDefinableIn_preimage_fin hcond2 ![3, 4]
    have hc1 : Set.IsPEDefinableIn P (abelianPredSpec G) (4 + 1)
        {d : Fin 5 → G | φ₁ (d 0) = φ₂ (d 3)} :=
      isPEDefinableIn_preimage_fin hRs12 ![0, 3]
    have hc2 : Set.IsPEDefinableIn P (abelianPredSpec G) (4 + 1)
        {d : Fin 5 → G | φ₁ (d 1) = φ₁ (d 4)} :=
      isPEDefinableIn_preimage_fin hRs1 ![1, 4]
    have hc3 : Set.IsPEDefinableIn P (abelianPredSpec G) (4 + 1)
        {d : Fin 5 → G | φ₁ (d 2) = φ₂ (d 4)} :=
      isPEDefinableIn_preimage_fin hRs12 ![2, 4]
    have hproj1 : Set.IsPEDefinableIn P (abelianPredSpec G) (3 + 1) _ :=
      isPEDefinableIn_exists_tail (((hc0.inter hc1).inter hc2).inter hc3)
    have hproj2 : Set.IsPEDefinableIn P (abelianPredSpec G) 3 _ :=
      isPEDefinableIn_exists_tail hproj1
    refine hproj2.congr ?_
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ, exists_const]
    constructor
    · rintro ⟨b, c, ⟨⟨⟨hb_ker, t, k, hk, hc_eq⟩, h0b⟩, h1c⟩, h2c⟩
      have hb_ker' : b 0 ∈ φ₁.ker := hb_ker
      have hc_eq' : c 0 = (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ (b 0))) ^ t * k := hc_eq
      have h0b' : φ₁ (a 0) = φ₂ (b 0) := h0b
      have h1c' : φ₁ (a 1) = φ₁ (c 0) := h1c
      have h2c' : φ₁ (a 2) = φ₂ (c 0) := h2c
      have ht_val : Multiplicative.toAdd (φ₁ (a 1)) = t := by
        simp only [h1c', hc_eq', map_mul, MonoidHom.mem_ker.mp hk.1, mul_one, map_zpow, h11, h12,
          one_zpow, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
      have hφ2_c : Multiplicative.toAdd (φ₂ (c 0)) =
          Multiplicative.toAdd (φ₂ (b 0)) * t := by
        simp only [hc_eq', map_mul, MonoidHom.mem_ker.mp hk.2, mul_one, map_zpow, h21, one_mul, h22,
          toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, Int.cast_id]
        exact mul_comm t _
      rw [h2c', hφ2_c, ← h0b', ht_val]
    · intro hmul
      let n₁ : ℤ := Multiplicative.toAdd (φ₁ (a 0))
      let n₂ : ℤ := Multiplicative.toAdd (φ₁ (a 1))
      let b0 : G := s₂ ^ n₁
      let c0 : G := (s₁ * b0) ^ n₂
      refine ⟨fun _ ↦ b0, fun _ ↦ c0, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · refine ⟨?_, n₂, 1, (φ₁.ker ⊓ φ₂.ker).one_mem, ?_⟩
        · change φ₁ b0 = 1
          simp [b0, map_zpow, h12]
        · have hφ2_b0 : Multiplicative.toAdd (φ₂ b0) = n₁ := by
            simp [b0, map_zpow, h22, toAdd_zpow]
          change c0 = (s₁ * s₂ ^ Multiplicative.toAdd (φ₂ b0)) ^ n₂ * 1
          rw [hφ2_b0, mul_one]
      · change φ₁ (a 0) = φ₂ b0
        apply Multiplicative.toAdd.injective
        simp [b0, map_zpow, h22, toAdd_zpow, n₁]
      · change φ₁ (a 1) = φ₁ c0
        apply Multiplicative.toAdd.injective
        simp [c0, b0, map_zpow, map_mul, h11, h12, toAdd_zpow, n₂]
      · change φ₁ (a 2) = φ₂ c0
        apply Multiplicative.toAdd.injective
        have hφ2_c0 : Multiplicative.toAdd (φ₂ c0) = n₁ * n₂ := by
          simp only [c0, b0, map_zpow, map_mul, h21, h22, one_mul, toAdd_zpow, toAdd_ofAdd,
            zsmul_eq_mul, Int.cast_id, mul_one]
          exact mul_comm n₂ n₁
        rw [hφ2_c0]
        exact hmul.symm
  · refine hRs1.congr ?_
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_univ, exists_const]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective h, fun h ↦ congrArg Multiplicative.toAdd h⟩
  · intro r hr
    cases hr

/-- **Theorem B (`\label{thm:hyp}`)**: for every word-hyperbolic group `G` whose abelianisation
has torsion-free rank `≥ 2`, the Diophantine problem with abelianisation constraints
`DP(G, ab)` is undecidable. -/
theorem not_isDecidableDPAb_of_isWordHyperbolicGroup {G ι : Type*} [Group G] [Finite ι]
    [Primcodable ι] (hG : TauCeti.IsWordHyperbolicGroup G)
    (hrank : 2 ≤ PaperLib.Group.mulTorsionFreeRank (Group.Abelianization G))
    (P : Group.Generators G ι) :
    ¬ IsDecidableDPAb P :=
  not_isDecidableDP_of_isPEInterpretableRing_int P (abelianPredSpec G)
    (isPEInterpretableRing_int_of_isWordHyperbolic hG hrank P)

end TheoremB

/-! ### Non-Vacuity Witness (`FreeGroup (Fin 2)`) -/

section Witness

/-- Canonical generating family for `FreeGroup (Fin 2)`. -/
def freeGroupFinTwoGenerators : Group.Generators (FreeGroup (Fin 2)) (Fin 2) where
  val := FreeGroup.of
  closure_eq_top := by
    suffices h : ∀ x : FreeGroup (Fin 2), x ∈ Subgroup.closure (Set.range FreeGroup.of) by
      rw [eq_top_iff]
      exact fun x _ ↦ h x
    intro x
    induction x using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of i => exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i _ => exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
    | mul _ _ ha hb => exact Subgroup.mul_mem _ ha hb

/-- `FreeGroup (Fin 2)` is word-hyperbolic. -/
theorem isWordHyperbolicGroup_freeGroup_fin_two :
    TauCeti.IsWordHyperbolicGroup (FreeGroup (Fin 2)) :=
  Group.isNonElementaryWordHyperbolic_freeGroup_fin_two.isWordHyperbolicGroup

/-- The abelianisation of `FreeGroup (Fin 2)` has rational torsion-free rank `≥ 2`. -/
theorem mulTorsionFreeRank_abelianization_freeGroup_fin_two :
    2 ≤ PaperLib.Group.mulTorsionFreeRank (Group.Abelianization (FreeGroup (Fin 2))) := by
  let fwd : Group.Abelianization (FreeGroup (Fin 2)) →* (Fin 2 → Multiplicative ℤ) :=
    Group.Abelianization.lift (FreeGroup.lift fun i j ↦
      if i = j then Multiplicative.ofAdd 1 else 1)
  let bwd : (Fin 2 → Multiplicative ℤ) →* Group.Abelianization (FreeGroup (Fin 2)) :=
    { toFun := fun f ↦
        Group.Abelianization.of (FreeGroup.of 0 ^ Multiplicative.toAdd (f 0) *
          FreeGroup.of 1 ^ Multiplicative.toAdd (f 1))
      map_one' := by simp
      map_mul' := fun f g ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zpow_add, map_mul]
        rw [mul_assoc,
          ← mul_assoc (Group.Abelianization.of (FreeGroup.of 0 ^ Multiplicative.toAdd (g 0))),
          mul_comm (Group.Abelianization.of (FreeGroup.of 0 ^ Multiplicative.toAdd (g 0)))
            (Group.Abelianization.of (FreeGroup.of 1 ^ Multiplicative.toAdd (f 1))),
          mul_assoc, ← mul_assoc] }
  have he : Group.Abelianization (FreeGroup (Fin 2)) ≃* (Fin 2 → Multiplicative ℤ) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ by
        obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective _ x
        change bwd (fwd (Group.Abelianization.of w)) = Group.Abelianization.of w
        induction w using FreeGroup.induction_on with
        | one => simp
        | of i =>
          fin_cases i <;> simp [fwd, bwd]
        | inv_of i _ =>
          fin_cases i <;> simp [fwd, bwd]
        | mul u v hu hv =>
          simp only [map_mul, hu, hv]
      right_inv := fun f ↦ by
        ext j
        fin_cases j <;> simp [fwd, bwd, toAdd_zpow]
      map_mul' := fwd.map_mul }
  rw [PaperLib.Group.mulTorsionFreeRank_congr he,
    PaperLib.Group.mulTorsionFreeRank_pi_multiplicative_int]

/-- **Concrete Non-Vacuity Witness for Theorem B**: `DP(FreeGroup (Fin 2), ab)` is
undecidable. -/
theorem not_isDecidableDPAb_freeGroup_fin_two :
    ¬ IsDecidableDPAb freeGroupFinTwoGenerators :=
  not_isDecidableDPAb_of_isWordHyperbolicGroup
    isWordHyperbolicGroup_freeGroup_fin_two
    mulTorsionFreeRank_abelianization_freeGroup_fin_two
    freeGroupFinTwoGenerators

end Witness

end HyperbolicGroups

end Papers.arxiv_2204_13946
