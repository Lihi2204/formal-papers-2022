module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. P. S. Bhaskara Rao, Alexander Steinicke,
   "Complements and Improvements Regarding Distributivity of the Product for $\sigma$-Algebras
   with Respect to the Intersection", arXiv:2208.01428 (v1), https://arxiv.org/abs/2208.01428.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2208_01428.BlackwellSpaces
public import Papers.arxiv_2208_01428.CountablePartitions
public import Papers.arxiv_2208_01428.SeparationAndExamples

import PaperLib.SetTheory.Descriptive.UniversalProjective
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Uncountable Counterexamples to Distributivity of Product $\sigma$-Algebras

This module formalizes the transfinite Aumann–Halmos construction on $[0, 1]$, the Rao–Rao
analytic non-Borel bijection construction on $[0, 1]$, the incomparable infinite-intersection
counterexample, and the general failure of product-intersection distributivity when two countably
separated $\sigma$-algebras intersect in a non-partition $\sigma$-algebra whose countably generated
sub-$\sigma$-algebras are given by countable partitions, from K. P. S. Bhaskara Rao and Alexander
Steinicke, *Complements and Improvements Regarding Distributivity of the Product for
$\sigma$-Algebras with Respect to the Intersection* (`arXiv:2208.01428v1`), in Lean with standard
axioms.

## Main declarations

- `uncountableBiconullBorelUnitInterval`, `mk_unitInterval_eq_continuum`,
  `mk_uncountableBiconullBorelUnitInterval`: the family $\mathcal{U}$ of uncountable Borel subsets
  of $[0, 1]$ with uncountable complement, both $[0, 1]$ and $\mathcal{U}$ having cardinality
  $\mathfrak{c}$.
- `exists_aumannHalmos_triples_and_involution`, `aumannHalmosInvolution`,
  `aumannHalmosInvolution_involutive`, `aumannHalmosSigmaAlgebra`,
  `countablyGenerated_aumannHalmosSigmaAlgebra`, `countablySeparated_aumannHalmosSigmaAlgebra`,
  `borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable`,
  `not_countablySeparated_borel_inf_aumannHalmosSigmaAlgebra`,
  `sup_prod_inf_ne_aumannHalmosSigmaAlgebra`: the Aumann–Halmos involution $f : [0, 1] \to [0, 1]$
  constructed by transfinite recursion below $\omega_{\mathfrak{c}}$, its pullback $\sigma$-algebra
  $\mathcal{D} = f^{-1}(\mathcal{B})$, the identity $\mathcal{B} \cap \mathcal{D} =
  \mathrm{countableCocountable}([0, 1])$, and the resulting failure of product-intersection
  distributivity.
- `exists_non_partition_infinite_inf_incomparable_prod_inf_ne`: incomparable $\sigma$-algebras
  $\mathcal{F}, \mathcal{G}$ not given by countable partitions with infinite intersection violating
  $(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
  \mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$.
- `isBlackwellSpace_comap_of_bijective`,
  `not_countablySeparated_borel_inf_comap_analytic_nonBorel`,
  `sup_prod_inf_ne_of_analytic_nonBorel_bijection`,
  `exists_analytic_not_measurableSet_bijection_unitInterval`: the Rao–Rao analytic non-Borel
  bijection counterexample on $[0, 1]$ and unconditional existence of such pairs $(A, f)$.
- `not_countablySeparated_of_hasCountablePartitionSubalgebras_not_partition`,
  `sup_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras`,
  `exists_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras`,
  `exists_hasCountablePartitionSubalgebras_inf_and_prod_inf_ne`: general non-distributivity when
  countably separated $\sigma$-algebras intersect in a non-partition $\sigma$-algebra whose
  countably generated sub-$\sigma$-algebras are given by countable partitions, and the concrete
  witness completing the second claim of Section 2.

## Source correspondence

`main.tex` (`arXiv:2208.01428v1`):
- Section 2, second part of  (lines 226–227, 239–243):
  `exists_hasCountablePartitionSubalgebras_inf_and_prod_inf_ne`.
- Section 3, opening paragraph (line 251):
  `exists_non_partition_infinite_inf_incomparable_prod_inf_ne`.
- Section 3, Example 3.5(a) (lines 309–320):
  `uncountableBiconullBorelUnitInterval`, `mk_unitInterval_eq_continuum`,
  `mk_uncountableBiconullBorelUnitInterval`, `exists_aumannHalmos_triples_and_involution`,
  `aumannHalmosInvolution`, `aumannHalmosInvolution_involutive`, `aumannHalmosSigmaAlgebra`,
  `countablyGenerated_aumannHalmosSigmaAlgebra`, `countablySeparated_aumannHalmosSigmaAlgebra`,
  `borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable`,
  `not_countablySeparated_borel_inf_aumannHalmosSigmaAlgebra`,
  `sup_prod_inf_ne_aumannHalmosSigmaAlgebra`.
- Section 3, Example 3.5(b) (line 334):
  `isBlackwellSpace_comap_of_bijective`, `countablySeparated_comap_subtype_of_bijective`,
  `not_countablySeparated_borel_inf_comap_analytic_nonBorel`,
  `sup_prod_inf_ne_of_analytic_nonBorel_bijection`,
  `exists_analytic_not_measurableSet_bijection_unitInterval`.
- Section 3, Theorem 3.6 (, lines 340–346):
  `not_countablySeparated_of_hasCountablePartitionSubalgebras_not_partition`,
  `sup_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras`,
  `exists_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_01428

open Cardinal Function MeasurableSpace MeasureTheory Ordinal Set

universe u

/-! ### Aumann–Halmos Transfinite Construction on $[0, 1]$ -/

/-- The family of Borel subsets $M \subseteq [0, 1]$ such that neither $M$ nor $[0, 1] \setminus M$
is countable. -/
def uncountableBiconullBorelUnitInterval : Set (Set UnitInterval) :=
  {M : Set UnitInterval | MeasurableSet M ∧ ¬ M.Countable ∧ ¬ Mᶜ.Countable}

/-- Explicit definitional formula for `uncountableBiconullBorelUnitInterval`. -/
theorem uncountableBiconullBorelUnitInterval_def :
    uncountableBiconullBorelUnitInterval =
      {M : Set UnitInterval | MeasurableSet M ∧ ¬ M.Countable ∧ ¬ Mᶜ.Countable} :=
  rfl

/-- Membership characterization for `uncountableBiconullBorelUnitInterval`. -/
@[simp, grind =]
theorem mem_uncountableBiconullBorelUnitInterval_iff {M : Set UnitInterval} :
    M ∈ uncountableBiconullBorelUnitInterval ↔
      MeasurableSet M ∧ ¬ M.Countable ∧ ¬ Mᶜ.Countable :=
  Iff.rfl

/-- The compact unit interval $[0, 1]$ is a Polish space. -/
private theorem polishSpace_unitInterval : PolishSpace UnitInterval :=
  isClosed_Icc.polishSpace

/-- The compact unit interval $[0, 1]$ has cardinality continuum $\mathfrak{c}$. -/
theorem mk_unitInterval_eq_continuum : #UnitInterval = 𝔠 :=
  Cardinal.mk_Icc_real zero_lt_one

/-- The compact unit interval $[0, 1]$ is uncountable. -/
theorem not_countable_unitInterval : ¬ Countable UnitInterval := by
  rw [← Cardinal.mk_le_aleph0_iff, mk_unitInterval_eq_continuum, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- Every uncountable Borel subset of $[0, 1]$ has cardinality continuum $\mathfrak{c}$. -/
private theorem mk_eq_continuum_of_measurableSet_not_countable {M : Set UnitInterval}
    (hM : MeasurableSet M) (hunc : ¬ M.Countable) : #M = 𝔠 := by
  have : PolishSpace UnitInterval := polishSpace_unitInterval
  exact hM.analyticSet.mk_eq_continuum_of_not_countable hunc

/-- Removing a subset `S` of cardinality strictly less than $\mathfrak{c}$ from a subset `M` of
cardinality $\mathfrak{c}$ leaves a subset `M \ S` of cardinality $\mathfrak{c}$. -/
private theorem mk_sdiff_eq_continuum_of_lt {M S : Set UnitInterval}
    (hM : #M = 𝔠) (hS : #S < 𝔠) : #(M \ S : Set UnitInterval) = 𝔠 := by
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_set_le _).trans_eq mk_unitInterval_eq_continuum
  · by_contra! hlt
    have hsub : M ⊆ (M \ S) ∪ S := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · exact Or.inl ⟨hx, hxS⟩
    have hle : #M ≤ #(M \ S : Set UnitInterval) + #S :=
      (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
    rw [hM] at hle
    exact (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt hS).not_ge hle

/-- The family `uncountableBiconullBorelUnitInterval` of uncountable Borel subsets of $[0, 1]$ with
uncountable complement has cardinality $\mathfrak{c}$. -/
theorem mk_uncountableBiconullBorelUnitInterval :
    #uncountableBiconullBorelUnitInterval = 𝔠 := by
  have : PolishSpace UnitInterval := polishSpace_unitInterval
  refine le_antisymm ?_ ?_
  · have hcode : ∀ M : uncountableBiconullBorelUnitInterval,
        ∃ α : ℕ → ℕ,
          {z : UnitInterval | (α, z) ∈ Descriptive.universalProjectiveSigma 1 UnitInterval} =
            M.1 := by
      intro M
      have hsig : Descriptive.IsProjectiveSigma 1 M.1 :=
        Descriptive.isProjectiveSigma_one_iff_analyticSet.mpr M.2.1.analyticSet
      exact Descriptive.exists_section_universalProjectiveSigma_eq hsig
    choose code hcode using hcode
    have hcode_inj : Injective code := by
      intro M₁ M₂ heq
      apply Subtype.ext
      rw [← hcode M₁, ← hcode M₂, heq]
    have hbaire : #(ℕ → ℕ) = 𝔠 := by
      rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
    exact (Cardinal.mk_le_of_injective hcode_inj).trans_eq hbaire
  · let seg : Set.Ioo (0 : ℝ) 1 → Set UnitInterval := fun t ↦ {x : UnitInterval | x.1 ≤ t.1}
    have hseg_mem : ∀ t : Set.Ioo (0 : ℝ) 1, seg t ∈ uncountableBiconullBorelUnitInterval := by
      intro t
      have hclosed : IsClosed (seg t) := isClosed_le continuous_subtype_val continuous_const
      refine ⟨hclosed.measurableSet, ?_, ?_⟩
      · intro hcnt
        have himg_eq : (Subtype.val : UnitInterval → ℝ) '' seg t = Set.Icc 0 t.1 := by
          ext r
          simp only [seg, mem_image, mem_ofPred_eq, Subtype.exists, mem_Icc]
          refine ⟨?_, fun ⟨h0, hrt⟩ ↦ ⟨r, ⟨h0, hrt.trans t.2.2.le⟩, hrt, rfl⟩⟩
          rintro ⟨u, ⟨h0, _⟩, hut, rfl⟩
          exact ⟨h0, hut⟩
        have hIcc_cnt : (Set.Icc (0 : ℝ) t.1).Countable := himg_eq ▸ hcnt.image Subtype.val
        exact t.2.1.not_ge (Cardinal.Real.Icc_countable_iff.mp hIcc_cnt)
      · intro hcnt
        have himg_eq : (Subtype.val : UnitInterval → ℝ) '' (seg t)ᶜ = Set.Ioc t.1 1 := by
          ext r
          simp only [seg, mem_image, mem_compl_iff, mem_ofPred_eq, not_le, Subtype.exists, mem_Ioc]
          refine ⟨?_, fun ⟨htr, hr1⟩ ↦ ⟨r, ⟨(t.2.1.trans htr).le, hr1⟩, htr, rfl⟩⟩
          rintro ⟨u, ⟨_, hu1⟩, htu, rfl⟩
          exact ⟨htu, hu1⟩
        have hIoc_cnt : (Set.Ioc t.1 (1 : ℝ)).Countable := himg_eq ▸ hcnt.image Subtype.val
        exact t.2.2.not_ge (Cardinal.Real.Ioc_countable_iff.mp hIoc_cnt)
    let emb : Set.Ioo (0 : ℝ) 1 → uncountableBiconullBorelUnitInterval :=
      fun t ↦ ⟨seg t, hseg_mem t⟩
    have hemb_inj : Injective emb := by
      intro t₁ t₂ heq
      apply Subtype.ext
      have hset : seg t₁ = seg t₂ := congrArg Subtype.val heq
      have hle₁ : t₁.1 ≤ t₂.1 := by
        have hx : (⟨t₁.1, ⟨t₁.2.1.le, t₁.2.2.le⟩⟩ : UnitInterval) ∈ seg t₁ :=
          show t₁.1 ≤ t₁.1 from le_rfl
        rw [hset] at hx
        exact hx
      have hle₂ : t₂.1 ≤ t₁.1 := by
        have hx : (⟨t₂.1, ⟨t₂.2.1.le, t₂.2.2.le⟩⟩ : UnitInterval) ∈ seg t₂ :=
          show t₂.1 ≤ t₂.1 from le_rfl
        rw [← hset] at hx
        exact hx
      exact le_antisymm hle₁ hle₂
    rw [← Cardinal.mk_Ioo_real zero_lt_one]
    exact Cardinal.mk_le_of_injective hemb_inj

/-- Single step of the Aumann–Halmos transfinite construction: given a set `M` in
`uncountableBiconullBorelUnitInterval` and a subset `S` of previously chosen points of cardinality
strictly smaller than $\mathfrak{c}$, there exists a triple `(x, y, z)` of pairwise distinct points
outside `S` with `x, y ∈ M` and `z ∈ Mᶜ`. -/
private theorem exists_disjoint_triple_of_mk_lt_continuum
    (M : uncountableBiconullBorelUnitInterval) {S : Set UnitInterval} (hS : #S < 𝔠) :
    ∃ p : UnitInterval × UnitInterval × UnitInterval,
      p.1 ∈ M.1 ∧ p.2.1 ∈ M.1 ∧ p.2.2 ∈ M.1ᶜ ∧ p.1 ≠ p.2.1 ∧
        p.1 ∉ S ∧ p.2.1 ∉ S ∧ p.2.2 ∉ S := by
  have hM_card : #(M.1 \ S : Set UnitInterval) = 𝔠 :=
    mk_sdiff_eq_continuum_of_lt
      (mk_eq_continuum_of_measurableSet_not_countable M.2.1 M.2.2.1) hS
  have hMc_card : #(M.1ᶜ \ S : Set UnitInterval) = 𝔠 :=
    mk_sdiff_eq_continuum_of_lt
      (mk_eq_continuum_of_measurableSet_not_countable M.2.1.compl M.2.2.2) hS
  have h1lt : (1 : Cardinal) < #(M.1 \ S : Set UnitInterval) := by
    rw [hM_card]
    exact Cardinal.nat_lt_continuum 1
  have hnt : Nontrivial (M.1 \ S : Set UnitInterval) := by
    rw [← not_subsingleton_iff_nontrivial, ← Cardinal.le_one_iff_subsingleton, not_le]
    exact h1lt
  obtain ⟨u, v, huv⟩ := exists_pair_ne (M.1 \ S : Set UnitInterval)
  have hne_zero : #(M.1ᶜ \ S : Set UnitInterval) ≠ 0 := by
    rw [hMc_card]
    exact Cardinal.continuum_ne_zero
  obtain ⟨w, hw⟩ := Cardinal.mk_set_ne_zero_iff.mp hne_zero
  exact ⟨(u.1, v.1, w), u.2.1, v.2.1, hw.1, fun h ↦ huv (Subtype.ext h), u.2.2, v.2.2, hw.2⟩

/-- Existence of the Aumann–Halmos transfinite family of pairwise-disjoint triples
$(x_M, y_M, z_M)$ for $M \in \mathcal{U}$ and the involution $f : [0, 1] \to [0, 1]$ mapping
$x_M \mapsto z_M$, $z_M \mapsto x_M$, and fixing $y_M$ and all points outside
$\bigcup_{M \in \mathcal{U}} \{x_M, y_M, z_M\}$. -/
theorem exists_aumannHalmos_triples_and_involution :
    ∃ (x y z : uncountableBiconullBorelUnitInterval → UnitInterval)
      (f : UnitInterval → UnitInterval),
      (∀ M, x M ∈ M.1 ∧ y M ∈ M.1 ∧ z M ∈ M.1ᶜ ∧ x M ≠ y M) ∧
      (∀ M₁ M₂, M₁ ≠ M₂ →
        Disjoint ({x M₁, y M₁, z M₁} : Set UnitInterval) {x M₂, y M₂, z M₂}) ∧
      (∀ M, f (x M) = z M ∧ f (z M) = x M ∧ f (y M) = y M) ∧
      (∀ w, (∀ M, w ∉ ({x M, y M, z M} : Set UnitInterval)) → f w = w) ∧
      Involutive f := by
  classical
  let U := uncountableBiconullBorelUnitInterval
  obtain ⟨r, hwo, hr⟩ := Cardinal.exists_ord_eq U
  let usedSet : ∀ (M : U), (∀ N : U, r N M → UnitInterval × UnitInterval × UnitInterval) →
      Set UnitInterval :=
    fun M prev ↦
      range (fun N : {N : U // r N M} ↦ (prev N.1 N.2).1) ∪
        range (fun N : {N : U // r N M} ↦ (prev N.1 N.2).2.1) ∪
        range (fun N : {N : U // r N M} ↦ (prev N.1 N.2).2.2)
  have hused_lt : ∀ (M : U)
      (prev : ∀ N : U, r N M → UnitInterval × UnitInterval × UnitInterval),
      #(usedSet M prev) < 𝔠 := by
    intro M prev
    have hI_lt : #{N : U // r N M} < 𝔠 := by
      have hlt : (Ordinal.typein r M).card < #U := Cardinal.card_typein_lt M hr
      rwa [Ordinal.card_typein, mk_uncountableBiconullBorelUnitInterval] at hlt
    have hr₁ : #(range fun N : {N : U // r N M} ↦ (prev N.1 N.2).1) < 𝔠 :=
      Cardinal.mk_range_le.trans_lt hI_lt
    have hr₂ : #(range fun N : {N : U // r N M} ↦ (prev N.1 N.2).2.1) < 𝔠 :=
      Cardinal.mk_range_le.trans_lt hI_lt
    have hr₃ : #(range fun N : {N : U // r N M} ↦ (prev N.1 N.2).2.2) < 𝔠 :=
      Cardinal.mk_range_le.trans_lt hI_lt
    have h₁₂ :
        #((range (fun N : {N : U // r N M} ↦ (prev N.1 N.2).1) ∪
            range (fun N : {N : U // r N M} ↦ (prev N.1 N.2).2.1) : Set UnitInterval)) < 𝔠 :=
      (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hr₁ hr₂)
    exact (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h₁₂ hr₃)
  let step : ∀ (M : U) (prev : ∀ N : U, r N M → UnitInterval × UnitInterval × UnitInterval),
      UnitInterval × UnitInterval × UnitInterval :=
    fun M prev ↦ (exists_disjoint_triple_of_mk_lt_continuum M (hused_lt M prev)).choose
  let triple : U → UnitInterval × UnitInterval × UnitInterval := hwo.wf.fix step
  have htriple_spec : ∀ M : U,
      (triple M).1 ∈ M.1 ∧ (triple M).2.1 ∈ M.1 ∧ (triple M).2.2 ∈ M.1ᶜ ∧
        (triple M).1 ≠ (triple M).2.1 ∧
        (triple M).1 ∉ usedSet M (fun N _ ↦ triple N) ∧
        (triple M).2.1 ∉ usedSet M (fun N _ ↦ triple N) ∧
        (triple M).2.2 ∉ usedSet M (fun N _ ↦ triple N) := by
    intro M
    have hfix : triple M = step M (fun N _ ↦ triple N) := hwo.wf.fix_eq step M
    rw [hfix]
    exact (exists_disjoint_triple_of_mk_lt_continuum M
      (hused_lt M (fun N _ ↦ triple N))).choose_spec
  let x : U → UnitInterval := fun M ↦ (triple M).1
  let y : U → UnitInterval := fun M ↦ (triple M).2.1
  let z : U → UnitInterval := fun M ↦ (triple M).2.2
  have hdisj_lt : ∀ {N M : U}, r N M →
      Disjoint ({x N, y N, z N} : Set UnitInterval) {x M, y M, z M} := by
    intro N M hNM
    have hspec := htriple_spec M
    have hmem_used : ∀ w ∈ ({x N, y N, z N} : Set UnitInterval),
        w ∈ usedSet M (fun K _ ↦ triple K) := by
      intro w hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨⟨N, hNM⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨N, hNM⟩, rfl⟩)
      · exact Or.inr ⟨⟨N, hNM⟩, rfl⟩
    refine Set.disjoint_left.mpr fun w hwN hwM ↦ ?_
    have hw_used := hmem_used w hwN
    rcases hwM with rfl | rfl | rfl
    · exact hspec.2.2.2.2.1 hw_used
    · exact hspec.2.2.2.2.2.1 hw_used
    · exact hspec.2.2.2.2.2.2 hw_used
  have hdisj : ∀ M₁ M₂ : U, M₁ ≠ M₂ →
      Disjoint ({x M₁, y M₁, z M₁} : Set UnitInterval) {x M₂, y M₂, z M₂} := by
    intro M₁ M₂ hne
    by_cases hlt : r M₁ M₂
    · exact hdisj_lt hlt
    · by_cases hgt : r M₂ M₁
      · exact (hdisj_lt hgt).symm
      · exact False.elim (hne (hwo.trichotomous M₁ M₂ hlt hgt))
  have hx_inj : Injective x := by
    intro M₁ M₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj M₁ M₂ hne) (Or.inl rfl) (Or.inl heq)
  have hz_inj : Injective z := by
    intro M₁ M₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hdisj M₁ M₂ hne) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq))
  have hxz_ne : ∀ M₁ M₂ : U, x M₁ ≠ z M₂ := by
    intro M₁ M₂ heq
    by_cases hM : M₁ = M₂
    · subst hM
      have hm : x M₁ ∈ M₁.1 := (htriple_spec M₁).1
      rw [heq] at hm
      exact (htriple_spec M₁).2.2.1 hm
    · exact Set.disjoint_left.mp (hdisj M₁ M₂ hM) (Or.inl rfl) (Or.inr (Or.inr heq))
  have hyx_ne : ∀ M₁ M₂ : U, y M₁ ≠ x M₂ := by
    intro M₁ M₂ heq
    by_cases hM : M₁ = M₂
    · subst hM
      exact (htriple_spec M₁).2.2.2.1 heq.symm
    · exact Set.disjoint_left.mp (hdisj M₁ M₂ hM) (Or.inr (Or.inl rfl)) (Or.inl heq)
  have hyz_ne : ∀ M₁ M₂ : U, y M₁ ≠ z M₂ := by
    intro M₁ M₂ heq
    by_cases hM : M₁ = M₂
    · subst hM
      have hm : y M₁ ∈ M₁.1 := (htriple_spec M₁).2.1
      rw [heq] at hm
      exact (htriple_spec M₁).2.2.1 hm
    · exact Set.disjoint_left.mp (hdisj M₁ M₂ hM) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr heq))
  let f : UnitInterval → UnitInterval := fun w ↦
    if hx : ∃ M : U, w = x M then z hx.choose
    else if hz : ∃ M : U, w = z M then x hz.choose
    else w
  have hfx : ∀ M : U, f (x M) = z M := by
    intro M
    dsimp only [f]
    split_ifs with hx hz
    · exact congrArg z (hx_inj hx.choose_spec.symm)
    · exact False.elim (hx ⟨M, rfl⟩)
    · exact False.elim (hx ⟨M, rfl⟩)
  have hfz : ∀ M : U, f (z M) = x M := by
    intro M
    dsimp only [f]
    split_ifs with hx hz
    · obtain ⟨M', hM'⟩ := hx
      exact False.elim (hxz_ne M' M hM'.symm)
    · exact congrArg x (hz_inj hz.choose_spec.symm)
    · exact False.elim (hz ⟨M, rfl⟩)
  have hfy : ∀ M : U, f (y M) = y M := by
    intro M
    dsimp only [f]
    split_ifs with hx hz
    · obtain ⟨M', hM'⟩ := hx
      exact False.elim (hyx_ne M M' hM')
    · obtain ⟨M', hM'⟩ := hz
      exact False.elim (hyz_ne M M' hM')
    · rfl
  have hf_out : ∀ w : UnitInterval,
      (∀ M : U, w ≠ x M) → (∀ M : U, w ≠ z M) → f w = w := by
    intro w hnx hnz
    dsimp only [f]
    split_ifs with hx hz
    · obtain ⟨M', hM'⟩ := hx
      exact False.elim (hnx M' hM')
    · obtain ⟨M', hM'⟩ := hz
      exact False.elim (hnz M' hM')
    · rfl
  refine ⟨x, y, z, f, ?_, hdisj, fun M ↦ ⟨hfx M, hfz M, hfy M⟩, ?_, ?_⟩
  · intro M
    have hs := htriple_spec M
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · intro w hw
    exact hf_out w (fun M h ↦ hw M (by simp [h])) (fun M h ↦ hw M (by simp [h]))
  · intro w
    by_cases hx : ∃ M : U, w = x M
    · obtain ⟨M, rfl⟩ := hx
      rw [hfx M, hfz M]
    · by_cases hz : ∃ M : U, w = z M
      · obtain ⟨M, rfl⟩ := hz
        rw [hfz M, hfx M]
      · push Not at hx hz
        rw [hf_out w hx hz, hf_out w hx hz]

/-- The Aumann–Halmos involution $f : [0, 1] \to [0, 1]$, mapping $x_M \leftrightarrow z_M$ and
fixing $y_M$ for each $M \in \mathcal{U}$, while fixing all remaining points of $[0, 1]$. -/
noncomputable def aumannHalmosInvolution : UnitInterval → UnitInterval :=
  exists_aumannHalmos_triples_and_involution.choose_spec.choose_spec.choose_spec.choose

/-- The Aumann–Halmos map `aumannHalmosInvolution` is an involution ($f \circ f = \mathrm{id}$). -/
theorem aumannHalmosInvolution_involutive : Involutive aumannHalmosInvolution :=
  exists_aumannHalmos_triples_and_involution.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2

/-- The Aumann–Halmos map `aumannHalmosInvolution` is bijective. -/
theorem aumannHalmosInvolution_bijective : Bijective aumannHalmosInvolution :=
  aumannHalmosInvolution_involutive.bijective

/-- For every $M \in \mathcal{U}$, there exist $x \in M$, $y \in M$, and $z \in M^c$ with
$x \ne y$, $f(x) = z$, $f(z) = x$, and $f(y) = y$. -/
theorem exists_triple_spec_aumannHalmosInvolution (M : uncountableBiconullBorelUnitInterval) :
    ∃ x y z : UnitInterval,
      x ∈ M.1 ∧ y ∈ M.1 ∧ z ∈ M.1ᶜ ∧ x ≠ y ∧
        aumannHalmosInvolution x = z ∧
        aumannHalmosInvolution z = x ∧
        aumannHalmosInvolution y = y := by
  let h := exists_aumannHalmos_triples_and_involution
  let x := h.choose
  let y := h.choose_spec.choose
  let z := h.choose_spec.choose_spec.choose
  have hspec := h.choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨hxM, hyM, hzM, hxy⟩ := hspec.1 M
  obtain ⟨hfx, hfz, hfy⟩ := hspec.2.2.1 M
  exact ⟨x M, y M, z M, hxM, hyM, hzM, hxy, hfx, hfz, hfy⟩

/-- The Aumann–Halmos $\sigma$-algebra $\mathcal{D} = \sigma(f) = \{f^{-1}(B) : B \in \mathcal{B}\}$
on $[0, 1]$, defined as the pullback of the Borel $\sigma$-algebra along
`aumannHalmosInvolution`. -/
@[instance_reducible]
noncomputable def aumannHalmosSigmaAlgebra : MeasurableSpace UnitInterval :=
  MeasurableSpace.comap aumannHalmosInvolution inferInstance

/-- Explicit definitional formula for `aumannHalmosSigmaAlgebra`. -/
theorem aumannHalmosSigmaAlgebra_def :
    aumannHalmosSigmaAlgebra = MeasurableSpace.comap aumannHalmosInvolution inferInstance :=
  rfl

/-- Characterization of measurable sets in `aumannHalmosSigmaAlgebra` as preimages of Borel sets
under `aumannHalmosInvolution`. -/
theorem measurableSet_aumannHalmosSigmaAlgebra_iff {B : Set UnitInterval} :
    MeasurableSet[aumannHalmosSigmaAlgebra] B ↔
      ∃ C : Set UnitInterval, MeasurableSet C ∧ aumannHalmosInvolution ⁻¹' C = B :=
  MeasurableSpace.measurableSet_comap

/-- Because `aumannHalmosInvolution` is an involution, a set $B \subseteq [0, 1]$ is measurable in
`aumannHalmosSigmaAlgebra` if and only if $f^{-1}(B)$ is Borel measurable. -/
@[simp, grind =]
theorem measurableSet_aumannHalmosSigmaAlgebra_iff_preimage {B : Set UnitInterval} :
    MeasurableSet[aumannHalmosSigmaAlgebra] B ↔
      MeasurableSet (aumannHalmosInvolution ⁻¹' B) := by
  rw [measurableSet_aumannHalmosSigmaAlgebra_iff]
  refine ⟨?_, fun h ↦ ⟨aumannHalmosInvolution ⁻¹' B, h, ?_⟩⟩
  · rintro ⟨C, hCm, rfl⟩
    have hpre : aumannHalmosInvolution ⁻¹' (aumannHalmosInvolution ⁻¹' C) = C := by
      ext w
      simp [aumannHalmosInvolution_involutive w]
    rwa [hpre]
  · ext w
    simp [aumannHalmosInvolution_involutive w]

/-- Pullback of any countably generated point-separating $\sigma$-algebra along an injective map is
countably generated and countably separated. -/
private theorem countablyGenerated_and_countablySeparated_comap_of_injective
    {X Y : Type*} [mY : MeasurableSpace Y] [CountablyGenerated Y] [hYsep : SeparatesPoints Y]
    {g : X → Y} (hg : Injective g) :
    @CountablyGenerated X (mY.comap g) ∧ @CountablySeparated X (mY.comap g) := by
  let _ : MeasurableSpace X := mY.comap g
  have hcg : CountablyGenerated X := CountablyGenerated.comap g
  have hsep : SeparatesPoints X :=
    ⟨fun x₁ x₂ hx ↦ hg (@SeparatesPoints.separates Y mY hYsep (g x₁) (g x₂)
      fun s hs hgx₁ ↦ hx (g ⁻¹' s) ⟨s, hs, rfl⟩ hgx₁)⟩
  exact ⟨hcg, countablySeparated_of_separatesPoints⟩

/-- The Aumann–Halmos $\sigma$-algebra $\mathcal{D}$ on $[0, 1]$ is countably generated. -/
theorem countablyGenerated_aumannHalmosSigmaAlgebra :
    @CountablyGenerated UnitInterval aumannHalmosSigmaAlgebra :=
  (countablyGenerated_and_countablySeparated_comap_of_injective
    aumannHalmosInvolution_bijective.injective).1

/-- The Aumann–Halmos $\sigma$-algebra $\mathcal{D}$ on $[0, 1]$ is countably separated. -/
theorem countablySeparated_aumannHalmosSigmaAlgebra :
    @CountablySeparated UnitInterval aumannHalmosSigmaAlgebra :=
  (countablyGenerated_and_countablySeparated_comap_of_injective
    aumannHalmosInvolution_bijective.injective).2

/-- Helper for the Aumann–Halmos intersection calculation: if $E, F \subseteq [0, 1]$ are Borel
sets with $f^{-1}(F) = E$ and $F$ uncountable, then $E \setminus F$ is countable. -/
private theorem countable_sdiff_of_preimage_aumannHalmosInvolution {E F : Set UnitInterval}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hF_unc : ¬ F.Countable)
    (hpre : aumannHalmosInvolution ⁻¹' F = E) :
    (E \ F).Countable := by
  by_contra hdiff_unc
  have hcompl_unc : ¬ (E \ F)ᶜ.Countable := by
    intro hc
    have hsub : F ⊆ (E \ F)ᶜ := fun w hwF hwEF ↦ hwEF.2 hwF
    exact hF_unc (hc.mono hsub)
  let M : uncountableBiconullBorelUnitInterval :=
    ⟨E \ F, hE.diff hF, hdiff_unc, hcompl_unc⟩
  obtain ⟨_, y, _, -, hyM, -, -, -, -, hfy⟩ := exists_triple_spec_aumannHalmosInvolution M
  have hyF : y ∈ F := by
    have hy_pre : y ∈ aumannHalmosInvolution ⁻¹' F := hpre.symm ▸ hyM.1
    simpa only [mem_preimage, hfy] using hy_pre
  exact hyM.2 hyF

/-- The intersection $\mathcal{B} \cap \mathcal{D}$ of the Borel $\sigma$-algebra on $[0, 1]$ with
`aumannHalmosSigmaAlgebra` is the countable-cocountable $\sigma$-algebra on $[0, 1]$. -/
theorem borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable :
    (inferInstance : MeasurableSpace UnitInterval) ⊓ aumannHalmosSigmaAlgebra =
      MeasurableSpace.countableCocountable UnitInterval := by
  refine le_antisymm ?_ ?_
  · intro B ⟨hB, hBD⟩
    let C : Set UnitInterval := aumannHalmosInvolution ⁻¹' B
    have hC : MeasurableSet C := measurableSet_aumannHalmosSigmaAlgebra_iff_preimage.mp hBD
    have hpreBC : aumannHalmosInvolution ⁻¹' C = B := by
      ext w
      simp [C, aumannHalmosInvolution_involutive w]
    rw [MeasurableSpace.measurableSet_countableCocountable_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨hB_unc, hBc_unc⟩ := hnot
    have hC_unc : ¬ C.Countable := by
      intro hCc
      have himg : aumannHalmosInvolution '' C = B :=
        image_preimage_eq B aumannHalmosInvolution_bijective.surjective
      exact hB_unc (himg ▸ hCc.image aumannHalmosInvolution)
    have hBC_cnt : (B \ C).Countable :=
      countable_sdiff_of_preimage_aumannHalmosInvolution hB hC hC_unc hpreBC
    have hCB_cnt : (C \ B).Countable :=
      countable_sdiff_of_preimage_aumannHalmosInvolution hC hB hB_unc rfl
    have hBUC_unc : ¬ (B ∪ C).Countable := fun hc ↦ hB_unc (hc.mono subset_union_left)
    have hBUCc_unc : ¬ (B ∪ C)ᶜ.Countable := by
      intro hc
      have hsub : Bᶜ ⊆ (B ∪ C)ᶜ ∪ (C \ B) := by
        intro w hwBc
        by_cases hwC : w ∈ C
        · exact Or.inr ⟨hwC, hwBc⟩
        · exact Or.inl fun hwBUC ↦ hwBUC.elim hwBc hwC
      exact hBc_unc ((hc.union hCB_cnt).mono hsub)
    let M : uncountableBiconullBorelUnitInterval := ⟨B ∪ C, hB.union hC, hBUC_unc, hBUCc_unc⟩
    obtain ⟨x, _, z, hxM, -, hzMc, -, hfx, -, -⟩ := exists_triple_spec_aumannHalmosInvolution M
    have hzxB : z ∉ B := fun hzB ↦ hzMc (Or.inl hzB)
    have hzxC : z ∉ C := fun hzC ↦ hzMc (Or.inr hzC)
    have hx_notB : x ∉ B := by
      intro hxB
      have hfxC : aumannHalmosInvolution x ∈ C := by
        rw [← hpreBC] at hxB
        exact hxB
      exact hzxC (hfx ▸ hfxC)
    have hx_notC : x ∉ C := by
      intro hxC
      have hfxB : aumannHalmosInvolution x ∈ B := hxC
      exact hzxB (hfx ▸ hfxB)
    exact hxM.elim hx_notB hx_notC
  · have hsingD : @MeasurableSingletonClass UnitInterval aumannHalmosSigmaAlgebra :=
      @measurableSingletonClass_of_countablySeparated UnitInterval aumannHalmosSigmaAlgebra
        countablySeparated_aumannHalmosSigmaAlgebra
    exact le_inf MeasurableSpace.countableCocountable_le_of_measurableSingletonClass
      (@MeasurableSpace.countableCocountable_le_of_measurableSingletonClass UnitInterval
        aumannHalmosSigmaAlgebra hsingD)

/-- The intersection $\mathcal{B} \cap \mathcal{D}$ of the Borel $\sigma$-algebra on $[0, 1]$ with
`aumannHalmosSigmaAlgebra` is not countably separated. -/
theorem not_countablySeparated_borel_inf_aumannHalmosSigmaAlgebra :
    ¬ @CountablySeparated UnitInterval
        ((inferInstance : MeasurableSpace UnitInterval) ⊓ aumannHalmosSigmaAlgebra) := by
  rw [borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable]
  exact (not_countablyGenerated_and_not_countablySeparated_countableCocountable
    not_countable_unitInterval).2

/-- Failure of product-intersection distributivity for the Aumann–Halmos pair $(\mathcal{B},
\mathcal{D})$ on $[0, 1]$:
$((\mathcal{D} \vee \mathcal{B}) \otimes \mathcal{B}) \cap
((\mathcal{D} \vee \mathcal{B}) \otimes \mathcal{D}) \ne
(\mathcal{D} \vee \mathcal{B}) \otimes (\mathcal{D} \cap \mathcal{B})$. -/
theorem sup_prod_inf_ne_aumannHalmosSigmaAlgebra :
    ((aumannHalmosSigmaAlgebra ⊔ inferInstance).prod inferInstance) ⊓
        ((aumannHalmosSigmaAlgebra ⊔ inferInstance).prod aumannHalmosSigmaAlgebra) ≠
      (aumannHalmosSigmaAlgebra ⊔ inferInstance).prod
        (aumannHalmosSigmaAlgebra ⊓ inferInstance) :=
  sup_prod_inf_ne_of_not_countablySeparated_inf inferInstance
    countablySeparated_aumannHalmosSigmaAlgebra
    not_countablySeparated_borel_inf_aumannHalmosSigmaAlgebra

/-! ### Incomparable Non-Partition $\sigma$-Algebras with Infinite Intersection -/

/-- There exist $\sigma$-algebras $\mathcal{F}$ and $\mathcal{G}$ on a set $U$, neither given by a
countable partition, with $\mathcal{F} \cap \mathcal{G}$ infinite and $\mathcal{F}, \mathcal{G}$
incomparable under inclusion, together with a measurable space $(X, \mathcal{A})$ such that
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) \ne
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem exists_non_partition_infinite_inf_incomparable_prod_inf_ne :
    ∃ (U : Type) (mF mG : MeasurableSpace U) (X : Type) (mA : MeasurableSpace X),
      ¬ IsGivenByCountablePartition mF ∧
      ¬ IsGivenByCountablePartition mG ∧
      {s : Set U | MeasurableSet[mF ⊓ mG] s}.Infinite ∧
      ¬ (mF ≤ mG) ∧
      ¬ (mG ≤ mF) ∧
      (mA.prod mF) ⊓ (mA.prod mG) ≠ mA.prod (mF ⊓ mG) := by
  let mF : MeasurableSpace UnitInterval := inferInstance
  let mG : MeasurableSpace UnitInterval := aumannHalmosSigmaAlgebra
  have hnot_part_inf : ¬ IsGivenByCountablePartition (mF ⊓ mG) := by
    rw [borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable]
    exact not_isGivenByCountablePartition_countableCocountable not_countable_unitInterval
  refine ⟨UnitInterval, mF, mG, UnitInterval, mG ⊔ mF, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hF ↦ hnot_part_inf (hF.of_le inf_le_left)
  · exact fun hG ↦ hnot_part_inf (hG.of_le inf_le_right)
  · have : Infinite UnitInterval := by
      rw [← not_finite_iff_infinite]
      intro hfin
      exact not_countable_unitInterval inferInstance
    have hrange_inf : (range (fun u : UnitInterval ↦ ({u} : Set UnitInterval))).Infinite :=
      Set.infinite_range_of_injective Set.singleton_injective
    refine hrange_inf.mono ?_
    rintro _ ⟨u, rfl⟩
    rw [mem_ofPred_eq, borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable,
      MeasurableSpace.measurableSet_countableCocountable_iff]
    exact Or.inl (Set.countable_singleton u)
  · intro hle
    apply not_countablySeparated_borel_inf_aumannHalmosSigmaAlgebra
    rw [inf_eq_left.mpr hle]
    exact inferInstance
  · intro hle
    apply not_countablySeparated_borel_inf_aumannHalmosSigmaAlgebra
    rw [inf_eq_right.mpr hle]
    exact countablySeparated_aumannHalmosSigmaAlgebra
  · rw [inf_comm mF mG]
    exact sup_prod_inf_ne_aumannHalmosSigmaAlgebra

/-! ### Rao–Rao Analytic Non-Borel Bijection Counterexample on $[0, 1]$ -/

/-- Pulling back a countably separated $\sigma$-algebra along an injective map preserves countable
separation. -/
private theorem countablySeparated_comap_of_injective {X Y : Type*} {mY : MeasurableSpace Y}
    (hcs : @CountablySeparated Y mY) {g : X → Y} (hg : Injective g) :
    @CountablySeparated X (mY.comap g) := by
  obtain ⟨S, hSc, hSm, hS⟩ :=
    (@countablySeparated_iff_exists_countable_isSymmetricSeparator Y mY).mp hcs
  refine (@countablySeparated_iff_exists_countable_isSymmetricSeparator X (mY.comap g)).mpr
    ⟨(preimage g) '' S, hSc.image (preimage g), ?_, ?_⟩
  · rintro _ ⟨A, hAS, rfl⟩
    exact ⟨A, hSm A hAS, rfl⟩
  · rw [isSymmetricSeparator_iff]
    intro x₁ x₂ hx
    obtain ⟨A, hAS, hA⟩ := isSymmetricSeparator_iff.mp hS (hg.ne hx)
    exact ⟨g ⁻¹' A, mem_image_of_mem (preimage g) hAS, hA⟩

/-- Pulling back a Blackwell $\sigma$-algebra along a bijection yields a Blackwell space. -/
theorem isBlackwellSpace_comap_of_bijective {X Y : Type*} [mY : MeasurableSpace Y]
    (hY : IsBlackwellSpace Y) {f : X → Y} (hf : Bijective f) :
    @IsBlackwellSpace X (mY.comap f) := by
  let e : X ≃ Y := Equiv.ofBijective f hf
  have he_eq : (e : X → Y) = f := rfl
  rw [← he_eq]
  obtain ⟨hY_cg, hY_sep, hY_max⟩ := isBlackwellSpace_iff_forall_countablySeparated.mp hY
  have hX_cg : @CountablyGenerated X (mY.comap e) := @CountablyGenerated.comap X Y mY hY_cg e
  have hX_sep : @SeparatesPoints X (mY.comap e) :=
    let _ : MeasurableSpace X := mY.comap e
    ⟨fun x₁ x₂ hx ↦ e.injective (@SeparatesPoints.separates Y mY hY_sep (e x₁) (e x₂)
      fun s hs hex₁ ↦ hx (e ⁻¹' s) ⟨s, hs, rfl⟩ hex₁)⟩
  refine (@isBlackwellSpace_iff_forall_countablySeparated X (mY.comap e)).mpr
    ⟨hX_cg, hX_sep, fun mW hW_le hW_cs ↦ ?_⟩
  have hV_le : mW.comap e.symm ≤ mY := by
    calc
      mW.comap e.symm ≤ (mY.comap e).comap e.symm := MeasurableSpace.comap_mono hW_le
      _ = mY.comap (e ∘ e.symm) := MeasurableSpace.comap_comp
      _ = mY := by rw [e.self_comp_symm, MeasurableSpace.comap_id]
  have hV_cs : @CountablySeparated Y (mW.comap e.symm) :=
    countablySeparated_comap_of_injective hW_cs e.symm.injective
  have hV_eq : mW.comap e.symm = mY := hY_max (mW.comap e.symm) hV_le hV_cs
  calc
    mW = mW.comap (e.symm ∘ e) := by rw [e.symm_comp_self, MeasurableSpace.comap_id]
    _ = (mW.comap e.symm).comap e := MeasurableSpace.comap_comp.symm
    _ = mY.comap e := by rw [hV_eq]

/-- For any subset $A \subseteq [0, 1]$ and bijection $f : [0, 1] \to A$, the pullback
$\mathcal{D} = f^{-1}(\mathcal{B}_A)$ of the subspace Borel $\sigma$-algebra on $A$ is countably
separated. -/
theorem countablySeparated_comap_subtype_of_bijective {A : Set UnitInterval} {f : UnitInterval → A}
    (hf : Bijective f) :
    @CountablySeparated UnitInterval (MeasurableSpace.comap f inferInstance) :=
  (countablyGenerated_and_countablySeparated_comap_of_injective hf.injective).2

/-- **Rao–Rao analytic non-Borel intersection theorem**: if $A \subseteq [0, 1]$ is an analytic,
non-Borel subset and $f : [0, 1] \to A$ is a bijection, then the intersection
$\mathcal{B}([0, 1]) \cap f^{-1}(\mathcal{B}_A)$ is not countably separated. -/
theorem not_countablySeparated_borel_inf_comap_analytic_nonBorel
    {A : Set UnitInterval} (hA_an : AnalyticSet A) (hA_nb : ¬ MeasurableSet A)
    {f : UnitInterval → A} (hf : Bijective f) :
    ¬ @CountablySeparated UnitInterval
        ((inferInstance : MeasurableSpace UnitInterval) ⊓
          MeasurableSpace.comap f inferInstance) := by
  intro hcs
  have : PolishSpace UnitInterval := polishSpace_unitInterval
  have : StandardBorelSpace UnitInterval := inferInstance
  have hBD :
      (inferInstance : MeasurableSpace UnitInterval) =
        MeasurableSpace.comap f inferInstance := by
    let mB : MeasurableSpace UnitInterval := inferInstance
    let mA : MeasurableSpace A := inferInstance
    let mD : MeasurableSpace UnitInterval := MeasurableSpace.comap f mA
    obtain ⟨m₀, hm₀_cg, hm₀_sep, hm₀_le⟩ :=
      @exists_countablyGenerated_le_of_countablySeparated UnitInterval (mB ⊓ mD) hcs
    have hm₀_eq_B : m₀ = mB :=
      (@isBlackwellSpace_iff UnitInterval mB).mp isBlackwellSpace_unitInterval |>.2.2 m₀
        (hm₀_le.trans inf_le_left) hm₀_cg hm₀_sep
    have hD_bw : @IsBlackwellSpace UnitInterval mD :=
      @isBlackwellSpace_comap_of_bijective UnitInterval A mA
        (isBlackwellSpace_of_analyticSet_unitInterval hA_an) f hf
    have hm₀_eq_D : m₀ = mD :=
      (@isBlackwellSpace_iff UnitInterval mD).mp hD_bw |>.2.2 m₀
        (hm₀_le.trans inf_le_right) hm₀_cg hm₀_sep
    exact hm₀_eq_B.symm.trans hm₀_eq_D
  have hf_meas : Measurable f := by
    intro s hs
    have hmem : MeasurableSet[MeasurableSpace.comap f inferInstance] (f ⁻¹' s) := ⟨s, hs, rfl⟩
    rwa [← hBD] at hmem
  let g : UnitInterval → UnitInterval := Subtype.val ∘ f
  have hg_meas : Measurable g := measurable_subtype_coe.comp hf_meas
  have hg_inj : Injective g := Subtype.val_injective.comp hf.injective
  have hg_img : MeasurableSet (g '' univ) :=
    MeasurableSet.univ.image_of_measurable_injOn hg_meas hg_inj.injOn
  have hg_eq : g '' univ = A := by
    rw [image_univ, range_comp, hf.surjective.range_eq, image_univ, Subtype.range_coe]
  exact hA_nb (hg_eq ▸ hg_img)

/-- Failure of product-intersection distributivity for the Rao–Rao pair
$(\mathcal{B}([0, 1]), f^{-1}(\mathcal{B}_A))$ associated with any analytic non-Borel subset
$A \subseteq [0, 1]$ and bijection $f : [0, 1] \to A$. -/
theorem sup_prod_inf_ne_of_analytic_nonBorel_bijection
    {A : Set UnitInterval} (hA_an : AnalyticSet A) (hA_nb : ¬ MeasurableSet A)
    {f : UnitInterval → A} (hf : Bijective f) :
    (((MeasurableSpace.comap f inferInstance) ⊔ inferInstance).prod inferInstance) ⊓
        (((MeasurableSpace.comap f inferInstance) ⊔ inferInstance).prod
          (MeasurableSpace.comap f inferInstance)) ≠
      ((MeasurableSpace.comap f inferInstance) ⊔ inferInstance).prod
        ((MeasurableSpace.comap f inferInstance) ⊓ inferInstance) :=
  sup_prod_inf_ne_of_not_countablySeparated_inf inferInstance
    (countablySeparated_comap_subtype_of_bijective hf)
    (not_countablySeparated_borel_inf_comap_analytic_nonBorel hA_an hA_nb hf)

/-- Unconditional existence of an analytic, non-Borel subset $A \subseteq [0, 1]$ together with a
bijection $f : [0, 1] \to A$. -/
theorem exists_analytic_not_measurableSet_bijection_unitInterval :
    ∃ (A : Set UnitInterval) (f : UnitInterval → A),
      AnalyticSet A ∧ ¬ MeasurableSet A ∧ Bijective f := by
  have : PolishSpace UnitInterval := polishSpace_unitInterval
  have hunc : ¬ (univ : Set UnitInterval).Countable := by
    rw [countable_univ_iff]
    exact not_countable_unitInterval
  obtain ⟨A, hAsig, hAnpi⟩ :=
    Descriptive.exists_isProjectiveSigma_not_isProjectivePi_of_polish hunc 1
  have hA_an : AnalyticSet A := Descriptive.isProjectiveSigma_one_iff_analyticSet.mp hAsig
  have hA_nb : ¬ MeasurableSet A := by
    intro hAm
    apply hAnpi
    rw [Descriptive.isProjectivePi_iff, Descriptive.isProjectiveSigma_one_iff_analyticSet]
    exact hAm.compl.analyticSet
  have hA_unc : ¬ A.Countable := fun hc ↦ hA_nb hc.measurableSet
  have hcard : #UnitInterval = #A :=
    mk_unitInterval_eq_continuum.trans (hA_an.mk_eq_continuum_of_not_countable hA_unc).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  exact ⟨A, e, hA_an, hA_nb, e.bijective⟩

/-! ### Countable-Partition Sub-$\sigma$-Algebras on Intersections -/

/-- If every countably generated sub-$\sigma$-algebra of $m_H$ is given by a countable partition,
yet $m_H$ itself is not given by a countable partition, then $m_H$ is not countably separated. -/
theorem not_countablySeparated_of_hasCountablePartitionSubalgebras_not_partition
    {U : Type*} {mH : MeasurableSpace U}
    (hsub : HasCountablePartitionSubalgebras mH) (hnot : ¬ IsGivenByCountablePartition mH) :
    ¬ @CountablySeparated U mH := by
  intro hcs
  obtain ⟨m₀, hm₀_cg, hm₀_sep, hm₀_le⟩ :=
    @exists_countablyGenerated_le_of_countablySeparated U mH hcs
  have hm₀_part : IsGivenByCountablePartition m₀ :=
    hasCountablePartitionSubalgebras_iff.mp hsub m₀ hm₀_le hm₀_cg
  obtain ⟨P, hP_cnt, -, hP_disj, hP_gen⟩ := isGivenByCountablePartition_iff.mp hm₀_part
  have hB_sub : ∀ B ∈ P, B.Subsingleton := by
    intro B hBP x hxB y hyB
    refine @SeparatesPoints.separates U m₀ hm₀_sep x y fun E hEm hxE ↦ ?_
    obtain ⟨S, hSP, rfl⟩ := (hP_gen E).mp hEm
    obtain ⟨B', hB'S, hxB'⟩ := mem_sUnion.mp hxE
    have hBeq : B = B' := by
      by_contra hne
      exact Set.disjoint_left.mp (hP_disj hBP (hSP hB'S) hne) hxB hxB'
    exact mem_sUnion.mpr ⟨B', hB'S, hBeq ▸ hyB⟩
  obtain ⟨S, hSP, huniv⟩ := (hP_gen univ).mp (@MeasurableSet.univ U m₀)
  have huniv_cnt : (univ : Set U).Countable := by
    rw [huniv]
    exact (hP_cnt.mono hSP).sUnion fun B hBS ↦ (hB_sub B (hSP hBS)).countable
  have : Countable U := countable_univ_iff.mp huniv_cnt
  exact hnot (isGivenByCountablePartition_of_countable mH)

/-- If $\mathcal{F}$ and $\mathcal{G}$ are countably separated $\sigma$-algebras on $U$ such that
every countably generated sub-$\sigma$-algebra of $\mathcal{F} \cap \mathcal{G}$ is given by a
countable partition while $\mathcal{F} \cap \mathcal{G}$ itself is not given by a countable
partition, then product-intersection distributivity fails for $\mathcal{A} = \mathcal{G} \vee
\mathcal{F}$:
$((\mathcal{G} \vee \mathcal{F}) \otimes \mathcal{F}) \cap
((\mathcal{G} \vee \mathcal{F}) \otimes \mathcal{G}) \ne
(\mathcal{G} \vee \mathcal{F}) \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem sup_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras
    {U : Type*} {mF mG : MeasurableSpace U}
    (hF : @CountablySeparated U mF) (hG : @CountablySeparated U mG)
    (hsub : HasCountablePartitionSubalgebras (mF ⊓ mG))
    (hnot : ¬ IsGivenByCountablePartition (mF ⊓ mG)) :
    ((mG ⊔ mF).prod mF) ⊓ ((mG ⊔ mF).prod mG) ≠ (mG ⊔ mF).prod (mF ⊓ mG) := by
  have hnot_cs : ¬ @CountablySeparated U (mF ⊓ mG) :=
    not_countablySeparated_of_hasCountablePartitionSubalgebras_not_partition hsub hnot
  rw [inf_comm mF mG]
  exact sup_prod_inf_ne_of_not_countablySeparated_inf hF hG hnot_cs

/-- Existential form: whenever $\mathcal{F}$ and $\mathcal{G}$ are countably separated
$\sigma$-algebras on $U$ whose intersection satisfies `HasCountablePartitionSubalgebras` but not
`IsGivenByCountablePartition`, there exists a measurable space $(X, \mathcal{A})$ for which
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) \ne
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem exists_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras
    {U : Type u} {mF mG : MeasurableSpace U}
    (hF : @CountablySeparated U mF) (hG : @CountablySeparated U mG)
    (hsub : HasCountablePartitionSubalgebras (mF ⊓ mG))
    (hnot : ¬ IsGivenByCountablePartition (mF ⊓ mG)) :
    ∃ (X : Type u) (mA : MeasurableSpace X),
      (mA.prod mF) ⊓ (mA.prod mG) ≠ mA.prod (mF ⊓ mG) :=
  ⟨U, mG ⊔ mF, sup_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras
    hF hG hsub hnot⟩

/-- Concrete witness for the negative clause on countable-partition sub-$\sigma$-algebras: there
exist measurable spaces $(X, \mathcal{A})$ and $\sigma$-algebras $\mathcal{F}, \mathcal{G}$ on $U$
such that every countably generated sub-$\sigma$-algebra of $\mathcal{F} \cap \mathcal{G}$ is
given by a countable partition, $\mathcal{F} \cap \mathcal{G}$ itself is not given by a countable
partition, and $(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) \ne
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem exists_hasCountablePartitionSubalgebras_inf_and_prod_inf_ne :
    ∃ (X U : Type) (mA : MeasurableSpace X) (mF mG : MeasurableSpace U),
      HasCountablePartitionSubalgebras (mF ⊓ mG) ∧
      ¬ IsGivenByCountablePartition (mF ⊓ mG) ∧
      (mA.prod mF) ⊓ (mA.prod mG) ≠ mA.prod (mF ⊓ mG) := by
  let mF : MeasurableSpace UnitInterval := inferInstance
  let mG : MeasurableSpace UnitInterval := aumannHalmosSigmaAlgebra
  have hsub : HasCountablePartitionSubalgebras (mF ⊓ mG) := by
    rw [borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable]
    exact hasCountablePartitionSubalgebras_countableCocountable UnitInterval
  have hnot : ¬ IsGivenByCountablePartition (mF ⊓ mG) := by
    rw [borel_inf_aumannHalmosSigmaAlgebra_eq_countableCocountable]
    exact not_isGivenByCountablePartition_countableCocountable not_countable_unitInterval
  exact ⟨UnitInterval, UnitInterval, mG ⊔ mF, mF, mG, hsub, hnot,
    sup_prod_inf_ne_of_countablySeparated_hasCountablePartitionSubalgebras
      inferInstance countablySeparated_aumannHalmosSigmaAlgebra hsub hnot⟩

end Papers.arxiv_2208_01428
