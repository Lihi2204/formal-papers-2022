module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
public import TauCeti.RepresentationTheory.CharacterTable.Table
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import PaperLib.RepresentationTheory.Induction.Gallagher
import Mathlib.Algebra.Group.TransferInstance
import TauCeti.RepresentationTheory.CharacterTable.External.Basic
import TauCeti.RepresentationTheory.Induction.Clifford.Equivalence
import TauCeti.RepresentationTheory.Induction.Clifford.Surjectivity

/-!
# Counting Irreducible Characters by Degree and the Clifford–Gallagher Formula

For a finite group `G` and a natural number `k`, let `N_k(G)`
(`Papers.arxiv_2201_07071.numIrredCharOfDegree G k`)
denote the number of irreducible complex characters of `G` of degree `k`. This module establishes
the fundamental counting properties of `N_k(G)` (invariance under group isomorphism, degree-zero
vanishing, the degree-one count `|Group.Abelianization G| = [G : [G, G]]`, abelian groups, direct
products with an abelian factor, divisibility by `|G|`, and the degree-square sum identity) and
proves the Clifford–Gallagher decomposition formula for finite semidirect products `G = N ⋊ H` with
an abelian normal subgroup `N`:
$$
N_k(G) = \sum_{\mu \in \Omega}
  \begin{cases}
    N_{k / [H : H_\mu]}(H_\mu) & \text{if } [H : H_\mu] \mid k, \\
    0 & \text{otherwise},
  \end{cases}
$$
where `Ω` is a complete set of `H`-orbit representatives in `Hom(N, ℂˣ)` and
`H_μ = Papers.arxiv_2201_07071.linearCharStabilizer H μ` is the stabilizer of `μ` in `H`.

## Main declarations

* `Papers.arxiv_2201_07071.numIrredCharOfDegree`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_def`: number `N_k(G)` of
  irreducible complex characters of a finite group `G` of degree `k`.
* `Papers.arxiv_2201_07071.numIrredCharOfDegree_zero`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_congr`: vanishing at degree
  `0` and invariance under multiplicative group isomorphism.
* `Papers.arxiv_2201_07071.numIrredCharOfDegree_one_eq_card_abelianization`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_one_eq_index_commutator`: degree-one counts
  `N_1(G) = |Group.Abelianization G| = (commutator G).index`.
* `Papers.arxiv_2201_07071.numIrredCharOfDegree_eq_zero_of_isMulCommutative_of_ne_one`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_one_of_isMulCommutative`,
  `Papers.arxiv_2201_07071.numIrredCharOfDegree_prod_of_isMulCommutative`: abelian groups and
  direct products with
  an abelian factor.
* `Papers.arxiv_2201_07071.numIrredCharOfDegree_eq_zero_of_not_dvd`,
  `Papers.arxiv_2201_07071.sum_numIrredCharOfDegree_mul_sq_eq_card`: divisibility vanishing and
  the sum-of-squares
  identity `∑ k ∈ range (|G| + 1), N_k(G) * k ^ 2 = |G|`.
* `Papers.arxiv_2201_07071.linearCharStabilizer`,
  `Papers.arxiv_2201_07071.mem_linearCharStabilizer_iff`: stabilizer in `H` of a
  complex linear character `μ : N →* ℂˣ` under conjugation.
* `Papers.arxiv_2201_07071.numIrredCharOfDegree_eq_sum_of_abelian_normal_complement`:
  Clifford–Gallagher degree
  counting formula for a finite group `G` split as an abelian normal subgroup `N` and complement
  `H`.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`:
  - Section 1 (Introduction): `Papers.arxiv_2201_07071.numIrredCharOfDegree` (`N_k(G)`).
  - Section 3 (unnumbered Clifford–Gallagher display): `linearCharStabilizer`,
    `Papers.arxiv_2201_07071.numIrredCharOfDegree_eq_sum_of_abelian_normal_complement`.
-/

public section


namespace Papers.arxiv_2201_07071

open CategoryTheory MonoidalCategory TauCeti

universe u v

/-! ### 1. Counting Irreducible Complex Characters by Degree -/

section IsoHelper

variable {G : Type u} [Group G]

private lemma isIrreducible_comp_mulEquiv {H : Type v} [Group H] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible]
    (e : H ≃* G) : Representation.IsIrreducible (ρ.comp e.toMonoidHom) := by
  let eSub : Subrepresentation (ρ.comp e.toMonoidHom) ≃o Subrepresentation ρ :=
    { toFun W := ⟨W.toSubmodule, fun g _ hv ↦ by
        have hmem : ρ (e (e.symm g)) _ ∈ W.toSubmodule := W.apply_mem_toSubmodule (e.symm g) hv
        rwa [e.apply_symm_apply] at hmem⟩
      invFun W := ⟨W.toSubmodule, fun h _ hv ↦ W.apply_mem_toSubmodule (e h) hv⟩
      left_inv _ := Subrepresentation.toSubmodule_injective rfl
      right_inv _ := Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.isSimpleOrder_iff eSub).mpr hρ

private lemma comp_mem_irreducibleCharacters {H : Type v} [Group H]
    (e : H ≃* G) {f : G → ℂ} (hf : f ∈ irreducibleCharacters ℂ G) :
    f ∘ e ∈ irreducibleCharacters ℂ H := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hf
  have hirr : Representation.IsIrreducible (ρ.comp e.toMonoidHom) :=
    @isIrreducible_comp_mulEquiv G _ H _ _ _ _ ρ hρ e
  exact mem_irreducibleCharacters_iff.mpr ⟨n, ρ.comp e.toMonoidHom, hirr, funext fun _ ↦ rfl⟩

end IsoHelper

section BasicCount

/-- The number `N_k(G)` of irreducible complex characters of a finite group `G` having
degree `k`. -/
noncomputable def numIrredCharOfDegree (G : Type u) [Group G] [Finite G] (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦ characterDegree ℂ i = k).card

/-- Defining formula for `numIrredCharOfDegree`. -/
theorem numIrredCharOfDegree_def (G : Type u) [Group G] [Finite G] (k : ℕ) :
    numIrredCharOfDegree G k =
      (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
        characterDegree ℂ i = k).card :=
  (rfl)

/-- Taking a direct product with a finite abelian group `A` multiplies `N_k(G)` by `|A|`. -/
theorem numIrredCharOfDegree_prod_of_isMulCommutative (G : Type u) (A : Type v)
    [Group G] [Finite G] [Group A] [Finite A] [IsMulCommutative A] (k : ℕ) :
    numIrredCharOfDegree (G × A) k = Nat.card A * numIrredCharOfDegree G k := by
  let f : Fin (Nat.card (ConjClasses (G × A))) →
      Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses A)) :=
    fun j ↦ (Representation.existsUnique_nonempty_equiv_externalTensor
      (irreducibleRepresentation ℂ j)).choose
  have hf_spec (j : Fin (Nat.card (ConjClasses (G × A)))) :
      Nonempty ((irreducibleRepresentation ℂ j).Equiv
        ((irreducibleRepresentation ℂ (f j).1).externalTensor
          (irreducibleRepresentation ℂ (f j).2))) :=
    (Representation.existsUnique_nonempty_equiv_externalTensor
      (irreducibleRepresentation ℂ j)).choose_spec.1
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h12
    have he₁ := (hf_spec j₁).some
    have he₂ := (hf_spec j₂).some
    rw [h12] at he₁
    exact (TauCeti.Representation.nonempty_equiv_iff_eq (irreducibleRepresentation ℂ)
      (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)).mp ⟨he₁.trans he₂.symm⟩
  have hf_surj : Function.Surjective f := by
    intro p
    have hirr : ((irreducibleRepresentation ℂ p.1).externalTensor
        (irreducibleRepresentation ℂ p.2)).IsIrreducible :=
      Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
    have hmem := character_mem_irreducibleCharacters
      ((irreducibleRepresentation ℂ p.1).externalTensor (irreducibleRepresentation ℂ p.2))
    obtain ⟨j, hj⟩ := exists_irreducibleCharacter_eq ℂ hmem
    refine ⟨j, ?_⟩
    have hchar : ((irreducibleRepresentation ℂ p.1).externalTensor
        (irreducibleRepresentation ℂ p.2)).character =
        (irreducibleRepresentation ℂ j).character := by
      rw [character_irreducibleRepresentation, hj]
    have heq := Representation.nonempty_equiv_of_character_eq_of_isIrreducible
      ((irreducibleRepresentation ℂ p.1).externalTensor (irreducibleRepresentation ℂ p.2))
      (irreducibleRepresentation ℂ j) hchar
    exact ((Representation.existsUnique_nonempty_equiv_externalTensor
      (irreducibleRepresentation ℂ j)).choose_spec.2 p heq).symm
  let φ : Fin (Nat.card (ConjClasses (G × A))) ≃
      Fin (Nat.card (ConjClasses G)) × Fin (Nat.card (ConjClasses A)) :=
    Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hdeg (j : Fin (Nat.card (ConjClasses (G × A)))) :
      characterDegree ℂ j = characterDegree ℂ (φ j).1 := by
    have hrank := (hf_spec j).some.toLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun, Module.finrank_tensorProduct] at hrank
    have hφ : φ j = f j := rfl
    rw [hφ, hrank, characterDegree_eq_one_of_isMulCommutative (f j).2, mul_one]
  have hcard :
      (Finset.univ.filter fun j : Fin (Nat.card (ConjClasses (G × A))) ↦
        characterDegree ℂ j = k).card =
      ((Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
        characterDegree ℂ i = k) ×ˢ
        (Finset.univ : Finset (Fin (Nat.card (ConjClasses A))))).card := by
    refine Finset.card_equiv φ fun j ↦ ?_
    simp [hdeg j]
  have hconjA : Nat.card (ConjClasses A) = Nat.card A :=
    (isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ)).mp inferInstance
  rw [numIrredCharOfDegree_def, hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    hconjA, ← numIrredCharOfDegree_def, mul_comm]

variable {G : Type u} [Group G] [Finite G]

/-- No irreducible complex character of a finite group has degree `0`. -/
@[simp, grind =]
theorem numIrredCharOfDegree_zero : numIrredCharOfDegree G 0 = 0 := by
  rw [numIrredCharOfDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  exact (characterDegree_pos ℂ i).ne'

/-- Isomorphic finite groups have the same number of irreducible complex characters of each
degree `k`. -/
theorem numIrredCharOfDegree_congr {H : Type v} [Group H] [Finite H] (e : G ≃* H) (k : ℕ) :
    numIrredCharOfDegree G k = numIrredCharOfDegree H k := by
  let eIrr : irreducibleCharacters ℂ G ≃ irreducibleCharacters ℂ H :=
    { toFun f := ⟨f.1 ∘ e.symm, comp_mem_irreducibleCharacters e.symm f.2⟩
      invFun g := ⟨g.1 ∘ e, comp_mem_irreducibleCharacters e g.2⟩
      left_inv f := Subtype.ext (funext fun x ↦ by simp)
      right_inv g := Subtype.ext (funext fun y ↦ by simp) }
  let φ : Fin (Nat.card (ConjClasses G)) ≃ Fin (Nat.card (ConjClasses H)) :=
    (finEquivIrreducibleCharacters ℂ G).trans (eIrr.trans (finEquivIrreducibleCharacters ℂ H).symm)
  have hdeg (i : Fin (Nat.card (ConjClasses G))) :
      characterDegree ℂ (φ i) = characterDegree ℂ i := by
    have hφ : φ i = (finEquivIrreducibleCharacters ℂ H).symm
        (eIrr (finEquivIrreducibleCharacters ℂ G i)) := rfl
    have hchar : irreducibleCharacter ℂ (φ i) = irreducibleCharacter ℂ i ∘ e.symm := by
      rw [hφ]
      have h1 := congrArg Subtype.val ((finEquivIrreducibleCharacters ℂ H).apply_symm_apply
        (eIrr (finEquivIrreducibleCharacters ℂ G i)))
      rw [coe_finEquivIrreducibleCharacters_apply] at h1
      exact h1.trans (by dsimp [eIrr]; rw [coe_finEquivIrreducibleCharacters_apply])
    have h1 := congrFun hchar 1
    simp only [irreducibleCharacter_one, Function.comp_apply, map_one] at h1
    exact Nat.cast_injective h1
  rw [numIrredCharOfDegree_def, numIrredCharOfDegree_def]
  refine Finset.card_equiv φ fun i ↦ ?_
  simp [hdeg i]

/-- The number of degree-one irreducible complex characters of `G` equals
`|Group.Abelianization G|`. -/
theorem numIrredCharOfDegree_one_eq_card_abelianization :
    numIrredCharOfDegree G 1 = Nat.card (Group.Abelianization G) := by
  rw [numIrredCharOfDegree_def, ← linearDegreeRows_def ℂ G,
    card_linearDegreeRows_eq_card_abelianization]

/-- The number of degree-one irreducible complex characters of `G` equals `(commutator G).index`. -/
theorem numIrredCharOfDegree_one_eq_index_commutator :
    numIrredCharOfDegree G 1 = (commutator G).index := by
  rw [numIrredCharOfDegree_def, ← linearDegreeRows_def ℂ G,
    card_linearDegreeRows_eq_index_commutator]

/-- Every irreducible complex character of a finite abelian group has degree `1`, so `N_k(G) = 0`
for all `k ≠ 1`. -/
theorem numIrredCharOfDegree_eq_zero_of_isMulCommutative_of_ne_one [IsMulCommutative G]
    {k : ℕ} (hk : k ≠ 1) : numIrredCharOfDegree G k = 0 := by
  rw [numIrredCharOfDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  rw [characterDegree_eq_one_of_isMulCommutative i]
  exact hk.symm

/-- A finite abelian group `G` has exactly `|G|` irreducible complex characters of degree `1`. -/
theorem numIrredCharOfDegree_one_of_isMulCommutative [IsMulCommutative G] :
    numIrredCharOfDegree G 1 = Nat.card G := by
  have hall : linearDegreeRows ℂ G = Finset.univ :=
    (isMulCommutative_iff_linearDegreeRows_eq_univ (k := ℂ)).mp inferInstance
  have hconj : Nat.card (ConjClasses G) = Nat.card G :=
    (isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ)).mp inferInstance
  rw [numIrredCharOfDegree_def, ← linearDegreeRows_def ℂ G, hall, Finset.card_univ,
    Fintype.card_fin, hconj]

/-- If `k` does not divide `|G|`, then `G` has no irreducible complex characters of degree `k`. -/
theorem numIrredCharOfDegree_eq_zero_of_not_dvd {k : ℕ} (hk : ¬ k ∣ Nat.card G) :
    numIrredCharOfDegree G k = 0 := by
  rw [numIrredCharOfDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hdeg
  exact hk (hdeg ▸ characterDegree_dvd_card ℂ i)

/-- The sum over `0 ≤ k ≤ |G|` of `N_k(G) * k ^ 2` equals `|G|`. -/
theorem sum_numIrredCharOfDegree_mul_sq_eq_card :
    ∑ k ∈ Finset.range (Nat.card G + 1), numIrredCharOfDegree G k * k ^ 2 = Nat.card G := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))),
      characterDegree ℂ i ∈ Finset.range (Nat.card G + 1) := by
    intro i _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_of_dvd Nat.card_pos (characterDegree_dvd_card ℂ i)
  have hfib :
      ∑ k ∈ Finset.range (Nat.card G + 1),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.card (ConjClasses G)) ↦
          characterDegree ℂ i = k), characterDegree ℂ i ^ 2 =
        Nat.card G :=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ characterDegree ℂ i ^ 2)).trans
      (sum_characterDegree_sq_eq_card (k := ℂ) (G := G))
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hfib
  have hinner :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Nat.card (ConjClasses G)) ↦
          characterDegree ℂ i = k), characterDegree ℂ i ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (Nat.card (ConjClasses G)) ↦
          characterDegree ℂ i = k), k ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hinner, Finset.sum_const, smul_eq_mul, ← numIrredCharOfDegree_def]

end BasicCount

/-! ### 2. Stabilizer of a Linear Character in a Complement -/

section LinearCharStabilizer

variable {G : Type u} [Group G] {N : Subgroup G} [N.Normal]

/-- The stabilizer in a subgroup `H ≤ G` of a complex linear character `μ : N →* ℂˣ` under the
conjugation action `(h · μ)(n) = μ(h⁻¹ n h)`. -/
def linearCharStabilizer (H : Subgroup G) (μ : N →* ℂˣ) : Subgroup H where
  carrier := {h : H | ∀ n : N, μ (MulAut.conjNormal (h : G)⁻¹ n) = μ n}
  one_mem' n := by simp
  mul_mem' {h₁ h₂} hh₁ hh₂ n := by
    have hmul : MulAut.conjNormal ((h₁ * h₂ : H) : G)⁻¹ n =
        MulAut.conjNormal (h₂ : G)⁻¹ (MulAut.conjNormal (h₁ : G)⁻¹ n) := by
      ext
      simp [mul_assoc]
    rw [hmul, hh₂, hh₁]
  inv_mem' {h} hh n := by
    have hinv : MulAut.conjNormal ((h⁻¹ : H) : G)⁻¹ n = MulAut.conjNormal (h : G) n := by
      ext
      simp
    rw [hinv]
    have hcancel : MulAut.conjNormal (h : G)⁻¹ (MulAut.conjNormal (h : G) n) = n := by
      ext
      simp
    simpa [hcancel] using (hh (MulAut.conjNormal (h : G) n)).symm

/-- An element `h : H` lies in `linearCharStabilizer H μ` if and only if
`μ (h⁻¹ n h) = μ n` for all `n : N`. -/
@[simp, grind =]
theorem mem_linearCharStabilizer_iff {H : Subgroup G} {μ : N →* ℂˣ} {h : H} :
    h ∈ linearCharStabilizer H μ ↔ ∀ n : N, μ (MulAut.conjNormal (h : G)⁻¹ n) = μ n :=
  Iff.rfl

end LinearCharStabilizer

/-! ### 3. Clifford–Gallagher Formula for Semidirect Products -/

section ComplementHelpers

variable {G : Type} [Group G] {N H : Subgroup G} [N.Normal]

/-- Quotient isomorphism `H ≃* G ⧸ N` when `N ⊴ G`, `N ⊓ H = ⊥`, and `N ⊔ H = ⊤`. -/
private noncomputable def complementQuotientEquiv (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) :
    H ≃* (G ⧸ N) := by
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext h
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, f]
    refine ⟨fun hn ↦ ?_, fun h1 ↦ by subst h1; exact N.one_mem⟩
    have hmem : (h : G) ∈ N ⊓ H := ⟨hn, h.2⟩
    rw [hInf, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  have hsurj : Function.Surjective f := by
    have hle : N ⊔ H ≤ f.range.comap (QuotientGroup.mk' N) := by
      refine sup_le ?_ ?_
      · intro n hn
        refine ⟨1, ?_⟩
        rw [map_one]
        exact ((QuotientGroup.eq_one_iff n).mpr hn).symm
      · intro h hh
        exact ⟨⟨h, hh⟩, rfl⟩
    rw [hSup] at hle
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact hle (Subgroup.mem_top g)
  exact MulEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- Projection `G →* H` along a normal complement `N ⊴ G`. -/
private noncomputable def complementProjH (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) : G →* H :=
  (complementQuotientEquiv hInf hSup).symm.toMonoidHom.comp (QuotientGroup.mk' N)

private lemma complementProjH_apply_mem_H (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) (h : H) :
    complementProjH hInf hSup (h : G) = h :=
  (complementQuotientEquiv hInf hSup).symm_apply_apply h

private lemma complementProjH_surjective (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) :
    Function.Surjective (complementProjH hInf hSup) :=
  fun h ↦ ⟨(h : G), complementProjH_apply_mem_H hInf hSup h⟩

private lemma mem_N_iff_complementProjH_eq_one (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) (g : G) :
    g ∈ N ↔ complementProjH hInf hSup g = 1 := by
  simp only [complementProjH, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    EmbeddingLike.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

private lemma inv_projH_mul_mem_N (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) (g : G) :
    ((complementProjH hInf hSup g : H) : G)⁻¹ * g ∈ N := by
  rw [mem_N_iff_complementProjH_eq_one hInf hSup, map_mul, map_inv,
    complementProjH_apply_mem_H, inv_mul_cancel]

private lemma conjNormalFDRep_ofLinearCharacter (g : G) (μ : N →* ℂˣ) :
    conjNormalFDRep g (FDRep.ofLinearCharacter (k := ℂ) μ) =
      FDRep.ofLinearCharacter (k := ℂ) (μ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) :=
  FDRep.actionRes_obj_ofLinearCharacter (MulAut.conjNormal g⁻¹).toMonoidHom μ

end ComplementHelpers

section SubgroupOfHelpers

variable {G : Type} [Group G] {N T : Subgroup G}

/-- Canonical isomorphism `N ≃* N.subgroupOf T` for `N ≤ T`. -/
private def subgroupOfEquivOfLe (hle : N ≤ T) : N ≃* N.subgroupOf T where
  toFun n := ⟨⟨n.1, hle n.2⟩, n.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma liesOver_comp_mulEquiv {A B C : Type} [Group A] [Group B] [Group C]
    (e : A ≃* B) {φ : B →* C} {V : FDRep ℂ B} {W : FDRep ℂ C} (h : W.LiesOver φ V) :
    W.LiesOver (φ.comp e.toMonoidHom) ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj V) := by
  obtain ⟨f, hf⟩ := FDRep.liesOver_iff.mp h
  have hf' : (Action.res (FGModuleCat ℂ) e.toMonoidHom).map f ≠ 0 := fun h0 ↦ hf <| by
    apply Action.Hom.ext; apply FGModuleCat.hom_ext; ext x
    exact ConcreteCategory.congr_hom h0 x
  have htgt :
      (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj ((Action.res (FGModuleCat ℂ) φ).obj W) =
        (Action.res (FGModuleCat ℂ) (φ.comp e.toMonoidHom)).obj W := by
    rw [← Functor.comp_obj, ← MonoidHom.actionRes_comp]
  let g := (Action.res (FGModuleCat ℂ) e.toMonoidHom).map f ≫ (eqToIso htgt).hom
  refine FDRep.liesOver_iff.mpr ⟨g, fun h0 ↦ hf' ?_⟩
  have h1 := congrArg (fun k ↦ k ≫ (eqToIso htgt).inv) h0
  simpa only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id, Limits.zero_comp] using h1

private lemma liesOver_subgroupOf_iff (hle : N ≤ T) (μ : N →* ℂˣ) (W : FDRep ℂ T) :
    let eNT := subgroupOfEquivOfLe hle
    W.LiesOver (Subgroup.inclusion hle) (FDRep.ofLinearCharacter (k := ℂ) μ) ↔
      W.LiesOver (N.subgroupOf T).subtype
        (FDRep.ofLinearCharacter (k := ℂ) (μ.comp eNT.symm.toMonoidHom)) := by
  intro eNT
  constructor
  · intro h
    have h' := liesOver_comp_mulEquiv eNT.symm h
    have hsrc : (Action.res (FGModuleCat ℂ) eNT.symm.toMonoidHom).obj
        (FDRep.ofLinearCharacter (k := ℂ) μ) =
        FDRep.ofLinearCharacter (k := ℂ) (μ.comp eNT.symm.toMonoidHom) :=
      FDRep.actionRes_obj_ofLinearCharacter eNT.symm.toMonoidHom μ
    have hhom : (Subgroup.inclusion hle).comp eNT.symm.toMonoidHom =
        (N.subgroupOf T).subtype := rfl
    rwa [hsrc, hhom] at h'
  · intro h
    have h' := liesOver_comp_mulEquiv eNT h
    have hsrc : (Action.res (FGModuleCat ℂ) eNT.toMonoidHom).obj
        (FDRep.ofLinearCharacter (k := ℂ) (μ.comp eNT.symm.toMonoidHom)) =
        FDRep.ofLinearCharacter (k := ℂ) μ := by
      rw [FDRep.actionRes_obj_ofLinearCharacter]
      exact congrArg FDRep.ofLinearCharacter (MonoidHom.ext fun _ ↦ rfl)
    have hhom : (N.subgroupOf T).subtype.comp eNT.toMonoidHom = Subgroup.inclusion hle := rfl
    rwa [hsrc, hhom] at h'

end SubgroupOfHelpers

section NormalOrbitHelpers

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal]

private lemma simple_actionRes_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (U : FDRep ℂ B) [Simple U] :
    Simple ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj U) := by
  rw [FDRep.simple_iff_isIrreducible]
  have hU : Representation.IsIrreducible U.ρ := FDRep.isIrreducible_of_simple U
  have hρ : FDRep.ρ ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj U) =
      U.ρ.comp e.toMonoidHom := rfl
  rw [hρ]
  exact @isIrreducible_comp_mulEquiv B _ A _ _ _ _ U.ρ hU e

private lemma actionRes_mulEquiv_symm_obj {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (U : FDRep ℂ B) :
    (Action.res (FGModuleCat ℂ) e.symm.toMonoidHom).obj
      ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj U) = U := by
  rw [← Functor.comp_obj, ← MonoidHom.actionRes_comp]
  have hc : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id B :=
    MonoidHom.ext e.apply_symm_apply
  rw [hc, MonoidHom.actionRes_id]
  rfl

private lemma nonempty_iso_of_actionRes_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    {U₁ U₂ : FDRep ℂ B}
    (h : Nonempty ((Action.res (FGModuleCat ℂ) e.toMonoidHom).obj U₁ ≅
      (Action.res (FGModuleCat ℂ) e.toMonoidHom).obj U₂)) :
    Nonempty (U₁ ≅ U₂) := by
  obtain ⟨iso⟩ := h
  exact ⟨(eqToIso (actionRes_mulEquiv_symm_obj e U₁)).symm ≪≫
    (Action.res (FGModuleCat ℂ) e.symm.toMonoidHom).mapIso iso ≪≫
    eqToIso (actionRes_mulEquiv_symm_obj e U₂)⟩

/-- Any two simple `N`-constituents of a simple `G`-representation are `G`-conjugate. -/
private lemma exists_conj_of_liesOver_of_liesOver (W : FDRep ℂ G) [Simple W]
    {V₁ V₂ : FDRep ℂ N} [Simple V₁] [Simple V₂]
    (h₁ : W.LiesOver N.subtype V₁) (h₂ : W.LiesOver N.subtype V₂) :
    ∃ g : G, Nonempty (V₂ ≅ conjNormalFDRep g V₁) := by
  have hW : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have mkAtom : ∀ {V : FDRep ℂ N} [Simple V], W.LiesOver N.subtype V →
      ∃ σ : Subrepresentation (W.ρ.comp N.subtype),
        IsAtom σ ∧ Nonempty (V ≅ FDRep.of σ.toRepresentation) := by
    intro V _ hL
    have hV : Representation.IsIrreducible V.ρ := FDRep.isIrreducible_of_simple V
    obtain ⟨fCat, hfCat⟩ := FDRep.liesOver_iff.mp hL
    let f : Representation.IntertwiningMap V.ρ (W.ρ.comp N.subtype) :=
      ((FDRep.forget₂HomLinearEquiv V (N.resFDRep W)).symm fCat).hom
    have hf0 : f ≠ 0 := fun h0 ↦ hfCat <| by
      apply Action.Hom.ext; ext v; exact DFunLike.congr_fun h0 v
    have hfinj : Function.Injective f := (hV.injective_or_eq_zero f).resolve_right hf0
    have hf_inter (n : N) (v : V) : f.toLinearMap (V.ρ n v) = (W.ρ.comp N.subtype) n (f v) :=
      LinearMap.congr_fun (f.isIntertwining' n) v
    let σ : Subrepresentation (W.ρ.comp N.subtype) :=
      ⟨LinearMap.range f.toLinearMap, fun n _ hv ↦ by
        obtain ⟨v, rfl⟩ := hv
        exact ⟨V.ρ n v, hf_inter n v⟩⟩
    let eLin : V ≃ₗ[ℂ] σ.toSubmodule := LinearEquiv.ofInjective f.toLinearMap hfinj
    let eRep : Representation.Equiv V.ρ σ.toRepresentation :=
      Representation.Equiv.mk eLin fun n ↦ LinearMap.ext fun v ↦ Subtype.ext (hf_inter n v)
    have hσirr : σ.toRepresentation.IsIrreducible :=
      Representation.isIrreducible_of_linearEquiv eRep.toLinearEquiv
        eRep.toIntertwiningMap.isIntertwining hV
    have hσatom : IsAtom σ := by
      rw [← Subrepresentation.isSimpleModule_asSubmodule_iff,
        ← σ.asModuleEquivAsSubmodule.isSimpleModule_iff,
        ← _root_.Representation.irreducible_iff_isSimpleModule_asModule]
      exact hσirr
    exact ⟨σ, hσatom, nonempty_fdRepIso_iff.mpr ⟨eRep⟩⟩
  obtain ⟨σ₁, hσ₁, ⟨e₁⟩⟩ := mkAtom h₁
  obtain ⟨σ₂, hσ₂, ⟨e₂⟩⟩ := mkAtom h₂
  obtain ⟨g, ⟨eMod⟩⟩ :=
    @Representation.exists_nonempty_linearEquiv_conjSubrep ℂ G W _ _ _ _ N _ W.ρ hW σ₁ σ₂ hσ₁ hσ₂
  have eRep2 : Nonempty (FDRep.of σ₂.toRepresentation ≅
      FDRep.of (Representation.conjSubrep W.ρ g σ₁).toRepresentation) := by
    let eAs : _root_.Representation.asModule σ₂.toRepresentation ≃ₗ[MonoidAlgebra ℂ N]
        _root_.Representation.asModule (Representation.conjSubrep W.ρ g σ₁).toRepresentation :=
      (Subrepresentation.asModuleEquivAsSubmodule σ₂).trans
        (eMod.trans (Subrepresentation.asModuleEquivAsSubmodule _).symm)
    exact nonempty_fdRepIso_iff.mpr ⟨Representation.equivOfAsModuleLinearEquiv eAs⟩
  refine ⟨g, ⟨e₂ ≪≫ eRep2.some ≪≫ _root_.Representation.fdRepIsoConjSubrep W.ρ g σ₁ ≪≫
    (conjNormalFDRepFunctor g).mapIso e₁.symm⟩⟩

private lemma liesOver_of_liesOver_conjNormalFDRep (W : FDRep ℂ G) {V : FDRep ℂ N} (g : G)
    (h : W.LiesOver N.subtype (conjNormalFDRep g V)) : W.LiesOver N.subtype V := by
  obtain ⟨f, hf⟩ := FDRep.liesOver_iff.mp h
  have hf' : (conjNormalFDRepFunctor g⁻¹).map f ≠ 0 := by
    intro h0
    apply hf
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    ext v
    exact ConcreteCategory.congr_hom h0 v
  have hinv : conjNormalFDRep g⁻¹ (conjNormalFDRep g V) = V := by
    rw [← conjNormalFDRep_mul, inv_mul_cancel, conjNormalFDRep_one]
  obtain ⟨eW⟩ := mem_inertia_iff.mp (FDRep.inertia_resFDRep W N ▸ Subgroup.mem_top g⁻¹)
  let φ := (eqToIso hinv).inv ≫ (conjNormalFDRepFunctor g⁻¹).map f ≫ eW.hom
  refine FDRep.liesOver_iff.mpr ⟨φ, fun h0 ↦ hf' ?_⟩
  have h1 := congrArg (fun k ↦ (eqToIso hinv).hom ≫ k) h0
  simp only [φ, Limits.comp_zero, Iso.hom_inv_id_assoc] at h1
  exact (cancel_mono eW.hom).mp (h1.trans Limits.zero_comp.symm)

private lemma simple_fdRep_of {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ A V) [ρ.IsIrreducible] :
    Simple (FDRep.of ρ) := by
  have : Representation.IsIrreducible (FDRep.of ρ).ρ := by
    rw [FDRep.of_ρ']
    infer_instance
  exact FDRep.simple_of_isIrreducible (FDRep.of ρ)

private lemma nonempty_iso_of_character_eq {A : Type} [Group A] [Finite A]
    (X Y : FDRep ℂ A) [Simple X] [Simple Y] (h : X.character = Y.character) :
    Nonempty (X ≅ Y) := by
  have _ : Representation.IsIrreducible X.ρ := FDRep.isIrreducible_of_simple X
  have _ : Representation.IsIrreducible Y.ρ := FDRep.isIrreducible_of_simple Y
  exact nonempty_fdRepIso_iff.mpr
    (Representation.nonempty_equiv_of_character_eq_of_isIrreducible Y.ρ X.ρ h.symm)

end NormalOrbitHelpers

section AbelianComplementHelpers

variable {G : Type} [Group G] {N H : Subgroup G} [N.Normal] [IsMulCommutative N]

private lemma conjNormal_inv_eq_projH (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) (g : G) (n : N) :
    MulAut.conjNormal g⁻¹ n = MulAut.conjNormal ((complementProjH hInf hSup g : H) : G)⁻¹ n := by
  let h : H := complementProjH hInf hSup g
  let m : N := ⟨(h : G)⁻¹ * g, inv_projH_mul_mem_N hInf hSup g⟩
  have hg : g = (h : G) * (m : G) := by simp [m, h]
  have h1 : MulAut.conjNormal g⁻¹ n =
      MulAut.conjNormal (m : G)⁻¹ (MulAut.conjNormal (h : G)⁻¹ n) := by
    ext
    simp [hg, mul_assoc]
  rw [h1]
  have hm : MulAut.conjNormal (m : G)⁻¹ (MulAut.conjNormal (h : G)⁻¹ n) =
      m⁻¹ * MulAut.conjNormal (h : G)⁻¹ n * m := by
    ext
    simp
  rw [hm, mul_comm' m⁻¹, mul_assoc, inv_mul_cancel, mul_one]

private lemma mem_inertia_ofLinearCharacter_iff_projH (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) (g : G) :
    g ∈ inertia (FDRep.ofLinearCharacter (k := ℂ) μ) ↔
      complementProjH hInf hSup g ∈ linearCharStabilizer H μ := by
  rw [mem_inertia_iff, conjNormalFDRep_ofLinearCharacter,
    FDRep.nonempty_iso_ofLinearCharacter_iff, mem_linearCharStabilizer_iff, MonoidHom.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, conjNormal_inv_eq_projH hInf hSup g n]

private lemma inertia_ofLinearCharacter_eq_comap (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) :
    inertia (FDRep.ofLinearCharacter (k := ℂ) μ) =
      (linearCharStabilizer H μ).comap (complementProjH hInf hSup) := by
  ext g
  rw [Subgroup.mem_comap]
  exact mem_inertia_ofLinearCharacter_iff_projH hInf hSup μ g

private lemma index_inertia_ofLinearCharacter (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) :
    (inertia (FDRep.ofLinearCharacter (k := ℂ) μ)).index =
      (linearCharStabilizer H μ).index := by
  rw [inertia_ofLinearCharacter_eq_comap hInf hSup μ,
    Subgroup.index_comap_of_surjective _ (complementProjH_surjective hInf hSup)]

/-- Canonical isomorphism `inertia (ofLinearCharacter μ) ⧸ N ≃* linearCharStabilizer H μ`. -/
private noncomputable def inertiaQuotientEquivStab (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) :
    (inertia (FDRep.ofLinearCharacter (k := ℂ) μ) ⧸
        N.subgroupOf (inertia (FDRep.ofLinearCharacter (k := ℂ) μ))) ≃*
      linearCharStabilizer H μ := by
  let T := inertia (FDRep.ofLinearCharacter (k := ℂ) μ)
  let φ : T →* linearCharStabilizer H μ :=
    { toFun t := ⟨complementProjH hInf hSup t.1,
        (mem_inertia_ofLinearCharacter_iff_projH hInf hSup μ t.1).mp t.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _) }
  have hsurj : Function.Surjective φ := by
    intro h
    have hmem : ((h.1 : H) : G) ∈ T := by
      rw [mem_inertia_ofLinearCharacter_iff_projH hInf hSup μ, complementProjH_apply_mem_H]
      exact h.2
    exact ⟨⟨(h.1 : G), hmem⟩, Subtype.ext (complementProjH_apply_mem_H hInf hSup h.1)⟩
  have hker : φ.ker = N.subgroupOf T := by
    ext t
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Subtype.ext_iff, Subgroup.coe_one, ← mem_N_iff_complementProjH_eq_one hInf hSup]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Canonical linear extension of `μ : N →* ℂˣ` to `inertia (FDRep.ofLinearCharacter μ)`,
sending `h * n` (with `h ∈ H_μ`, `n ∈ N`) to `μ n`. -/
private noncomputable def canonicalLinearExtension (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) :
    inertia (FDRep.ofLinearCharacter (k := ℂ) μ) →* ℂˣ where
  toFun t := μ ⟨((complementProjH hInf hSup t.1 : H) : G)⁻¹ * t.1,
    inv_projH_mul_mem_N hInf hSup t.1⟩
  map_one' := by
    refine (congrArg μ (Subtype.ext ?_)).trans (map_one μ)
    simp
  map_mul' t₁ t₂ := by
    let h₁ : H := complementProjH hInf hSup t₁.1
    let h₂ : H := complementProjH hInf hSup t₂.1
    let n₁ : N := ⟨(h₁ : G)⁻¹ * t₁.1, inv_projH_mul_mem_N hInf hSup t₁.1⟩
    let n₂ : N := ⟨(h₂ : G)⁻¹ * t₂.1, inv_projH_mul_mem_N hInf hSup t₂.1⟩
    have hprod :
        (⟨((complementProjH hInf hSup (t₁ * t₂).1 : H) : G)⁻¹ * (t₁ * t₂).1,
          inv_projH_mul_mem_N hInf hSup (t₁ * t₂).1⟩ : N) =
        MulAut.conjNormal (h₂ : G)⁻¹ n₁ * n₂ := by
      ext
      simp only [Subgroup.coe_mul, map_mul, mul_inv_rev, MulAut.conjNormal_apply,
        inv_inv, h₁, h₂, n₁, n₂]
      group
    rw [hprod, map_mul]
    have ht₂ : h₂ ∈ linearCharStabilizer H μ :=
      (mem_inertia_ofLinearCharacter_iff_projH hInf hSup μ t₂.1).mp t₂.2
    rw [(mem_linearCharStabilizer_iff.mp ht₂) n₁]

private lemma canonicalLinearExtension_res_iso (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) :
    let T := inertia (FDRep.ofLinearCharacter (k := ℂ) μ)
    let N_T := N.subgroupOf T
    let eNT := subgroupOfEquivOfLe (le_inertia (FDRep.ofLinearCharacter (k := ℂ) μ))
    Nonempty (N_T.resFDRep (FDRep.ofLinearCharacter (k := ℂ)
        (canonicalLinearExtension hInf hSup μ)) ≅
      FDRep.ofLinearCharacter (k := ℂ) (μ.comp eNT.symm.toMonoidHom)) := by
  intro T N_T eNT
  have hcomp : (canonicalLinearExtension hInf hSup μ).comp N_T.subtype =
      μ.comp eNT.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    have hker : complementProjH hInf hSup x.1.1 = 1 :=
      (mem_N_iff_complementProjH_eq_one hInf hSup x.1.1).mp x.2
    have harg : (⟨((complementProjH hInf hSup x.1.1 : H) : G)⁻¹ * x.1.1,
        inv_projH_mul_mem_N hInf hSup x.1.1⟩ : N) = eNT.symm x := by
      ext
      simp [hker, eNT, subgroupOfEquivOfLe]
    exact congrArg μ harg
  change Nonempty ((Action.res (FGModuleCat ℂ) N_T.subtype).obj
      (FDRep.ofLinearCharacter (k := ℂ) (canonicalLinearExtension hInf hSup μ)) ≅ _)
  rw [FDRep.actionRes_obj_ofLinearCharacter, hcomp]
  exact ⟨Iso.refl _⟩

end AbelianComplementHelpers

section CliffordGallagherType0

variable {G : Type} [Group G] [Finite G] {N H : Subgroup G} [N.Normal] [IsMulCommutative N]

/-- Packaged representation `Ind_{T_μ}^G (B_μ ⊗ Inf(U_j))` in the Clifford–Gallagher construction
over `G : Type`. -/
private noncomputable def cliffordGallagherRep (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) (j : Fin (Nat.card (ConjClasses (linearCharStabilizer H μ)))) : FDRep ℂ G :=
  let Vμ : FDRep ℂ N := FDRep.ofLinearCharacter (k := ℂ) μ
  let eQ := inertiaQuotientEquivStab hInf hSup μ
  let Bμ : FDRep ℂ (inertia Vμ) :=
    FDRep.ofLinearCharacter (k := ℂ) (canonicalLinearExtension hInf hSup μ)
  let Uμj : FDRep ℂ (inertia Vμ ⧸ N.subgroupOf (inertia Vμ)) :=
    (Action.res (FGModuleCat ℂ) eQ.toMonoidHom).obj (FDRep.of (irreducibleRepresentation ℂ j))
  indFDRep (Bμ ⊗ inflFDRep (N.subgroupOf (inertia Vμ)) Uμj)

private lemma simple_cliffordGallagherRep (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) (j : Fin (Nat.card (ConjClasses (linearCharStabilizer H μ)))) :
    Simple (cliffordGallagherRep hInf hSup μ j) := by
  let Vμ : FDRep ℂ N := FDRep.ofLinearCharacter (k := ℂ) μ
  let eQ := inertiaQuotientEquivStab hInf hSup μ
  let Uμj : FDRep ℂ (inertia Vμ ⧸ N.subgroupOf (inertia Vμ)) :=
    (Action.res (FGModuleCat ℂ) eQ.toMonoidHom).obj (FDRep.of (irreducibleRepresentation ℂ j))
  let WT : FDRep ℂ (inertia Vμ) :=
    FDRep.ofLinearCharacter (k := ℂ) (canonicalLinearExtension hInf hSup μ) ⊗
      inflFDRep (N.subgroupOf (inertia Vμ)) Uμj
  have _ : Simple (FDRep.of (irreducibleRepresentation ℂ j)) :=
    simple_fdRep_of (irreducibleRepresentation ℂ j)
  have _ : Simple Uμj := simple_actionRes_mulEquiv eQ (FDRep.of (irreducibleRepresentation ℂ j))
  have _ : Nontrivial Uμj := (FDRep.isIrreducible_of_simple Uμj).nontrivial
  have _ : Simple WT :=
    gallagher_simple_tensor_infl (canonicalLinearExtension_res_iso hInf hSup μ) Uμj
  have hWT_lies : WT.LiesOver (Subgroup.inclusion (le_inertia Vμ)) Vμ :=
    (liesOver_subgroupOf_iff (le_inertia Vμ) μ WT).mpr
      (gallagher_liesOver_tensor_infl (canonicalLinearExtension_res_iso hInf hSup μ) Uμj)
  exact FDRep.simple_indFDRep_of_inertia Vμ WT hWT_lies

private lemma finrank_cliffordGallagherRep (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (μ : N →* ℂˣ) (j : Fin (Nat.card (ConjClasses (linearCharStabilizer H μ)))) :
    Module.finrank ℂ (cliffordGallagherRep hInf hSup μ j) =
      (linearCharStabilizer H μ).index * characterDegree ℂ j := by
  let Vμ : FDRep ℂ N := FDRep.ofLinearCharacter (k := ℂ) μ
  let eQ := inertiaQuotientEquivStab hInf hSup μ
  let Bμ : FDRep ℂ (inertia Vμ) :=
    FDRep.ofLinearCharacter (k := ℂ) (canonicalLinearExtension hInf hSup μ)
  let Uμj : FDRep ℂ (inertia Vμ ⧸ N.subgroupOf (inertia Vμ)) :=
    (Action.res (FGModuleCat ℂ) eQ.toMonoidHom).obj (FDRep.of (irreducibleRepresentation ℂ j))
  change Module.finrank ℂ (indFDRep (Bμ ⊗ inflFDRep (N.subgroupOf (inertia Vμ)) Uμj)) = _
  have hfinWT :
      Module.finrank ℂ (Bμ ⊗ inflFDRep (N.subgroupOf (inertia Vμ)) Uμj : FDRep ℂ (inertia Vμ)) =
        characterDegree ℂ j := by
    change Module.finrank ℂ
      (TensorProduct ℂ Bμ (inflFDRep (N.subgroupOf (inertia Vμ)) Uμj)) = _
    rw [Module.finrank_tensorProduct, FDRep.finrank_ofLinearCharacter, one_mul, finrank_inflFDRep]
    exact Module.finrank_fin_fun ℂ
  rw [finrank_indFDRep, index_inertia_ofLinearCharacter hInf hSup μ, hfinWT]

/-- Forward map of the Clifford–Gallagher bijection indexing `Irr(G)` by
`Σ μ : Ω, Irr(linearCharStabilizer H μ)`. -/
private noncomputable def cliffordGallagherIndex (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (Ω : Finset (N →* ℂˣ))
    (p : Σ μ : Ω, Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1)))) :
    Fin (Nat.card (ConjClasses G)) :=
  have _ := simple_cliffordGallagherRep hInf hSup p.1.1 p.2
  (finEquivIrreducibleCharacters ℂ G).symm
    ⟨(cliffordGallagherRep hInf hSup p.1.1 p.2).character,
      FDRep.character_mem_irreducibleCharacters (cliffordGallagherRep hInf hSup p.1.1 p.2)⟩

private lemma irreducibleCharacter_cliffordGallagherIndex (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (Ω : Finset (N →* ℂˣ))
    (p : Σ μ : Ω, Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1)))) :
    irreducibleCharacter ℂ (cliffordGallagherIndex hInf hSup Ω p) =
      (cliffordGallagherRep hInf hSup p.1.1 p.2).character := by
  have _ := simple_cliffordGallagherRep hInf hSup p.1.1 p.2
  have h1 := congrArg Subtype.val ((finEquivIrreducibleCharacters ℂ G).apply_symm_apply
    ⟨(cliffordGallagherRep hInf hSup p.1.1 p.2).character,
      FDRep.character_mem_irreducibleCharacters (cliffordGallagherRep hInf hSup p.1.1 p.2)⟩)
  simpa only [coe_finEquivIrreducibleCharacters_apply, cliffordGallagherIndex] using h1

private lemma characterDegree_cliffordGallagherIndex (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (Ω : Finset (N →* ℂˣ))
    (p : Σ μ : Ω, Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1)))) :
    characterDegree ℂ (cliffordGallagherIndex hInf hSup Ω p) =
      (linearCharStabilizer H p.1.1).index * characterDegree ℂ p.2 := by
  have h1 := congrFun (irreducibleCharacter_cliffordGallagherIndex hInf hSup Ω p) 1
  simp only [irreducibleCharacter_one] at h1
  have hchar1 : (cliffordGallagherRep hInf hSup p.1.1 p.2).character 1 =
      (Module.finrank ℂ (cliffordGallagherRep hInf hSup p.1.1 p.2) : ℂ) :=
    Representation.char_one (cliffordGallagherRep hInf hSup p.1.1 p.2).ρ
  rw [hchar1] at h1
  exact Nat.cast_injective
    (h1.trans (congrArg Nat.cast (finrank_cliffordGallagherRep hInf hSup p.1.1 p.2)))

private lemma cliffordGallagherIndex_injective (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (Ω : Finset (N →* ℂˣ))
    (hΩ : ∀ χ : N →* ℂˣ, ∃! μ ∈ Ω, ∃ h : H, ∀ n : N,
      χ n = μ (MulAut.conjNormal (h : G)⁻¹ n)) :
    Function.Injective (cliffordGallagherIndex hInf hSup Ω) := by
  let V : (N →* ℂˣ) → FDRep ℂ N := fun μ ↦ FDRep.ofLinearCharacter (k := ℂ) μ
  let eQ : ∀ μ : N →* ℂˣ,
      (inertia (V μ) ⧸ N.subgroupOf (inertia (V μ))) ≃* linearCharStabilizer H μ :=
    fun μ ↦ inertiaQuotientEquivStab hInf hSup μ
  let U : ∀ (μ : N →* ℂˣ), Fin (Nat.card (ConjClasses (linearCharStabilizer H μ))) →
      FDRep ℂ (inertia (V μ) ⧸ N.subgroupOf (inertia (V μ))) :=
    fun μ j ↦ (Action.res (FGModuleCat ℂ) (eQ μ).toMonoidHom).obj
      (FDRep.of (irreducibleRepresentation ℂ j))
  let WT : ∀ (μ : N →* ℂˣ), Fin (Nat.card (ConjClasses (linearCharStabilizer H μ))) →
      FDRep ℂ (inertia (V μ)) :=
    fun μ j ↦ FDRep.ofLinearCharacter (k := ℂ) (canonicalLinearExtension hInf hSup μ) ⊗
      inflFDRep (N.subgroupOf (inertia (V μ))) (U μ j)
  have hU_simple : ∀ μ j, Simple (U μ j) := fun μ j ↦ by
    have _ := simple_fdRep_of (irreducibleRepresentation ℂ j)
    exact simple_actionRes_mulEquiv (eQ μ) (FDRep.of (irreducibleRepresentation ℂ j))
  have hWT_simple : ∀ μ j, Simple (WT μ j) := fun μ j ↦ by
    have _ := hU_simple μ j
    exact gallagher_simple_tensor_infl (canonicalLinearExtension_res_iso hInf hSup μ) (U μ j)
  have hWT_lies : ∀ μ j, (WT μ j).LiesOver (Subgroup.inclusion (le_inertia (V μ))) (V μ) :=
    fun μ j ↦ by
      have _ := hU_simple μ j
      have _ : Nontrivial (U μ j) := (FDRep.isIrreducible_of_simple (U μ j)).nontrivial
      exact (liesOver_subgroupOf_iff (le_inertia (V μ)) μ (WT μ j)).mpr
        (gallagher_liesOver_tensor_infl (canonicalLinearExtension_res_iso hInf hSup μ) (U μ j))
  have hWG_lies : ∀ μ j, (cliffordGallagherRep hInf hSup μ j).LiesOver N.subtype (V μ) :=
    fun μ j ↦ FDRep.liesOver_indFDRep_of_inertia (V μ) (WT μ j) (hWT_lies μ j)
  rintro ⟨⟨μ₁, hμ₁⟩, j₁⟩ ⟨⟨μ₂, hμ₂⟩, j₂⟩ heq
  have _ := simple_cliffordGallagherRep hInf hSup μ₁ j₁
  have _ := simple_cliffordGallagherRep hInf hSup μ₂ j₂
  have hch : (cliffordGallagherRep hInf hSup μ₁ j₁).character =
      (cliffordGallagherRep hInf hSup μ₂ j₂).character :=
    (irreducibleCharacter_cliffordGallagherIndex hInf hSup Ω ⟨⟨μ₁, hμ₁⟩, j₁⟩).symm.trans
      ((congrArg (irreducibleCharacter ℂ) heq).trans
        (irreducibleCharacter_cliffordGallagherIndex hInf hSup Ω ⟨⟨μ₂, hμ₂⟩, j₂⟩))
  obtain ⟨eG⟩ := nonempty_iso_of_character_eq
    (cliffordGallagherRep hInf hSup μ₁ j₁) (cliffordGallagherRep hInf hSup μ₂ j₂) hch
  have hμeq : μ₁ = μ₂ := by
    have hlies2 : (cliffordGallagherRep hInf hSup μ₁ j₁).LiesOver N.subtype (V μ₂) :=
      (hWG_lies μ₂ j₂).of_iso_left eG.symm
    obtain ⟨g, ⟨eg⟩⟩ := exists_conj_of_liesOver_of_liesOver
      (cliffordGallagherRep hInf hSup μ₁ j₁) (hWG_lies μ₁ j₁) hlies2
    rw [conjNormalFDRep_ofLinearCharacter] at eg
    have hchar_eq := (FDRep.nonempty_iso_ofLinearCharacter_iff μ₂ _).mp ⟨eg⟩
    have hmatch₁ : ∃ h : H, ∀ n : N, μ₂ n = μ₁ (MulAut.conjNormal (h : G)⁻¹ n) :=
      ⟨complementProjH hInf hSup g, fun n ↦ by
        have hn : μ₂ n = μ₁ (MulAut.conjNormal g⁻¹ n) := DFunLike.congr_fun hchar_eq n
        rwa [conjNormal_inv_eq_projH hInf hSup g n] at hn⟩
    have hmatch₂ : ∃ h : H, ∀ n : N, μ₂ n = μ₂ (MulAut.conjNormal (h : G)⁻¹ n) :=
      ⟨1, fun n ↦ by simp⟩
    exact (hΩ μ₂).unique ⟨hμ₁, hmatch₁⟩ ⟨hμ₂, hmatch₂⟩
  subst hμeq
  have _ := hWT_simple μ₁ j₁
  have _ := hWT_simple μ₁ j₂
  have hWT_iso : Nonempty (WT μ₁ j₁ ≅ WT μ₁ j₂) :=
    FDRep.nonempty_iso_of_liesOver_inertia_of_nonempty_iso_indFDRep
      (V μ₁) (WT μ₁ j₁) (WT μ₁ j₂) (hWT_lies μ₁ j₁) (hWT_lies μ₁ j₂) ⟨eG⟩
  have hU_iso : Nonempty (U μ₁ j₁ ≅ U μ₁ j₂) :=
    (gallagher_nonempty_iso_tensor_infl_iff (canonicalLinearExtension_res_iso hInf hSup μ₁)
      (U μ₁ j₁) (U μ₁ j₂)).mp hWT_iso
  have hRep_iso : Nonempty (FDRep.of (irreducibleRepresentation ℂ j₁) ≅
      FDRep.of (irreducibleRepresentation ℂ j₂)) :=
    nonempty_iso_of_actionRes_mulEquiv (eQ μ₁) hU_iso
  have hj : j₁ = j₂ :=
    (TauCeti.Representation.nonempty_equiv_iff_eq (irreducibleRepresentation ℂ)
      (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ)).mp
      (nonempty_fdRepIso_iff.mp hRep_iso)
  subst hj
  rfl

private lemma cliffordGallagherIndex_surjective (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤)
    (Ω : Finset (N →* ℂˣ))
    (hΩ : ∀ χ : N →* ℂˣ, ∃! μ ∈ Ω, ∃ h : H, ∀ n : N,
      χ n = μ (MulAut.conjNormal (h : G)⁻¹ n)) :
    Function.Surjective (cliffordGallagherIndex hInf hSup Ω) := by
  let V : (N →* ℂˣ) → FDRep ℂ N := fun μ ↦ FDRep.ofLinearCharacter (k := ℂ) μ
  let eQ : ∀ μ : N →* ℂˣ,
      (inertia (V μ) ⧸ N.subgroupOf (inertia (V μ))) ≃* linearCharStabilizer H μ :=
    fun μ ↦ inertiaQuotientEquivStab hInf hSup μ
  let B : ∀ μ : N →* ℂˣ, FDRep ℂ (inertia (V μ)) :=
    fun μ ↦ FDRep.ofLinearCharacter (k := ℂ) (canonicalLinearExtension hInf hSup μ)
  let U : ∀ (μ : N →* ℂˣ), Fin (Nat.card (ConjClasses (linearCharStabilizer H μ))) →
      FDRep ℂ (inertia (V μ) ⧸ N.subgroupOf (inertia (V μ))) :=
    fun μ j ↦ (Action.res (FGModuleCat ℂ) (eQ μ).toMonoidHom).obj
      (FDRep.of (irreducibleRepresentation ℂ j))
  intro i
  let W : FDRep ℂ G := FDRep.of (irreducibleRepresentation ℂ i)
  have _ : Simple W := simple_fdRep_of (irreducibleRepresentation ℂ i)
  have _ : Nontrivial W := (FDRep.isIrreducible_of_simple W).nontrivial
  obtain ⟨σ, hσ⟩ := _root_.Representation.exists_isAtom (W.ρ.comp N.subtype)
  have _ : Representation.IsIrreducible σ.toRepresentation :=
    Representation.isIrreducible_toRepresentation_of_isAtom hσ
  let V₀ : FDRep ℂ N := FDRep.of σ.toRepresentation
  have _ : Simple V₀ := simple_fdRep_of σ.toRepresentation
  have hW_lies_V₀ : W.LiesOver N.subtype V₀ := FDRep.liesOver_of_ne_bot W N.subtype hσ.1
  obtain ⟨χ, hχ⟩ := FDRep.exists_character_eq_of_commute V₀ fun x y ↦ by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm' x y]
  obtain ⟨eV₀⟩ := nonempty_iso_of_character_eq V₀ (V χ) (by
    rw [hχ]; funext n; exact (FDRep.char_ofLinearCharacter χ n).symm)
  have hW_lies_χ : W.LiesOver N.subtype (V χ) := hW_lies_V₀.of_iso_right eV₀
  obtain ⟨μ, ⟨hμΩ, h, hh⟩, -⟩ := hΩ χ
  have hVχ_eq : V χ = conjNormalFDRep (h : G) (V μ) := by
    dsimp only [V]
    rw [conjNormalFDRep_ofLinearCharacter]
    exact congrArg FDRep.ofLinearCharacter (MonoidHom.ext hh)
  rw [hVχ_eq] at hW_lies_χ
  have hW_lies_μ : W.LiesOver N.subtype (V μ) :=
    liesOver_of_liesOver_conjNormalFDRep W (h : G) hW_lies_χ
  obtain ⟨W', _, hW'lies, ⟨eInd⟩⟩ :=
    FDRep.exists_simple_liesOver_inertia_nonempty_iso_indFDRep (V μ) W hW_lies_μ
  have hW'liesT := (liesOver_subgroupOf_iff (le_inertia (V μ)) μ W').mp hW'lies
  obtain ⟨U₀, _, ⟨eGal⟩⟩ :=
    gallagher_exists_simple_iso_tensor_infl (canonicalLinearExtension_res_iso hInf hSup μ)
      W' hW'liesT
  let U' : FDRep ℂ (linearCharStabilizer H μ) :=
    (Action.res (FGModuleCat ℂ) (eQ μ).symm.toMonoidHom).obj U₀
  have _ : Simple U' := simple_actionRes_mulEquiv (eQ μ).symm U₀
  obtain ⟨j, hj⟩ :=
    exists_irreducibleCharacter_eq ℂ (FDRep.character_mem_irreducibleCharacters U')
  have hUj_iso : Nonempty (U μ j ≅ U₀) := by
    have _ := simple_fdRep_of (irreducibleRepresentation ℂ j)
    obtain ⟨eU'⟩ := nonempty_iso_of_character_eq (FDRep.of (irreducibleRepresentation ℂ j)) U'
      ((character_irreducibleRepresentation ℂ j).trans hj)
    exact ⟨(Action.res (FGModuleCat ℂ) (eQ μ).toMonoidHom).mapIso eU' ≪≫
      eqToIso (actionRes_mulEquiv_symm_obj (eQ μ).symm U₀)⟩
  obtain ⟨eU⟩ := hUj_iso
  have eWT : B μ ⊗ inflFDRep (N.subgroupOf (inertia (V μ))) (U μ j) ≅ W' :=
    (Iso.refl (B μ) ⊗ᵢ inflFDRepIso (N.subgroupOf (inertia (V μ))) eU) ≪≫ eGal
  obtain ⟨eWG⟩ := nonempty_iso_indFDRep eWT
  have eTotal : cliffordGallagherRep hInf hSup μ j ≅ W := eWG ≪≫ eInd
  refine ⟨⟨⟨μ, hμΩ⟩, j⟩, irreducibleCharacter_injective ℂ ?_⟩
  rw [irreducibleCharacter_cliffordGallagherIndex]
  exact (FDRep.char_iso eTotal).trans (character_irreducibleRepresentation ℂ i)

/-- Core Clifford–Gallagher degree-counting theorem for a finite group `G : Type` split as an
abelian normal subgroup `N` and complement `H`. -/
private theorem numIrredCharOfDegree_eq_sum_of_abelian_normal_complement_type0
    (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) (Ω : Finset (N →* ℂˣ))
    (hΩ : ∀ χ : N →* ℂˣ, ∃! μ ∈ Ω, ∃ h : H, ∀ n : N,
      χ n = μ (MulAut.conjNormal (h : G)⁻¹ n))
    (k : ℕ) :
    numIrredCharOfDegree G k =
      ∑ μ ∈ Ω,
        if (linearCharStabilizer H μ).index ∣ k then
          numIrredCharOfDegree (linearCharStabilizer H μ) (k / (linearCharStabilizer H μ).index)
        else 0 := by
  classical
  let Φ : (Σ μ : Ω, Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1)))) ≃
      Fin (Nat.card (ConjClasses G)) :=
    Equiv.ofBijective (cliffordGallagherIndex hInf hSup Ω)
      ⟨cliffordGallagherIndex_injective hInf hSup Ω hΩ,
        cliffordGallagherIndex_surjective hInf hSup Ω hΩ⟩
  rw [numIrredCharOfDegree_def]
  have hcard :
      (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
        characterDegree ℂ i = k).card =
      (Finset.univ.filter fun p :
          Σ μ : Ω, Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1))) ↦
        (linearCharStabilizer H p.1.1).index * characterDegree ℂ p.2 = k).card := by
    refine (Finset.card_equiv Φ fun p ↦ ?_).symm
    have hΦp : Φ p = cliffordGallagherIndex hInf hSup Ω p := rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hΦp,
      characterDegree_cliffordGallagherIndex hInf hSup Ω p]
  rw [hcard]
  have hsigma :
      (Finset.univ.filter fun p :
          Σ μ : Ω, Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1))) ↦
        (linearCharStabilizer H p.1.1).index * characterDegree ℂ p.2 = k).card =
      ∑ μ : Ω,
        (Finset.univ.filter
          fun j : Fin (Nat.card (ConjClasses (linearCharStabilizer H μ.1))) ↦
            (linearCharStabilizer H μ.1).index * characterDegree ℂ j = k).card := by
    rw [← Finset.card_sigma]
    congr 1
    ext ⟨μ, j⟩
    simp
  rw [hsigma, Finset.sum_coe_sort Ω (fun μ ↦
    (Finset.univ.filter fun j : Fin (Nat.card (ConjClasses (linearCharStabilizer H μ))) ↦
      (linearCharStabilizer H μ).index * characterDegree ℂ j = k).card)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hpos : 0 < (linearCharStabilizer H μ).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  split_ifs with hdvd
  · rw [numIrredCharOfDegree_def]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmul
      rw [← hmul, Nat.mul_div_cancel_left _ hpos]
    · intro hdiv
      rw [hdiv, Nat.mul_div_cancel' hdvd]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hmul
    exact hdvd ⟨characterDegree ℂ j, hmul.symm⟩

end CliffordGallagherType0

section CliffordGallagher

variable {G : Type u} [Group G] [Finite G] {N H : Subgroup G} [N.Normal] [IsMulCommutative N]

/-- **Clifford–Gallagher degree-counting formula for a finite semidirect product with an abelian
normal subgroup.** Let `N ⊴ G` be an abelian normal subgroup with complement `H ≤ G`
(`N ⊓ H = ⊥`, `N ⊔ H = ⊤`), and let `Ω : Finset (N →* ℂˣ)` be a complete set of `H`-orbit
representatives under conjugation. Then for every `k : ℕ`,
`N_k(G) = ∑ μ ∈ Ω, if [H : H_μ] ∣ k then N_{k / [H : H_μ]}(H_μ) else 0`,
where `H_μ = linearCharStabilizer H μ`. -/
theorem numIrredCharOfDegree_eq_sum_of_abelian_normal_complement
    (hInf : N ⊓ H = ⊥) (hSup : N ⊔ H = ⊤) (Ω : Finset (N →* ℂˣ))
    (hΩ : ∀ χ : N →* ℂˣ, ∃! μ ∈ Ω, ∃ h : H, ∀ n : N,
      χ n = μ (MulAut.conjNormal (h : G)⁻¹ n))
    (k : ℕ) :
    numIrredCharOfDegree G k =
      ∑ μ ∈ Ω,
        if (linearCharStabilizer H μ).index ∣ k then
          numIrredCharOfDegree (linearCharStabilizer H μ) (k / (linearCharStabilizer H μ).index)
        else 0 := by
  classical
  obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
  let N' : Subgroup G' := N.map e.toMonoidHom
  let H' : Subgroup G' := H.map e.toMonoidHom
  have hN' : N'.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  let eN : N ≃* N' := e.subgroupMap N
  let eH : H ≃* H' := e.subgroupMap H
  have hCommN' : IsMulCommutative N' :=
    ⟨⟨fun a b ↦ by
      obtain ⟨a₀, rfl⟩ := eN.surjective a
      obtain ⟨b₀, rfl⟩ := eN.surjective b
      rw [← map_mul, ← map_mul, mul_comm' a₀ b₀]⟩⟩
  have hInf' : N' ⊓ H' = ⊥ := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_bot,
      N', H']
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
      have hba : b = a := e.injective hab
      subst hba
      have hmem : b ∈ N ⊓ H := ⟨ha, hb⟩
      rw [hInf, Subgroup.mem_bot] at hmem
      simp [hmem]
    · rintro rfl
      exact ⟨⟨1, N.one_mem, map_one e⟩, ⟨1, H.one_mem, map_one e⟩⟩
  have hSup' : N' ⊔ H' = ⊤ := by
    have hmap : (N ⊔ H).map e.toMonoidHom = N' ⊔ H' := Subgroup.map_sup N H e.toMonoidHom
    rw [← hmap, hSup]
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, MulEquiv.coe_toMonoidHom, iff_true]
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  let toChar' : (N →* ℂˣ) → (N' →* ℂˣ) := fun μ ↦ μ.comp eN.symm.toMonoidHom
  have htoChar'_inj : Function.Injective toChar' := fun μ₁ μ₂ h ↦ by
    apply MonoidHom.ext
    intro n
    have hn : toChar' μ₁ (eN n) = toChar' μ₂ (eN n) := DFunLike.congr_fun h (eN n)
    simpa [toChar'] using hn
  have hcoeN (x : N) : ((eN x : N') : G') = e (x : G) := MulEquiv.coe_subgroupMap_apply e N x
  have hcoeH (x : H) : ((eH x : H') : G') = e (x : G) := MulEquiv.coe_subgroupMap_apply e H x
  have hconj_eq (h : H) (n : N) :
      eN (MulAut.conjNormal (h : G)⁻¹ n) =
        MulAut.conjNormal ((eH h : H') : G')⁻¹ (eN n) := by
    apply Subtype.ext
    rw [hcoeN, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hcoeH, hcoeN]
    simp [map_mul, map_inv]
  let Ω' : Finset (N' →* ℂˣ) := Ω.image toChar'
  have hΩ' : ∀ χ' : N' →* ℂˣ, ∃! μ' ∈ Ω', ∃ h' : H', ∀ n' : N',
      χ' n' = μ' (MulAut.conjNormal (h' : G')⁻¹ n') := by
    intro χ'
    obtain ⟨μ, ⟨hμΩ, h, hh⟩, huniq⟩ := hΩ (χ'.comp eN.toMonoidHom)
    refine ⟨toChar' μ, ⟨Finset.mem_image_of_mem toChar' hμΩ, eH h, fun n' ↦ ?_⟩, ?_⟩
    · obtain ⟨n, rfl⟩ := eN.surjective n'
      rw [← hconj_eq h n]
      simpa [toChar'] using hh n
    · rintro μ' ⟨hμ'Ω', h', hh'⟩
      obtain ⟨μ₀, hμ₀Ω, rfl⟩ := Finset.mem_image.mp hμ'Ω'
      congr 1
      refine huniq μ₀ ⟨hμ₀Ω, eH.symm h', fun n ↦ ?_⟩
      have h1 := hh' (eN n)
      have h2 := hconj_eq (eH.symm h') n
      rw [eH.apply_symm_apply] at h2
      rw [← h2] at h1
      simpa [toChar'] using h1
  have hstab_eq (μ : N →* ℂˣ) :
      linearCharStabilizer H' (toChar' μ) = (linearCharStabilizer H μ).map eH.toMonoidHom := by
    ext h'
    obtain ⟨h, rfl⟩ := eH.surjective h'
    simp only [mem_linearCharStabilizer_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · intro hh'
      refine ⟨h, fun n ↦ ?_, rfl⟩
      have h1 := hh' (eN n)
      rw [← hconj_eq h n] at h1
      simpa [toChar'] using h1
    · rintro ⟨h₀, hh₀, hh₀eq⟩ n'
      have heqh : h₀ = h := eH.injective hh₀eq
      subst heqh
      obtain ⟨n, rfl⟩ := eN.surjective n'
      rw [← hconj_eq h₀ n]
      simpa [toChar'] using hh₀ n
  have hbase := numIrredCharOfDegree_eq_sum_of_abelian_normal_complement_type0
    hInf' hSup' Ω' hΩ' k
  rw [numIrredCharOfDegree_congr e k, hbase, Finset.sum_image (fun _ _ _ _ h ↦ htoChar'_inj h)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hidx : (linearCharStabilizer H' (toChar' μ)).index = (linearCharStabilizer H μ).index := by
    rw [hstab_eq μ]
    have hsurjH : Function.Surjective eH.toMonoidHom := eH.surjective
    have h1 := Subgroup.index_comap_of_surjective
      ((linearCharStabilizer H μ).map eH.toMonoidHom) hsurjH
    have h2 : ((linearCharStabilizer H μ).map eH.toMonoidHom).comap eH.toMonoidHom =
        linearCharStabilizer H μ :=
      Subgroup.comap_map_eq_self_of_injective eH.injective _
    rw [h2] at h1
    exact h1.symm
  have eStab : linearCharStabilizer H μ ≃* linearCharStabilizer H' (toChar' μ) :=
    (eH.subgroupMap (linearCharStabilizer H μ)).trans (MulEquiv.subgroupCongr (hstab_eq μ).symm)
  rw [hidx]
  split_ifs with hdvd
  · exact (numIrredCharOfDegree_congr eStab _).symm
  · rfl

end CliffordGallagher

end Papers.arxiv_2201_07071
