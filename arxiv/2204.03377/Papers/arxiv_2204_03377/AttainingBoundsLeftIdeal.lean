module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller,
   "The $\mathcal{R}$-height of semigroups and their bi-ideals", arXiv:2204.03377 (v1),
   https://arxiv.org/abs/2204.03377v1. Original paper copyright (c) 2022 Craig Miller, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.BaerLevi
public import Papers.arxiv_2204_03377.Bounds
public import Mathlib.Data.Fintype.Card

/-!
# Attaining the Bounds on $\mathcal{R}$-Height for Left Ideals (Section 4, Part 2)

This module formalizes the left-ideal attainability constructions in Section 4 (`main.tex`) of
Craig Miller, *"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v1`):

1. **Right simple idempotent-free base (`prop:rightsimple`)**: principal left ideals of right
   simple idempotent-free semigroups (instantiated on `BaerLevi ℕ`) have $\HR(S) = 1$ and
   $\HR(S^1 a) = 2$.
2. **Left-ideal extension construction (`thm:leftideal`, `fig:leftideal`) and Question (4)**:
   explicit normal form `LeftIdealExtNF S T = S ⊕ T ⊕ (T × S)` for `LeftIdealExt S T`, kernel
   $K = T \cup TS$, left ideal $B = T^1(A \cup \{c\})$ with $\HR(U) = \HR(S) + 1$ and
   $\HR(B) = \HR(A) + 2$, and the inductive Question (4) family achieving $\HR(S) = n$ and
   $\HR(A) = 2n$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_2204_03377.prop_rightSimple`,
  `Papers.arxiv_2204_03377.baerLevi_nat_leftIdeal_rHeight`.
- `Papers.arxiv_2204_03377.leftIdealExtRels`,
  `Papers.arxiv_2204_03377.LeftIdealExt`,
  `Papers.arxiv_2204_03377.LeftIdealExtNF`,
  `Papers.arxiv_2204_03377.leftIdealExtMulEquiv`,
  `Papers.arxiv_2204_03377.thm_leftIdeal`,
  `Papers.arxiv_2204_03377.exists_leftIdeal_rHeight_eq_two_mul`.

## Source correspondence

- `main.tex` (`arXiv:2204.03377v1`, Section 4, lines 595–657):
  - `\label{prop:rightsimple}`: `prop_rightSimple`, `baerLevi_nat_leftIdeal_rHeight`.
  - `\label{thm:leftideal}`, `\label{fig:leftideal}`: `thm_leftIdeal`.
  - Question (4) Corollary (`main.tex:649-656`): `exists_leftIdeal_rHeight_eq_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### 1. Right Simple Idempotent-Free Semigroups (`prop:rightsimple`) and `BaerLevi ℕ` -/

section PropRightSimple

private lemma mul_ne_self_of_isRightSimple_noIdem {S : Type*} [Semigroup S]
    (hS : IsRightSimple S) (hNoIdem : ¬ ∃ e : S, IsIdempotentElem e) (t a : S) :
    t * a ≠ a := by
  intro hta
  obtain ⟨y, hy⟩ := isRightSimple_iff_forall_exists_mul.mp hS (a * a) t
  refine hNoIdem ⟨t, ?_⟩
  change t * t = t
  calc t * t = t * ((a * a) * y) := by rw [hy]
    _ = ((t * a) * a) * y := by simp only [mul_assoc]
    _ = (a * a) * y := by rw [hta]
    _ = t := hy

/-- **Proposition**: Let $S$ be a nonempty right simple semigroup
with no idempotent, and let $A = S^1 a$ be a principal left ideal of $S$. Then $\HR(S) = 1$,
$A \setminus \{a\} = S a$, the $\mathcal{R}_A$-classes are $\{a\}$ and $S a$ (with $a^2 <_A a$),
and hence $\HR(A) = 2$. -/
theorem prop_rightSimple {S : Type*} [Semigroup S] [Nonempty S] (hS : IsRightSimple S)
    (hNoIdem : ¬ ∃ e : S, IsIdempotentElem e) (a : S) :
    let A := LeftIdeal.principal a
    let aA : A := ⟨a, LeftIdeal.mem_principal_iff.mpr (GreenLLE.refl a)⟩
    let aaA : A := ⟨a * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left a a)⟩
    rHeight S = 1 ∧
      (A : Set S) \ {a} = (· * a) '' Set.univ ∧
      greenRClass aA = {aA} ∧
      (∀ s t : S, GreenR
        (⟨s * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left s a)⟩ : A)
        ⟨t * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left t a)⟩) ∧
      greenRClass aaA = {x : A | x ≠ aA} ∧
      (GreenRLE aaA aA ∧ ¬ GreenRLE aA aaA) ∧
      rHeight A = 2 := by
  intro A aA aaA
  have hRS : rHeight S = 1 := IsRightSimple.rHeight_eq_one hS
  have hmul_ne : ∀ s : S, s * a ≠ a := fun s ↦ mul_ne_self_of_isRightSimple_noIdem hS hNoIdem s a
  have hDiff : (A : Set S) \ {a} = (· * a) '' Set.univ := by
    ext x
    simp only [Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
      Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, hu⟩, hxa⟩
      cases u with
      | one => rw [one_mul, WithOne.coe_inj] at hu; exact absurd hu.symm hxa
      | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact ⟨s, hu⟩
    · rintro ⟨s, rfl⟩; exact ⟨⟨s, (WithOne.coe_mul s a).symm⟩, hmul_ne s⟩
  have hMulR : ∀ s t : S, GreenR
      (⟨s * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left s a)⟩ : A)
      ⟨t * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left t a)⟩ := by
    have hle : ∀ s t : S, GreenRLE
        (⟨s * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left s a)⟩ : A)
        ⟨t * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left t a)⟩ := by
      intro s t
      obtain ⟨x, hx⟩ := isRightSimple_iff_forall_exists_mul.mp hS (t * a) s
      refine greenRLE_iff.mpr
        ⟨(⟨x * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left x a)⟩ : A), ?_⟩
      rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
      change (t * a) * (x * a) = s * a; rw [← mul_assoc (t * a) x a, hx]
    exact fun s t ↦ ⟨hle s t, hle t s⟩
  have hNotRa : ∀ u : S, ¬ GreenRLE aA
      ⟨u * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left u a)⟩ := by
    intro u h
    have haa : GreenR aA aaA := ⟨h.trans (hMulR u a).1,
      greenRLE_iff.mpr ⟨aA, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext rfl⟩⟩
    obtain ⟨v, hv⟩ := greenRLE_iff.mp haa.1
    cases v with
    | one =>
      exact hmul_ne a (congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hv)))
    | coe b =>
      have hmul : (a * a) * b.1 = a :=
        congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul aaA b).trans hv))
      obtain ⟨y, hy⟩ := greenLLE_iff.mp (LeftIdeal.mem_principal_iff.mp b.2)
      cases y with
      | one =>
        rw [one_mul, WithOne.coe_inj] at hy; rw [← hy] at hmul
        exact hNoIdem ⟨a * a, show (a * a) * (a * a) = a * a by
          calc (a * a) * (a * a) = ((a * a) * a) * a := by simp only [mul_assoc]
            _ = a * a := by rw [hmul]⟩
      | coe s =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hy; rw [← hy] at hmul
        exact hNoIdem ⟨a * a * s, show (a * a * s) * (a * a * s) = a * a * s by
          calc (a * a * s) * (a * a * s) = ((a * a * (s * a)) * a) * s := by simp only [mul_assoc]
            _ = a * a * s := by rw [hmul]⟩
  have hClassA : greenRClass aA = {aA} := by
    ext x; simp only [mem_greenRClass_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ GreenR.refl aA⟩
    by_contra hne
    obtain ⟨u, -, hu⟩ := hDiff.subset ⟨x.2, fun hxa ↦ hne (Subtype.ext hxa)⟩
    exact hNotRa u ((Subtype.ext hu.symm :
      x = ⟨u * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left u a)⟩) ▸ hx.2)
  have hClassAA : greenRClass aaA = {x : A | x ≠ aA} := by
    ext x; simp only [mem_greenRClass_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx hEq ↦ hNotRa a (hEq ▸ hx.1), fun hne ↦ ?_⟩
    obtain ⟨s, -, hs⟩ := hDiff.subset ⟨x.2, fun hxa ↦ hne (Subtype.ext hxa)⟩
    exact (Subtype.ext hs.symm :
      x = ⟨s * a, LeftIdeal.mem_principal_iff.mpr (greenLLE_mul_left s a)⟩) ▸ hMulR s a
  have hStrict : GreenRLE aaA aA ∧ ¬ GreenRLE aA aaA :=
    ⟨greenRLE_iff.mpr ⟨aA, by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext rfl⟩,
      hNotRa a⟩
  have hHeightA : rHeight A = 2 := by
    refine le_antisymm ?_ (le_rHeight_iff.mpr
      ⟨fun i ↦ if i = 0 then aaA else aA, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all⟩)
    rw [rHeight_def]
    refine (Set.chainHeight_le_encard _ _).trans ?_
    have hsub : (Set.univ : Set (GreenRPoset A)) ⊆ {GreenRPoset.mk aA, GreenRPoset.mk aaA} := by
      intro c _; induction c using GreenRPoset.inductionOn with | h x =>
      by_cases hxa : x = aA
      · subst hxa; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr
          (GreenRPoset.mk_eq_mk_iff.mpr ((Set.ext_iff.mp hClassAA x).mpr hxa)))
    exact (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans (by
      rw [Set.encard_singleton]; norm_num))
  exact ⟨hRS, hDiff, hClassA, hMulR, hClassAA, hStrict, hHeightA⟩

/-- Instantiation of `prop_rightSimple` on `BaerLevi ℕ` with $a = \mathrm{evenShift}$:
$\HR(\mathcal{BL}(\mathbb{N})) = 1$ and $\HR(\mathcal{BL}(\mathbb{N})^1 \cdot \mathrm{evenShift})
= 2$. -/
theorem baerLevi_nat_leftIdeal_rHeight :
    let S := BaerLevi ℕ
    let A := LeftIdeal.principal BaerLevi.evenShift
    rHeight S = 1 ∧ rHeight A = 2 := by
  have ⟨_, _, hRS, hNoIdem, _⟩ := BaerLevi.witness_baerLevi_nat
  have hp := prop_rightSimple hRS hNoIdem BaerLevi.evenShift
  exact ⟨hp.1, hp.2.2.2.2.2.2⟩

end PropRightSimple

/-! ### 2. Left-Ideal Extensions (`thm:leftideal`, `fig:leftideal`) and Question (4) -/

section LeftIdealExtension

/-- Defining relations on `FreeSemigroup (S ⊕ T)` for the extension of a semigroup `S` by a
right simple idempotent-free semigroup `T`: $a b = a \cdot b$, $c d = c \cdot d$, and $a c = c$. -/
@[expose] def leftIdealExtRels (S T : Type*) [Semigroup S] [Semigroup T] :
    Set (FreeSemigroup (S ⊕ T) × FreeSemigroup (S ⊕ T)) :=
  { p | (∃ a b : S, p = (FreeSemigroup.of (Sum.inl a) * FreeSemigroup.of (Sum.inl b),
          FreeSemigroup.of (Sum.inl (a * b)))) ∨
        (∃ c d : T, p = (FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inr d),
          FreeSemigroup.of (Sum.inr (c * d)))) ∨
        (∃ (a : S) (c : T), p = (FreeSemigroup.of (Sum.inl a) * FreeSemigroup.of (Sum.inr c),
          FreeSemigroup.of (Sum.inr c))) }

lemma leftIdealExtRels_def (S T : Type*) [Semigroup S] [Semigroup T] :
    leftIdealExtRels S T =
      { p | (∃ a b : S, p = (FreeSemigroup.of (Sum.inl a) * FreeSemigroup.of (Sum.inl b),
              FreeSemigroup.of (Sum.inl (a * b)))) ∨
            (∃ c d : T, p = (FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inr d),
              FreeSemigroup.of (Sum.inr (c * d)))) ∨
            (∃ (a : S) (c : T), p = (FreeSemigroup.of (Sum.inl a) * FreeSemigroup.of (Sum.inr c),
              FreeSemigroup.of (Sum.inr c))) } := rfl

/-- The presented semigroup $U = \langle S \cup T \mid a b = a \cdot b,\, c d = c \cdot d,\,
a c = c \rangle$ of Theorem `\label{thm:leftideal}`. -/
@[expose] def LeftIdealExt (S T : Type*) [Semigroup S] [Semigroup T] : Type _ :=
  PresentedSemigroup (leftIdealExtRels S T)

lemma leftIdealExt_def (S T : Type*) [Semigroup S] [Semigroup T] :
    LeftIdealExt S T = PresentedSemigroup (leftIdealExtRels S T) := rfl

instance instSemigroupLeftIdealExt (S T : Type*) [Semigroup S] [Semigroup T] :
    Semigroup (LeftIdealExt S T) :=
  inferInstanceAs <| Semigroup (PresentedSemigroup (leftIdealExtRels S T))

/-- Normal form carrier $S \cup T \cup T S$ modeled as `S ⊕ T ⊕ (T × S)` for
`LeftIdealExt S T`. -/
@[expose] def LeftIdealExtNF (S T : Type*) : Type _ := S ⊕ T ⊕ (T × S)

namespace LeftIdealExtNF

/-- Embed $a \in S$ into `LeftIdealExtNF S T`. -/
@[expose] def ofS {S T : Type*} (a : S) : LeftIdealExtNF S T := Sum.inl a

/-- Embed $c \in T$ into `LeftIdealExtNF S T`. -/
@[expose] def ofT {S T : Type*} (c : T) : LeftIdealExtNF S T := Sum.inr (Sum.inl c)

/-- Embed $(c, a) \in T \times S$ (representing $c a$) into `LeftIdealExtNF S T`. -/
@[expose] def ofTS {S T : Type*} (c : T) (a : S) : LeftIdealExtNF S T := Sum.inr (Sum.inr (c, a))

lemma ofS_injective {S T : Type*} : Function.Injective (@ofS S T) := Sum.inl_injective
lemma ofT_injective {S T : Type*} : Function.Injective (@ofT S T) := fun _ _ h ↦
  Sum.inl.inj (Sum.inr.inj h)
@[simp] lemma ofTS_inj {S T : Type*} {c₁ c₂ : T} {a₁ a₂ : S} :
    ofTS c₁ a₁ = ofTS c₂ a₂ ↔ c₁ = c₂ ∧ a₁ = a₂ :=
  ⟨fun h ↦ Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h)), fun ⟨hc, ha⟩ ↦ hc ▸ ha ▸ rfl⟩

@[elab_as_elim]
private def recCases {S T : Type*} {C : LeftIdealExtNF S T → Sort*}
    (hs : ∀ a : S, C (ofS a)) (ht : ∀ c : T, C (ofT c)) (hts : ∀ c : T, ∀ a : S, C (ofTS c a))
    (x : LeftIdealExtNF S T) : C x :=
  match x with
  | Sum.inl a => hs a | Sum.inr (Sum.inl c) => ht c | Sum.inr (Sum.inr (c, a)) => hts c a

/-- Multiplication on `LeftIdealExtNF S T` implementing $S \cup T \cup T S$ with $a c = c$. -/
@[expose] def mul {S T : Type*} [Semigroup S] [Semigroup T] :
    LeftIdealExtNF S T → LeftIdealExtNF S T → LeftIdealExtNF S T
  | Sum.inl a, Sum.inl b => ofS (a * b)
  | Sum.inl _, Sum.inr (Sum.inl c) => ofT c
  | Sum.inl _, Sum.inr (Sum.inr (c, b)) => ofTS c b
  | Sum.inr (Sum.inl c), Sum.inl a => ofTS c a
  | Sum.inr (Sum.inl c), Sum.inr (Sum.inl d) => ofT (c * d)
  | Sum.inr (Sum.inl c), Sum.inr (Sum.inr (d, a)) => ofTS (c * d) a
  | Sum.inr (Sum.inr (c, a)), Sum.inl b => ofTS c (a * b)
  | Sum.inr (Sum.inr (c, _)), Sum.inr (Sum.inl d) => ofT (c * d)
  | Sum.inr (Sum.inr (c, _)), Sum.inr (Sum.inr (d, b)) => ofTS (c * d) b

instance instMul (S T : Type*) [Semigroup S] [Semigroup T] :
    Mul (LeftIdealExtNF S T) := ⟨mul⟩

lemma mul_def {S T : Type*} [Semigroup S] [Semigroup T] (x y : LeftIdealExtNF S T) :
    x * y = mul x y := rfl

@[simp, grind =] lemma ofS_mul_ofS {S T : Type*} [Semigroup S] [Semigroup T] (a b : S) :
    (ofS a : LeftIdealExtNF S T) * ofS b = ofS (a * b) := rfl
@[simp, grind =] lemma ofS_mul_ofT {S T : Type*} [Semigroup S] [Semigroup T] (a : S) (c : T) :
    (ofS a : LeftIdealExtNF S T) * ofT c = ofT c := rfl
@[simp, grind =] lemma ofS_mul_ofTS {S T : Type*} [Semigroup S] [Semigroup T] (a : S) (c : T)
    (b : S) : (ofS a : LeftIdealExtNF S T) * ofTS c b = ofTS c b := rfl
@[simp, grind =] lemma ofT_mul_ofS {S T : Type*} [Semigroup S] [Semigroup T] (c : T) (a : S) :
    (ofT c : LeftIdealExtNF S T) * ofS a = ofTS c a := rfl
@[simp, grind =] lemma ofT_mul_ofT {S T : Type*} [Semigroup S] [Semigroup T] (c d : T) :
    (ofT c : LeftIdealExtNF S T) * ofT d = ofT (c * d) := rfl
@[simp, grind =] lemma ofT_mul_ofTS {S T : Type*} [Semigroup S] [Semigroup T] (c d : T)
    (a : S) : (ofT c : LeftIdealExtNF S T) * ofTS d a = ofTS (c * d) a := rfl
@[simp, grind =] lemma ofTS_mul_ofS {S T : Type*} [Semigroup S] [Semigroup T] (c : T)
    (a b : S) : (ofTS c a : LeftIdealExtNF S T) * ofS b = ofTS c (a * b) := rfl
@[simp, grind =] lemma ofTS_mul_ofT {S T : Type*} [Semigroup S] [Semigroup T] (c : T) (a : S)
    (d : T) : (ofTS c a : LeftIdealExtNF S T) * ofT d = ofT (c * d) := rfl
@[simp, grind =] lemma ofTS_mul_ofTS {S T : Type*} [Semigroup S] [Semigroup T] (c : T) (a : S)
    (d : T) (b : S) : (ofTS c a : LeftIdealExtNF S T) * ofTS d b = ofTS (c * d) b := rfl

instance instSemigroup (S T : Type*) [Semigroup S] [Semigroup T] :
    Semigroup (LeftIdealExtNF S T) where
  mul := (· * ·)
  mul_assoc x y z := by
    induction x using recCases <;> induction y using recCases <;> induction z using recCases <;>
      simp only [ofS_mul_ofS, ofS_mul_ofT, ofS_mul_ofTS, ofT_mul_ofS, ofT_mul_ofT, ofT_mul_ofTS,
        ofTS_mul_ofS, ofTS_mul_ofT, ofTS_mul_ofTS, mul_assoc]

end LeftIdealExtNF

private def leftIdealExtGen {S T : Type*} (x : S ⊕ T) : LeftIdealExtNF S T :=
  match x with | Sum.inl a => LeftIdealExtNF.ofS a | Sum.inr c => LeftIdealExtNF.ofT c

private def leftIdealExtRep {S T : Type*} : LeftIdealExtNF S T → FreeSemigroup (S ⊕ T)
  | Sum.inl a => FreeSemigroup.of (Sum.inl a)
  | Sum.inr (Sum.inl c) => FreeSemigroup.of (Sum.inr c)
  | Sum.inr (Sum.inr (c, a)) => FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inl a)

private lemma con_leftIdealExtRep_mul {S T : Type*} [Semigroup S] [Semigroup T]
    (u v : LeftIdealExtNF S T) :
    SemigroupPresentation.con (leftIdealExtRels S T)
      (leftIdealExtRep u * leftIdealExtRep v) (leftIdealExtRep (u * v)) := by
  let C := SemigroupPresentation.con (leftIdealExtRels S T)
  have hSS : ∀ a b : S, C (FreeSemigroup.of (Sum.inl a) * FreeSemigroup.of (Sum.inl b))
      (FreeSemigroup.of (Sum.inl (a * b))) := fun a b ↦
    SemigroupPresentation.con_of_mem (Or.inl ⟨a, b, rfl⟩)
  have hTT : ∀ c d : T, C (FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inr d))
      (FreeSemigroup.of (Sum.inr (c * d))) := fun c d ↦
    SemigroupPresentation.con_of_mem (Or.inr (Or.inl ⟨c, d, rfl⟩))
  have hST : ∀ (a : S) (c : T), C (FreeSemigroup.of (Sum.inl a) * FreeSemigroup.of (Sum.inr c))
      (FreeSemigroup.of (Sum.inr c)) := fun a c ↦
    SemigroupPresentation.con_of_mem (Or.inr (Or.inr ⟨a, c, rfl⟩))
  induction u using LeftIdealExtNF.recCases with
  | hs a =>
    induction v using LeftIdealExtNF.recCases with
    | hs b => exact hSS a b
    | ht d => exact hST a d
    | hts d b =>
      change C (FreeSemigroup.of (Sum.inl a) *
          (FreeSemigroup.of (Sum.inr d) * FreeSemigroup.of (Sum.inl b)))
        (FreeSemigroup.of (Sum.inr d) * FreeSemigroup.of (Sum.inl b))
      rw [← mul_assoc]; exact C.mul (hST a d) (C.refl _)
  | ht c =>
    induction v using LeftIdealExtNF.recCases with
    | hs b => exact C.refl _
    | ht d => exact hTT c d
    | hts d b =>
      change C (FreeSemigroup.of (Sum.inr c) *
          (FreeSemigroup.of (Sum.inr d) * FreeSemigroup.of (Sum.inl b)))
        (FreeSemigroup.of (Sum.inr (c * d)) * FreeSemigroup.of (Sum.inl b))
      rw [← mul_assoc]; exact C.mul (hTT c d) (C.refl _)
  | hts c a =>
    induction v using LeftIdealExtNF.recCases with
    | hs b =>
      change C ((FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inl a)) *
          FreeSemigroup.of (Sum.inl b))
        (FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inl (a * b)))
      rw [mul_assoc]; exact C.mul (C.refl _) (hSS a b)
    | ht d =>
      change C ((FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inl a)) *
          FreeSemigroup.of (Sum.inr d)) (FreeSemigroup.of (Sum.inr (c * d)))
      exact C.trans (by simpa only [mul_assoc] using C.mul (C.refl _) (hST a d)) (hTT c d)
    | hts d b =>
      change C ((FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inl a)) *
          (FreeSemigroup.of (Sum.inr d) * FreeSemigroup.of (Sum.inl b)))
        (FreeSemigroup.of (Sum.inr (c * d)) * FreeSemigroup.of (Sum.inl b))
      exact C.trans (by simpa only [mul_assoc] using C.mul (C.refl _) (C.mul (hST a d) (C.refl _)))
        (C.mul (hTT c d) (C.refl _))

private lemma con_leftIdealExtRep_lift {S T : Type*} [Semigroup S] [Semigroup T]
    (w : FreeSemigroup (S ⊕ T)) :
    SemigroupPresentation.con (leftIdealExtRels S T) w
      (leftIdealExtRep (FreeSemigroup.lift (@leftIdealExtGen S T) w)) := by
  let C := SemigroupPresentation.con (leftIdealExtRels S T)
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => cases x <;> exact C.refl _
  | ih2 x y hx hy =>
    have hmul := C.mul hx hy
    have hstep := con_leftIdealExtRep_mul (leftIdealExtGen x)
      (FreeSemigroup.lift (@leftIdealExtGen S T) y)
    rw [FreeSemigroup.lift_of] at hmul
    rw [show FreeSemigroup.lift (@leftIdealExtGen S T) (FreeSemigroup.of x * y) =
      leftIdealExtGen x * FreeSemigroup.lift (@leftIdealExtGen S T) y from by
      rw [map_mul, FreeSemigroup.lift_of]]
    exact C.trans hmul hstep

/-- Canonical multiplicative isomorphism `LeftIdealExt S T ≃* LeftIdealExtNF S T` proving
the normal form $S \cup T \cup T S$ for `LeftIdealExt S T`. -/
noncomputable def leftIdealExtMulEquiv (S T : Type*) [Semigroup S] [Semigroup T] :
    LeftIdealExt S T ≃* LeftIdealExtNF S T :=
  PresentedSemigroup.mulEquivOfKer leftIdealExtGen
    (fun u v huv ↦ by
      rcases huv with ⟨a, b, hEq⟩ | ⟨c, d, hEq⟩ | ⟨a, c, hEq⟩ <;> cases hEq <;>
        simp only [map_mul, FreeSemigroup.lift_of, leftIdealExtGen,
          LeftIdealExtNF.ofS_mul_ofS, LeftIdealExtNF.ofT_mul_ofT, LeftIdealExtNF.ofS_mul_ofT])
    (fun x ↦ by
      induction x using LeftIdealExtNF.recCases with
      | hs a => exact ⟨FreeSemigroup.of (Sum.inl a), rfl⟩
      | ht c => exact ⟨FreeSemigroup.of (Sum.inr c), rfl⟩
      | hts c a =>
        exact ⟨FreeSemigroup.of (Sum.inr c) * FreeSemigroup.of (Sum.inl a),
          by simp [leftIdealExtGen]⟩)
    (fun u v huv ↦ by
      have hu := con_leftIdealExtRep_lift u; have hv := con_leftIdealExtRep_lift v
      rw [huv] at hu; exact (SemigroupPresentation.con (leftIdealExtRels S T)).trans hu hv.symm)

@[simp]
lemma leftIdealExtMulEquiv_of_inl {S T : Type*} [Semigroup S] [Semigroup T] (a : S) :
    leftIdealExtMulEquiv S T (PresentedSemigroup.of (leftIdealExtRels S T) (Sum.inl a)) =
      LeftIdealExtNF.ofS a :=
  PresentedSemigroup.mulEquivOfKer_apply_of _ _ _ _ (Sum.inl a)

@[simp]
lemma leftIdealExtMulEquiv_of_inr {S T : Type*} [Semigroup S] [Semigroup T] (c : T) :
    leftIdealExtMulEquiv S T (PresentedSemigroup.of (leftIdealExtRels S T) (Sum.inr c)) =
      LeftIdealExtNF.ofT c :=
  PresentedSemigroup.mulEquivOfKer_apply_of _ _ _ _ (Sum.inr c)

/-- **Theorem and Figure `\label{fig:leftideal}`**: Let $S$ be any
semigroup, $A \le S$ a left ideal, $T$ a nonempty right simple semigroup with no idempotent, and
$c \in T$. In $U = \mathrm{LeftIdealExt}\,S\,T$ and its left ideal $B = T^1(A \cup \{c\})$:
1. $K = T \cup T S$ is the kernel of $U$ and forms a single $\mathcal{R}_U$-class strictly below
   all $\mathcal{R}_S$-classes, and $\le_U$ restricts to $\le_S$ on $S$.
2. $B \cap S = A$, $\{c\}$ and $T A \cup T c$ are $\mathcal{R}_B$-classes strictly below all
   $A$-classes with $c^2 <_B c$, and $\le_B$ restricts to $\le_A$ on $A$.
3. $\HR(U) = \HR(S) + 1$ and $\HR(B) = \HR(A) + 2$. -/
theorem thm_leftIdeal {S T : Type*} [Semigroup S] [Semigroup T]
    (hT : IsRightSimple T) (hT_noIdem : ¬ ∃ e : T, IsIdempotentElem e)
    (A : LeftIdeal S) (c : T) :
    let U := LeftIdealExt S T
    let ofS : S → U := fun a ↦ PresentedSemigroup.of (leftIdealExtRels S T) (Sum.inl a)
    let ofT : T → U := fun t ↦ PresentedSemigroup.of (leftIdealExtRels S T) (Sum.inr t)
    let K : Set U := { q : U | (∃ t : T, q = ofT t) ∨ ∃ (t : T) (a : S), q = ofT t * ofS a }
    let B : LeftIdeal U := LeftIdeal.span (ofS '' (A : Set S) ∪ {ofT c})
    let cB : B := ⟨ofT c, LeftIdeal.subset_span _ (Or.inr rfl)⟩
    let ccB : B := ⟨ofT (c * c), by
      have hcc : ofT (c * c) = ofT c * ofT c :=
        (PresentedSemigroup.mk_eq_mk_of_mem (Or.inr (Or.inl ⟨c, c, rfl⟩))).symm
      rw [hcc]; exact B.mul_left_mem (ofT c) (LeftIdeal.subset_span _ (Or.inr rfl))⟩
    let TATc : Set U :=
      { q : U | (∃ t : T, q = ofT t * ofT c) ∨ ∃ (t : T) (a : S), a ∈ A ∧ q = ofT t * ofS a }
    IsKernel U K ∧
      (∀ k₁ ∈ K, ∀ k₂ ∈ K, GreenR k₁ k₂) ∧
      (∀ a : S, ∀ k ∈ K, GreenRLE k (ofS a) ∧ ¬ GreenRLE (ofS a) k) ∧
      (∀ a b : S, GreenRLE (ofS a) (ofS b) ↔ GreenRLE a b) ∧
      ((B : Set U) ∩ Set.range ofS = ofS '' (A : Set S)) ∧
      greenRClass cB = {cB} ∧
      greenRClass ccB = { x : B | x.1 ∈ TATc } ∧
      (GreenRLE ccB cB ∧ ¬ GreenRLE cB ccB) ∧
      (∀ a : S, ∀ ha : a ∈ A,
        GreenRLE cB ⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ ∧
          ¬ GreenRLE ⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ cB) ∧
      (∀ a b : S, ∀ ha : a ∈ A, ∀ hb : b ∈ A,
        GreenRLE (⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ : B)
          ⟨ofS b, LeftIdeal.subset_span _ (Or.inl ⟨b, hb, rfl⟩)⟩ ↔
          GreenRLE (⟨a, ha⟩ : A) ⟨b, hb⟩) ∧
      rHeight U = rHeight S + 1 ∧
      rHeight B = rHeight A + 2 := by
  intro U ofS ofT K B cB ccB TATc
  let e : U ≃* LeftIdealExtNF S T := leftIdealExtMulEquiv S T
  have he_S : ∀ a : S, e (ofS a) = LeftIdealExtNF.ofS a := fun a ↦ leftIdealExtMulEquiv_of_inl a
  have he_T : ∀ t : T, e (ofT t) = LeftIdealExtNF.ofT t := fun t ↦ leftIdealExtMulEquiv_of_inr t
  have he_TS : ∀ (t : T) (a : S), e (ofT t * ofS a) = LeftIdealExtNF.ofTS t a := fun t a ↦ by
    rw [map_mul, he_T, he_S, LeftIdealExtNF.ofT_mul_ofS]
  have hofS_inj : Function.Injective ofS := fun a b h ↦
    LeftIdealExtNF.ofS_injective (by simpa only [he_S] using congrArg e h)
  have hofT_inj : Function.Injective ofT := fun s t h ↦
    LeftIdealExtNF.ofT_injective (by simpa only [he_T] using congrArg e h)
  have hofT_mul_ofT : ∀ s t : T, ofT s * ofT t = ofT (s * t) := fun s t ↦
    e.injective (by simp only [map_mul, he_T, LeftIdealExtNF.ofT_mul_ofT])
  have hofS_mul_ofS : ∀ a b : S, ofS a * ofS b = ofS (a * b) := fun a b ↦
    e.injective (by simp only [map_mul, he_S, LeftIdealExtNF.ofS_mul_ofS])
  have hofS_mul_ofT : ∀ (a : S) (t : T), ofS a * ofT t = ofT t := fun a t ↦
    e.injective (by simp only [map_mul, he_S, he_T, LeftIdealExtNF.ofS_mul_ofT])
  have hK_iff : ∀ q : U, q ∈ K ↔
      (∃ t : T, e q = LeftIdealExtNF.ofT t) ∨
        ∃ (t : T) (a : S), e q = LeftIdealExtNF.ofTS t a := fun q ↦
    ⟨by rintro (⟨t, rfl⟩ | ⟨t, a, rfl⟩) <;>
        [exact Or.inl ⟨t, he_T t⟩; exact Or.inr ⟨t, a, he_TS t a⟩],
     by rintro (⟨t, ht⟩ | ⟨t, a, hts⟩)
        · exact Or.inl ⟨t, e.injective (ht.trans (he_T t).symm)⟩
        · exact Or.inr ⟨t, a, e.injective (hts.trans (he_TS t a).symm)⟩⟩
  have hU_trich : ∀ q : U, (∃ a : S, q = ofS a) ∨ q ∈ K := fun q ↦ by
    induction hq : e q using LeftIdealExtNF.recCases with
    | hs a => exact Or.inl ⟨a, e.injective (hq.trans (he_S a).symm)⟩
    | ht t => exact Or.inr ((hK_iff q).mpr (Or.inl ⟨t, hq⟩))
    | hts t a => exact Or.inr ((hK_iff q).mpr (Or.inr ⟨t, a, hq⟩))
  have hS_not_mem_K : ∀ a : S, ofS a ∉ K := fun a hK ↦ by
    rcases (hK_iff (ofS a)).mp hK with ⟨t, ht⟩ | ⟨t, b, hts⟩ <;> rw [he_S] at * <;> cases ‹_›
  have hK_ideal : IsTwoSidedIdeal K := by
    rw [isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet]
    refine ⟨fun s q hq ↦ (hK_iff (s * q)).mpr ?_, fun q s hq ↦ (hK_iff (q * s)).mpr ?_⟩
    · rcases (hK_iff q).mp hq with ⟨t, hqt⟩ | ⟨t, a, hqts⟩ <;>
        rcases hU_trich s with ⟨b, rfl⟩ | (⟨d, rfl⟩ | ⟨d, b, rfl⟩) <;> simp [map_mul, *]
    · rcases (hK_iff q).mp hq with ⟨t, hqt⟩ | ⟨t, a, hqts⟩ <;>
        rcases hU_trich s with ⟨b, rfl⟩ | (⟨d, rfl⟩ | ⟨d, b, rfl⟩) <;> simp [map_mul, *]
  have hK_greenR : ∀ k₁ ∈ K, ∀ k₂ ∈ K, GreenR k₁ k₂ := by
    have hTT : ∀ s t : T, GreenRLE (ofT s) (ofT t) := fun s t ↦ by
      obtain ⟨x, hx⟩ := isRightSimple_iff_forall_exists_mul.mp hT t s
      exact greenRLE_iff.mpr ⟨(ofT x : U), by
        rw [← WithOne.coe_mul, WithOne.coe_inj, hofT_mul_ofT, hx]⟩
    have hT_to_k : ∀ k ∈ K, ∃ d : T, GreenRLE k (ofT d) ∧ GreenRLE (ofT d) k := by
      rintro k (⟨t, rfl⟩ | ⟨t, a, rfl⟩)
      · exact ⟨t, GreenRLE.refl _, GreenRLE.refl _⟩
      · obtain ⟨x, hx⟩ := isRightSimple_iff_forall_exists_mul.mp hT t t
        exact ⟨t, greenRLE_mul_right (ofT t) (ofS a), greenRLE_iff.mpr ⟨(ofT x : U), by
          rw [← WithOne.coe_mul, WithOne.coe_inj, mul_assoc, hofS_mul_ofT, hofT_mul_ofT, hx]⟩⟩
    intro k₁ hk₁ k₂ hk₂
    obtain ⟨d₁, h1a, h1b⟩ := hT_to_k k₁ hk₁; obtain ⟨d₂, h2a, h2b⟩ := hT_to_k k₂ hk₂
    exact ⟨h1a.trans ((hTT d₁ d₂).trans h2b), h2a.trans ((hTT d₂ d₁).trans h1b)⟩
  have hK_kernel : IsKernel U K := by
    refine ⟨hK_ideal, ⟨ofT c, Or.inl ⟨c, rfl⟩⟩, fun I hI ⟨k₀, hk₀⟩ hIK ↦ Set.Subset.antisymm hIK ?_⟩
    intro k hk; obtain ⟨u, hu⟩ := greenRLE_iff.mp (hK_greenR k hk k₀ (hIK hk₀)).1
    cases u with
    | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ hk₀
    | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hI.mul_right hk₀ s
  have hK_lt_S : ∀ a : S, ∀ k ∈ K, GreenRLE k (ofS a) ∧ ¬ GreenRLE (ofS a) k := by
    intro a k hk; refine ⟨greenRLE_iff.mpr ⟨(k : U), ?_⟩, fun h ↦ ?_⟩
    · rw [← WithOne.coe_mul, WithOne.coe_inj]
      rcases hk with ⟨t, rfl⟩ | ⟨t, b, rfl⟩
      · exact hofS_mul_ofT a t
      · rw [← mul_assoc, hofS_mul_ofT]
    · obtain ⟨u, hu⟩ := greenRLE_iff.mp h
      cases u with
      | one => rw [mul_one, WithOne.coe_inj] at hu; exact hS_not_mem_K a (hu ▸ hk)
      | coe s =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        exact hS_not_mem_K a (hu ▸ hK_ideal.mul_right hk s)
  have hS_order : ∀ a b : S, GreenRLE (ofS a) (ofS b) ↔ GreenRLE a b := by
    intro a b; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨u, hu⟩ := greenRLE_iff.mp h
      cases u with
      | one => rw [mul_one, WithOne.coe_inj] at hu; exact (hofS_inj hu) ▸ GreenRLE.refl a
      | coe s =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        rcases hU_trich s with ⟨c', rfl⟩ | hsK
        · rw [hofS_mul_ofS] at hu; exact greenRLE_iff.mpr ⟨(c' : S), by
            rw [← WithOne.coe_mul, WithOne.coe_inj]; exact hofS_inj hu⟩
        · exact absurd (hu ▸ hK_ideal.mul_left (ofS b) hsK) (hS_not_mem_K a)
    · obtain ⟨u, hu⟩ := greenRLE_iff.mp h
      cases u with
      | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ GreenRLE.refl (ofS a)
      | coe s =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        exact greenRLE_iff.mpr ⟨(ofS s : U), by
          rw [← WithOne.coe_mul, WithOne.coe_inj, hofS_mul_ofS, hu]⟩
  have hB_mem_iff : ∀ q : U, q ∈ B ↔ (∃ a ∈ A, q = ofS a) ∨ q = ofT c ∨ q ∈ TATc := by
    intro q; refine ⟨fun hq ↦ ?_, ?_⟩
    · obtain ⟨x, hx, u, hu⟩ := LeftIdeal.mem_span_iff.mp hq
      rcases hx with ⟨a, ha, rfl⟩ | rfl
      · cases u with
        | one => rw [one_mul, WithOne.coe_inj] at hu; exact Or.inl ⟨a, ha, hu.symm⟩
        | coe s =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; rw [← hu]
          rcases hU_trich s with ⟨s', rfl⟩ | (⟨t, rfl⟩ | ⟨t, b, rfl⟩)
          · rw [hofS_mul_ofS]; exact Or.inl ⟨s' * a, A.mul_left_mem s' ha, rfl⟩
          · exact Or.inr (Or.inr (Or.inr ⟨t, a, ha, rfl⟩))
          · rw [mul_assoc, hofS_mul_ofS]
            exact Or.inr (Or.inr (Or.inr ⟨t, b * a, A.mul_left_mem b ha, rfl⟩))
      · cases u with
        | one => rw [one_mul, WithOne.coe_inj] at hu; exact Or.inr (Or.inl hu.symm)
        | coe s =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; rw [← hu]
          rcases hU_trich s with ⟨s', rfl⟩ | (⟨t, rfl⟩ | ⟨t, b, rfl⟩)
          · rw [hofS_mul_ofT]; exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
          · rw [mul_assoc, hofS_mul_ofT]; exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
    · rintro (⟨a, ha, rfl⟩ | rfl | (⟨t, rfl⟩ | ⟨t, a, ha, rfl⟩))
      · exact LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)
      · exact LeftIdeal.subset_span _ (Or.inr rfl)
      · exact B.mul_left_mem (ofT t) (LeftIdeal.subset_span _ (Or.inr rfl))
      · exact B.mul_left_mem (ofT t) (LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩))
  have hB_inter_S : (B : Set U) ∩ Set.range ofS = ofS '' (A : Set S) := by
    ext q; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_range, Set.mem_image]
    refine ⟨fun ⟨hqB, s, hsq⟩ ↦ ?_, by
      rintro ⟨a, ha, rfl⟩; exact ⟨LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩), a, rfl⟩⟩
    subst hsq
    rcases (hB_mem_iff (ofS s)).mp hqB with ⟨a, ha, heq⟩ | heq | (⟨t, heq⟩ | ⟨t, a, _, heq⟩)
    · exact ⟨a, ha, heq.symm⟩
    · exact False.elim (hS_not_mem_K s (heq ▸ Or.inl ⟨c, rfl⟩))
    · exact False.elim (hS_not_mem_K s (heq ▸ Or.inl ⟨t * c, hofT_mul_ofT t c⟩))
    · exact False.elim (hS_not_mem_K s (heq ▸ Or.inr ⟨t, a, rfl⟩))
  have hc_not_mul : ∀ b : B, ofT c * b.1 ≠ ofT c ∧ ∀ b' : B, (ofT c * b.1) * b'.1 ≠ ofT c := by
    have hc_mul_ne : ∀ (t₁ : T) (b : B), ofT t₁ * b.1 ≠ ofT c := by
      rintro t₁ ⟨b, hb⟩ h
      rcases (hB_mem_iff b).mp hb with ⟨a, _, rfl⟩ | rfl | (⟨t₂, rfl⟩ | ⟨t₂, a, _, rfl⟩)
      · have heq := congrArg e h; rw [he_TS, he_T] at heq; cases heq
      · rw [hofT_mul_ofT] at h
        exact mul_ne_self_of_isRightSimple_noIdem hT hT_noIdem t₁ c (hofT_inj h)
      · rw [← mul_assoc, hofT_mul_ofT, hofT_mul_ofT] at h
        exact mul_ne_self_of_isRightSimple_noIdem hT hT_noIdem (t₁ * t₂) c (hofT_inj h)
      · have heq := congrArg e (by simpa only [← mul_assoc, hofT_mul_ofT] using h)
        rw [he_TS, he_T] at heq; cases heq
    have hmul_of_mem : ∀ (t₁ : T) (a : S) (b' : B), ofT t₁ * ofS a * b'.1 ≠ ofT c := by
      rintro t₁ a ⟨b', hb'⟩ h
      rcases (hB_mem_iff b').mp hb' with ⟨a', _, rfl⟩ | rfl | (⟨t₂, rfl⟩ | ⟨t₂, a', _, rfl⟩)
      · rw [mul_assoc, hofS_mul_ofS] at h
        have heq := congrArg e h; rw [he_TS, he_T] at heq; cases heq
      · rw [mul_assoc, hofS_mul_ofT, hofT_mul_ofT] at h
        exact mul_ne_self_of_isRightSimple_noIdem hT hT_noIdem t₁ c (hofT_inj h)
      · rw [mul_assoc, ← mul_assoc (ofS a), hofS_mul_ofT, ← mul_assoc, hofT_mul_ofT,
          hofT_mul_ofT] at h
        exact mul_ne_self_of_isRightSimple_noIdem hT hT_noIdem (t₁ * t₂) c (hofT_inj h)
      · rw [mul_assoc, ← mul_assoc (ofS a), hofS_mul_ofT, ← mul_assoc, hofT_mul_ofT] at h
        have heq := congrArg e h; rw [he_TS, he_T] at heq; cases heq
    intro b; refine ⟨hc_mul_ne c b, fun b' ↦ ?_⟩
    rcases (hB_mem_iff b.1).mp b.2 with ⟨a, _, ha⟩ | hc | (⟨t, ht⟩ | ⟨t, a, _, hta⟩)
    · rw [ha]; exact hmul_of_mem c a b'
    · rw [hc, hofT_mul_ofT]; exact hc_mul_ne (c * c) b'
    · rw [ht, ← mul_assoc, hofT_mul_ofT, hofT_mul_ofT]; exact hc_mul_ne (c * t * c) b'
    · rw [hta, ← mul_assoc, hofT_mul_ofT]; exact hmul_of_mem (c * t) a b'
  have hc_not_le_mul :
      ∀ b : B, ¬ GreenRLE cB (⟨ofT c * b.1, B.mul_left_mem (ofT c) b.2⟩ : B) := by
    intro b h; obtain ⟨u, hu⟩ := greenRLE_iff.mp h
    cases u with
    | one =>
      exact (hc_not_mul b).1 (congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))
    | coe b' =>
      exact (hc_not_mul b).2 b'
        (congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu)))
  have hTATc_greenR : ∀ x y : B, x.1 ∈ TATc → y.1 ∈ TATc → GreenR x y := by
    have hle : ∀ x y : B, x.1 ∈ TATc → y.1 ∈ TATc → GreenRLE x y := by
      intro ⟨x, hxB⟩ ⟨y, hyB⟩ hx hy
      have hL_y : ∃ t' : T, (y = ofT t' * ofT c) ∨ (∃ a' : S, y = ofT t' * ofS a') := by
        rcases hy with ⟨t', rfl⟩ | ⟨t', a', _, rfl⟩
        · exact ⟨t', Or.inl rfl⟩
        · exact ⟨t', Or.inr ⟨a', rfl⟩⟩
      obtain ⟨t', hy'⟩ := hL_y
      have hmul_eq : ∀ t w : T, (∃ w' : T, y * (ofT w' * ofT c) = ofT t * ofT c) ∧
          ∀ a : S, ∃ w' : T, y * (ofT w' * ofS a) = ofT t * ofS a := by
        intro t _
        rcases hy' with rfl | ⟨a', rfl⟩
        · obtain ⟨w', hw'⟩ := isRightSimple_iff_forall_exists_mul.mp hT (t' * c) t
          exact ⟨⟨w', by rw [← mul_assoc, hofT_mul_ofT, hofT_mul_ofT, hw']⟩, fun a ↦
            ⟨w', by rw [← mul_assoc, hofT_mul_ofT, hofT_mul_ofT, hw']⟩⟩
        · obtain ⟨w', hw'⟩ := isRightSimple_iff_forall_exists_mul.mp hT t' t
          exact ⟨⟨w', by
              rw [mul_assoc, ← mul_assoc (ofS a'), hofS_mul_ofT, ← mul_assoc, hofT_mul_ofT, hw']⟩,
            fun a ↦ ⟨w', by
              rw [mul_assoc, ← mul_assoc (ofS a'), hofS_mul_ofT, ← mul_assoc, hofT_mul_ofT, hw']⟩⟩
      rcases hx with ⟨t, rfl⟩ | ⟨t, a, ha, rfl⟩
      · obtain ⟨w, hw⟩ := (hmul_eq t c).1
        exact greenRLE_iff.mpr
          ⟨(⟨ofT w * ofT c, B.mul_left_mem _ (LeftIdeal.subset_span _ (Or.inr rfl))⟩ : B),
            by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext hw⟩
      · obtain ⟨w, hw⟩ := (hmul_eq t c).2 a
        exact greenRLE_iff.mpr
          ⟨(⟨ofT w * ofS a,
            B.mul_left_mem _ (LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩))⟩ : B),
            by rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext hw⟩
    exact fun x y hx hy ↦ ⟨hle x y hx hy, hle y x hy hx⟩
  have hc_lt_a : ∀ a : S, ∀ ha : a ∈ A,
      GreenRLE cB ⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ ∧
        ¬ GreenRLE ⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ cB := by
    intro a ha
    refine ⟨greenRLE_iff.mpr ⟨cB, by
      rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext (hofS_mul_ofT a c)⟩, fun h ↦ ?_⟩
    obtain ⟨u, hu⟩ := greenRLE_iff.mp h
    cases u with
    | one =>
      have heq := congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))
      change ofT c = ofS a at heq; exact hS_not_mem_K a (heq ▸ Or.inl ⟨c, rfl⟩)
    | coe b =>
      have heq := congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))
      change ofT c * b.1 = ofS a at heq
      exact hS_not_mem_K a (heq ▸ hK_ideal.mul_right (Or.inl ⟨c, rfl⟩) b.1)
  have hcc_in_TATc : ccB.1 ∈ TATc := Or.inl ⟨c, (hofT_mul_ofT c c).symm⟩
  have hTATc_lt_c : ∀ x : B, x.1 ∈ TATc → GreenRLE x cB ∧ ¬ GreenRLE cB x := by
    intro ⟨x, hxB⟩ hx
    have hle : GreenRLE (⟨x, hxB⟩ : B) cB := by
      rcases hx with ⟨t, rfl⟩ | ⟨t, a, ha, rfl⟩ <;>
        obtain ⟨w, hw⟩ := isRightSimple_iff_forall_exists_mul.mp hT c t
      · exact greenRLE_iff.mpr ⟨(⟨ofT w * ofT c,
          B.mul_left_mem _ (LeftIdeal.subset_span _ (Or.inr rfl))⟩ : B), by
          rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
          change ofT c * (ofT w * ofT c) = ofT t * ofT c; rw [← mul_assoc, hofT_mul_ofT, hw]⟩
      · exact greenRLE_iff.mpr ⟨(⟨ofT w * ofS a,
          B.mul_left_mem _ (LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩))⟩ : B), by
          rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
          change ofT c * (ofT w * ofS a) = ofT t * ofS a; rw [← mul_assoc, hofT_mul_ofT, hw]⟩
    refine ⟨hle, fun hback ↦ hc_not_le_mul cB ?_⟩
    have hEq : (⟨ofT c * cB.1, B.mul_left_mem (ofT c) cB.2⟩ : B) = ccB :=
      Subtype.ext (hofT_mul_ofT c c)
    exact hEq ▸ hback.trans (hTATc_greenR ⟨x, hxB⟩ ccB hx hcc_in_TATc).1
  have hClass_cB : greenRClass cB = {cB} := by
    ext ⟨x, hxB⟩; simp only [mem_greenRClass_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hEq ↦ hEq ▸ GreenR.refl cB⟩
    rcases (hB_mem_iff x).mp hxB with ⟨a, ha, rfl⟩ | rfl | hxTATc
    · exact False.elim ((hc_lt_a a ha).2 hx.1)
    · rfl
    · exact False.elim ((hTATc_lt_c ⟨x, hxB⟩ hxTATc).2 hx.2)
  have hClass_ccB : greenRClass ccB = { x : B | x.1 ∈ TATc } := by
    ext ⟨x, hxB⟩; simp only [mem_greenRClass_iff, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hxTATc ↦ hTATc_greenR ⟨x, hxB⟩ ccB hxTATc hcc_in_TATc⟩
    rcases (hB_mem_iff x).mp hxB with ⟨a, ha, rfl⟩ | rfl | hxTATc
    · exact False.elim ((hc_lt_a a ha).2 (hx.1.trans (hTATc_lt_c ccB hcc_in_TATc).1))
    · exact False.elim ((hTATc_lt_c ccB hcc_in_TATc).2 hx.1)
    · exact hxTATc
  have hcc_lt_c : GreenRLE ccB cB ∧ ¬ GreenRLE cB ccB := hTATc_lt_c ccB hcc_in_TATc
  have hB_order : ∀ a b : S, ∀ ha : a ∈ A, ∀ hb : b ∈ A,
      GreenRLE (⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ : B)
        ⟨ofS b, LeftIdeal.subset_span _ (Or.inl ⟨b, hb, rfl⟩)⟩ ↔
        GreenRLE (⟨a, ha⟩ : A) ⟨b, hb⟩ := by
    intro a b ha hb; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨u, hu⟩ := greenRLE_iff.mp h
      cases u with
      | one =>
        exact (hofS_inj (congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu)))) ▸
          GreenRLE.refl (⟨a, ha⟩ : A)
      | coe x =>
        have hmul := congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))
        change ofS b * x.1 = ofS a at hmul
        rcases (hB_mem_iff x.1).mp x.2 with ⟨s, hsA, hxs⟩ | hxc | hxTATc
        · rw [hxs, hofS_mul_ofS] at hmul; refine greenRLE_iff.mpr ⟨(⟨s, hsA⟩ : A), ?_⟩
          rw [← WithOne.coe_mul, WithOne.coe_inj]; exact Subtype.ext (hofS_inj hmul)
        · rw [hxc, hofS_mul_ofT] at hmul
          exact False.elim (hS_not_mem_K a (hmul.symm ▸ Or.inl ⟨c, rfl⟩))
        · have hxK : x.1 ∈ K := by
            rcases hxTATc with ⟨t, hxt⟩ | ⟨t, s, _, hxt⟩
            · exact hxt ▸ Or.inl ⟨t * c, hofT_mul_ofT t c⟩
            · exact hxt ▸ Or.inr ⟨t, s, rfl⟩
          exact False.elim (hS_not_mem_K a (hmul ▸ hK_ideal.mul_left (ofS b) hxK))
    · obtain ⟨u, hu⟩ := greenRLE_iff.mp h
      cases u with
      | one =>
        have heq : b = a := congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))
        subst heq; exact GreenRLE.refl _
      | coe x =>
        have hmul : b * x.1 = a :=
          congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hu))
        exact greenRLE_iff.mpr
          ⟨(⟨ofS x.1, LeftIdeal.subset_span _ (Or.inl ⟨x.1, x.2, rfl⟩)⟩ : B), by
            rw [← WithOne.coe_mul, WithOne.coe_inj]; apply Subtype.ext
            change ofS b * ofS x.1 = ofS a; rw [hofS_mul_ofS, hmul]⟩
  have hHeight_U : rHeight U = rHeight S + 1 := by
    refine ENat.eq_of_forall_natCast_le_iff fun m ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      have hadd : ((m + 1 : ℕ) : ℕ∞) ≤ rHeight S + 1 ↔ (m : ℕ∞) ≤ rHeight S := by
        push_cast; exact WithTop.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)
      rw [hadd, le_rHeight_iff, le_rHeight_iff]; constructor
      · rintro ⟨f, hf⟩
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
        · have hfS : ∀ k : Fin m, ∃ a : S, f k.succ = ofS a := fun k ↦ by
            rcases hU_trich (f k.succ) with ⟨a, ha⟩ | hkK
            · exact ⟨a, ha⟩
            · exfalso; have h0k := hf (Fin.succ_pos k)
              rcases hU_trich (f 0) with ⟨a0, ha0⟩ | h0K
              · exact h0k.2 (by rw [ha0]; exact (hK_lt_S a0 (f k.succ) hkK).1)
              · exact h0k.2 (hK_greenR (f k.succ) hkK (f 0) h0K).1
          choose g hg using hfS; refine ⟨g, fun i j hij ↦ ?_⟩
          have hlt := hf (Fin.succ_lt_succ_iff.mpr hij); rw [hg i, hg j] at hlt
          rwa [hS_order, hS_order] at hlt
      · rintro ⟨f, hf⟩
        refine ⟨Fin.cons (ofT c) fun k ↦ ofS (f k), fun i j hij ↦ ?_⟩
        cases i using Fin.cases with
        | zero => cases j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl _)
          | succ j' => exact hK_lt_S (f j') (ofT c) (Or.inl ⟨c, rfl⟩)
        | succ i' => cases j using Fin.cases with
          | zero => exact absurd hij (Fin.succ_pos _).not_gt
          | succ j' => simpa only [Fin.cons_succ, hS_order] using hf (Fin.succ_lt_succ_iff.mp hij)
  have hHeight_B : rHeight B = rHeight A + 2 := by
    refine ENat.eq_of_forall_natCast_le_iff fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        have : Nonempty B := ⟨cB⟩
        exact ⟨fun _ ↦ le_trans (by decide : (1 : ℕ∞) ≤ 2) le_add_self,
          fun _ ↦ (one_le_rHeight (S := B)).trans_eq (by simp)⟩
      | succ m =>
        have hadd : ((m + 2 : ℕ) : ℕ∞) ≤ rHeight A + 2 ↔ (m : ℕ∞) ≤ rHeight A := by
          push_cast; exact WithTop.add_le_add_iff_right (by decide : (2 : ℕ∞) ≠ ⊤)
        rw [hadd, le_rHeight_iff, le_rHeight_iff]; constructor
        · rintro ⟨f, hf⟩
          by_cases hm0 : m = 0
          · subst hm0; exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
          · have hf_memA : ∀ k : Fin m, ∃ (a : S) (ha : a ∈ A), f k.succ.succ =
                ⟨ofS a, LeftIdeal.subset_span _ (Or.inl ⟨a, ha, rfl⟩)⟩ := by
              intro k
              rcases (hB_mem_iff (f k.succ.succ).1).mp (f k.succ.succ).2 with
                ⟨a, ha, hfa⟩ | hfc | hfTATc
              · exact ⟨a, ha, Subtype.ext hfa⟩
              · exfalso
                have hfc_eq : f k.succ.succ = cB := Subtype.ext hfc
                have h01 := hf (Fin.lt_def.mpr (by
                  change (0 : Fin (m + 2)).1 < (1 : Fin (m + 2)).1
                  simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))
                have h1_idx : (1 : Fin (m + 2)) = Fin.succ 0 := Fin.ext (by
                  change 1 % (m + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
                have hf_TATc : ∀ idx : Fin (m + 2), idx < k.succ.succ → (f idx).1 ∈ TATc := by
                  intro idx hidx
                  have hlt_c := hf hidx; rw [hfc_eq] at hlt_c
                  rcases (hB_mem_iff (f idx).1).mp (f idx).2 with ⟨a0, ha0, h0a⟩ | h0c | h0T
                  · exfalso
                    have h_eq : f idx = ⟨ofS a0, LeftIdeal.subset_span _ (Or.inl ⟨a0, ha0, rfl⟩)⟩ :=
                      Subtype.ext h0a
                    rw [h_eq] at hlt_c; exact (hc_lt_a a0 ha0).2 hlt_c.1
                  · exfalso; have h_eq : f idx = cB := Subtype.ext h0c
                    rw [h_eq] at hlt_c; exact hlt_c.2 (GreenRLE.refl cB)
                  · exact h0T
                have h1_lt : (1 : Fin (m + 2)) < k.succ.succ := by
                  rw [h1_idx]; exact Fin.succ_lt_succ_iff.mpr (Fin.succ_pos k)
                exact h01.2 (hTATc_greenR (f 1) (f 0) (hf_TATc 1 h1_lt)
                  (hf_TATc 0 (Fin.succ_pos _))).1
              · exfalso
                have h0k := hf (show (0 : Fin (m + 2)) < k.succ.succ from Fin.succ_pos _)
                rcases (hB_mem_iff (f 0).1).mp (f 0).2 with ⟨a0, ha0, h0a⟩ | h0c | h0T
                · have h_eq : f 0 = ⟨ofS a0, LeftIdeal.subset_span _ (Or.inl ⟨a0, ha0, rfl⟩)⟩ :=
                    Subtype.ext h0a
                  rw [h_eq] at h0k
                  exact h0k.2 ((hTATc_lt_c _ hfTATc).1.trans (hc_lt_a a0 ha0).1)
                · have h_eq : f 0 = cB := Subtype.ext h0c
                  rw [h_eq] at h0k; exact h0k.2 (hTATc_lt_c _ hfTATc).1
                · exact h0k.2 (hTATc_greenR _ (f 0) hfTATc h0T).1
            choose val hmem hfeq using hf_memA; refine ⟨fun k ↦ ⟨val k, hmem k⟩, fun i j hij ↦ ?_⟩
            have hlt := hf (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hij))
            rw [hfeq i, hfeq j] at hlt; rwa [hB_order, hB_order] at hlt
        · rintro ⟨f, hf⟩
          let g : Fin (m + 2) → B := Fin.cons ccB (Fin.cons cB
            fun k ↦ ⟨ofS (f k).1, LeftIdeal.subset_span _ (Or.inl ⟨(f k).1, (f k).2, rfl⟩)⟩)
          refine ⟨g, fun i j hij ↦ ?_⟩
          cases i using Fin.cases with
          | zero => cases j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl _)
            | succ j' => cases j' using Fin.cases with
              | zero => exact hcc_lt_c
              | succ k => exact greenRLT_trans hcc_lt_c (hc_lt_a (f k).1 (f k).2)
          | succ i' => cases j using Fin.cases with
            | zero => exact absurd hij (Fin.succ_pos _).not_gt
            | succ j' =>
              have hij' := Fin.succ_lt_succ_iff.mp hij
              cases i' using Fin.cases with
              | zero => cases j' using Fin.cases with
                | zero => exact absurd hij' (lt_irrefl _)
                | succ k => exact hc_lt_a (f k).1 (f k).2
              | succ i'' => cases j' using Fin.cases with
                | zero => exact absurd hij' (Fin.succ_pos _).not_gt
                | succ j'' =>
                  have hlt := hf (Fin.succ_lt_succ_iff.mp hij')
                  exact ⟨(hB_order (f i'').1 (f j'').1 (f i'').2 (f j'').2).mpr hlt.1,
                    mt (hB_order (f j'').1 (f i'').1 (f j'').2 (f i'').2).mp hlt.2⟩
  exact ⟨hK_kernel, hK_greenR, hK_lt_S, hS_order, hB_inter_S, hClass_cB, hClass_ccB, hcc_lt_c,
    hc_lt_a, hB_order, hHeight_U, hHeight_B⟩

/-- **Question (4) Corollary (`main.tex:649-656`)**: For every $n \ge 1$, there exists a
semigroup $S$ with a left ideal $A$ such that $\HR(S) = n$ and $\HR(A) = 2n$. -/
theorem exists_leftIdeal_rHeight_eq_two_mul :
    ∀ n : ℕ, 1 ≤ n →
      ∃ (S : Type) (_ : Semigroup S) (A : LeftIdeal S),
        rHeight S = n ∧ rHeight A = 2 * n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨h1, h2⟩ := baerLevi_nat_leftIdeal_rHeight
    exact ⟨BaerLevi ℕ, inferInstance, LeftIdeal.principal BaerLevi.evenShift, h1, by simpa using h2⟩
  | succ k hk ih =>
    obtain ⟨S, instS, A, hS, hA⟩ := ih
    have ⟨_, _, hT_rs, hT_noIdem, _⟩ := BaerLevi.witness_baerLevi_nat
    let ofS : S → LeftIdealExt S (BaerLevi ℕ) :=
      fun a ↦ PresentedSemigroup.of (leftIdealExtRels S (BaerLevi ℕ)) (Sum.inl a)
    let ofT : BaerLevi ℕ → LeftIdealExt S (BaerLevi ℕ) :=
      fun t ↦ PresentedSemigroup.of (leftIdealExtRels S (BaerLevi ℕ)) (Sum.inr t)
    let B : LeftIdeal (LeftIdealExt S (BaerLevi ℕ)) :=
      LeftIdeal.span (ofS '' (A : Set S) ∪ {ofT BaerLevi.evenShift})
    have hthm := thm_leftIdeal hT_rs hT_noIdem A BaerLevi.evenShift
    refine ⟨LeftIdealExt S (BaerLevi ℕ), inferInstance, B, ?_, ?_⟩
    · rw [hthm.2.2.2.2.2.2.2.2.2.2.1, hS]; push_cast; ring
    · have hB := hthm.2.2.2.2.2.2.2.2.2.2.2
      dsimp only at hB; rw [hB, hA]; push_cast; ring

end LeftIdealExtension

end Papers.arxiv_2204_03377
