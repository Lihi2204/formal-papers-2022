module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Gould, Georgia Schneider,
   "Semigroups of straight left inverse quotients", arXiv:2205.01405,
   https://arxiv.org/abs/2205.01405. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import Papers.arxiv_2205_01405.RightAmple
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Algebra.Group.Subsemigroup.Operations

/-!
# Left I-Orders, Straightness, and Fountain–Gould Left Orders

Formalization of Sections 1 and 2 of Victoria Gould and Georgia Schneider,
*"Semigroups of straight left inverse quotients"* (`arXiv:2205.01405`):

- **Left I-orders and straight left I-orders** (Definition `\label{defn:inverseiquotient}`):
  `IsLeftIOrder`, `IsStraightLeftIOrder`, homomorphism variants `IsLeftIOrderHom` and
  `IsStraightLeftIOrderHom`, together with the literal Definition 1.1 typo predicate
  `IsLiteralSRelLeftIOrder` and counterexample `not_isLiteralSRelLeftIOrder_multiplicativeNat`.
- **$\mathcal{L}$-class intersection criterion** (Lemma `\label{IntersectLclass}`):
  `intersectLClass` and `intersectLClass_hom`.
- **Comparison with left Fountain–Gould orders** (Lemma `\label{fg-i}` and Example 2.3):
  `IsSquareCancellable`, `HasSubgroupInverseIn`, `IsLeftFountainGouldOrder`,
  `isStraightLeftIOrder_of_isLeftFountainGouldOrder`, and the bicyclic right-unit witness
  `bicyclicRightUnit_isStraightLeftIOrder` / `bicyclicRightUnit_not_isLeftFountainGouldOrder`.
- **Automatic straightness for completely semisimple inverse semigroups with ACC on
  $\le_{\mathcal{J}}$ and finite inverse semigroups** (Theorem `\label{thm:css}` and Corollary
  `\label{cor:straight}`): `isStraightLeftIOrder_of_isCompletelySemisimple` and
  `isStraightLeftIOrder_of_finite`.
- **Non-straight left I-order of surjective partial bijections on a countably infinite set**
  (Example `\label{nonstraight}`): `surjectivePartialPermSubsemigroup`,
  `surjectivePartialPerm_isLeftIOrder`, and `surjectivePartialPerm_not_isStraightLeftIOrder`.
- **Clifford semigroup coincidence** (Example 2.7):
  `isLeftIOrder_iff_isLeftFountainGouldOrder_of_isCliffordSemigroup`.
-/

@[expose] public section

namespace Papers.arxiv_2205_01405

/-! ### 1. Left I-Orders and Straightness (Definition `\label{defn:inverseiquotient}`) -/

section LeftIOrders

/-- A subsemigroup $S$ of an inverse semigroup $Q$ is a *left I-order* in $Q$ (and $Q$ is a
*semigroup of left I-quotients* of $S$) if every $q \in Q$ can be written as $q = a^{-1} b$ for
some $a, b \in S$. -/
def IsLeftIOrder {Q : Type*} [InverseSemigroup Q] (S : Subsemigroup Q) : Prop :=
  ∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, q = star a * b

lemma isLeftIOrder_def {Q : Type*} [InverseSemigroup Q] (S : Subsemigroup Q) :
    IsLeftIOrder S = ∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, q = star a * b := rfl

@[simp, grind =]
theorem isLeftIOrder_iff {Q : Type*} [InverseSemigroup Q] {S : Subsemigroup Q} :
    IsLeftIOrder S ↔ ∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, q = star a * b := Iff.rfl

/-- A subsemigroup $S$ of an inverse semigroup $Q$ is a *straight left I-order* in $Q$ (and $Q$ is
a *semigroup of straight left I-quotients* of $S$) if every $q \in Q$ can be written as
$q = a^{-1} b$ for some $a, b \in S$ with $a \mathrel{\mathcal{R}^Q} b$. -/
def IsStraightLeftIOrder {Q : Type*} [InverseSemigroup Q] (S : Subsemigroup Q) : Prop :=
  ∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, Semigroup.GreenR a b ∧ q = star a * b

lemma isStraightLeftIOrder_def {Q : Type*} [InverseSemigroup Q] (S : Subsemigroup Q) :
    IsStraightLeftIOrder S =
      ∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, Semigroup.GreenR a b ∧ q = star a * b := rfl

@[simp, grind =]
theorem isStraightLeftIOrder_iff {Q : Type*} [InverseSemigroup Q] {S : Subsemigroup Q} :
    IsStraightLeftIOrder S ↔
      ∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, Semigroup.GreenR a b ∧ q = star a * b := Iff.rfl

/-- Every straight left I-order is a left I-order. -/
theorem IsStraightLeftIOrder.isLeftIOrder {Q : Type*} [InverseSemigroup Q] {S : Subsemigroup Q}
    (hS : IsStraightLeftIOrder S) : IsLeftIOrder S :=
  fun q ↦ let ⟨a, ha, b, hb, _, hq⟩ := hS q; ⟨a, ha, b, hb, hq⟩

/-- Homomorphism formulation of `IsLeftIOrder`: the image of `φ : S →ₙ* Q` is a left I-order in
`Q`. -/
def IsLeftIOrderHom {S Q : Type*} [Semigroup S] [InverseSemigroup Q] (φ : S →ₙ* Q) : Prop :=
  ∀ q : Q, ∃ a b : S, q = star (φ a) * φ b

lemma isLeftIOrderHom_def {S Q : Type*} [Semigroup S] [InverseSemigroup Q] (φ : S →ₙ* Q) :
    IsLeftIOrderHom φ = ∀ q : Q, ∃ a b : S, q = star (φ a) * φ b := rfl

@[simp, grind =]
theorem isLeftIOrderHom_iff {S Q : Type*} [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q} :
    IsLeftIOrderHom φ ↔ ∀ q : Q, ∃ a b : S, q = star (φ a) * φ b := Iff.rfl

/-- Homomorphism formulation of `IsStraightLeftIOrder`: every `q : Q` equals `(φ a)⁻¹ (φ b)` for
some `a, b : S` with `φ a` and `φ b` $\mathcal{R}$-related in `Q`. -/
def IsStraightLeftIOrderHom {S Q : Type*} [Semigroup S] [InverseSemigroup Q] (φ : S →ₙ* Q) :
    Prop :=
  ∀ q : Q, ∃ a b : S, Semigroup.GreenR (φ a) (φ b) ∧ q = star (φ a) * φ b

lemma isStraightLeftIOrderHom_def {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (φ : S →ₙ* Q) :
    IsStraightLeftIOrderHom φ =
      ∀ q : Q, ∃ a b : S, Semigroup.GreenR (φ a) (φ b) ∧ q = star (φ a) * φ b := rfl

@[simp, grind =]
theorem isStraightLeftIOrderHom_iff {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    {φ : S →ₙ* Q} :
    IsStraightLeftIOrderHom φ ↔
      ∀ q : Q, ∃ a b : S, Semigroup.GreenR (φ a) (φ b) ∧ q = star (φ a) * φ b := Iff.rfl

/-- Equivalence between `IsLeftIOrderHom φ` and `IsLeftIOrder φ.srange`. -/
theorem isLeftIOrderHom_iff_srange {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (φ : S →ₙ* Q) : IsLeftIOrderHom φ ↔ IsLeftIOrder φ.srange := by
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨a, b, hq⟩ := h q
    exact ⟨φ a, ⟨a, rfl⟩, φ b, ⟨b, rfl⟩, hq⟩
  · obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hq⟩ := h q
    exact ⟨a, b, hq⟩

/-- Equivalence between `IsStraightLeftIOrderHom φ` and `IsStraightLeftIOrder φ.srange`. -/
theorem isStraightLeftIOrderHom_iff_srange {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (φ : S →ₙ* Q) : IsStraightLeftIOrderHom φ ↔ IsStraightLeftIOrder φ.srange := by
  refine ⟨fun h q ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨a, b, hr, hq⟩ := h q
    exact ⟨φ a, ⟨a, rfl⟩, φ b, ⟨b, rfl⟩, hr, hq⟩
  · obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hr, hq⟩ := h q
    exact ⟨a, b, hr, hq⟩

/-- Literal condition from the slip "$a \mathrel{\mathcal{R}} b$ in $S$" in Definition 1.1 of
`arXiv:2205.01405` (whereas the intended condition is $a \mathrel{\mathcal{R}^Q} b$ in $Q$). -/
def IsLiteralSRelLeftIOrder {Q : Type*} [InverseSemigroup Q] (S : Subsemigroup Q) : Prop :=
  ∀ q : Q, ∃ a b : S, Semigroup.GreenR a b ∧ q = star (a : Q) * (b : Q)

/-- Counterexample to the literal "$a \mathrel{\mathcal{R}} b$ in $S$" wording in Definition 1.1:
the additive submonoid $\mathbb{N}$ inside the group $(\mathbb{Z}, +)$ (which is a completely
semisimple inverse semigroup with trivial $\mathcal{J}$-order) is a straight left I-order under
$\mathcal{R}^Q$, yet fails the literal $\mathcal{R}^S$ condition. -/
theorem not_isLiteralSRelLeftIOrder_multiplicativeNat :
    let G := Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)
    let S : Subsemigroup G :=
      { carrier := {x : G | 0 ≤ Multiplicative.toAdd x.val}
        mul_mem' := fun {a b} ha hb ↦ by
          change 0 ≤ Multiplicative.toAdd a.val + Multiplicative.toAdd b.val
          exact add_nonneg ha hb }
    IsLeftIOrder S ∧ IsStraightLeftIOrder S ∧
      Semigroup.IsCompletelySemisimple G ∧ ¬ IsLiteralSRelLeftIOrder S := by
  intro G S
  have hL : IsLeftIOrder S := by
    intro q
    let k : ℤ := Multiplicative.toAdd q.val
    refine ⟨⟨Multiplicative.ofAdd (max (-k) 0)⟩, le_max_right (-k) 0,
      ⟨Multiplicative.ofAdd (max k 0)⟩, le_max_right k 0, ?_⟩
    apply Semigroup.GroupAsInverseSemigroup.ext
    apply Multiplicative.toAdd.injective
    change k = -(max (-k) 0) + max k 0
    omega
  have hS : IsStraightLeftIOrder S := by
    intro q
    obtain ⟨a, ha, b, hb, hq⟩ := hL q
    exact ⟨a, ha, b, hb, Semigroup.Group.greenH a b |>.greenR, hq⟩
  refine ⟨hL, hS, Semigroup.Group.isCompletelySemisimple G, fun hLit ↦ ?_⟩
  obtain ⟨a, b, hab, hq⟩ := hLit ⟨Multiplicative.ofAdd (1 : ℤ)⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Semigroup.greenR_iff.mp hab
  have hab_eq : (a : G) = (b : G) := by
    apply Semigroup.GroupAsInverseSemigroup.ext
    apply Multiplicative.toAdd.injective
    have ha_nn : 0 ≤ Multiplicative.toAdd (a : G).val := a.2
    have hb_nn : 0 ≤ Multiplicative.toAdd (b : G).val := b.2
    have h1 : Multiplicative.toAdd (b : G).val ≤ Multiplicative.toAdd (a : G).val := by
      cases u with
      | one =>
        have h1' := congrArg (fun x : S ↦ Multiplicative.toAdd (x : G).val)
          (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))
        omega
      | coe s =>
        have hs_nn : 0 ≤ Multiplicative.toAdd (s : G).val := s.2
        have h1' := congrArg (fun x : S ↦ Multiplicative.toAdd (x : G).val)
          (WithOne.coe_inj.mp ((WithOne.coe_mul b s).trans hu))
        change Multiplicative.toAdd (b : G).val + Multiplicative.toAdd (s : G).val =
          Multiplicative.toAdd (a : G).val at h1'
        omega
    have h2 : Multiplicative.toAdd (a : G).val ≤ Multiplicative.toAdd (b : G).val := by
      cases v with
      | one =>
        have h2' := congrArg (fun x : S ↦ Multiplicative.toAdd (x : G).val)
          (WithOne.coe_inj.mp ((mul_one _).symm.trans hv))
        omega
      | coe t =>
        have ht_nn : 0 ≤ Multiplicative.toAdd (t : G).val := t.2
        have h2' := congrArg (fun x : S ↦ Multiplicative.toAdd (x : G).val)
          (WithOne.coe_inj.mp ((WithOne.coe_mul a t).trans hv))
        change Multiplicative.toAdd (a : G).val + Multiplicative.toAdd (t : G).val =
          Multiplicative.toAdd (b : G).val at h2'
        omega
    omega
  have h1 := congrArg (fun x : G ↦ Multiplicative.toAdd x.val) hq
  rw [hab_eq] at h1
  change (1 : ℤ) = -(Multiplicative.toAdd (b : G).val) +
    Multiplicative.toAdd (b : G).val at h1
  omega

end LeftIOrders

/-! ### 2. The $\mathcal{L}$-Class Intersection Criterion (Lemma `\label{IntersectLclass}`) -/

section IntersectLClass

/-- **Lemma `\label{IntersectLclass}`**: Let $S$ be a left I-order in $Q$. Then $S$ is straight in
$Q$ if and only if $S$ intersects every $\mathcal{L}$-class of $Q$. -/
theorem intersectLClass {Q : Type*} [InverseSemigroup Q] {S : Subsemigroup Q}
    (hS : IsLeftIOrder S) :
    IsStraightLeftIOrder S ↔ ∀ q : Q, ∃ b ∈ S, Semigroup.GreenL b q := by
  refine ⟨fun hStraight q ↦ ?_, fun hInter q ↦ ?_⟩
  · obtain ⟨a, _, b, hb, hab, rfl⟩ := hStraight q
    refine ⟨b, hb, InverseSemigroup.greenL_iff_star_mul_eq.mpr ?_⟩
    have hR : a * star a = b * star b := InverseSemigroup.greenR_iff_mul_star_eq.mp hab
    calc star b * b = star b * (b * star b) * b := by
          rw [← mul_assoc (star b) b (star b), InverseSemigroup.star_mul_self_mul_star b]
      _ = star b * (a * star a) * b := by rw [hR]
      _ = star (star a * b) * (star a * b) := by
          simp only [star_mul, star_star, mul_assoc]
  · obtain ⟨a, ha, b, hb, rfl⟩ := hS q
    let f : Q := (a * star a) * (b * star b)
    have hf_idem : f ∈ InverseSemigroup.idempotents Q :=
      InverseSemigroup.mul_mem_idempotents
        (InverseSemigroup.mul_star_self_mem_idempotents a)
        (InverseSemigroup.mul_star_self_mem_idempotents b)
    obtain ⟨u, hu, huf⟩ := hInter f
    have hu_star : star u * u = f := by
      rw [InverseSemigroup.greenL_iff_star_mul_eq.mp huf,
        InverseSemigroup.star_eq_self_of_mem_idempotents hf_idem,
        InverseSemigroup.mem_idempotents_iff.mp hf_idem]
    have hfa : f * (a * star a) = f := by
      calc ((a * star a) * (b * star b)) * (a * star a)
          = ((a * star a) * (a * star a)) * (b * star b) := by
            rw [mul_assoc (a * star a), InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.mul_star_self_mem_idempotents b)
              (InverseSemigroup.mul_star_self_mem_idempotents a), ← mul_assoc]
        _ = f := by
            rw [InverseSemigroup.mem_idempotents_iff.mp
              (InverseSemigroup.mul_star_self_mem_idempotents a)]
    have hfb : f * (b * star b) = f := by
      rw [mul_assoc, InverseSemigroup.mem_idempotents_iff.mp
        (InverseSemigroup.mul_star_self_mem_idempotents b)]
    refine ⟨u * a, S.mul_mem hu ha, u * b, S.mul_mem hu hb, ?_, ?_⟩
    · rw [InverseSemigroup.greenR_iff_mul_star_eq]
      have hua : (u * a) * star (u * a) = u * star u := by
        calc (u * a) * star (u * a)
            = u * (a * star a) * star u := by simp only [star_mul, mul_assoc]
          _ = (u * star u * u) * (a * star a) * star u := by
              nth_rw 1 [← InverseSemigroup.mul_star_mul_self u]
          _ = u * (f * (a * star a)) * star u := by
              simp only [mul_assoc, ← hu_star]
          _ = (u * star u * u) * star u := by
              rw [hfa]; simp only [mul_assoc, ← hu_star]
          _ = u * star u := by rw [InverseSemigroup.mul_star_mul_self u]
      have hub : (u * b) * star (u * b) = u * star u := by
        calc (u * b) * star (u * b)
            = u * (b * star b) * star u := by simp only [star_mul, mul_assoc]
          _ = (u * star u * u) * (b * star b) * star u := by
              nth_rw 1 [← InverseSemigroup.mul_star_mul_self u]
          _ = u * (f * (b * star b)) * star u := by
              simp only [mul_assoc, ← hu_star]
          _ = (u * star u * u) * star u := by
              rw [hfb]; simp only [mul_assoc, ← hu_star]
          _ = u * star u := by rw [InverseSemigroup.mul_star_mul_self u]
      exact hua.trans hub.symm
    · calc star a * b
          = (star a * a * star a) * (b * star b * b) := by
            rw [InverseSemigroup.star_mul_self_mul_star a,
              InverseSemigroup.mul_star_mul_self b]
        _ = star a * f * b := by simp only [f, mul_assoc]
        _ = star a * (star u * u) * b := by rw [hu_star]
        _ = star (u * a) * (u * b) := by simp only [star_mul, mul_assoc]

/-- Homomorphism version of Lemma `\label{IntersectLclass}`. -/
theorem intersectLClass_hom {S Q : Type*} [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q}
    (hφ : IsLeftIOrderHom φ) :
    IsStraightLeftIOrderHom φ ↔ ∀ q : Q, ∃ b : S, Semigroup.GreenL (φ b) q := by
  rw [isStraightLeftIOrderHom_iff_srange, intersectLClass ((isLeftIOrderHom_iff_srange φ).mp hφ)]
  exact ⟨fun h q ↦ let ⟨_, ⟨b, rfl⟩, hL⟩ := h q; ⟨b, hL⟩,
    fun h q ↦ let ⟨b, hL⟩ := h q; ⟨φ b, ⟨b, rfl⟩, hL⟩⟩

end IntersectLClass

/-! ### 3. Fountain–Gould Left Orders and Lemma `\label{fg-i}` -/

section FountainGouldOrders

/-- An element $a$ of a semigroup $S$ is *square-cancellable* if $u a^2 = v a^2 \implies u a = v a$
and $a^2 u = a^2 v \implies a u = a v$ for all $u, v \in S^1$. -/
def IsSquareCancellable {S : Type*} [Semigroup S] (a : S) : Prop :=
  (∀ u v : WithOne S, u * (a : WithOne S) * (a : WithOne S) =
      v * (a : WithOne S) * (a : WithOne S) →
    u * (a : WithOne S) = v * (a : WithOne S)) ∧
  (∀ u v : WithOne S, (a : WithOne S) * (a : WithOne S) * u =
      (a : WithOne S) * (a : WithOne S) * v →
    (a : WithOne S) * u = (a : WithOne S) * v)

/-- $a^\sharp$ is the group inverse of $a$ in some subgroup of $Q$. -/
def HasSubgroupInverseIn {Q : Type*} [Semigroup Q] (a aSharp : Q) : Prop :=
  ∃ G : Set Q, Semigroup.IsSubgroupSet G ∧ a ∈ G ∧ aSharp ∈ G ∧
    ∃ e ∈ G, IsIdempotentElem e ∧
      (∀ g ∈ G, e * g = g ∧ g * e = g) ∧ a * aSharp = e ∧ aSharp * a = e

/-- A subsemigroup $S$ of $Q$ is a *left Fountain–Gould order* in $Q$ if every $q \in Q$ can be
written as $q = a^\sharp b$ for some $a, b \in S$ where $a^\sharp$ is the inverse of $a$ in a
subgroup of $Q$, and every square-cancellable element of $S$ lies in a subgroup of $Q$. -/
def IsLeftFountainGouldOrder {Q : Type*} [Semigroup Q] (S : Subsemigroup Q) : Prop :=
  (∀ q : Q, ∃ a ∈ S, ∃ b ∈ S, ∃ aSharp : Q, HasSubgroupInverseIn a aSharp ∧ q = aSharp * b) ∧
    (∀ a : S, IsSquareCancellable a → Semigroup.MemSubgroup (a : Q))

private lemma eq_star_of_hasSubgroupInverseIn {Q : Type*} [InverseSemigroup Q] {a aSharp : Q}
    (h : HasSubgroupInverseIn a aSharp) : aSharp = star a ∧ a * star a = star a * a := by
  obtain ⟨G, _, ha, haS, e, _, _, hid, haaS, haSa⟩ := h
  have hinv : IsSemigroupInverse a aSharp := by
    rw [isSemigroupInverse_iff]
    exact ⟨by rw [haaS, (hid a ha).1], by rw [haSa, (hid aSharp haS).1]⟩
  have hstar : aSharp = star a :=
    (InverseSemigroup.isSemigroupInverse_iff_eq_star a aSharp).mp hinv
  refine ⟨hstar, ?_⟩
  rw [← hstar, haaS, haSa]

/-- **Lemma `\label{fg-i}`**: Every left Fountain–Gould order in an inverse semigroup $Q$ is a
straight left I-order in $Q$. -/
theorem isStraightLeftIOrder_of_isLeftFountainGouldOrder {Q : Type*} [InverseSemigroup Q]
    {S : Subsemigroup Q} (hFG : IsLeftFountainGouldOrder S) : IsStraightLeftIOrder S := by
  have hL : IsLeftIOrder S := by
    intro q
    obtain ⟨a, ha, b, hb, aSharp, haS, rfl⟩ := hFG.1 q
    rw [(eq_star_of_hasSubgroupInverseIn haS).1]
    exact ⟨a, ha, b, hb, rfl⟩
  refine (intersectLClass hL).mpr fun q ↦ ?_
  obtain ⟨a, ha, b, hb, aSharp, haS, rfl⟩ := hFG.1 q
  obtain ⟨hstar, hcomm⟩ := eq_star_of_hasSubgroupInverseIn haS
  refine ⟨a * b, S.mul_mem ha hb, InverseSemigroup.greenL_iff_star_mul_eq.mpr ?_⟩
  rw [hstar]
  calc star (a * b) * (a * b)
      = star b * (star a * a) * b := by simp only [star_mul, mul_assoc]
    _ = star b * (a * star a) * b := by rw [hcomm]
    _ = star (star a * b) * (star a * b) := by
        simp only [star_mul, star_star, mul_assoc]

end FountainGouldOrders

/-! ### 4. Example 2.3: Bicyclic Right-Unit Subsemigroup -/

section ExampleBicyclicRightUnit

/-- The right-unit subsemigroup $S = \{(0, n) \mid n \in \mathbb{N}\}$ of the bicyclic monoid
$\mathcal{B}$. -/
def bicyclicRightUnitSubsemigroup : Subsemigroup Semigroup.BicyclicMonoid :=
  Semigroup.BicyclicMonoid.rightUnitSubmonoid.toSubsemigroup

/-- **Example 2.3 (Part 1)**: The right-unit subsemigroup $S = \{(0, n) \mid n \in \mathbb{N}\}$
is a straight left I-order in $\mathcal{B}$. -/
theorem bicyclicRightUnit_isStraightLeftIOrder :
    IsStraightLeftIOrder bicyclicRightUnitSubsemigroup := by
  have hL : IsLeftIOrder bicyclicRightUnitSubsemigroup := by
    intro x
    refine ⟨⟨0, x.left⟩, Semigroup.BicyclicMonoid.mem_rightUnitSubmonoid_iff.mpr rfl,
      ⟨0, x.right⟩, Semigroup.BicyclicMonoid.mem_rightUnitSubmonoid_iff.mpr rfl,
      Semigroup.BicyclicMonoid.eq_star_rightUnit_mul_rightUnit x⟩
  refine (intersectLClass hL).mpr fun x ↦ ?_
  exact ⟨⟨0, x.right⟩, Semigroup.BicyclicMonoid.mem_rightUnitSubmonoid_iff.mpr rfl,
    Semigroup.BicyclicMonoid.greenL_iff.mpr rfl⟩

/-- **Example 2.3 (Part 2)**: The right-unit subsemigroup $S = \{(0, n) \mid n \in \mathbb{N}\}$
is not a left Fountain–Gould order in $\mathcal{B}$. -/
theorem bicyclicRightUnit_not_isLeftFountainGouldOrder :
    ¬ IsLeftFountainGouldOrder bicyclicRightUnitSubsemigroup := by
  intro hFG
  obtain ⟨a, ha, b, hb, aSharp, haS, hq⟩ := hFG.1 Semigroup.BicyclicMonoid.q
  obtain ⟨hstar, hcomm⟩ := eq_star_of_hasSubgroupInverseIn haS
  have ha0 : a.left = 0 := Semigroup.BicyclicMonoid.mem_rightUnitSubmonoid_iff.mp ha
  have hb0 : b.left = 0 := Semigroup.BicyclicMonoid.mem_rightUnitSubmonoid_iff.mp hb
  have har : a.left = a.right := by
    have h1 := congrArg Semigroup.BicyclicMonoid.left hcomm
    simp only [Semigroup.BicyclicMonoid.mul_star_self, Semigroup.BicyclicMonoid.star_mul_self,
      Semigroup.BicyclicMonoid.idem_left] at h1
    exact h1
  have ha1 : a = 1 :=
    Semigroup.BicyclicMonoid.ext ha0 (har.symm.trans ha0)
  have hq0 : Semigroup.BicyclicMonoid.q.left = 0 := by
    rw [hq, hstar, ha1, star_one, one_mul]
    exact hb0
  simp only [Semigroup.BicyclicMonoid.q_left] at hq0
  omega

end ExampleBicyclicRightUnit

/-! ### 5. Completely Semisimple & Finite Inverse Semigroups -/

section CompletelySemisimpleAndFinite

/-- Quotient partial order $S / \mathcal{J}$ induced by `Semigroup.GreenJLE`. -/
abbrev GreenJPoset (S : Type*) [Semigroup S] : Type _ :=
  PreorderQuot (@Semigroup.GreenJLE S _) Semigroup.GreenJLE.refl
    (fun _ _ _ ↦ Semigroup.GreenJLE.trans)

/-- Canonical projection $a \mapsto J_a$ onto `GreenJPoset S`. -/
def greenJMk {S : Type*} [Semigroup S] (a : S) : GreenJPoset S :=
  preorderQuotMk (@Semigroup.GreenJLE S _) Semigroup.GreenJLE.refl
    (fun _ _ _ ↦ Semigroup.GreenJLE.trans) a

@[simp, grind =]
theorem greenJMk_le_iff {S : Type*} [Semigroup S] {a b : S} :
    greenJMk a ≤ greenJMk b ↔ Semigroup.GreenJLE a b := Iff.rfl

@[simp, grind =]
theorem greenJMk_eq_iff {S : Type*} [Semigroup S] {a b : S} :
    greenJMk a = greenJMk b ↔ Semigroup.GreenJ a b :=
  preorderQuotMk_eq_iff

private lemma eq_of_greenJ_of_le_of_isCompletelySemisimple {Q : Type*} [InverseSemigroup Q]
    (hCSS : Semigroup.IsCompletelySemisimple Q) {e f : Q}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hef : e * f = e)
    (hJ : Semigroup.GreenJ e f) : e = f := by
  obtain ⟨u, v, huv⟩ := hJ.2
  have hee : (e : WithOne Q) * (e : WithOne Q) = (e : WithOne Q) := by
    rw [← WithOne.coe_mul, he.eq]
  have hff : (f : WithOne Q) * (f : WithOne Q) = (f : WithOne Q) := by
    rw [← WithOne.coe_mul, hf.eq]
  have hfev : (f : WithOne Q) = ((f : WithOne Q) * u * (e : WithOne Q)) *
      ((e : WithOne Q) * v * (f : WithOne Q)) := by
    calc (f : WithOne Q) = (f : WithOne Q) * (f : WithOne Q) := hff.symm
      _ = ((f : WithOne Q) * (f : WithOne Q)) * (f : WithOne Q) := by nth_rw 1 [← hff]
      _ = (f : WithOne Q) * (u * (e : WithOne Q) * v) * (f : WithOne Q) := by
          nth_rw 2 [← huv]
      _ = (f : WithOne Q) * u * (e : WithOne Q) * (v * (f : WithOne Q)) := by
          simp only [mul_assoc]
      _ = (f : WithOne Q) * u * ((e : WithOne Q) * (e : WithOne Q)) * (v * (f : WithOne Q)) := by
          rw [hee]
      _ = ((f : WithOne Q) * u * (e : WithOne Q)) * ((e : WithOne Q) * v * (f : WithOne Q)) := by
          simp only [mul_assoc]
  have exists_coe_triple : ∀ (p : Q) (w : WithOne Q) (r : Q),
      ∃ z : Q, (z : WithOne Q) = (p : WithOne Q) * w * (r : WithOne Q) := fun p w r ↦
    WithOne.cases_on w ⟨p * r, by rw [mul_one, WithOne.coe_mul]⟩
      fun t ↦ ⟨p * t * r, by rw [WithOne.coe_mul, WithOne.coe_mul]⟩
  obtain ⟨x, hx⟩ := exists_coe_triple f u e
  obtain ⟨y, hy⟩ := exists_coe_triple e v f
  have hxy : x * y = f := WithOne.coe_inj.mp (by rw [WithOne.coe_mul, hx, hy, ← hfev])
  have hfx : f * x = x := WithOne.coe_inj.mp (by
    calc ((f * x : Q) : WithOne Q)
        = (f : WithOne Q) * ((f : WithOne Q) * u * (e : WithOne Q)) := by
          rw [WithOne.coe_mul, hx]
      _ = ((f : WithOne Q) * (f : WithOne Q)) * u * (e : WithOne Q) := by
          simp only [mul_assoc]
      _ = (x : WithOne Q) := by rw [hff, ← hx])
  have hxe : x * e = x := WithOne.coe_inj.mp (by
    calc ((x * e : Q) : WithOne Q)
        = ((f : WithOne Q) * u * (e : WithOne Q)) * (e : WithOne Q) := by
          rw [WithOne.coe_mul, hx]
      _ = (f : WithOne Q) * u * ((e : WithOne Q) * (e : WithOne Q)) := by
          simp only [mul_assoc]
      _ = (x : WithOne Q) := by rw [hee, ← hx])
  have hRx : Semigroup.GreenR x f :=
    ⟨⟨(x : WithOne Q), by rw [← WithOne.coe_mul, hfx]⟩,
      ⟨(y : WithOne Q), by rw [← WithOne.coe_mul, hxy]⟩⟩
  have hxstar : x * star x = f := by
    rw [InverseSemigroup.greenR_iff_mul_star_eq.mp hRx,
      InverseSemigroup.star_eq_self_of_mem_idempotents hf, hf.eq]
  have hstarx_idem : IsIdempotentElem (star x * x) :=
    InverseSemigroup.star_mul_self_mem_idempotents x
  have hD : Semigroup.GreenD (star x * x) f :=
    (InverseSemigroup.greenD_idempotents_iff hstarx_idem hf).mpr
      ⟨star x, by rw [star_star], by rw [star_star, hxstar]⟩
  have hstarx_le_f : (star x * x) * f = star x * x := by
    calc (star x * x) * f = (star x * (x * e)) * f := by rw [hxe]
      _ = (star x * x) * (e * f) := by simp only [mul_assoc]
      _ = (star x * x) * e := by rw [hef]
      _ = star x * x := by rw [mul_assoc, hxe]
  have hstarx_eq_f : star x * x = f :=
    hCSS hstarx_idem hf hD hstarx_le_f
      ((InverseSemigroup.comm_of_idempotent hf hstarx_idem).trans hstarx_le_f)
  calc e = e * f := hef.symm
    _ = e * (star x * x) := by rw [hstarx_eq_f]
    _ = (star x * x) * e := InverseSemigroup.comm_of_idempotent he hstarx_idem
    _ = star x * x := by rw [mul_assoc, hxe]
    _ = f := hstarx_eq_f

/-- **Theorem `\label{thm:css}`**: Let $Q$ be a completely semisimple inverse semigroup with the
ascending chain condition on the $\le_{\mathcal{J}}$-order. Then any left I-order in $Q$ is
straight. -/
theorem isStraightLeftIOrder_of_isCompletelySemisimple {Q : Type*} [InverseSemigroup Q]
    (hCSS : Semigroup.IsCompletelySemisimple Q) (hACC : WellFoundedGT (GreenJPoset Q))
    {S : Subsemigroup Q} (hS : IsLeftIOrder S) : IsStraightLeftIOrder S := by
  by_contra hNot
  have hNotInter : ¬ ∀ q : Q, ∃ x ∈ S, Semigroup.GreenL x q :=
    fun h ↦ hNot ((intersectLClass hS).mpr h)
  push Not at hNotInter
  obtain ⟨q₀, hq₀⟩ := hNotInter
  let e₀ : Q := star q₀ * q₀
  have he₀_idem : IsIdempotentElem e₀ := InverseSemigroup.star_mul_self_mem_idempotents q₀
  have he₀_miss : ∀ x ∈ S, ¬ Semigroup.GreenL x e₀ := fun x hx hLx ↦
    hq₀ x hx (hLx.trans (InverseSemigroup.greenL_star_mul_self q₀).symm)
  let T : Set (GreenJPoset Q) :=
    {j : GreenJPoset Q |
      ∃ e : Q, IsIdempotentElem e ∧ greenJMk e = j ∧ ∀ x ∈ S, ¬ Semigroup.GreenL x e}
  obtain ⟨jₘ, ⟨e, he_idem, hje, he_miss⟩, hjₘ_max⟩ :=
    hACC.has_min T ⟨greenJMk e₀, e₀, he₀_idem, rfl, he₀_miss⟩
  subst hje
  obtain ⟨a, ha, b, hb, hab⟩ := hS e
  have he_star : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he_idem
  have hba : star b * a = e := by
    calc star b * a = star b * star (star a) := by rw [star_star]
      _ = star (star a * b) := (star_mul (star a) b).symm
      _ = star e := by rw [hab]
      _ = e := he_star
  let f : Q := star a * a
  have hf_idem : IsIdempotentElem f := InverseSemigroup.star_mul_self_mem_idempotents a
  have hef_mul : e * f = e := by
    calc e * f = (star b * a) * (star a * a) := by rw [hba]
      _ = star b * (a * star a * a) := by simp only [mul_assoc]
      _ = star b * a := by rw [InverseSemigroup.mul_star_mul_self a]
      _ = e := hba
  have hef_le : greenJMk e ≤ greenJMk f :=
    greenJMk_le_iff.mpr ⟨(e : WithOne Q), 1, by rw [mul_one, ← WithOne.coe_mul, hef_mul]⟩
  have hef_ne : greenJMk e ≠ greenJMk f := by
    intro heq
    have hef_eq : e = f :=
      eq_of_greenJ_of_le_of_isCompletelySemisimple hCSS he_idem hf_idem hef_mul
        (greenJMk_eq_iff.mp heq)
    exact he_miss a ha (hef_eq ▸ InverseSemigroup.greenL_star_mul_self a)
  have hef_lt : greenJMk e < greenJMk f := lt_of_le_of_ne hef_le hef_ne
  let g : Q := a * star a
  have hg_idem : IsIdempotentElem g := InverseSemigroup.mul_star_self_mem_idempotents a
  have hJg : greenJMk g = greenJMk f := by
    rw [greenJMk_eq_iff]
    exact (InverseSemigroup.greenR_mul_star_self a).symm.greenD.greenJ.trans
      (InverseSemigroup.greenL_star_mul_self a).greenD.greenJ
  have hg_not_mem : greenJMk g ∉ T := fun hgT ↦ hjₘ_max (greenJMk g) hgT (hJg ▸ hef_lt)
  have hg_hit : ∃ c ∈ S, Semigroup.GreenL c g := by
    by_contra hmiss
    push Not at hmiss
    exact hg_not_mem ⟨g, hg_idem, rfl, hmiss⟩
  obtain ⟨c, hc, hcg⟩ := hg_hit
  have hcc : star c * c = g := by
    rw [InverseSemigroup.greenL_iff_star_mul_eq.mp hcg,
      InverseSemigroup.star_eq_self_of_mem_idempotents hg_idem,
      InverseSemigroup.mem_idempotents_iff.mp hg_idem]
  have hcb_L : Semigroup.GreenL (c * b) e := by
    rw [InverseSemigroup.greenL_iff_star_mul_eq, he_star, he_idem.eq]
    calc star (c * b) * (c * b)
        = star b * (star c * c) * b := by simp only [star_mul, mul_assoc]
      _ = star b * (a * star a) * b := by rw [hcc]
      _ = (star b * a) * (star a * b) := by simp only [mul_assoc]
      _ = e * e := by rw [hba, ← hab]
      _ = e := he_idem.eq
  exact he_miss (c * b) (S.mul_mem hc hb) hcb_L

/-- **Corollary `\label{cor:straight}`**: Every left I-order in a finite inverse semigroup is
straight. -/
theorem isStraightLeftIOrder_of_finite {Q : Type*} [InverseSemigroup Q] [Finite Q]
    {S : Subsemigroup Q} (hS : IsLeftIOrder S) : IsStraightLeftIOrder S := by
  have hFin : Finite (GreenJPoset Q) :=
    Quotient.finite (preorderSetoid (@Semigroup.GreenJLE Q _) Semigroup.GreenJLE.refl
      (fun _ _ _ ↦ Semigroup.GreenJLE.trans))
  have hACC : WellFoundedGT (GreenJPoset Q) :=
    @Finite.wellFounded_of_trans_of_irrefl (GreenJPoset Q) hFin (· > ·)
      ⟨fun _ _ _ h1 h2 ↦ lt_trans h2 h1⟩ ⟨fun _ h ↦ lt_irrefl _ h⟩
  exact isStraightLeftIOrder_of_isCompletelySemisimple
    (Semigroup.isCompletelySemisimple_of_finite Q) hACC hS

end CompletelySemisimpleAndFinite

/-! ### 6. Example `\label{nonstraight}`: Surjective Partial Bijections -/

section ExampleNonStraight

open InverseSemigroup InverseSemigroup.PartialPerm

/-- The subsemigroup $S \subseteq \mathcal{I}(X)$ of surjective partial bijections on $X$. -/
def surjectivePartialPermSubsemigroup (X : Type*) : Subsemigroup (PartialPerm X) where
  carrier := {f : PartialPerm X | f.ran = Set.univ}
  mul_mem' {f g} hf hg := by
    change (f * g).ran = Set.univ
    rw [ran_mul]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hz : z ∈ g.ran := hg.symm ▸ Set.mem_univ z
    obtain ⟨y, hy⟩ := mem_ran_iff.mp hz
    exact ⟨y, hf.symm ▸ Set.mem_univ y, hy⟩

private noncomputable def partialPermOfSubsetEquiv {X : Type*} {A B : Set X} (e : A ≃ B) :
    PartialPerm X where
  toPEquiv :=
    { toFun := fun x ↦
        have := Classical.propDecidable (x ∈ A)
        if hx : x ∈ A then some (e ⟨x, hx⟩).1 else none
      invFun := fun y ↦
        have := Classical.propDecidable (y ∈ B)
        if hy : y ∈ B then some (e.symm ⟨y, hy⟩).1 else none
      inv := fun x y ↦ by
        classical
        simp only
        constructor
        · intro h
          split_ifs at h with hy
          rcases h with ⟨⟩
          have hx : (e.symm ⟨y, hy⟩).1 ∈ A := (e.symm ⟨y, hy⟩).2
          have hsub : (⟨(e.symm ⟨y, hy⟩).1, hx⟩ : A) = e.symm ⟨y, hy⟩ := rfl
          simp only [hx, ↓reduceDIte, hsub, Equiv.apply_symm_apply]
        · intro h
          split_ifs at h with hx
          rcases h with ⟨⟩
          have hy : (e ⟨x, hx⟩).1 ∈ B := (e ⟨x, hx⟩).2
          have hsub : (⟨(e ⟨x, hx⟩).1, hy⟩ : B) = e ⟨x, hx⟩ := rfl
          simp only [hy, ↓reduceDIte, hsub, Equiv.symm_apply_apply] }

private lemma mem_toPEquiv_partialPermOfSubsetEquiv_iff {X : Type*} {A B : Set X} (e : A ≃ B)
    {x y : X} :
    y ∈ (partialPermOfSubsetEquiv e).toPEquiv x ↔ ∃ hx : x ∈ A, (e ⟨x, hx⟩).1 = y := by
  classical
  change (partialPermOfSubsetEquiv e).toPEquiv.toFun x = some y ↔ _
  dsimp only [partialPermOfSubsetEquiv]
  split_ifs with hx
  · exact ⟨fun h ↦ ⟨hx, Option.some.inj h⟩, fun ⟨_, h⟩ ↦ congrArg some h⟩
  · exact ⟨fun h ↦ False.elim h, fun ⟨hx', _⟩ ↦ False.elim (hx hx')⟩

private lemma ran_partialPermOfSubsetEquiv {X : Type*} {A B : Set X} (e : A ≃ B) :
    (partialPermOfSubsetEquiv e).ran = B := by
  ext y
  rw [mem_ran_iff]
  refine ⟨?_, fun hy ↦ ⟨(e.symm ⟨y, hy⟩).1,
    mem_toPEquiv_partialPermOfSubsetEquiv_iff e |>.mpr
      ⟨(e.symm ⟨y, hy⟩).2, congrArg Subtype.val (Equiv.apply_symm_apply e ⟨y, hy⟩)⟩⟩⟩
  rintro ⟨x, hx⟩
  obtain ⟨hxA, rfl⟩ := (mem_toPEquiv_partialPermOfSubsetEquiv_iff e).mp hx
  exact (e ⟨x, hxA⟩).2

private def setCast {X : Type*} {A B : Set X} (h : A = B) : A ≃ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma setCast_apply {X : Type*} {A B : Set X} (h : A = B) (x : A) :
    (setCast h x).1 = x.1 := rfl

private noncomputable def equivNatOfCountableInfinite {X : Type*} [Countable X]
    {U : Set X} (hU : U.Infinite) : U ≃ ℕ :=
  let hbij := Function.Embedding.schroeder_bernstein hU.natEmbedding.injective
    (Classical.choose_spec (Countable.exists_injective_nat U))
  (Equiv.ofBijective (Classical.choose hbij) (Classical.choose_spec hbij)).symm

private lemma subsetEquivOfCountableInfinite {X : Type*} [Countable X]
    {U V : Set X} (hU : U.Infinite) (hV : V.Infinite) : Nonempty (U ≃ V) :=
  ⟨(equivNatOfCountableInfinite hU).trans (equivNatOfCountableInfinite hV).symm⟩

private lemma splitInfinite {X : Type*} [Countable X] {U : Set X} (hU : U.Infinite) :
    ∃ V W : Set X, Disjoint V W ∧ V ∪ W = U ∧ V.Infinite ∧ W.Infinite := by
  let e : U ≃ ℕ := equivNatOfCountableInfinite hU
  let V : Set X := {x : X | ∃ hx : x ∈ U, Even (e ⟨x, hx⟩)}
  let W : Set X := {x : X | ∃ hx : x ∈ U, Odd (e ⟨x, hx⟩)}
  refine ⟨V, W, Set.disjoint_left.mpr ?_, Set.ext fun x ↦ ?_, ?_, ?_⟩
  · rintro x ⟨hxV, hEven⟩ ⟨hxW, hOdd⟩
    have hEq : (⟨x, hxV⟩ : U) = ⟨x, hxW⟩ := rfl
    rw [hEq] at hEven
    exact (Nat.not_even_iff_odd.mpr hOdd) hEven
  · simp only [Set.mem_union, Set.mem_ofPred_eq, V, W]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · rcases Nat.even_or_odd (e ⟨x, hx⟩) with hE | hO
      · exact Or.inl ⟨hx, hE⟩
      · exact Or.inr ⟨hx, hO⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (e.symm (2 * n)).1) (fun m n hmn ↦ ?_) fun n ↦
        ⟨(e.symm (2 * n)).2, ?_⟩
    · have h1 : e.symm (2 * m) = e.symm (2 * n) := Subtype.ext hmn
      have h2 : 2 * m = 2 * n := e.symm.injective h1
      omega
    · have hsub : (⟨(e.symm (2 * n)).1, (e.symm (2 * n)).2⟩ : U) = e.symm (2 * n) := rfl
      rw [hsub, Equiv.apply_symm_apply]
      exact even_two_mul n
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ (e.symm (2 * n + 1)).1) (fun m n hmn ↦ ?_) fun n ↦
        ⟨(e.symm (2 * n + 1)).2, ?_⟩
    · have h1 : e.symm (2 * m + 1) = e.symm (2 * n + 1) := Subtype.ext hmn
      have h2 : 2 * m + 1 = 2 * n + 1 := e.symm.injective h1
      omega
    · have hsub : (⟨(e.symm (2 * n + 1)).1, (e.symm (2 * n + 1)).2⟩ : U) =
          e.symm (2 * n + 1) := rfl
      rw [hsub, Equiv.apply_symm_apply]
      exact odd_two_mul_add_one n

private lemma splitInfiniteFinite {X : Type*} [Countable X] {U D : Set X}
    (hU : U.Infinite) (hD : D.Finite) :
    ∃ V W : Set X, Disjoint V W ∧ V ∪ W = U ∧ Nonempty (V ≃ D) ∧ W.Infinite := by
  let e : U ≃ ℕ := equivNatOfCountableInfinite hU
  let n : ℕ := D.ncard
  let eD : D ≃ Fin n := hD.equivFin
  let V : Set X := {x : X | ∃ hx : x ∈ U, e ⟨x, hx⟩ < n}
  let W : Set X := {x : X | ∃ hx : x ∈ U, n ≤ e ⟨x, hx⟩}
  refine ⟨V, W, Set.disjoint_left.mpr ?_, Set.ext fun x ↦ ?_, ⟨?_⟩, ?_⟩
  · rintro x ⟨hxV, hlt⟩ ⟨hxW, hle⟩
    have hEq : (⟨x, hxV⟩ : U) = ⟨x, hxW⟩ := rfl
    rw [hEq] at hlt
    omega
  · simp only [Set.mem_union, Set.mem_ofPred_eq, V, W]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · rcases lt_or_ge (e ⟨x, hx⟩) n with hlt | hle
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hle⟩
  · refine
      { toFun := fun x ↦ eD.symm ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun y ↦ ⟨(e.symm (eD y).1).1, (e.symm (eD y).1).2, by
          have hsub : (⟨(e.symm (eD y).1).1, (e.symm (eD y).1).2⟩ : U) =
              e.symm (eD y).1 := rfl
          rw [hsub, Equiv.apply_symm_apply]
          exact (eD y).2⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          have h1 : (eD (eD.symm ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩)).val = e ⟨x.1, x.2.1⟩ :=
            congrArg Fin.val (Equiv.apply_symm_apply eD ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩)
          have hsub : (⟨(e.symm (eD (eD.symm ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩)).val).1,
              (e.symm (eD (eD.symm ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩)).val).2⟩ : U) =
              e.symm (eD (eD.symm ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩)).val := rfl
          change (e.symm (eD (eD.symm ⟨e ⟨x.1, x.2.1⟩, x.2.2⟩)).val).1 = x.1
          rw [h1, Equiv.symm_apply_apply]
        right_inv := fun y ↦ by
          apply Subtype.ext
          have hsub : (⟨(e.symm (eD y).1).1, (e.symm (eD y).1).2⟩ : U) =
              e.symm (eD y).1 := rfl
          change (eD.symm ⟨e ⟨(e.symm (eD y).1).1, (e.symm (eD y).1).2⟩, _⟩).1 = y.1
          simp only [hsub, Equiv.apply_symm_apply]
          exact congrArg Subtype.val (Equiv.symm_apply_apply eD y) }
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (e.symm (n + k)).1) (fun j k hjk ↦ ?_) fun k ↦
        ⟨(e.symm (n + k)).2, ?_⟩
    · have h1 : e.symm (n + j) = e.symm (n + k) := Subtype.ext hjk
      have h2 : n + j = n + k := e.symm.injective h1
      omega
    · have hsub : (⟨(e.symm (n + k)).1, (e.symm (n + k)).2⟩ : U) = e.symm (n + k) := rfl
      rw [hsub, Equiv.apply_symm_apply]
      omega

private noncomputable def equivUnion {X : Type*} {A₁ A₂ B₁ B₂ : Set X}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂) :
    (A₁ ∪ A₂ : Set X) ≃ (B₁ ∪ B₂ : Set X) where
  toFun x :=
    have := Classical.propDecidable (x.1 ∈ A₁)
    if hx : x.1 ∈ A₁ then ⟨(e₁ ⟨x.1, hx⟩).1, Or.inl (e₁ ⟨x.1, hx⟩).2⟩
    else ⟨(e₂ ⟨x.1, x.2.resolve_left hx⟩).1, Or.inr (e₂ ⟨x.1, x.2.resolve_left hx⟩).2⟩
  invFun y :=
    have := Classical.propDecidable (y.1 ∈ B₁)
    if hy : y.1 ∈ B₁ then ⟨(e₁.symm ⟨y.1, hy⟩).1, Or.inl (e₁.symm ⟨y.1, hy⟩).2⟩
    else ⟨(e₂.symm ⟨y.1, y.2.resolve_left hy⟩).1, Or.inr (e₂.symm ⟨y.1, y.2.resolve_left hy⟩).2⟩
  left_inv x := by
    classical
    apply Subtype.ext
    dsimp only
    rcases Classical.em (x.1 ∈ A₁) with hx1 | hx1
    · have hB1 : (e₁ ⟨x.1, hx1⟩).1 ∈ B₁ := (e₁ ⟨x.1, hx1⟩).2
      simp only [hx1, ↓reduceDIte, hB1]
      exact congrArg Subtype.val (Equiv.symm_apply_apply e₁ ⟨x.1, hx1⟩)
    · have hx2 : x.1 ∈ A₂ := x.2.resolve_left hx1
      have hB2 : (e₂ ⟨x.1, hx2⟩).1 ∈ B₂ := (e₂ ⟨x.1, hx2⟩).2
      have hnotB1 : (e₂ ⟨x.1, hx2⟩).1 ∉ B₁ := Set.disjoint_right.mp hB hB2
      simp only [hx1, ↓reduceDIte, hnotB1]
      exact congrArg Subtype.val (Equiv.symm_apply_apply e₂ ⟨x.1, hx2⟩)
  right_inv y := by
    classical
    apply Subtype.ext
    dsimp only
    rcases Classical.em (y.1 ∈ B₁) with hy1 | hy1
    · have hA1 : (e₁.symm ⟨y.1, hy1⟩).1 ∈ A₁ := (e₁.symm ⟨y.1, hy1⟩).2
      simp only [hy1, ↓reduceDIte, hA1]
      exact congrArg Subtype.val (Equiv.apply_symm_apply e₁ ⟨y.1, hy1⟩)
    · have hy2 : y.1 ∈ B₂ := y.2.resolve_left hy1
      have hA2 : (e₂.symm ⟨y.1, hy2⟩).1 ∈ A₂ := (e₂.symm ⟨y.1, hy2⟩).2
      have hnotA1 : (e₂.symm ⟨y.1, hy2⟩).1 ∉ A₁ := Set.disjoint_right.mp hA hA2
      simp only [hy1, ↓reduceDIte, hnotA1]
      exact congrArg Subtype.val (Equiv.apply_symm_apply e₂ ⟨y.1, hy2⟩)

private lemma equivUnion_apply_left {X : Type*} {A₁ A₂ B₁ B₂ : Set X}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂)
    {x : X} (hx1 : x ∈ A₁) (hxU : x ∈ A₁ ∪ A₂) :
    (equivUnion hA hB e₁ e₂ ⟨x, hxU⟩).1 = (e₁ ⟨x, hx1⟩).1 := by
  classical
  simp only [equivUnion, Equiv.coe_fn_mk, hx1, ↓reduceDIte]

private lemma equivUnion_apply_right {X : Type*} {A₁ A₂ B₁ B₂ : Set X}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂)
    {x : X} (hx1 : x ∉ A₁) (hx2 : x ∈ A₂) (hxU : x ∈ A₁ ∪ A₂) :
    (equivUnion hA hB e₁ e₂ ⟨x, hxU⟩).1 = (e₂ ⟨x, hx2⟩).1 := by
  classical
  simp only [equivUnion, Equiv.coe_fn_mk, hx1, ↓reduceDIte]

private noncomputable def partialPermDomainEquivRange {X : Type*} (γ : PartialPerm X) :
    γ.dom ≃ γ.ran where
  toFun x := ⟨Classical.choose (mem_dom_iff.mp x.2),
    mem_ran_iff.mpr ⟨x.1, Classical.choose_spec (mem_dom_iff.mp x.2)⟩⟩
  invFun y := ⟨Classical.choose (mem_ran_iff.mp y.2),
    mem_dom_iff.mpr ⟨y.1, Classical.choose_spec (mem_ran_iff.mp y.2)⟩⟩
  left_inv x := Subtype.ext <|
    γ.toPEquiv.inj (Classical.choose_spec (mem_ran_iff.mp
      (mem_ran_iff.mpr ⟨x.1, Classical.choose_spec (mem_dom_iff.mp x.2)⟩)))
      (Classical.choose_spec (mem_dom_iff.mp x.2))
  right_inv y := Subtype.ext <|
    γ.toPEquiv.symm.inj (PEquiv.mem_iff_mem γ.toPEquiv |>.mpr
      (Classical.choose_spec (mem_dom_iff.mp
        (mem_dom_iff.mpr ⟨y.1, Classical.choose_spec (mem_ran_iff.mp y.2)⟩))))
      (PEquiv.mem_iff_mem γ.toPEquiv |>.mpr (Classical.choose_spec (mem_ran_iff.mp y.2)))

private lemma mem_toPEquiv_iff_domainEquivRange {X : Type*} (γ : PartialPerm X) {x y : X} :
    y ∈ γ.toPEquiv x ↔ ∃ hx : x ∈ γ.dom, (partialPermDomainEquivRange γ ⟨x, hx⟩).1 = y := by
  refine ⟨fun h ↦ ⟨mem_dom_iff.mpr ⟨y, h⟩, ?_⟩, fun ⟨hx, h⟩ ↦ ?_⟩
  · exact γ.toPEquiv.symm.inj (PEquiv.mem_iff_mem γ.toPEquiv |>.mpr
      (Classical.choose_spec (mem_dom_iff.mp (mem_dom_iff.mpr ⟨y, h⟩))))
      (PEquiv.mem_iff_mem γ.toPEquiv |>.mpr h)
  · rw [← h]
    exact Classical.choose_spec (mem_dom_iff.mp hx)

private lemma exists_surjective_factor_of_ran_compl_infinite {X : Type*} [Countable X]
    (γ : PartialPerm X) (hC : γ.domᶜ.Infinite) :
    ∃ α ∈ surjectivePartialPermSubsemigroup X,
      ∃ β ∈ surjectivePartialPermSubsemigroup X, γ = star α * β := by
  let A : Set X := γ.dom
  let B : Set X := γ.ran
  let C : Set X := Aᶜ
  let D : Set X := Bᶜ
  have hAC_disj : Disjoint A C := disjoint_compl_right
  have hAC_univ : A ∪ C = Set.univ := Set.union_compl_self A
  have hBD_disj : Disjoint B D := disjoint_compl_right
  have hBD_univ : B ∪ D = Set.univ := Set.union_compl_self B
  have hFactor : ∀ (V W : Set X), Disjoint V W → V ∪ W = C →
      Nonempty (W ≃ C) → Nonempty (V ≃ D) →
      ∃ α ∈ surjectivePartialPermSubsemigroup X,
        ∃ β ∈ surjectivePartialPermSubsemigroup X, γ = star α * β := by
    intro V W hVW_disj hVW_univ ⟨eW⟩ ⟨eV⟩
    have hAW_disj : Disjoint A W :=
      Set.disjoint_of_subset_right (hVW_univ ▸ Set.subset_union_right) hAC_disj
    have hAV_disj : Disjoint A V :=
      Set.disjoint_of_subset_right (hVW_univ ▸ Set.subset_union_left) hAC_disj
    let eAlpha : (A ∪ W : Set X) ≃ (Set.univ : Set X) :=
      (equivUnion hAW_disj hAC_disj (Equiv.refl A) eW).trans (setCast hAC_univ)
    let eBeta : (A ∪ V : Set X) ≃ (Set.univ : Set X) :=
      (equivUnion hAV_disj hBD_disj (partialPermDomainEquivRange γ) eV).trans
        (setCast hBD_univ)
    let α : PartialPerm X := partialPermOfSubsetEquiv eAlpha
    let β : PartialPerm X := partialPermOfSubsetEquiv eBeta
    refine ⟨α, ran_partialPermOfSubsetEquiv eAlpha, β, ran_partialPermOfSubsetEquiv eBeta, ?_⟩
    apply PartialPerm.ext_mem_iff
    intro x z
    simp only [α, β, toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem,
      mem_toPEquiv_partialPermOfSubsetEquiv_iff]
    constructor
    · intro hxz
      rw [mem_toPEquiv_iff_domainEquivRange] at hxz
      obtain ⟨hxA, rfl⟩ := hxz
      refine ⟨x, ⟨Or.inl hxA, ?_⟩, ⟨Or.inl hxA, ?_⟩⟩
      · exact equivUnion_apply_left hAW_disj hAC_disj (Equiv.refl A) eW hxA (Or.inl hxA)
      · exact equivUnion_apply_left hAV_disj hBD_disj (partialPermDomainEquivRange γ) eV
          hxA (Or.inl hxA)
    · rintro ⟨y, ⟨hyAW, hyx⟩, ⟨hyAV, hyz⟩⟩
      have hyA : y ∈ A := by
        rcases hyAW with hyA | hyW
        · exact hyA
        · rcases hyAV with hyA | hyV
          · exact hyA
          · exact False.elim (Set.disjoint_left.mp hVW_disj hyV hyW)
      have hyx' : y = x :=
        (equivUnion_apply_left hAW_disj hAC_disj (Equiv.refl A) eW hyA hyAW).symm.trans hyx
      subst hyx'
      rw [mem_toPEquiv_iff_domainEquivRange]
      refine ⟨hyA, ?_⟩
      exact (equivUnion_apply_left hAV_disj hBD_disj (partialPermDomainEquivRange γ) eV
        hyA hyAV).symm.trans hyz
  by_cases hD : D.Infinite
  · obtain ⟨V, W, hVW_disj, hVW_univ, hV_inf, hW_inf⟩ := splitInfinite hC
    exact hFactor V W hVW_disj hVW_univ
      (subsetEquivOfCountableInfinite hW_inf hC) (subsetEquivOfCountableInfinite hV_inf hD)
  · rw [Set.not_infinite] at hD
    obtain ⟨V, W, hVW_disj, hVW_univ, hVD, hW_inf⟩ := splitInfiniteFinite hC hD
    exact hFactor V W hVW_disj hVW_univ (subsetEquivOfCountableInfinite hW_inf hC) hVD

/-- **Example `\label{nonstraight}` (Part 1)**: On a countably infinite set $X$, the subsemigroup
$S \subseteq \mathcal{I}(X)$ of surjective partial bijections is a left I-order in $\mathcal{I}(X)$.
-/
theorem surjectivePartialPerm_isLeftIOrder (X : Type*) [Countable X] [Infinite X] :
    IsLeftIOrder (surjectivePartialPermSubsemigroup X) := by
  intro γ
  by_cases hC : γ.domᶜ.Infinite
  · exact exists_surjective_factor_of_ran_compl_infinite γ hC
  · rw [Set.not_infinite] at hC
    by_cases hD : γ.ranᶜ.Infinite
    · have hC' : (star γ).domᶜ.Infinite := by simpa only [dom_star] using hD
      obtain ⟨α, hα, β, hβ, hstar⟩ := exists_surjective_factor_of_ran_compl_infinite (star γ) hC'
      refine ⟨β, hβ, α, hα, ?_⟩
      calc γ = star (star γ) := (star_star γ).symm
        _ = star (star α * β) := by rw [hstar]
        _ = star β * α := by rw [star_mul, star_star]
    · rw [Set.not_infinite] at hD
      let A : Set X := γ.dom
      let B : Set X := γ.ran
      let C : Set X := Aᶜ
      have hAC_disj : Disjoint A C := disjoint_compl_right
      have hCA_disj : Disjoint C A := disjoint_compl_left
      have hCA_univ : C ∪ A = Set.univ := Set.compl_union_self A
      have hA_inf : A.Infinite := by
        intro hA_fin
        have hUniv : (Set.univ : Set X).Finite := (Set.union_compl_self A) ▸ hA_fin.union hC
        exact Set.infinite_univ hUniv
      obtain ⟨eBeta0⟩ := subsetEquivOfCountableInfinite hA_inf (Set.infinite_univ (α := X))
      let β : PartialPerm X := partialPermOfSubsetEquiv eBeta0
      have hβ : β ∈ surjectivePartialPermSubsemigroup X := ran_partialPermOfSubsetEquiv eBeta0
      let γ0 : A ≃ B := partialPermDomainEquivRange γ
      let E : Set X := {y : X | ∃ hy : y ∈ A, (eBeta0 ⟨y, hy⟩).1 ∈ B}
      have hEA : E ⊆ A := fun _ hy ↦ hy.1
      have hCE_disj : Disjoint C E := Set.disjoint_of_subset_right hEA hCA_disj
      let eEA : E ≃ A :=
        { toFun := fun y ↦ γ0.symm ⟨(eBeta0 ⟨y.1, y.2.1⟩).1, y.2.2⟩
          invFun := fun x ↦
            ⟨(eBeta0.symm ⟨(γ0 x).1, Set.mem_univ _⟩).1,
              (eBeta0.symm ⟨(γ0 x).1, Set.mem_univ _⟩).2, by
                have hsub : (⟨(eBeta0.symm ⟨(γ0 x).1, Set.mem_univ _⟩).1,
                    (eBeta0.symm ⟨(γ0 x).1, Set.mem_univ _⟩).2⟩ : A) =
                    eBeta0.symm ⟨(γ0 x).1, Set.mem_univ _⟩ := rfl
                rw [hsub, Equiv.apply_symm_apply]
                exact (γ0 x).2⟩
          left_inv := fun y ↦ by
            apply Subtype.ext
            change (eBeta0.symm ⟨(γ0 (γ0.symm ⟨(eBeta0 ⟨y.1, y.2.1⟩).1, y.2.2⟩)).1,
              Set.mem_univ _⟩).1 = y.1
            have h1 : (γ0 (γ0.symm ⟨(eBeta0 ⟨y.1, y.2.1⟩).1, y.2.2⟩)).1 =
                (eBeta0 ⟨y.1, y.2.1⟩).1 :=
              congrArg Subtype.val (Equiv.apply_symm_apply γ0 ⟨(eBeta0 ⟨y.1, y.2.1⟩).1, y.2.2⟩)
            have h2 : (⟨(γ0 (γ0.symm ⟨(eBeta0 ⟨y.1, y.2.1⟩).1, y.2.2⟩)).1, Set.mem_univ _⟩ :
                (Set.univ : Set X)) = eBeta0 ⟨y.1, y.2.1⟩ :=
              Subtype.ext h1
            exact congrArg Subtype.val
              ((congrArg eBeta0.symm h2).trans (Equiv.symm_apply_apply eBeta0 ⟨y.1, y.2.1⟩))
          right_inv := fun x ↦ by
            apply Subtype.ext
            let z : A := eBeta0.symm ⟨(γ0 x).1, Set.mem_univ _⟩
            change (γ0.symm ⟨(eBeta0 ⟨z.1, z.2⟩).1, _⟩).1 = x.1
            have hz : (⟨z.1, z.2⟩ : A) = z := rfl
            have h1 : (eBeta0 ⟨z.1, z.2⟩).1 = (γ0 x).1 := by
              rw [hz]
              exact congrArg Subtype.val
                (Equiv.apply_symm_apply eBeta0 ⟨(γ0 x).1, Set.mem_univ _⟩)
            have h2 : (⟨(eBeta0 ⟨z.1, z.2⟩).1, by
                rw [hz, Equiv.apply_symm_apply]
                exact (γ0 x).2⟩ : B) = γ0 x := Subtype.ext h1
            exact congrArg Subtype.val ((congrArg γ0.symm h2).trans (Equiv.symm_apply_apply γ0 x)) }
      let eAlpha : (C ∪ E : Set X) ≃ (Set.univ : Set X) :=
        (equivUnion hCE_disj hCA_disj (Equiv.refl C) eEA).trans (setCast hCA_univ)
      let α : PartialPerm X := partialPermOfSubsetEquiv eAlpha
      refine ⟨α, ran_partialPermOfSubsetEquiv eAlpha, β, hβ, ?_⟩
      apply PartialPerm.ext_mem_iff
      intro x z
      simp only [α, β, toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem,
        mem_toPEquiv_partialPermOfSubsetEquiv_iff]
      constructor
      · intro hxz
        rw [mem_toPEquiv_iff_domainEquivRange] at hxz
        obtain ⟨hxA, rfl⟩ := hxz
        let y : E := eEA.symm ⟨x, hxA⟩
        have hyE : y.1 ∈ E := y.2
        have hyA : y.1 ∈ A := hyE.1
        have hy_not_C : y.1 ∉ C := fun hyC ↦ hyC hyA
        have h1 : γ0.symm ⟨(eBeta0 ⟨y.1, hyA⟩).1, hyE.2⟩ = ⟨x, hxA⟩ := by
          change eEA ⟨y.1, hyE⟩ = ⟨x, hxA⟩
          rw [show (⟨y.1, hyE⟩ : E) = y from Subtype.eta y y.2, Equiv.apply_symm_apply]
        refine ⟨y.1, ⟨Or.inr hyE, ?_⟩, ⟨hyA, ?_⟩⟩
        · exact (equivUnion_apply_right hCE_disj hCA_disj (Equiv.refl C) eEA
            hy_not_C hyE (Or.inr hyE)).trans (congrArg Subtype.val h1)
        · exact congrArg Subtype.val
            ((Equiv.apply_symm_apply γ0 ⟨(eBeta0 ⟨y.1, hyA⟩).1, hyE.2⟩).symm.trans
              (congrArg γ0 h1))
      · rintro ⟨y, ⟨hyCE, hyx⟩, ⟨hyA, hyz⟩⟩
        have hy_not_C : y ∉ C := fun hyC ↦ hyC hyA
        have hyE : y ∈ E := hyCE.resolve_left hy_not_C
        have hyx' : (γ0.symm ⟨(eBeta0 ⟨y, hyA⟩).1, hyE.2⟩).1 = x :=
          (equivUnion_apply_right hCE_disj hCA_disj (Equiv.refl C) eEA
            hy_not_C hyE hyCE).symm.trans hyx
        have hxA : x ∈ A := hyx' ▸ (γ0.symm ⟨(eBeta0 ⟨y, hyA⟩).1, hyE.2⟩).2
        have hgx : (γ0 ⟨x, hxA⟩).1 = z := by
          have hsub : (⟨x, hxA⟩ : A) = γ0.symm ⟨(eBeta0 ⟨y, hyA⟩).1, hyE.2⟩ :=
            Subtype.ext hyx'.symm
          rw [hsub, Equiv.apply_symm_apply]
          exact hyz
        exact (mem_toPEquiv_iff_domainEquivRange γ).mpr ⟨hxA, hgx⟩

/-- **Example `\label{nonstraight}` (Part 2)**: On an infinite set $X$, the subsemigroup
$S \subseteq \mathcal{I}(X)$ of surjective partial bijections is not straight in $\mathcal{I}(X)$.
-/
theorem surjectivePartialPerm_not_isStraightLeftIOrder (X : Type*) [Infinite X] :
    ¬ IsStraightLeftIOrder (surjectivePartialPermSubsemigroup X) := by
  intro hStraight
  obtain ⟨a, _, b, hb, hab, hEq⟩ := hStraight (partialId (∅ : Set X))
  have hb_univ : b.ran = Set.univ := hb
  have hab_dom : a.dom = b.dom := (greenR_iff_dom_eq a b).mp hab
  have h_ran : (star a * b).ran = Set.univ := by
    ext z
    simp only [mem_ran_iff, toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem,
      Set.mem_univ, iff_true]
    obtain ⟨x, hxb⟩ := mem_ran_iff.mp (hb_univ ▸ Set.mem_univ z)
    have hx_adom : x ∈ a.dom := hab_dom ▸ mem_dom_iff.mpr ⟨z, hxb⟩
    obtain ⟨y, hya⟩ := mem_dom_iff.mp hx_adom
    exact ⟨y, x, hya, hxb⟩
  have h1 : (∅ : Set X) = Set.univ := by
    rw [← ran_partialId (∅ : Set X), hEq, h_ran]
  exact Set.empty_ne_univ h1

end ExampleNonStraight

/-! ### 7. Example 2.7: Clifford Semigroup Coincidence -/

section ExampleClifford

/-- **Example 2.7**: If $Q$ is a Clifford inverse semigroup, then a subsemigroup $S$ of $Q$ is a
left I-order in $Q$ if and only if $S$ is a left Fountain–Gould order in $Q$. -/
theorem isLeftIOrder_iff_isLeftFountainGouldOrder_of_isCliffordSemigroup
    {Q : Type*} [InverseSemigroup Q] (hC : Semigroup.IsCliffordSemigroup Q)
    (S : Subsemigroup Q) :
    IsLeftIOrder S ↔ IsLeftFountainGouldOrder S := by
  have hNorm : ∀ x : Q, x * star x = star x * x :=
    ((Semigroup.isCliffordSemigroup_tfae Q).out 1 2).mp hC
  have hMemSub : ∀ x : Q, Semigroup.MemSubgroup x := fun x ↦ by
    refine Semigroup.memSubgroup_iff_exists_idempotent_greenH.mpr
      ⟨star x * x, ?_, InverseSemigroup.star_mul_self_mem_idempotents x⟩
    rw [Semigroup.greenH_iff]
    refine ⟨InverseSemigroup.greenL_star_mul_self x, ?_⟩
    simpa only [hNorm x] using InverseSemigroup.greenR_mul_star_self x
  refine ⟨fun hL ↦ ⟨fun q ↦ ?_, fun a _ ↦ hMemSub a.1⟩, fun hFG q ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hq⟩ := hL q
    refine ⟨a, ha, b, hb, star a, ?_, hq⟩
    let e : Q := star a * a
    have he_idem : IsIdempotentElem e := InverseSemigroup.star_mul_self_mem_idempotents a
    have hHa : Semigroup.GreenH a e :=
      ⟨InverseSemigroup.greenL_star_mul_self a,
        by simpa only [hNorm a] using InverseSemigroup.greenR_mul_star_self a⟩
    have hHstar : Semigroup.GreenH (star a) e := by
      rw [Semigroup.greenH_iff, InverseSemigroup.greenL_iff_star_mul_eq,
        InverseSemigroup.greenR_iff_mul_star_eq, star_star,
        InverseSemigroup.star_eq_self_of_mem_idempotents he_idem, he_idem.eq, hNorm a]
      exact ⟨rfl, rfl⟩
    have hG := Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem he_idem
    refine ⟨Semigroup.greenHClass e, hG, hHa, hHstar,
      e, Semigroup.mem_greenHClass_self e, he_idem, fun g hg ↦
        ⟨he_idem.mul_eq_right_of_greenRLE hg.greenR.1,
          he_idem.mul_eq_left_of_greenLLE hg.greenL.1⟩,
      hNorm a, rfl⟩
  · obtain ⟨a, ha, b, hb, aSharp, haS, hq⟩ := hFG.1 q
    exact ⟨a, ha, b, hb, (eq_star_of_hasSubgroupInverseIn haS).1 ▸ hq⟩

end ExampleClifford

end Papers.arxiv_2205_01405
