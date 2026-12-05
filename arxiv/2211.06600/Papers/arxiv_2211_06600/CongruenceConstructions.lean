module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Csaba Tóth,
"Right regular triples of semigroups", arXiv:2211.06600 (v1),
https://arxiv.org/abs/2211.06600. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2211_06600.StructuralTransfer

/-!
# Sandwich Congruences and Quotient Constructions of Right Regular Triples

Formalization of the sandwich right congruence $\alpha_P$, quotient constructions, direct-product
constructions, retract/group-ideal specializations (Section 3, second part), and the Section 1
non-isomorphism separation example of Csaba Tóth, *Right regular triples of semigroups*
(`arXiv:2211.06600v1`).

For a semigroup $A$ and a map $P : B \to A$, the relation
$\alpha_P(a_1, a_2) \iff \forall a \in A,\,\forall b \in B,\, a P(b) a_1 = a P(b) a_2$ is always a
right congruence on $A$. When $\alpha_P$ is a two-sided congruence on $A$ (in particular, whenever
$A$ is medial or $P$ is surjective, in which case $\alpha_P$ coincides with the right colon
congruence $\theta_A^*$ of $\theta_A$), $(A, B, A / \alpha_P)$ is right regular with respect to
$(P, b \mapsto [P(b)]_{\alpha_P})$. Dually, for semigroups $A, B$ and $\varphi : A \to B$ whose
sandwich relation $\alpha_\varphi$ on $B$ is a two-sided congruence, the product triple
$(A \times B, A, A / \theta_A^* \times B / \alpha_\varphi)$ is right regular with respect to
$(a \mapsto (a, \varphi(a)), a \mapsto ([a]_{\theta_A^*}, [\varphi(a)]_{\alpha_\varphi}))$,
yielding specializations to surjective maps, retract homomorphisms onto retract two-sided ideals,
and canonical retractions onto group two-sided ideals.

## Main declarations

- `Papers.arxiv_2211_06600.reesSandwichRel`, `Papers.arxiv_2211_06600.reesSandwichSetoid`,
  `Papers.arxiv_2211_06600.reesSandwichRel_mul_right`,
  `Papers.arxiv_2211_06600.IsMulCongruence`, `Papers.arxiv_2211_06600.IsMulCongruence.toCon`,
  `Papers.arxiv_2211_06600.isMulCongruence_reesSandwichRel_iff_mul_left`.
- `Papers.arxiv_2211_06600.rightRegCon_reesColMatrix_eq_bot_of_reesSandwichRel_eq`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_self_of_reesSandwichRel_eq`,
  `Papers.arxiv_2211_06600.isRightRegularTriple_self_of_reesSandwichRel_eq`.
- `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_reesSandwichRel`,
  `Papers.arxiv_2211_06600.isMulCongruence_reesSandwichRel_of_isMedial`,
  `Papers.arxiv_2211_06600.reesSandwichCon_of_isMedial`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_of_isMedial`,
  `Papers.arxiv_2211_06600.isRightRegularTriple_quotient_of_isMedial`.
- `Papers.arxiv_2211_06600.rightColon_rightRegCon_le_reesSandwichRel`,
  `Papers.arxiv_2211_06600.reesSandwichRel_eq_rightColon_rightRegCon_of_surjective`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_rightColon_of_surjective`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_twoSidedIdeal_of_surjective`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_fst`.
- `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_quotient`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_surjective`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_isRetractHom`,
  `Papers.arxiv_2211_06600.isRetractHom_groupIdealRetractHom_of_isSubgroupSet`,
  `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_isSubgroupSet_twoSidedIdeal`.
- `Papers.arxiv_2211_06600.zmod2_prod_zmod3_isRightRegularTriple_not_quotient_mulEquiv`,
  `Papers.arxiv_2211_06600.exists_nontrivial_isRightRegularTriple_not_quotient_mulEquiv`,
  `Papers.arxiv_2211_06600.rightZero_const_reesSandwichRel_eq_witness`,
  `Papers.arxiv_2211_06600.leftZero_prod_rightZero_medial_quotient_isSimple_witness`,
  `Papers.arxiv_2211_06600.zmod2_prod_finMonogenic_groupIdeal_isRightRegularTripleWith_witness`.

## Source correspondence

- `main.tex` (`arXiv:2211.06600v1`):
  - Section 1 (, line 85, existence of a right regular triple $(A, B, C)$ with
    $A / \theta_A \not\cong B$ and $B / \theta_B \not\cong C$):
    `Papers.arxiv_2211_06600.zmod2_prod_zmod3_isRightRegularTriple_not_quotient_mulEquiv`,
    `Papers.arxiv_2211_06600.exists_nontrivial_isRightRegularTriple_not_quotient_mulEquiv`.
  - Section 3 sandwich right congruence $\alpha_P$ (lines 238–240):
    `Papers.arxiv_2211_06600.reesSandwichRel`, `Papers.arxiv_2211_06600.reesSandwichSetoid`,
    `Papers.arxiv_2211_06600.reesSandwichRel_mul_right`,
    `Papers.arxiv_2211_06600.IsMulCongruence`, `Papers.arxiv_2211_06600.IsMulCongruence.toCon`,
    `Papers.arxiv_2211_06600.isMulCongruence_reesSandwichRel_iff_mul_left`.
  - Section 3 Remark 1 (lines 241–243):
    `Papers.arxiv_2211_06600.rightRegCon_reesColMatrix_eq_bot_of_reesSandwichRel_eq`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_self_of_reesSandwichRel_eq`,
    `Papers.arxiv_2211_06600.isRightRegularTriple_self_of_reesSandwichRel_eq`.
  - Section 3 Theorem 7 (, lines 252–269):
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_reesSandwichRel`.
  - Section 3 medial congruence observation and Corollary 1 (lines 274–279):
    `Papers.arxiv_2211_06600.isMulCongruence_reesSandwichRel_of_isMedial`,
    `Papers.arxiv_2211_06600.reesSandwichCon_of_isMedial`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_of_isMedial`,
    `Papers.arxiv_2211_06600.isRightRegularTriple_quotient_of_isMedial`.
  - Section 3 Remark 2 (, lines 284–288):
    `Papers.arxiv_2211_06600.rightColon_rightRegCon_le_reesSandwichRel`,
    `Papers.arxiv_2211_06600.reesSandwichRel_eq_rightColon_rightRegCon_of_surjective`.
  - Section 3 Corollary 2 (lines 291–295) and Corollary 3 (lines 302–306):
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_quotient_rightColon_of_surjective`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_twoSidedIdeal_of_surjective`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_fst`.
  - Section 3 Theorem 8 (, lines 310–328) and Corollaries 4–6 (lines 332–350):
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_quotient`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_surjective`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_isRetractHom`,
    `Papers.arxiv_2211_06600.isRetractHom_groupIdealRetractHom_of_isSubgroupSet`,
    `Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_of_isSubgroupSet_twoSidedIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06600

open Semigroup

/-! ### 1. The Sandwich Right Congruence $\alpha_P$ and Multiplicative Congruences -/

section SandwichRel

/-- For a semigroup $A$ and a map $P : B \to A$, the sandwich relation $\alpha_P$ on $A$ relates
$a_1$ and $a_2$ when $a P(b) a_1 = a P(b) a_2$ for all $a \in A$ and $b \in B$. -/
@[expose] def reesSandwichRel {A B : Type*} [Semigroup A] (P : B → A) (a₁ a₂ : A) : Prop :=
  ∀ (a : A) (b : B), a * P b * a₁ = a * P b * a₂

lemma reesSandwichRel_def {A B : Type*} [Semigroup A] (P : B → A) (a₁ a₂ : A) :
    reesSandwichRel P a₁ a₂ = ∀ (a : A) (b : B), a * P b * a₁ = a * P b * a₂ := rfl

@[simp, grind =] theorem reesSandwichRel_iff {A B : Type*} [Semigroup A]
    {P : B → A} {a₁ a₂ : A} :
    reesSandwichRel P a₁ a₂ ↔ ∀ (a : A) (b : B), a * P b * a₁ = a * P b * a₂ := Iff.rfl

/-- Setoid structure on $A$ induced by `Papers.arxiv_2211_06600.reesSandwichRel P`. -/
@[expose] def reesSandwichSetoid {A B : Type*} [Semigroup A] (P : B → A) : Setoid A where
  r := reesSandwichRel P
  iseqv :=
    ⟨fun _ _ _ ↦ rfl,
     fun h a b ↦ (h a b).symm,
     fun h₁ h₂ a b ↦ (h₁ a b).trans (h₂ a b)⟩

lemma reesSandwichSetoid_def {A B : Type*} [Semigroup A] (P : B → A) :
    reesSandwichSetoid P =
      ⟨reesSandwichRel P,
        ⟨fun _ _ _ ↦ rfl,
         fun h a b ↦ (h a b).symm,
         fun h₁ h₂ a b ↦ (h₁ a b).trans (h₂ a b)⟩⟩ := rfl

@[simp] theorem reesSandwichSetoid_r {A B : Type*} [Semigroup A] (P : B → A) :
    (reesSandwichSetoid P).r = reesSandwichRel P := rfl

/-- The sandwich relation $\alpha_P$ is always a right congruence on $A$: if $(a_1, a_2) \in
\alpha_P$, then $(a_1 u, a_2 u) \in \alpha_P$ for every $u \in A$. -/
theorem reesSandwichRel_mul_right {A B : Type*} [Semigroup A] {P : B → A} {a₁ a₂ : A}
    (h : reesSandwichRel P a₁ a₂) (u : A) : reesSandwichRel P (a₁ * u) (a₂ * u) :=
  fun a b ↦ by rw [← mul_assoc, ← mul_assoc, h a b]

/-- A binary relation $r$ on a magma $S$ is a *multiplicative congruence* if it is an equivalence
relation compatible with multiplication in both arguments. -/
@[expose] def IsMulCongruence {S : Type*} [Mul S] (r : S → S → Prop) : Prop :=
  Equivalence r ∧ ∀ ⦃w x y z : S⦄, r w x → r y z → r (w * y) (x * z)

lemma isMulCongruence_def {S : Type*} [Mul S] (r : S → S → Prop) :
    IsMulCongruence r =
      (Equivalence r ∧ ∀ ⦃w x y z : S⦄, r w x → r y z → r (w * y) (x * z)) := rfl

@[simp, grind =] theorem isMulCongruence_iff {S : Type*} [Mul S] {r : S → S → Prop} :
    IsMulCongruence r ↔
      Equivalence r ∧ ∀ ⦃w x y z : S⦄, r w x → r y z → r (w * y) (x * z) := Iff.rfl

/-- Bundles a relation $r$ satisfying `Papers.arxiv_2211_06600.IsMulCongruence r` as `Con S`. -/
@[expose] def IsMulCongruence.toCon {S : Type*} [Mul S] {r : S → S → Prop}
    (h : IsMulCongruence r) : Con S where
  r := r
  iseqv := h.1
  mul' h₁ h₂ := h.2 h₁ h₂

lemma IsMulCongruence.toCon_def {S : Type*} [Mul S] {r : S → S → Prop} (h : IsMulCongruence r) :
    h.toCon = ⟨⟨r, h.1⟩, fun h₁ h₂ ↦ h.2 h₁ h₂⟩ := rfl

@[simp, grind =] theorem IsMulCongruence.toCon_iff {S : Type*} [Mul S] {r : S → S → Prop}
    (h : IsMulCongruence r) {x y : S} :
    h.toCon x y ↔ r x y := Iff.rfl

/-- For any semigroup $A$ and map $P : B \to A$, the sandwich right congruence $\alpha_P$ is a
two-sided multiplicative congruence on $A$ if and only if it is preserved by left
multiplication. -/
theorem isMulCongruence_reesSandwichRel_iff_mul_left {A B : Type*} [Semigroup A] {P : B → A} :
    IsMulCongruence (reesSandwichRel P) ↔
      ∀ (u : A) ⦃a₁ a₂ : A⦄, reesSandwichRel P a₁ a₂ → reesSandwichRel P (u * a₁) (u * a₂) :=
  ⟨fun h u _ _ ha ↦ h.2 (h.1.refl u) ha,
   fun hL ↦
     ⟨(reesSandwichSetoid P).iseqv,
      fun {_ x y _} hwx hyz ↦
        (reesSandwichSetoid P).iseqv.trans (reesSandwichRel_mul_right hwx y) (hL x hyz)⟩⟩

end SandwichRel

/-! ### 2. Faithfulness of $\alpha_P$, Quotient Constructions, and Medial Semigroups -/

section QuotientConstructions

private noncomputable def mulEquivOfSurjectiveOfConIff {M Q : Type*} [Mul M] [Mul Q]
    (c : Con M) (f : M →ₙ* Q) (hf : Function.Surjective f)
    (hc : ∀ x y : M, c x y ↔ f x = f y) : c.Quotient ≃* Q := by
  let g := hf.hasRightInverse.choose
  have hg : Function.RightInverse g f := hf.hasRightInverse.choose_spec
  exact
    { toFun := fun q ↦ Con.liftOn q f fun _ _ h ↦ (hc _ _).mp h
      invFun := fun p ↦ c.toQuotient (g p)
      left_inv := fun q ↦ Con.induction_on q fun m ↦ c.eq.mpr ((hc _ _).mpr (hg (f m)))
      right_inv := fun p ↦ hg p
      map_mul' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun m₁ m₂ ↦ map_mul f m₁ m₂ }

private def conQuotientCongr {S : Type*} [Mul S] {c₁ c₂ : Con S}
    (h : ∀ x y : S, c₁ x y ↔ c₂ x y) : c₁.Quotient ≃* c₂.Quotient where
  toFun q := Con.liftOn q c₂.toQuotient fun _ _ hxy ↦ c₂.eq.mpr ((h _ _).mp hxy)
  invFun r := Con.liftOn r c₁.toQuotient fun _ _ hxy ↦ c₁.eq.mpr ((h _ _).mpr hxy)
  left_inv q := Con.induction_on q fun _ ↦ rfl
  right_inv r := Con.induction_on r fun _ ↦ rfl
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ ↦ rfl

private def prodMulEquiv {M₁ M₂ N₁ N₂ : Type*} [Mul M₁] [Mul M₂] [Mul N₁] [Mul N₂]
    (e₁ : M₁ ≃* N₁) (e₂ : M₂ ≃* N₂) : (M₁ × M₂) ≃* (N₁ × N₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_mul' p q := Prod.ext (map_mul e₁ p.1 q.1) (map_mul e₂ p.2 q.2)

private lemma IsRightRegularTripleWith.congrRight
    {A B C C' : Type*} [Semigroup A] [Semigroup C] [Semigroup C']
    {P : B → A} {P' : B → C} {P'' : B → C'} (h : IsRightRegularTripleWith A B C P P')
    (eC : C ≃* C') (he : ∀ b : B, eC (P' b) = P'' b) :
    IsRightRegularTripleWith A B C' P P'' :=
  let ⟨e⟩ := h
  ⟨e.trans (ReesColMatrix.mapMulEquiv eC he)⟩

/-- If $\alpha_P$ is the identity relation on a nonempty semigroup $A$ and $B$ is nonempty, then
$\theta_{\mathcal{M}(A; B; P)}$ is `⊥` on $\mathcal{M}(A; B; P)$. -/
theorem rightRegCon_reesColMatrix_eq_bot_of_reesSandwichRel_eq
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B] {P : B → A}
    (hP : ∀ ⦃a₁ a₂ : A⦄, reesSandwichRel P a₁ a₂ → a₁ = a₂) :
    rightRegCon (ReesColMatrix A B P) = ⊥ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  refine isLeftReductive_iff_rightRegCon_eq_bot.mp (isLeftReductive_iff.mpr fun x y hxy ↦ ?_)
  have hc : x.col = y.col := by
    simpa only [ReesColMatrix.mul_col] using congrArg ReesColMatrix.col (hxy ⟨a₀, b₀⟩)
  refine ReesColMatrix.ext (hP fun a b ↦ ?_) hc
  simpa only [ReesColMatrix.mul_val] using congrArg ReesColMatrix.val (hxy ⟨a, b⟩)

/-- If $\alpha_P$ is the identity relation on a nonempty semigroup $A$ and $B$ is nonempty, then
$(A, B, A)$ is right regular with respect to $(P, P)$. -/
theorem isRightRegularTripleWith_self_of_reesSandwichRel_eq
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B] {P : B → A}
    (hP : ∀ ⦃a₁ a₂ : A⦄, reesSandwichRel P a₁ a₂ → a₁ = a₂) :
    IsRightRegularTripleWith A B A P P :=
  ⟨(isLeftReductive_iff_rightRegCon_eq_bot.mpr
      (rightRegCon_reesColMatrix_eq_bot_of_reesSandwichRel_eq hP)).quotientRightRegConMulEquiv⟩

/-- If $\alpha_P$ is the identity relation on a nonempty semigroup $A$ and $B$ is nonempty, then
$(A, B, A)$ is a right regular triple. -/
theorem isRightRegularTriple_self_of_reesSandwichRel_eq
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B] {P : B → A}
    (hP : ∀ ⦃a₁ a₂ : A⦄, reesSandwichRel P a₁ a₂ → a₁ = a₂) :
    IsRightRegularTriple A B A :=
  (isRightRegularTripleWith_self_of_reesSandwichRel_eq hP).isRightRegularTriple

/-- For a nonempty semigroup $A$, a nonempty index type $B$, and a map $P : B \to A$ whose sandwich
relation $\alpha_P$ is a two-sided congruence on $A$, $(A, B, A / \alpha_P)$ is right regular with
respect to $(P, b \mapsto [P(b)]_{\alpha_P})$. -/
theorem isRightRegularTripleWith_quotient_reesSandwichRel
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B]
    (P : B → A) (hP : IsMulCongruence (reesSandwichRel P)) :
    IsRightRegularTripleWith A B hP.toCon.Quotient P (fun b ↦ hP.toCon.toQuotient (P b)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let P' : B → hP.toCon.Quotient := fun b ↦ hP.toCon.toQuotient (P b)
  let Φ : ReesColMatrix A B P →ₙ* ReesColMatrix hP.toCon.Quotient B P' :=
    ReesColMatrix.mapMulHom hP.toCon.mkMulHom fun _ ↦ rfl
  have hΦ_surj : Function.Surjective Φ := fun ⟨q, b⟩ ↦
    Con.induction_on q fun a ↦ ⟨⟨a, b⟩, rfl⟩
  have hΦ_ker : ∀ x y : ReesColMatrix A B P,
      rightRegCon (ReesColMatrix A B P) x y ↔ Φ x = Φ y := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun hΦ ↦ rightRegCon_iff.mpr fun z ↦ ?_⟩
    · have hc : x.col = y.col := by
        simpa only [ReesColMatrix.mul_col] using
          congrArg ReesColMatrix.col (rightRegCon_iff.mp hxy ⟨a₀, b₀⟩)
      refine ReesColMatrix.ext ?_ hc
      change hP.toCon.toQuotient x.val = hP.toCon.toQuotient y.val
      rw [Con.eq, hP.toCon_iff, reesSandwichRel_iff]
      intro a b
      simpa only [ReesColMatrix.mul_val] using
        congrArg ReesColMatrix.val (rightRegCon_iff.mp hxy ⟨a, b⟩)
    · have hc : x.col = y.col :=
        congrArg (ReesColMatrix.col : ReesColMatrix hP.toCon.Quotient B P' → B) hΦ
      have hv : hP.toCon.toQuotient x.val = hP.toCon.toQuotient y.val :=
        congrArg (ReesColMatrix.val : ReesColMatrix hP.toCon.Quotient B P' → _) hΦ
      have hRel : reesSandwichRel P x.val y.val := hP.toCon_iff.mp (hP.toCon.eq.mp hv)
      exact ReesColMatrix.ext (reesSandwichRel_iff.mp hRel z.val z.col) hc
  exact ⟨mulEquivOfSurjectiveOfConIff _ Φ hΦ_surj hΦ_ker⟩

/-- On any medial semigroup $A$, the sandwich relation $\alpha_P$ is a two-sided multiplicative
congruence for every map $P : B \to A$. -/
theorem isMulCongruence_reesSandwichRel_of_isMedial
    {A B : Type*} [Semigroup A] (hA : IsMedial A) (P : B → A) :
    IsMulCongruence (reesSandwichRel P) :=
  isMulCongruence_reesSandwichRel_iff_mul_left.mpr fun u a₁ a₂ ha ↦
    reesSandwichRel_iff.mpr fun a b ↦ by
      rw [← mul_assoc (a * P b) u a₁, isMedial_iff.mp hA a (P b) u a₁,
        reesSandwichRel_iff.mp ha (a * u) b, ← isMedial_iff.mp hA a (P b) u a₂,
        mul_assoc (a * P b) u a₂]

/-- The two-sided sandwich congruence $\alpha_P \in \mathrm{Con}(A)$ on a medial semigroup $A$. -/
@[expose] def reesSandwichCon_of_isMedial {A B : Type*} [Semigroup A] (hA : IsMedial A)
    (P : B → A) : Con A :=
  (isMulCongruence_reesSandwichRel_of_isMedial hA P).toCon

lemma reesSandwichCon_of_isMedial_def {A B : Type*} [Semigroup A] (hA : IsMedial A) (P : B → A) :
    reesSandwichCon_of_isMedial hA P = (isMulCongruence_reesSandwichRel_of_isMedial hA P).toCon :=
      rfl

@[simp, grind =] theorem reesSandwichCon_of_isMedial_iff
    {A B : Type*} [Semigroup A] (hA : IsMedial A) (P : B → A) {a₁ a₂ : A} :
    reesSandwichCon_of_isMedial hA P a₁ a₂ ↔ reesSandwichRel P a₁ a₂ := Iff.rfl

/-- For any nonempty medial semigroup $A$, nonempty index type $B$, and map $P : B \to A$,
$(A, B, A / \alpha_P)$ is right regular with respect to $(P, b \mapsto [P(b)]_{\alpha_P})$. -/
theorem isRightRegularTripleWith_quotient_of_isMedial
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B] (hA : IsMedial A) (P : B → A) :
    IsRightRegularTripleWith A B (reesSandwichCon_of_isMedial hA P).Quotient P
      (fun b ↦ (reesSandwichCon_of_isMedial hA P).toQuotient (P b)) :=
  isRightRegularTripleWith_quotient_reesSandwichRel P
    (isMulCongruence_reesSandwichRel_of_isMedial hA P)

/-- For any nonempty medial semigroup $A$, nonempty index type $B$, and map $P : B \to A$,
$(A, B, A / \alpha_P)$ is a right regular triple. -/
theorem isRightRegularTriple_quotient_of_isMedial
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B] (hA : IsMedial A) (P : B → A) :
    IsRightRegularTriple A B (reesSandwichCon_of_isMedial hA P).Quotient :=
  (isRightRegularTripleWith_quotient_of_isMedial hA P).isRightRegularTriple

end QuotientConstructions

/-! ### 3. Surjective Sandwich Maps, Colon Congruences $\theta_A^*$, Ideals, and Projections -/

section SurjectiveAndProjections

private lemma isMulCongruence_coe_con {S : Type*} [Mul S] (c : Con S) :
    IsMulCongruence (⇑c : S → S → Prop) :=
  ⟨c.iseqv, fun {_ _ _ _} h₁ h₂ ↦ c.mul h₁ h₂⟩

/-- For any semigroup $A$ and map $P : B \to A$, the right colon congruence $\theta_A^*$ is
contained in the sandwich relation $\alpha_P$. -/
theorem rightColon_rightRegCon_le_reesSandwichRel
    {A B : Type*} [Semigroup A] (P : B → A) ⦃a₁ a₂ : A⦄
    (h : (rightRegCon A).rightColon a₁ a₂) : reesSandwichRel P a₁ a₂ :=
  reesSandwichRel_iff.mpr fun a b ↦ rightColon_rightRegCon_iff.mp h a (P b)

/-- When $P : B \to A$ is surjective, the sandwich relation $\alpha_P$ equals the underlying
relation of the right colon congruence $\theta_A^*$. -/
theorem reesSandwichRel_eq_rightColon_rightRegCon_of_surjective
    {A B : Type*} [Semigroup A] {P : B → A} (hP : Function.Surjective P) :
    reesSandwichRel P = ⇑(rightRegCon A).rightColon := by
  ext a₁ a₂
  refine ⟨fun h ↦ rightColon_rightRegCon_iff.mpr fun a s ↦ ?_,
    fun h ↦ rightColon_rightRegCon_le_reesSandwichRel P h⟩
  obtain ⟨b, rfl⟩ := hP s
  exact reesSandwichRel_iff.mp h a b

/-- For any nonempty semigroup $A$ and surjective map $P : B \to A$, $(A, B, A / \theta_A^*)$ is
right regular with respect to $(P, b \mapsto [P(b)]_{\theta_A^*})$. -/
theorem isRightRegularTripleWith_quotient_rightColon_of_surjective
    {A B : Type*} [Semigroup A] [Nonempty A] {P : B → A} (hP : Function.Surjective P) :
    IsRightRegularTripleWith A B (rightRegCon A).rightColon.Quotient P
      (fun b ↦ (rightRegCon A).rightColon.toQuotient (P b)) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀, -⟩ := hP a₀
  have : Nonempty B := ⟨b₀⟩
  have hEq := reesSandwichRel_eq_rightColon_rightRegCon_of_surjective hP
  have hCon : IsMulCongruence (reesSandwichRel P) :=
    hEq ▸ isMulCongruence_coe_con (rightRegCon A).rightColon
  exact (isRightRegularTripleWith_quotient_reesSandwichRel P hCon).congrRight
    (conQuotientCongr fun x y ↦ by rw [hCon.toCon_iff, hEq]) fun _ ↦ rfl

/-- If $A$ is a nonempty bundled two-sided ideal of a semigroup $B$ and $P : B \to_{\mathrm{n}*} A$
is a surjective multiplicative homomorphism, then $(A, B, A / \theta_A^*)$ is right regular with
respect to $(P, b \mapsto [P(b)]_{\theta_A^*})$. -/
theorem isRightRegularTripleWith_twoSidedIdeal_of_surjective
    {B : Type*} [Semigroup B] (A : TwoSidedIdeal B) [Nonempty A]
    (P : B →ₙ* A) (hP : Function.Surjective P) :
    IsRightRegularTripleWith A B (rightRegCon A).rightColon.Quotient P
      (fun b ↦ (rightRegCon A).rightColon.toQuotient (P b)) :=
  isRightRegularTripleWith_quotient_rightColon_of_surjective hP

/-- For any nonempty semigroup $A$ and nonempty type $B$, $(A, A \times B, A / \theta_A^*)$ is right
regular with respect to $(\mathrm{fst}, (a, b) \mapsto [a]_{\theta_A^*})$. -/
theorem isRightRegularTripleWith_prod_fst
    {A B : Type*} [Semigroup A] [Nonempty A] [Nonempty B] :
    IsRightRegularTripleWith A (A × B) (rightRegCon A).rightColon.Quotient Prod.fst
      (fun p ↦ (rightRegCon A).rightColon.toQuotient p.1) := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  exact isRightRegularTripleWith_quotient_rightColon_of_surjective fun a ↦ ⟨(a, b₀), rfl⟩

end SurjectiveAndProjections

/-! ### 4. Direct-Product Right Regular Triples, Retract Ideals, and Group Ideals -/

section DirectProductConstructions

/-- For nonempty semigroups $A, B$ and a map $\varphi : A \to B$ whose sandwich relation
$\alpha_\varphi$ on $B$ is a two-sided congruence, $(A \times B, A, A / \theta_A^* \times B /
\alpha_\varphi)$ is right regular with respect to $(a \mapsto (a, \varphi(a)),
a \mapsto ([a]_{\theta_A^*}, [\varphi(a)]_{\alpha_\varphi}))$. -/
theorem isRightRegularTripleWith_prod_quotient
    {A B : Type*} [Semigroup A] [Semigroup B] [Nonempty A] [Nonempty B]
    (φ : A → B) (hφ : IsMulCongruence (reesSandwichRel φ)) :
    IsRightRegularTripleWith (A × B) A
      ((rightRegCon A).rightColon.Quotient × hφ.toCon.Quotient)
      (fun a ↦ (a, φ a))
      (fun a ↦ ((rightRegCon A).rightColon.toQuotient a, hφ.toCon.toQuotient (φ a))) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let PA : A → A × B := fun a ↦ (a, φ a)
  let P' : A → (rightRegCon A).rightColon.Quotient × hφ.toCon.Quotient :=
    fun a ↦ ((rightRegCon A).rightColon.toQuotient a, hφ.toCon.toQuotient (φ a))
  let π : A × B →ₙ* (rightRegCon A).rightColon.Quotient × hφ.toCon.Quotient :=
    ⟨fun p ↦ ((rightRegCon A).rightColon.toQuotient p.1, hφ.toCon.toQuotient p.2), fun _ _ ↦ rfl⟩
  let Φ : ReesColMatrix (A × B) A PA →ₙ*
      ReesColMatrix ((rightRegCon A).rightColon.Quotient × hφ.toCon.Quotient) A P' :=
    ReesColMatrix.mapMulHom π fun _ ↦ rfl
  have hΦ_surj : Function.Surjective Φ := fun ⟨⟨q₁, q₂⟩, a'⟩ ↦
    Con.induction_on q₁ fun a ↦
      Con.induction_on q₂ fun b ↦ ⟨⟨(a, b), a'⟩, rfl⟩
  have hΦ_ker : ∀ u v : ReesColMatrix (A × B) A PA,
      rightRegCon (ReesColMatrix (A × B) A PA) u v ↔ Φ u = Φ v := fun u v ↦ by
    refine ⟨fun huv ↦ ?_, fun hΦ ↦ rightRegCon_iff.mpr fun z ↦ ?_⟩
    · have hc : u.col = v.col := by
        simpa only [ReesColMatrix.mul_col] using
          congrArg ReesColMatrix.col (rightRegCon_iff.mp huv ⟨(a₀, b₀), a₀⟩)
      have h1 : (rightRegCon A).rightColon.toQuotient u.val.1 =
          (rightRegCon A).rightColon.toQuotient v.val.1 := by
        rw [Con.eq, rightColon_rightRegCon_iff]
        exact fun x x' ↦
          congrArg (fun m ↦ m.val.1) (rightRegCon_iff.mp huv ⟨(x, b₀), x'⟩)
      have h2 : hφ.toCon.toQuotient u.val.2 = hφ.toCon.toQuotient v.val.2 := by
        rw [Con.eq, hφ.toCon_iff, reesSandwichRel_iff]
        exact fun y x' ↦
          congrArg (fun m ↦ m.val.2) (rightRegCon_iff.mp huv ⟨(a₀, y), x'⟩)
      exact ReesColMatrix.ext (Prod.ext h1 h2) hc
    · have hc : u.col = v.col :=
        congrArg (ReesColMatrix.col : ReesColMatrix _ A P' → A) hΦ
      have h1 : (rightRegCon A).rightColon u.val.1 v.val.1 :=
        (rightRegCon A).rightColon.eq.mp
          (congrArg (fun m : ReesColMatrix _ A P' ↦ m.val.1) hΦ)
      have h2 : reesSandwichRel φ u.val.2 v.val.2 :=
        hφ.toCon_iff.mp (hφ.toCon.eq.mp
          (congrArg (fun m : ReesColMatrix _ A P' ↦ m.val.2) hΦ))
      exact ReesColMatrix.ext
        (Prod.ext (rightColon_rightRegCon_iff.mp h1 z.val.1 z.col)
          (reesSandwichRel_iff.mp h2 z.val.2 z.col)) hc
  exact ⟨mulEquivOfSurjectiveOfConIff _ Φ hΦ_surj hΦ_ker⟩

/-- For a nonempty semigroup $A$, a semigroup $B$, and a surjective map $\varphi : A \to B$,
$(A \times B, A, A / \theta_A^* \times B / \theta_B^*)$ is right regular with respect to
$(a \mapsto (a, \varphi(a)), a \mapsto ([a]_{\theta_A^*}, [\varphi(a)]_{\theta_B^*}))$. -/
theorem isRightRegularTripleWith_prod_of_surjective
    {A B : Type*} [Semigroup A] [Semigroup B] [Nonempty A]
    {φ : A → B} (hφ : Function.Surjective φ) :
    IsRightRegularTripleWith (A × B) A
      ((rightRegCon A).rightColon.Quotient × (rightRegCon B).rightColon.Quotient)
      (fun a ↦ (a, φ a))
      (fun a ↦
        ((rightRegCon A).rightColon.toQuotient a,
         (rightRegCon B).rightColon.toQuotient (φ a))) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have : Nonempty B := ⟨φ a₀⟩
  have hEq := reesSandwichRel_eq_rightColon_rightRegCon_of_surjective hφ
  have hCon : IsMulCongruence (reesSandwichRel φ) :=
    hEq ▸ isMulCongruence_coe_con (rightRegCon B).rightColon
  exact (isRightRegularTripleWith_prod_quotient φ hCon).congrRight
    (prodMulEquiv (MulEquiv.refl _) (conQuotientCongr fun x y ↦ by rw [hCon.toCon_iff, hEq]))
    fun _ ↦ rfl

/-- If $B$ is a bundled two-sided ideal of a nonempty semigroup $A$ and
$\varphi : A \to_{\mathrm{n}*} B$ is a retract homomorphism onto $B$, then
$(A \times B, A, A / \theta_A^* \times B / \theta_B^*)$ is right regular with respect to
$(a \mapsto (a, \varphi(a)), a \mapsto ([a]_{\theta_A^*}, [\varphi(a)]_{\theta_B^*}))$. -/
theorem isRightRegularTripleWith_prod_of_isRetractHom
    {A : Type*} [Semigroup A] [Nonempty A]
    (B : TwoSidedIdeal A) {φ : A →ₙ* B} (hφ : IsRetractHom B φ) :
    IsRightRegularTripleWith (A × B) A
      ((rightRegCon A).rightColon.Quotient × (rightRegCon B).rightColon.Quotient)
      (fun a ↦ (a, φ a))
      (fun a ↦
        ((rightRegCon A).rightColon.toQuotient a, (rightRegCon B).rightColon.toQuotient (φ a))) :=
  isRightRegularTripleWith_prod_of_surjective hφ.surjective

/-- If $B$ is a bundled two-sided ideal of a semigroup $A$ whose underlying set is a subgroup set
of $A$, then $\varphi_B(a) = a e$ is a retract homomorphism of $A$ onto $B$, where $e$ is the
identity element of $B$. -/
theorem isRetractHom_groupIdealRetractHom_of_isSubgroupSet
    {A : Type*} [Semigroup A]
    (B : TwoSidedIdeal A) (hB : IsSubgroupSet (B : Set A)) :
    IsRetractHom B (groupIdealRetractHom B hB) :=
  isRetractHom_groupIdealRetractHom B hB

/-- If $B$ is a bundled two-sided ideal of a semigroup $A$ whose underlying set is a subgroup set
of $A$, then $(A \times B, A, A / \theta_A^* \times B)$ is right regular with respect to
$(a \mapsto (a, \varphi_B(a)), a \mapsto ([a]_{\theta_A^*}, \varphi_B(a)))$, where $\varphi_B$ is
`Semigroup.groupIdealRetractHom B hB`. -/
theorem isRightRegularTripleWith_prod_of_isSubgroupSet_twoSidedIdeal
    {A : Type*} [Semigroup A]
    (B : TwoSidedIdeal A) (hB : IsSubgroupSet (B : Set A)) :
    IsRightRegularTripleWith (A × B) A
      ((rightRegCon A).rightColon.Quotient × B)
      (fun a ↦ (a, groupIdealRetractHom B hB a))
      (fun a ↦ ((rightRegCon A).rightColon.toQuotient a, groupIdealRetractHom B hB a)) := by
  have : Nonempty A := ⟨(groupIdealIdentity B hB).1⟩
  exact (isRightRegularTripleWith_prod_of_isRetractHom B
    (isRetractHom_groupIdealRetractHom B hB)).congrRight
    (prodMulEquiv (MulEquiv.refl _) (quotientRightColonGroupIdealMulEquiv B hB))
    fun _ ↦ rfl

end DirectProductConstructions

/-! ### 5. Concrete Non-Degenerate Witnesses and Section 1 Non-Isomorphism Separation -/

section Witnesses

private def monoidQuotientRightColonMulEquiv (M : Type*) [Monoid M] :
    (rightRegCon M).rightColon.Quotient ≃* M where
  toFun q := Con.liftOn q (fun m ↦ m) fun x y hxy ↦ by
    simpa only [one_mul] using rightColon_rightRegCon_iff.mp hxy 1 1
  invFun m := (rightRegCon M).rightColon.toQuotient m
  left_inv q := Con.induction_on q fun _ ↦ rfl
  right_inv _ := rfl
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ ↦ rfl

/-- On the nontrivial semigroups $A = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$,
$B = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, and $C = A / \theta_A^*$, the triple $(A, B, C)$
is right regular via projection
(`Papers.arxiv_2211_06600.isRightRegularTripleWith_prod_fst`), yet neither
$A / \theta_A \simeq^* B$ nor $B / \theta_B \simeq^* C$ holds. -/
theorem zmod2_prod_zmod3_isRightRegularTriple_not_quotient_mulEquiv :
    let A := Multiplicative (ZMod 2)
    let B := Multiplicative (ZMod 2) × Multiplicative (ZMod 3)
    let C := (rightRegCon A).rightColon.Quotient
    Nontrivial A ∧
      Nontrivial B ∧
      Nontrivial C ∧
      IsRightRegularTripleWith A B C Prod.fst
        (fun p ↦ (rightRegCon A).rightColon.toQuotient p.1) ∧
      IsRightRegularTriple A B C ∧
      IsEmpty ((rightRegCon A).Quotient ≃* B) ∧
      IsEmpty ((rightRegCon B).Quotient ≃* C) := by
  let A := Multiplicative (ZMod 2)
  let G₃ := Multiplicative (ZMod 3)
  let B := A × G₃
  let C := (rightRegCon A).rightColon.Quotient
  have hNA : Nontrivial A := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hNG₃ : Nontrivial G₃ := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hNB : Nontrivial B := inferInstance
  let eCA : C ≃* A := monoidQuotientRightColonMulEquiv A
  have hNC : Nontrivial C := eCA.toEquiv.nontrivial
  have hWith : IsRightRegularTripleWith A B C Prod.fst
      (fun p ↦ (rightRegCon A).rightColon.toQuotient p.1) :=
    isRightRegularTripleWith_prod_fst
  let eA : A ≃ ZMod 2 := Multiplicative.toAdd
  let eB : B ≃ ZMod 2 × ZMod 3 := Multiplicative.toAdd.prodCongr Multiplicative.toAdd
  have hNoBij : IsEmpty (ZMod 2 ≃ ZMod 2 × ZMod 3) := ⟨fun eqv ↦ by
    have hEq := Fintype.card_congr eqv
    rw [Fintype.card_prod, ZMod.card, ZMod.card] at hEq
    omega⟩
  have hEmptyAB : IsEmpty ((rightRegCon A).Quotient ≃* B) := ⟨fun e ↦
    hNoBij.false
      (eA.symm.trans
        ((Monoid.isLeftReductive A).quotientRightRegConMulEquiv.symm.toEquiv.trans
          (e.toEquiv.trans eB)))⟩
  have hEmptyBC : IsEmpty ((rightRegCon B).Quotient ≃* C) := ⟨fun e ↦
    hNoBij.false
      (eB.symm.trans
        ((Monoid.isLeftReductive B).quotientRightRegConMulEquiv.symm.toEquiv.trans
          (e.toEquiv.trans (eCA.toEquiv.trans eA)))).symm⟩
  exact ⟨hNA, hNB, hNC, hWith, hWith.isRightRegularTriple, hEmptyAB, hEmptyBC⟩

/-- Converse separation for the Nagy–Tóth quotient criterion: there exist nontrivial semigroups
$A, B, C$ forming a right regular triple $(A, B, C)$ for which both $(A / \theta_A) \simeq^* B$ and
$(B / \theta_B) \simeq^* C$ fail. -/
theorem exists_nontrivial_isRightRegularTriple_not_quotient_mulEquiv :
    ∃ (A B C : Type) (_ : Semigroup A) (_ : Semigroup B) (_ : Semigroup C),
      Nontrivial A ∧
        Nontrivial B ∧
        Nontrivial C ∧
        IsRightRegularTriple A B C ∧
        IsEmpty ((rightRegCon A).Quotient ≃* B) ∧
        IsEmpty ((rightRegCon B).Quotient ≃* C) := by
  obtain ⟨hNA, hNB, hNC, -, hTriple, hEmptyAB, hEmptyBC⟩ :=
    zmod2_prod_zmod3_isRightRegularTriple_not_quotient_mulEquiv
  exact ⟨_, _, _, inferInstance, inferInstance, inferInstance,
    hNA, hNB, hNC, hTriple, hEmptyAB, hEmptyBC⟩

/-- On the nontrivial non-commutative right-zero semigroup `RightZeroSemigroup (Fin 2)` with the
non-surjective constant map $P = \mathrm{const}_{\langle 0 \rangle}$, the sandwich relation
$\alpha_P$ is the identity relation, so $\theta_{\mathcal{M}(R; R; P)} = \bot$ and $(R, R, R)$
satisfies `IsRightRegularTripleWith R R R P P`. -/
theorem rightZero_const_reesSandwichRel_eq_witness :
    let R := RightZeroSemigroup (Fin 2)
    let P : R → R := fun _ ↦ ⟨0⟩
    Nontrivial R ∧
      ¬ Function.Surjective P ∧
      (∀ ⦃a₁ a₂ : R⦄, reesSandwichRel P a₁ a₂ → a₁ = a₂) ∧
      rightRegCon (ReesColMatrix R R P) = ⊥ ∧
      IsRightRegularTripleWith R R R P P := by
  let P : RightZeroSemigroup (Fin 2) → RightZeroSemigroup (Fin 2) := fun _ ↦ ⟨0⟩
  have hNotSurj : ¬ Function.Surjective P := fun hS ↦ by
    obtain ⟨x, hx⟩ := hS ⟨1⟩
    exact absurd (congrArg RightZeroSemigroup.val hx) (by decide)
  have hId : ∀ ⦃a₁ a₂ : RightZeroSemigroup (Fin 2)⦄, reesSandwichRel P a₁ a₂ → a₁ = a₂ :=
    fun a₁ a₂ h ↦ by
      simpa only [RightZeroSemigroup.mul_eq] using reesSandwichRel_iff.mp h ⟨0⟩ ⟨0⟩
  exact ⟨inferInstance, hNotSurj, hId,
    rightRegCon_reesColMatrix_eq_bot_of_reesSandwichRel_eq hId,
    isRightRegularTripleWith_self_of_reesSandwichRel_eq hId⟩

/-- On the nontrivial medial rectangular band
$M = \mathrm{LeftZeroSemigroup}(\mathrm{Fin}\,2) \times
\mathrm{RightZeroSemigroup}(\mathrm{Fin}\,2)$ (which is simple, yet neither left commutative, right
commutative, nor right simple), the sandwich congruence $\alpha_{\mathrm{id}}$ is a proper
nontrivial congruence on $M$, $(M, M, M / \alpha_{\mathrm{id}})$ is right regular, and simplicity
transfers from $M$ to $M / \alpha_{\mathrm{id}}$. -/
theorem leftZero_prod_rightZero_medial_quotient_isSimple_witness :
    let M := LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)
    let hMed : IsMedial M := leftZero_prod_rightZero_isMedial_not_isLeftCommutative.2.1
    let c := reesSandwichCon_of_isMedial hMed (id : M → M)
    Nontrivial M ∧
      ¬ IsLeftCommutative M ∧
      ¬ IsRightCommutative M ∧
      ¬ IsRightSimple M ∧
      IsSimple M ∧
      c ≠ ⊥ ∧
      Nontrivial c.Quotient ∧
      IsRightRegularTripleWith M M c.Quotient id (fun b ↦ c.toQuotient b) ∧
      IsSimple c.Quotient := by
  obtain ⟨hNM, hMed, hNotLC, hNotRC⟩ := leftZero_prod_rightZero_isMedial_not_isLeftCommutative
  let c := reesSandwichCon_of_isMedial hMed
    (id : LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2) → _)
  have hNotRS :
      ¬ IsRightSimple (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)) := fun hRS ↦ by
    obtain ⟨x, hx⟩ := isRightSimple_iff_forall_exists_mul.mp hRS (⟨0⟩, ⟨0⟩) (⟨1⟩, ⟨0⟩)
    have h01 : (0 : Fin 2) = 1 := congrArg (fun p ↦ p.1.val) hx
    exact absurd h01 (by decide)
  have hSimpM : IsSimple (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2)) :=
    isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦ ⟨(b.1, a.2), (a.1, b.2), rfl⟩
  have hcNeBot : c ≠ ⊥ := fun hBot ↦ by
    have hRel : c (⟨0⟩, ⟨0⟩) (⟨1⟩, ⟨0⟩) :=
      (reesSandwichCon_of_isMedial_iff hMed id).mpr fun a b ↦ Prod.ext rfl rfl
    rw [hBot] at hRel
    have h01 : (0 : Fin 2) = 1 := congrArg (fun p ↦ p.1.val) hRel
    exact absurd h01 (by decide)
  have hNontrivQ : Nontrivial c.Quotient :=
    ⟨⟨c.toQuotient (⟨0⟩, ⟨0⟩), c.toQuotient (⟨0⟩, ⟨1⟩), fun hEq ↦ by
      have hRel :=
        (reesSandwichCon_of_isMedial_iff hMed id).mp (c.eq.mp hEq) (⟨0⟩, ⟨0⟩) (⟨0⟩, ⟨0⟩)
      have h01 : (0 : Fin 2) = 1 := congrArg (fun p ↦ p.2.val) hRel
      exact absurd h01 (by decide)⟩⟩
  have hWith : IsRightRegularTripleWith
      (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2))
      (LeftZeroSemigroup (Fin 2) × RightZeroSemigroup (Fin 2))
      c.Quotient id (fun b ↦ c.toQuotient b) :=
    isRightRegularTripleWith_quotient_of_isMedial hMed id
  exact ⟨hNM, hNotLC, hNotRC, hNotRS, hSimpM, hcNeBot, hNontrivQ, hWith,
    hWith.isRightRegularTriple.isSimple hSimpM⟩

/-- On the 4-element non-cancellative non-group semigroup
$A = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times \mathrm{FinMonogenic}\,2\,1$, the
2-element subset $\mathrm{univ} \times \{g^2\}$ forms a proper nontrivial bundled two-sided ideal
$B$ whose underlying set is a subgroup set of $A$, instantiating the two-sided-ideal,
retract-homomorphism, and group-ideal right regular triple constructions. -/
theorem zmod2_prod_finMonogenic_groupIdeal_isRightRegularTripleWith_witness :
    let A := Multiplicative (ZMod 2) × FinMonogenic 2 1
    ∃ (B : TwoSidedIdeal A) (hB : IsSubgroupSet (B : Set A)),
      Nontrivial A ∧
        Nontrivial B ∧
        (B : Set A) ≠ Set.univ ∧
        ¬ IsLeftCancelMul A ∧
        ¬ IsSubgroupSet (Set.univ : Set A) ∧
        IsRightRegularTripleWith B A (rightRegCon B).rightColon.Quotient
          (groupIdealRetractHom B hB)
          (fun a ↦ (rightRegCon B).rightColon.toQuotient (groupIdealRetractHom B hB a)) ∧
        IsRightRegularTripleWith (A × B) A
          ((rightRegCon A).rightColon.Quotient × (rightRegCon B).rightColon.Quotient)
          (fun a ↦ (a, groupIdealRetractHom B hB a))
          (fun a ↦
            ((rightRegCon A).rightColon.toQuotient a,
             (rightRegCon B).rightColon.toQuotient (groupIdealRetractHom B hB a))) ∧
        IsRightRegularTripleWith (A × B) A
          ((rightRegCon A).rightColon.Quotient × B)
          (fun a ↦ (a, groupIdealRetractHom B hB a))
          (fun a ↦ ((rightRegCon A).rightColon.toQuotient a, groupIdealRetractHom B hB a)) := by
  let G := Multiplicative (ZMod 2)
  let N := FinMonogenic 2 1
  let A := G × N
  let g₀ : N := FinMonogenic.gen
  let z : N := g₀ * g₀
  obtain ⟨z₀, hz₀⟩ := isNullSemigroup_iff.mp isNullSemigroup_finMonogenic_two_one
  have hz : ∀ x y : N, x * y = z := fun x y ↦ (hz₀ x y).trans (hz₀ g₀ g₀).symm
  have hgz : g₀ ≠ z := by decide
  have hNA : Nontrivial A :=
    ⟨⟨(Multiplicative.ofAdd 0, g₀), (Multiplicative.ofAdd 0, z),
      fun h ↦ hgz (congrArg Prod.snd h)⟩⟩
  have hIdeal : IsTwoSidedIdeal (Set.univ ×ˢ ({z} : Set N) : Set A) :=
    isTwoSidedIdeal_iff.mpr
      ⟨fun s x _ ↦ ⟨trivial, hz s.2 x.2⟩,
       fun x s _ ↦ ⟨trivial, hz x.2 s.2⟩⟩
  let B : TwoSidedIdeal A := TwoSidedIdeal.ofSet (Set.univ ×ˢ ({z} : Set N)) hIdeal
  let ι : G →ₙ* A := ⟨fun g ↦ (g, z), fun _ _ ↦ Prod.ext rfl (hz z z).symm⟩
  have hRange : Set.range ι = (B : Set A) := by
    ext ⟨g, n⟩
    exact ⟨fun ⟨_, hg⟩ ↦ ⟨trivial, (congrArg Prod.snd hg).symm⟩,
      fun hn ↦ ⟨g, Prod.ext rfl hn.2.symm⟩⟩
  have hB : IsSubgroupSet (B : Set A) := hRange ▸ isSubgroupSet_range_mulHom ι
  have : Nonempty B := nonempty_of_isSubgroupSet_twoSidedIdeal B hB
  have : Nonempty A := ⟨(1, z)⟩
  have hNB : Nontrivial B :=
    ⟨⟨⟨(Multiplicative.ofAdd 0, z), ⟨trivial, rfl⟩⟩,
      ⟨(Multiplicative.ofAdd 1, z), ⟨trivial, rfl⟩⟩,
      fun h ↦ by
        have h01 : (0 : ZMod 2) = 1 := congrArg (fun x : B ↦ Multiplicative.toAdd x.1.1) h
        exact absurd h01 (by decide)⟩⟩
  have hProper : (B : Set A) ≠ Set.univ := fun hUniv ↦ by
    have hMem : ((1 : G), g₀) ∈ (B : Set A) := hUniv ▸ Set.mem_univ _
    exact hgz hMem.2
  have hNotLC : ¬ IsLeftCancelMul A := fun _ ↦ by
    have hEq : (((1 : G), z) * (1, g₀) : A) = (1, z) * (1, z) :=
      Prod.ext rfl ((hz z g₀).trans (hz z z).symm)
    exact hgz (congrArg Prod.snd (mul_left_cancel hEq))
  have hNotGrpA : ¬ IsSubgroupSet (Set.univ : Set A) := fun hSG ↦ by
    obtain ⟨e, -, -, hid, -, -⟩ := isSubgroupSet_iff.mp hSG
    have heg : e * (1, g₀) = (1, g₀) := (hid (1, g₀) trivial).1
    exact hgz ((congrArg Prod.snd heg).symm.trans (hz e.2 g₀))
  exact ⟨B, hB, hNA, hNB, hProper, hNotLC, hNotGrpA,
    isRightRegularTripleWith_twoSidedIdeal_of_surjective B
      (groupIdealRetractHom B hB) (groupIdealRetractHom_surjective B hB),
    isRightRegularTripleWith_prod_of_isRetractHom B
      (isRetractHom_groupIdealRetractHom_of_isSubgroupSet B hB),
    isRightRegularTripleWith_prod_of_isSubgroupSet_twoSidedIdeal B hB⟩

end Witnesses

end Papers.arxiv_2211_06600
