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

public import PaperLib.GroupTheory.Semigroup.ReesMatrix

/-!
# Right Regular Triples of Semigroups and Structural Property Transfer

Formalization of the foundational definitions and structural transfer theorems (Sections 1–3, first
part) of Csaba Tóth, *Right regular triples of semigroups* (`arXiv:2211.06600v1`). Given semigroups
$A, B, C$ and maps $P : B \to A$ and $P' : B \to C$, the triple $(A, B, C)$ is *right regular with
respect to* $(P, P')$ if the quotient of the column-indexed Rees matrix semigroup
$\mathcal{M}(A; B; P)$ by its right regular congruence $\theta_{\mathcal{M}(A; B; P)}$ is
isomorphic to $\mathcal{M}(C; B; P')$, and *right regular* if such a pair $(P, P')$ exists.

We establish functorial invariance under multiplicative equivalences, the Nagy–Tóth iterated
right-regular quotient criterion ($A / \theta_A \simeq^* B$ and $B / \theta_B \simeq^* C$ imply that
$(A, B, C)$ is right regular), transfer of right simplicity, the right-group property, and two-sided
simplicity from $A$ to $C$, transfer of left equalizer simplicity on $A$ to left cancellativity on
$C$ under either surjectivity of $P'$ or left commutativity of $C$, transfer of left reductivity
from $A$ to $C$ when $P$ is surjective, and concrete `[Nontrivial]` non-degenerate witnesses.

## Main declarations

- `Papers.arxiv_2211_06600.IsRightRegularTripleWith`,
  `Papers.arxiv_2211_06600.IsRightRegularTriple`,
  `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isRightRegularTriple`,
  `Papers.arxiv_2211_06600.IsRightRegularTripleWith.congr`,
  `Papers.arxiv_2211_06600.IsRightRegularTriple.congr`,
  `Papers.arxiv_2211_06600.isRightRegularTriple_of_quotient_rightRegCon_mulEquiv`.
- `Papers.arxiv_2211_06600.IsRightRegularTriple.isRightSimple`,
  `Papers.arxiv_2211_06600.IsRightRegularTriple.isRightGroup`,
  `Papers.arxiv_2211_06600.IsRightRegularTriple.isSimple`,
  `Papers.arxiv_2211_06600.isLeftEqualizerSimple_reesColMatrix`,
  `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isLeftCancelMul_of_surjective_right`,
  `Papers.arxiv_2211_06600.IsRightRegularTriple.isLeftCancelMul_of_isLeftCommutative`,
  `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isLeftReductive_of_surjective_left`.
- `Papers.arxiv_2211_06600.zmod2_prod_rightZero_isRightRegularTripleWith_id`,
  `Papers.arxiv_2211_06600.finMonogenic_prod_zmod2_isRightRegularTriple_witness`.

## Source correspondence

- `main.tex` (`arXiv:2211.06600v1`):
  - Abstract, Section 1 (, lines 68–69, 85), and Section 3 (line 249):
    `Papers.arxiv_2211_06600.IsRightRegularTripleWith`,
    `Papers.arxiv_2211_06600.IsRightRegularTriple`,
    `Papers.arxiv_2211_06600.IsRightRegularTripleWith.congr`,
    `Papers.arxiv_2211_06600.IsRightRegularTriple.congr`, and the cited Nagy–Tóth theorem
    `Papers.arxiv_2211_06600.isRightRegularTriple_of_quotient_rightRegCon_mulEquiv`.
  - Section 2 preliminaries (lines 88–114; Clifford–Preston Theorem 1.27 and Lemma 2.2, Nagy
    Theorem 2.1): provided by `PaperLib.GroupTheory.Semigroup.ReesMatrix`
    (`Semigroup.isRightGroup_iff_exists_mulEquiv_prod`,
    `Semigroup.isSimple_iff_forall_exists_mul_mul`,
    `Semigroup.isLeftEqualizerSimple_iff_isLeftCancelMul_quotient`).
  - Section 3 Theorem 1 (, lines 120–130):
    `Papers.arxiv_2211_06600.IsRightRegularTriple.isRightSimple`.
  - Section 3 Theorem 2 (, lines 132–148):
    `Papers.arxiv_2211_06600.IsRightRegularTriple.isRightGroup`.
  - Section 3 Theorem 3 (, lines 150–163):
    `Papers.arxiv_2211_06600.IsRightRegularTriple.isSimple`.
  - Section 3 Proposition 1 (, lines 168–180):
    `Papers.arxiv_2211_06600.isLeftEqualizerSimple_reesColMatrix`.
  - Section 3 Theorem 4 (, lines 185–197):
    `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isLeftCancelMul_of_surjective_right`.
  - Section 3 Theorem 5 (, lines 201–211):
    `Papers.arxiv_2211_06600.IsRightRegularTriple.isLeftCancelMul_of_isLeftCommutative`.
  - Section 3 Theorem 6 (unlabelled left-reductive transfer, lines 213–231):
    `Papers.arxiv_2211_06600.IsRightRegularTripleWith.isLeftReductive_of_surjective_left`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06600

open Semigroup

/-! ### 1. Right Regular Triples, Congruence Invariance, and the Nagy–Tóth Criterion -/

section Defs

/-- For semigroups $A, C$ and an index type $B$, $(A, B, C)$ is *right regular with respect to*
$(P, P')$ ($P : B \to A$, $P' : B \to C$) if the quotient of $\mathcal{M}(A; B; P)$ by its right
regular congruence $\theta_{\mathcal{M}(A; B; P)}$ is multiplicatively isomorphic to
$\mathcal{M}(C; B; P')$. -/
@[expose] def IsRightRegularTripleWith (A B C : Type*) [Semigroup A] [Semigroup C]
    (P : B → A) (P' : B → C) : Prop :=
  Nonempty ((rightRegCon (ReesColMatrix A B P)).Quotient ≃* ReesColMatrix C B P')

lemma isRightRegularTripleWith_def (A B C : Type*) [Semigroup A] [Semigroup C]
    (P : B → A) (P' : B → C) :
    IsRightRegularTripleWith A B C P P' =
      Nonempty ((rightRegCon (ReesColMatrix A B P)).Quotient ≃* ReesColMatrix C B P') := rfl

@[simp, grind =] theorem isRightRegularTripleWith_iff
    {A B C : Type*} [Semigroup A] [Semigroup C] {P : B → A} {P' : B → C} :
    IsRightRegularTripleWith A B C P P' ↔
      Nonempty ((rightRegCon (ReesColMatrix A B P)).Quotient ≃* ReesColMatrix C B P') := Iff.rfl

/-- For semigroups $A, C$ and an index type $B$, $(A, B, C)$ is *right regular* if there exist maps
$P : B \to A$ and $P' : B \to C$ such that $\mathcal{M}(A; B; P) / \theta_{\mathcal{M}(A; B; P)}
\simeq^* \mathcal{M}(C; B; P')$. -/
@[expose] def IsRightRegularTriple (A B C : Type*) [Semigroup A] [Semigroup C] : Prop :=
  ∃ (P : B → A) (P' : B → C), IsRightRegularTripleWith A B C P P'

lemma isRightRegularTriple_def (A B C : Type*) [Semigroup A] [Semigroup C] :
    IsRightRegularTriple A B C =
      ∃ (P : B → A) (P' : B → C), IsRightRegularTripleWith A B C P P' := rfl

@[simp, grind =] theorem isRightRegularTriple_iff
    {A B C : Type*} [Semigroup A] [Semigroup C] :
    IsRightRegularTriple A B C ↔
      ∃ (P : B → A) (P' : B → C), IsRightRegularTripleWith A B C P P' := Iff.rfl

/-- Any witness `IsRightRegularTripleWith A B C P P'` yields `IsRightRegularTriple A B C`. -/
theorem IsRightRegularTripleWith.isRightRegularTriple
    {A B C : Type*} [Semigroup A] [Semigroup C] {P : B → A} {P' : B → C}
    (h : IsRightRegularTripleWith A B C P P') : IsRightRegularTriple A B C :=
  ⟨P, P', h⟩

end Defs

section TransportAndQuotientCriterion

private def quotientRightRegConCongr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    (rightRegCon S).Quotient ≃* (rightRegCon T).Quotient where
  toFun q := Con.liftOn q (fun s ↦ (rightRegCon T).toQuotient (e s)) fun _ _ hab ↦
    (rightRegCon T).eq.mpr <| rightRegCon_iff.mpr fun t ↦ by
      simpa only [map_mul, e.apply_symm_apply] using congrArg e (rightRegCon_iff.mp hab (e.symm t))
  invFun r := Con.liftOn r (fun t ↦ (rightRegCon S).toQuotient (e.symm t)) fun _ _ hab ↦
    (rightRegCon S).eq.mpr <| rightRegCon_iff.mpr fun s ↦ by
      simpa only [map_mul, e.symm_apply_apply] using congrArg e.symm (rightRegCon_iff.mp hab (e s))
  left_inv q :=
    Con.induction_on q fun s ↦ congrArg (rightRegCon S).toQuotient (e.symm_apply_apply s)
  right_inv r :=
    Con.induction_on r fun t ↦ congrArg (rightRegCon T).toQuotient (e.apply_symm_apply t)
  map_mul' q₁ q₂ :=
    Con.induction_on₂ q₁ q₂ fun s₁ s₂ ↦ congrArg (rightRegCon T).toQuotient (map_mul e s₁ s₂)

private def reesColMatrixCongr {S S' Λ Λ' : Type*} [Semigroup S] [Semigroup S']
    {P : Λ → S} {Q : Λ' → S'} (eS : S ≃* S') (eΛ : Λ ≃ Λ')
    (hPQ : ∀ b : Λ, eS (P b) = Q (eΛ b)) :
    ReesColMatrix S Λ P ≃* ReesColMatrix S' Λ' Q where
  toFun x := ⟨eS x.val, eΛ x.col⟩
  invFun y := ⟨eS.symm y.val, eΛ.symm y.col⟩
  left_inv x := ReesColMatrix.ext (eS.symm_apply_apply x.val) (eΛ.symm_apply_apply x.col)
  right_inv y := ReesColMatrix.ext (eS.apply_symm_apply y.val) (eΛ.apply_symm_apply y.col)
  map_mul' x y := ReesColMatrix.ext (by simp only [ReesColMatrix.mul_val, map_mul, hPQ]) rfl

/-- Multiplicative equivalences $e_A : A \simeq^* A'$, $e_B : B \simeq^* B'$, and
$e_C : C \simeq^* C'$ preserve and reflect `IsRightRegularTripleWith` along the conjugated sandwich
maps $e_A \circ P \circ e_B^{-1}$ and $e_C \circ P' \circ e_B^{-1}$. -/
theorem IsRightRegularTripleWith.congr
    {A B C A' B' C' : Type*} [Semigroup A] [Semigroup B] [Semigroup C]
    [Semigroup A'] [Semigroup B'] [Semigroup C'] {P : B → A} {P' : B → C}
    (eA : A ≃* A') (eB : B ≃* B') (eC : C ≃* C') :
    IsRightRegularTripleWith A B C P P' ↔
      IsRightRegularTripleWith A' B' C' (eA ∘ P ∘ eB.symm) (eC ∘ P' ∘ eB.symm) := by
  let eMA := reesColMatrixCongr (P := P) (Q := eA ∘ P ∘ eB.symm) eA eB.toEquiv fun b ↦
    congrArg (eA ∘ P) (eB.symm_apply_apply b).symm
  let eMC := reesColMatrixCongr (P := P') (Q := eC ∘ P' ∘ eB.symm) eC eB.toEquiv fun b ↦
    congrArg (eC ∘ P') (eB.symm_apply_apply b).symm
  let eQA := quotientRightRegConCongr eMA
  exact ⟨fun ⟨e⟩ ↦ ⟨eQA.symm.trans (e.trans eMC)⟩,
    fun ⟨e'⟩ ↦ ⟨eQA.trans (e'.trans eMC.symm)⟩⟩

/-- Multiplicative equivalences $e_A : A \simeq^* A'$, $e_B : B \simeq^* B'$, and
$e_C : C \simeq^* C'$ preserve and reflect `IsRightRegularTriple`. -/
theorem IsRightRegularTriple.congr
    {A B C A' B' C' : Type*} [Semigroup A] [Semigroup B] [Semigroup C]
    [Semigroup A'] [Semigroup B'] [Semigroup C']
    (eA : A ≃* A') (eB : B ≃* B') (eC : C ≃* C') :
    IsRightRegularTriple A B C ↔ IsRightRegularTriple A' B' C' :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, (IsRightRegularTripleWith.congr eA eB eC).mp h⟩,
   fun ⟨_, _, h⟩ ↦ ⟨_, _, (IsRightRegularTripleWith.congr eA.symm eB.symm eC.symm).mp h⟩⟩

private noncomputable def mulEquivOfSurjectiveOfConIff {M P : Type*} [Mul M] [Mul P]
    (c : Con M) (f : M →ₙ* P) (hf : Function.Surjective f)
    (hc : ∀ x y : M, c x y ↔ f x = f y) : c.Quotient ≃* P := by
  let g := hf.hasRightInverse.choose
  have hg : Function.RightInverse g f := hf.hasRightInverse.choose_spec
  exact
    { toFun := fun q ↦ Con.liftOn q f fun _ _ h ↦ (hc _ _).mp h
      invFun := fun p ↦ c.toQuotient (g p)
      left_inv := fun q ↦ Con.induction_on q fun m ↦ c.eq.mpr ((hc _ _).mpr (hg (f m)))
      right_inv := fun p ↦ hg p
      map_mul' := fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun m₁ m₂ ↦ map_mul f m₁ m₂ }

private lemma exists_surjective_isRightRegularTripleWith_of_quotient_rightRegCon_mulEquiv
    {A B C : Type*} [Semigroup A] [Semigroup B] [Semigroup C] [Nonempty A] [Nonempty B]
    (eAB : (rightRegCon A).Quotient ≃* B) (eBC : (rightRegCon B).Quotient ≃* C) :
    ∃ (P : B → A) (P' : B → C),
      Function.Surjective P' ∧ IsRightRegularTripleWith A B C P P' := by
  obtain ⟨u₀⟩ := ‹Nonempty A›
  obtain ⟨w₀⟩ := ‹Nonempty B›
  let f₁ : A →ₙ* B := eAB.toMulHom.comp (rightRegCon A).mkMulHom
  let f₂ : B →ₙ* C := eBC.toMulHom.comp (rightRegCon B).mkMulHom
  have hf₁ : Function.Surjective f₁ := eAB.surjective.comp Quotient.mk''_surjective
  have hf₂ : Function.Surjective f₂ := eBC.surjective.comp Quotient.mk''_surjective
  have hf₁_iff : ∀ a₁ a₂ : A, f₁ a₁ = f₁ a₂ ↔ ∀ u : A, u * a₁ = u * a₂ := fun a₁ a₂ ↦ by
    change eAB (a₁ : (rightRegCon A).Quotient) = eAB (a₂ : (rightRegCon A).Quotient) ↔ _
    rw [eAB.injective.eq_iff, Con.eq, rightRegCon_iff]
  have hf₂_iff : ∀ b₁ b₂ : B, f₂ b₁ = f₂ b₂ ↔ ∀ w : B, w * b₁ = w * b₂ := fun b₁ b₂ ↦ by
    change eBC (b₁ : (rightRegCon B).Quotient) = eBC (b₂ : (rightRegCon B).Quotient) ↔ _
    rw [eBC.injective.eq_iff, Con.eq, rightRegCon_iff]
  let P : B → A := hf₁.hasRightInverse.choose
  have hP : ∀ b : B, f₁ (P b) = b := hf₁.hasRightInverse.choose_spec
  let P' : B → C := f₂
  let Φ : ReesColMatrix A B P →ₙ* ReesColMatrix C B P' :=
    ReesColMatrix.mapMulHom (f₂.comp f₁) fun b ↦ by
      simp only [MulHom.comp_apply, hP b]
      rfl
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    obtain ⟨b₀, hb₀⟩ := hf₂ y.val
    exact ⟨⟨P b₀, y.col⟩, ReesColMatrix.ext (by
      simp only [Φ, ReesColMatrix.mapMulHom_apply, MulHom.comp_apply, hP b₀, hb₀]) rfl⟩
  have hΦ_ker : ∀ x y : ReesColMatrix A B P,
      rightRegCon (ReesColMatrix A B P) x y ↔ Φ x = Φ y := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, fun hΦ ↦ rightRegCon_iff.mpr fun z ↦ ?_⟩
    · have hc : x.col = y.col := by
        simpa only [ReesColMatrix.mul_col] using
          congrArg ReesColMatrix.col (rightRegCon_iff.mp hxy ⟨u₀, w₀⟩)
      refine ReesColMatrix.ext ?_ hc
      change f₂ (f₁ x.val) = f₂ (f₁ y.val)
      refine (hf₂_iff _ _).mpr fun w ↦ ?_
      rw [← hP w, ← map_mul f₁, ← map_mul f₁]
      refine (hf₁_iff _ _).mpr fun u ↦ ?_
      simpa only [ReesColMatrix.mul_val, mul_assoc] using
        congrArg ReesColMatrix.val (rightRegCon_iff.mp hxy ⟨u, w⟩)
    · have hc : x.col = y.col :=
        congrArg (ReesColMatrix.col : ReesColMatrix C B P' → B) hΦ
      have hv : f₂ (f₁ x.val) = f₂ (f₁ y.val) :=
        congrArg (ReesColMatrix.val : ReesColMatrix C B P' → C) hΦ
      have hw : f₁ (P z.col * x.val) = f₁ (P z.col * y.val) := by
        simpa only [map_mul, hP z.col] using (hf₂_iff _ _).mp hv z.col
      have hu : z.val * P z.col * x.val = z.val * P z.col * y.val := by
        simpa only [mul_assoc] using (hf₁_iff _ _).mp hw z.val
      exact ReesColMatrix.ext hu hc
  exact ⟨P, P', hf₂, ⟨mulEquivOfSurjectiveOfConIff _ Φ hΦ_surj hΦ_ker⟩⟩

/-- Nagy–Tóth theorem: if $A$, $B$, $C$ are semigroups with $A$ and $B$ nonempty such that
$A / \theta_A \simeq^* B$ and $B / \theta_B \simeq^* C$, then $(A, B, C)$ is a right regular
triple. -/
theorem isRightRegularTriple_of_quotient_rightRegCon_mulEquiv
    {A B C : Type*} [Semigroup A] [Semigroup B] [Semigroup C] [Nonempty A] [Nonempty B]
    (eAB : (rightRegCon A).Quotient ≃* B) (eBC : (rightRegCon B).Quotient ≃* C) :
    IsRightRegularTriple A B C := by
  obtain ⟨P, P', -, h⟩ :=
    exists_surjective_isRightRegularTripleWith_of_quotient_rightRegCon_mulEquiv eAB eBC
  exact ⟨P, P', h⟩

end TransportAndQuotientCriterion

/-! ### 2. Structural Property Transfer along Right Regular Triples -/

section StructuralTransfer

/-- If $(A, B, C)$ is right regular with $B$ nonempty and $A$ right simple, then $C$ is right
simple. -/
theorem IsRightRegularTriple.isRightSimple
    {A B C : Type*} [Semigroup A] [Semigroup C] [Nonempty B]
    (h : IsRightRegularTriple A B C) (hA : IsRightSimple A) : IsRightSimple C := by
  obtain ⟨P, P', ⟨e⟩⟩ := h
  have hMA : IsRightSimple (ReesColMatrix A B P) := ReesColMatrix.isRightSimple_of hA
  have hQ : IsRightSimple (rightRegCon (ReesColMatrix A B P)).Quotient :=
    hMA.of_surjective (rightRegCon (ReesColMatrix A B P)).mkMulHom Quotient.mk''_surjective
  exact ReesColMatrix.isRightSimple_iff.mp (e.isRightSimple_iff.mp hQ)

/-- If $(A, B, C)$ is right regular with $B$ nonempty and $A$ a right group, then $C$ is a right
group. -/
theorem IsRightRegularTriple.isRightGroup
    {A B C : Type*} [Semigroup A] [Semigroup C] [Nonempty B]
    (h : IsRightRegularTriple A B C) (hA : IsRightGroup A) : IsRightGroup C := by
  have hCR : IsRightSimple C := h.isRightSimple hA.isRightSimple
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨P, P', ⟨e⟩⟩ := h
  have hALC : IsLeftCancelMul A := hA.isLeftCancelMul
  have hQLC : IsLeftCancelMul (rightRegCon (ReesColMatrix A B P)).Quotient :=
    isLeftEqualizerSimple_iff_isLeftCancelMul_quotient.mp isLeftEqualizerSimple_of_isLeftCancelMul
  have hMCLC : IsLeftCancelMul (ReesColMatrix C B P') :=
    e.symm.injective.isLeftCancelMul e.symm (map_mul _)
  refine isRightGroup_iff.mpr ⟨hCR, { mul_left_cancel := fun x c₁ c₂ hx ↦ ?_ }⟩
  dsimp only at hx
  obtain ⟨u, hu⟩ := isRightSimple_iff_forall_exists_mul.mp hCR (P' b₀) c₁
  obtain ⟨v, hv⟩ := isRightSimple_iff_forall_exists_mul.mp hCR (P' b₀) c₂
  have hMul : (⟨x, b₀⟩ : ReesColMatrix C B P') * ⟨u, b₀⟩ = ⟨x, b₀⟩ * ⟨v, b₀⟩ :=
    ReesColMatrix.ext (by simp only [ReesColMatrix.mul_val, mul_assoc, hu, hv, hx]) rfl
  have huv : u = v := congrArg ReesColMatrix.val (mul_left_cancel hMul)
  rw [← hu, ← hv, huv]

/-- If $(A, B, C)$ is right regular with $B$ nonempty and $A$ simple, then $C$ is simple. -/
theorem IsRightRegularTriple.isSimple
    {A B C : Type*} [Semigroup A] [Semigroup C] [Nonempty B]
    (h : IsRightRegularTriple A B C) (hA : IsSimple A) : IsSimple C := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨P, P', ⟨e⟩⟩ := h
  have : Nonempty A := ⟨P b₀⟩
  have : Nonempty C := ⟨P' b₀⟩
  have hMA : IsSimple (ReesColMatrix A B P) := ReesColMatrix.isSimple_of hA
  have hQ : IsSimple (rightRegCon (ReesColMatrix A B P)).Quotient :=
    hMA.of_surjective (rightRegCon (ReesColMatrix A B P)).mkMulHom Quotient.mk''_surjective
  have hMC : IsSimple (ReesColMatrix C B P') := hQ.of_surjective e.toMulHom e.surjective
  exact ReesColMatrix.isSimple_iff.mp hMC

/-- Proposition 1: if $A$ is left equalizer simple, then for any index type $\Lambda$ and sandwich
map $P : \Lambda \to A$, the Rees matrix semigroup $\mathcal{M}(A; \Lambda; P)$ is left equalizer
simple. -/
theorem isLeftEqualizerSimple_reesColMatrix
    {A Λ : Type*} [Semigroup A] {P : Λ → A} (hA : IsLeftEqualizerSimple A) :
    IsLeftEqualizerSimple (ReesColMatrix A Λ P) :=
  ReesColMatrix.isLeftEqualizerSimple hA

private lemma IsRightRegularTripleWith.isLeftCancelMul_reesColMatrix
    {A B C : Type*} [Semigroup A] [Semigroup C] {P : B → A} {P' : B → C}
    (h : IsRightRegularTripleWith A B C P P') (hA : IsLeftEqualizerSimple A) :
    IsLeftCancelMul (ReesColMatrix C B P') := by
  obtain ⟨e⟩ := h
  have hQLC : IsLeftCancelMul (rightRegCon (ReesColMatrix A B P)).Quotient :=
    isLeftEqualizerSimple_iff_isLeftCancelMul_quotient.mp (ReesColMatrix.isLeftEqualizerSimple hA)
  exact e.symm.injective.isLeftCancelMul e.symm (map_mul _)

/-- If $(A, B, C)$ is right regular with respect to $(P, P')$ with $P' : B \to C$ surjective and
$A$ left equalizer simple, then $C$ is left cancellative. -/
theorem IsRightRegularTripleWith.isLeftCancelMul_of_surjective_right
    {A B C : Type*} [Semigroup A] [Semigroup C]
    {P : B → A} {P' : B → C}
    (h : IsRightRegularTripleWith A B C P P') (hP' : Function.Surjective P')
    (hA : IsLeftEqualizerSimple A) : IsLeftCancelMul C := by
  have := h.isLeftCancelMul_reesColMatrix hA
  refine { mul_left_cancel := fun x c₁ c₂ hx ↦ ?_ }
  dsimp only at hx
  obtain ⟨b, hb⟩ := hP' x
  have hMul : (⟨x, b⟩ : ReesColMatrix C B P') * ⟨c₁, b⟩ = ⟨x, b⟩ * ⟨c₂, b⟩ :=
    ReesColMatrix.ext (by simp only [ReesColMatrix.mul_val, mul_assoc, hb, hx]) rfl
  exact congrArg ReesColMatrix.val (mul_left_cancel hMul)

/-- If $(A, B, C)$ is right regular with $B$ nonempty, $C$ left commutative, and $A$ left equalizer
simple, then $C$ is left cancellative. -/
theorem IsRightRegularTriple.isLeftCancelMul_of_isLeftCommutative
    {A B C : Type*} [Semigroup A] [Semigroup C] [Nonempty B]
    (h : IsRightRegularTriple A B C) (hC : IsLeftCommutative C)
    (hA : IsLeftEqualizerSimple A) : IsLeftCancelMul C := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨P, P', hWith⟩ := h
  have := hWith.isLeftCancelMul_reesColMatrix hA
  refine { mul_left_cancel := fun x c₁ c₂ hx ↦ ?_ }
  dsimp only at hx
  have hPx : P' b * x * c₁ = P' b * x * c₂ := by simpa only [mul_assoc] using congrArg (P' b * ·) hx
  have hComm : x * P' b * c₁ = x * P' b * c₂ := by
    rwa [isLeftCommutative_iff.mp hC (P' b) x c₁, isLeftCommutative_iff.mp hC (P' b) x c₂] at hPx
  have hMul : (⟨x, b⟩ : ReesColMatrix C B P') * ⟨c₁, b⟩ = ⟨x, b⟩ * ⟨c₂, b⟩ :=
    ReesColMatrix.ext hComm rfl
  exact congrArg ReesColMatrix.val (mul_left_cancel hMul)

/-- If $(A, B, C)$ is right regular with respect to $(P, P')$ with $B$ nonempty, $P : B \to A$
surjective, and $A$ left reductive, then $C$ is left reductive. -/
theorem IsRightRegularTripleWith.isLeftReductive_of_surjective_left
    {A B C : Type*} [Semigroup A] [Semigroup C] [Nonempty B]
    {P : B → A} {P' : B → C}
    (h : IsRightRegularTripleWith A B C P P') (hP : Function.Surjective P)
    (hA : IsLeftReductive A) : IsLeftReductive C := by
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨e⟩ := h
  have : Nonempty A := ⟨P b₀⟩
  have hMA : IsLeftReductive (ReesColMatrix A B P) :=
    ReesColMatrix.isLeftReductive_of_surjective hA hP
  have hMC : IsLeftReductive (ReesColMatrix C B P') :=
    (hMA.quotientRightRegConMulEquiv.symm.trans e).isLeftReductive_iff.mp hMA
  exact ReesColMatrix.isLeftReductive_base_of hMC

end StructuralTransfer

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- For the nontrivial non-commutative right group
$R = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{RightZeroSemigroup}(\mathrm{Fin}\,2)$ (which has no right identity element), $(R, R, R)$
satisfies `IsRightRegularTripleWith R R R id id` with surjective sandwich maps, while $R$
simultaneously satisfies `IsRightSimple`, `IsRightGroup`, `IsSimple`, `IsLeftEqualizerSimple`, and
`IsLeftReductive`. -/
theorem zmod2_prod_rightZero_isRightRegularTripleWith_id :
    let R := Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2)
    Nontrivial R ∧
      IsRightSimple R ∧
      IsRightGroup R ∧
      IsSimple R ∧
      IsLeftEqualizerSimple R ∧
      IsLeftReductive R ∧
      (¬ ∃ e : R, ∀ x, x * e = x) ∧
      (¬ ∀ x y : R, x * y = y * x) ∧
      Function.Surjective (id : R → R) ∧
      IsRightRegularTripleWith R R R id id := by
  obtain ⟨hNontriv, hRG, hNoRightId, hNotComm, -⟩ := zmod2_prod_rightZero_isRightGroup_separation
  let R := Multiplicative (ZMod 2) × RightZeroSemigroup (Fin 2)
  have hLC : IsLeftCancelMul R := hRG.isLeftCancelMul
  have hRedM : IsLeftReductive (ReesColMatrix R R id) := isLeftReductive_of_isLeftCancelMul
  exact ⟨hNontriv, hRG.isRightSimple, hRG, hRG.isRightSimple.isSimple,
    isLeftEqualizerSimple_of_isLeftCancelMul, isLeftReductive_of_isLeftCancelMul,
    hNoRightId, hNotComm, Function.surjective_id, ⟨hRedM.quotientRightRegConMulEquiv⟩⟩

/-- For the nontrivial non-cancellative left-equalizer-simple semigroup
$A = \mathrm{FinMonogenic}\,2\,1 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and the
nontrivial commutative group $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, we have
$A / \theta_A \simeq^* G$ and $G / \theta_G \simeq^* G$, and there exist $P : G \to A$ and a
surjective map $P' : G \to G$ witnessing `IsRightRegularTripleWith A G G P P'` (hence
`IsRightRegularTriple A G G`), with $G$ left commutative and left cancellative despite $A$ not
being left cancellative. -/
theorem finMonogenic_prod_zmod2_isRightRegularTriple_witness :
    let A := FinMonogenic 2 1 × Multiplicative (ZMod 2)
    let G := Multiplicative (ZMod 2)
    Nontrivial A ∧
      Nontrivial G ∧
      IsLeftEqualizerSimple A ∧
      ¬ IsLeftCancelMul A ∧
      IsLeftCommutative G ∧
      IsLeftCancelMul G ∧
      Nonempty ((rightRegCon A).Quotient ≃* G) ∧
      Nonempty ((rightRegCon G).Quotient ≃* G) ∧
      (∃ (P : G → A) (P' : G → G),
        Function.Surjective P' ∧ IsRightRegularTripleWith A G G P P') ∧
      IsRightRegularTriple A G G := by
  let N := FinMonogenic 2 1
  let G := Multiplicative (ZMod 2)
  let A := N × G
  have hNontrivN : Nontrivial N := nontrivial_finMonogenic_two_one
  have hNontrivG : Nontrivial G := ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  have hNontrivA : Nontrivial A := inferInstance
  obtain ⟨z, hz⟩ := isNullSemigroup_iff.mp isNullSemigroup_finMonogenic_two_one
  have : Nonempty A := ⟨(z, 1)⟩
  have hLesA : IsLeftEqualizerSimple A :=
    isLeftEqualizerSimple_iff.mpr fun a b x hx y ↦
      Prod.ext ((hz y.1 a.1).trans (hz y.1 b.1).symm)
        (congrArg (y.2 * ·) (mul_left_cancel (congrArg Prod.snd hx)))
  have hNotLCA : ¬ IsLeftCancelMul A := fun hLC ↦ by
    obtain ⟨u, v, huv⟩ := exists_pair_ne N
    have hEq : ((z, (1 : G)) * (u, 1) : A) = (z, 1) * (v, 1) :=
      Prod.ext ((hz z u).trans (hz z v).symm) rfl
    exact huv (congrArg Prod.fst (mul_left_cancel hEq))
  let π₂ : A →ₙ* G := ⟨Prod.snd, fun _ _ ↦ rfl⟩
  have hπ₂_surj : Function.Surjective π₂ := fun g ↦ ⟨(z, g), rfl⟩
  have hπ₂_ker : ∀ p q : A, rightRegCon A p q ↔ π₂ p = π₂ q := fun p q ↦ by
    refine ⟨fun hpq ↦ ?_, fun hpq ↦ rightRegCon_iff.mpr fun x ↦ ?_⟩
    · have h2 : (1 : G) * p.2 = 1 * q.2 := congrArg Prod.snd (rightRegCon_iff.mp hpq (z, 1))
      exact (one_mul p.2).symm.trans (h2.trans (one_mul q.2))
    · exact Prod.ext ((hz x.1 p.1).trans (hz x.1 q.1).symm) (congrArg (x.2 * ·) hpq)
  let eAB : (rightRegCon A).Quotient ≃* G :=
    mulEquivOfSurjectiveOfConIff (rightRegCon A) π₂ hπ₂_surj hπ₂_ker
  let eBC : (rightRegCon G).Quotient ≃* G :=
    (isLeftReductive_of_isLeftCancelMul (S := G)).quotientRightRegConMulEquiv
  obtain ⟨P, P', hP', hWith⟩ :=
    exists_surjective_isRightRegularTripleWith_of_quotient_rightRegCon_mulEquiv eAB eBC
  exact ⟨hNontrivA, hNontrivG, hLesA, hNotLCA, isLeftCommutative_of_commSemigroup, inferInstance,
    ⟨eAB⟩, ⟨eBC⟩, ⟨P, P', hP', hWith⟩, hWith.isRightRegularTriple⟩

end Witnesses

end Papers.arxiv_2211_06600
