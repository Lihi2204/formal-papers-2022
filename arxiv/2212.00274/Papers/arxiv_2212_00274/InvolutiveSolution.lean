module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_00274.LinearSolution
public import Papers.arxiv_2212_00274.InvolutiveExamples

/-!
# Left Non-Degenerate Involutive HYBE Solutions: Characterizations and Witnesses

This module formalizes the six-condition and five-condition characterizations of left
non-degenerate involutive set-theoretic solutions of the Hom-Yang--Baxter equation (HYBE) in terms
of $\lambda_x$ and $\alpha$, the commutation identities
$\alpha \circ \lambda_x = \alpha \circ \lambda_{\alpha^2(x)}$,
$\lambda_x \circ \alpha = \lambda_{\alpha^2(x)} \circ \alpha$, and
$\lambda_x \circ \alpha^2 = \alpha^2 \circ \lambda_x$, specializations at $\alpha = \mathrm{id}$
and constant endomorphisms $\alpha(u) = \theta$, and nontrivial positive and negative separation
witnesses, strictly inside `namespace Papers.«arxiv-2212.00274»`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `isLNDIHYBESolution_iff_six_of_bijective`, `isLNDIHYBESolution_iff_six_perm`: six-condition
  characterizations of left non-degenerate involutive HYBE solutions.
- `IsLNDIHYBESolution.hom_comp_ybeLeft_eq_sq`, `IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq`,
  `IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq_apply`,
  `IsLNDIHYBESolution.ybeLeft_comp_hom_comp_hom`, `IsLNDIHYBESolution.ybeLeft_comp_sq_comm`:
  $\alpha^2$-shift and $\alpha^2$-commutation identities for $\lambda_x$.
- `isLNDIHYBESolution_iff_five_of_bijective`, `isLNDIHYBESolution_iff_five_perm`: five-condition
  characterizations of left non-degenerate involutive HYBE solutions.
- `isLNDIHYBESolution_id_iff_of_bijective`, `isLNDIHYBESolution_id_iff`,
  `isLNDIHYBESolution_of_const_iff_of_bijective`, `isLNDIHYBESolution_of_const_iff`:
  specializations at $\alpha = \mathrm{id}$ and constant endomorphisms $\alpha(u) = \theta$.
- `exists_nontrivial_isLNDIHYBESolution_nonSwap_nonId`,
  `exists_nontrivial_not_isLNDIHYBESolution`,
  `exists_nontrivial_isLNDIHYBESolution_and_not_isNDIHYBESolution`,
  `exists_nontrivial_isNDIHYBESolution`, `exists_nontrivial_not_isNDIHYBESolution`: nontrivial
  positive and negative separation witnesses.

## Source correspondence

References `20221201.tex` (`arXiv:2212.00274v1`):
- Section 3, Theorem 3.9 `\label{Sec3ThmLNDIeqV}` (lines 428--594):
  `isLNDIHYBESolution_iff_six_of_bijective`, `isLNDIHYBESolution_iff_six_perm`.
- Section 3, Corollary 3.10 `\label{corxa2}` and `\eqref{ThmEqdeRive1}` (lines 474, 596--618):
  `IsLNDIHYBESolution.hom_comp_ybeLeft_eq_sq`, `IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq`,
  `IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq_apply`,
  `IsLNDIHYBESolution.ybeLeft_comp_hom_comp_hom`, `IsLNDIHYBESolution.ybeLeft_comp_sq_comm`.
- Section 3, Theorem 3.11 `\label{Sec3Thm2}` and line 653 (`\label{LNDISYBE}`, lines 621--653):
  `isLNDIHYBESolution_iff_five_of_bijective`, `isLNDIHYBESolution_iff_five_perm`,
  `isLNDIHYBESolution_id_iff_of_bijective`, `isLNDIHYBESolution_id_iff`.
- Section 3, Example 3.12 `\label{exTheta}` (lines 658--663):
  `isLNDIHYBESolution_of_const_iff_of_bijective`, `isLNDIHYBESolution_of_const_iff`.
- Section 3 and Section 4 separation witnesses:
  `exists_nontrivial_isLNDIHYBESolution_nonSwap_nonId`,
  `exists_nontrivial_not_isLNDIHYBESolution`,
  `exists_nontrivial_isLNDIHYBESolution_and_not_isNDIHYBESolution`,
  `exists_nontrivial_isNDIHYBESolution`, `exists_nontrivial_not_isNDIHYBESolution`.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter

/-! ### Section 1: Six-Condition and Five-Condition Characterizations -/

section Characterizations
variable {X : Type*}

private lemma perm_eq_of_he {r : X × X → X × X} {e : X → Equiv.Perm X}
    (he : ∀ x : X, ybeLeft r x = e x) (hbij : ∀ x : X, Function.Bijective (ybeLeft r x))
    (u : X) : Equiv.ofBijective (ybeLeft r u) (hbij u) = e u :=
  Equiv.ext fun v ↦ congr_fun (he u) v

private lemma involutive_iff_ybeRight_of_bijective {r : X × X → X × X}
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x)) :
    let e : X → Equiv.Perm X := fun x ↦ Equiv.ofBijective (ybeLeft r x) (hbij x)
    Function.Involutive r ↔ ∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x := by
  intro e
  constructor
  · intro hinv x y
    have h1 : e (ybeLeft r x y) (ybeRight r y x) = x := congr_arg Prod.fst (hinv (x, y))
    exact (e (ybeLeft r x y)).injective (h1.trans ((e (ybeLeft r x y)).apply_symm_apply x).symm)
  · intro hR ⟨x, y⟩
    have h1 : ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x := by
      rw [hR x y]; exact (e (ybeLeft r x y)).apply_symm_apply x
    have h2 : ybeRight r (ybeRight r y x) (ybeLeft r x y) = y := by
      rw [hR (ybeLeft r x y) (ybeRight r y x), h1]; exact (e x).symm_apply_apply y
    exact Prod.ext h1 h2

private lemma symm_hom_apply_of_bijective {r : X × X → X × X} {α : X → X}
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hLα : ∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α) (x y : X) :
    let e : X → Equiv.Perm X := fun u ↦ Equiv.ofBijective (ybeLeft r u) (hbij u)
    (e (α x)).symm (α y) = α ((e x).symm y) := by
  intro e
  apply (e (α x)).injective
  exact ((e (α x)).apply_symm_apply (α y)).trans
    ((congr_arg α ((e x).apply_symm_apply y)).symm.trans (congr_fun (hLα x) ((e x).symm y)))

private lemma hom_ybeLeft_eq_sq_of_c4_c5 {r : X × X → X × X} {α : X → X}
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x))
    (c4 : ∀ x y : X,
      α ∘ ybeLeft r (α x) ∘ ybeLeft r ((Equiv.ofBijective _ (hbij x)).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((Equiv.ofBijective _ (hbij y)).symm x) ∘ α)
    (c5 : ∀ x y : X,
      α ∘ ybeLeft r x ∘ ybeLeft r ((Equiv.ofBijective _ (hbij (α x))).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((Equiv.ofBijective _ (hbij y)).symm (α x)) ∘ α)
    (x w : X) : α (ybeLeft r x w) = α (ybeLeft r (α (α x)) w) := by
  let e : X → Equiv.Perm X := fun u ↦ Equiv.ofBijective (ybeLeft r u) (hbij u)
  have h45 := congr_fun ((c5 x (e (α x) x)).trans (c4 (α x) (e (α x) x)).symm) ((e x).symm w)
  have h1 : (Equiv.ofBijective (ybeLeft r (α x)) (hbij (α x))).symm (e (α x) x) = x :=
    (e (α x)).symm_apply_apply x
  have h2 : ybeLeft r x ((e x).symm w) = w := (e x).apply_symm_apply w
  simpa only [Function.comp_apply, h1, h2] using h45

private lemma hybe4_sides_of_bijective {r : X × X → X × X} {α : X → X}
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x))
    (hR : ∀ x y : X, ybeRight r y x = (Equiv.ofBijective _ (hbij (ybeLeft r x y))).symm x)
    (h2 : ∀ x y z : X, α (ybeLeft r (α x) (ybeLeft r y z)) =
      ybeLeft r (α (ybeLeft r x y)) (ybeLeft r (ybeRight r y x) (α z)))
    (hsq : ∀ x w : X, α (ybeLeft r x w) = α (ybeLeft r (α (α x)) w)) (x y z : X) :
    let e : X → Equiv.Perm X := fun u ↦ Equiv.ofBijective (ybeLeft r u) (hbij u)
    α (ybeRight r (α y) (ybeRight r x z)) =
      α ((e ((e (α (e z x))).symm (α (e (α z) (e x y))))).symm ((e (e z x)).symm z)) ∧
    ybeRight r (α (ybeRight r y x)) (ybeRight r (ybeLeft r x y) (α z)) =
      (e ((e (α (e (α z) (e x y)))).symm (α (e z x)))).symm
        ((e (e (α z) (e x y))).symm (α z)) := by
  intro e
  have ht2 : ∀ u v w : X, ybeLeft r (ybeRight r v u) (α w) =
      (e (α (ybeLeft r u v))).symm (α (ybeLeft r (α u) (ybeLeft r v w))) := fun u v w ↦
    (e (α (ybeLeft r u v))).injective <| (h2 u v w).symm.trans
      ((e (α (ybeLeft r u v))).apply_symm_apply _).symm
  constructor
  · rw [hR (ybeRight r x z) (α y), ht2 z x y, hR z x]; rfl
  · rw [hR (ybeRight r (ybeLeft r x y) (α z)) (α (ybeRight r y x)),
      ht2 (α z) (ybeLeft r x y) (ybeRight r y x)]
    have cancel_inner : ybeLeft r (ybeLeft r x y) (ybeRight r y x) = x := by
      rw [hR x y]; exact (e (ybeLeft r x y)).apply_symm_apply x
    rw [cancel_inner, ← hsq z x, hR (α z) (ybeLeft r x y)]; rfl

/-- Six-condition characterization of left non-degenerate involutive HYBE solutions given
bijectivity of all left translations $\lambda_x$. -/
theorem isLNDIHYBESolution_iff_six_of_bijective {r : X × X → X × X} (α : X → X)
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x)) :
    let e : X → Equiv.Perm X := fun x ↦ Equiv.ofBijective (ybeLeft r x) (hbij x)
    IsLNDIHYBESolution r α ↔
      (∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) ∧
      (∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α) ∧
      (∀ x y : X, α ∘ ybeLeft r (α x) ∘ ybeLeft r ((e x).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((e y).symm x) ∘ α) ∧
      (∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((e y).symm (α x)) ∘ α) ∧
      (∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm (α y)) =
        ybeLeft r y ∘ ybeLeft r ((e (α y)).symm (α x)) ∘ α) := by
  intro e
  have hR_symm : ∀ (hR : ∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) (u v : X),
      ybeRight r ((e u).symm v) u = (e v).symm u := fun hR u v ↦ by
    rw [hR u ((e u).symm v)]; exact congr_arg (fun t ↦ (e t).symm u) ((e u).apply_symm_apply v)
  constructor
  · rintro ⟨_, hinv, hhybe⟩
    have c2 := (involutive_iff_ybeRight_of_bijective hbij).mp hinv
    rcases (isHYBESolution_iff_ybeLeft_ybeRight_forall r α).mp hhybe with ⟨h1, h2, h3, h4⟩
    have c3 : ∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α := fun x ↦ funext fun y ↦ (h1 x y).1
    have c4 : ∀ x y : X, α ∘ ybeLeft r (α x) ∘ ybeLeft r ((e x).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((e y).symm x) ∘ α := fun x y ↦ funext fun z ↦ by
      have hz := h2 x ((e x).symm y) z
      have hx : ybeLeft r x ((e x).symm y) = y := (e x).apply_symm_apply y
      rw [hx, hR_symm c2 x y] at hz; exact hz
    have c5 : ∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((e y).symm (α x)) ∘ α := fun x y ↦ funext fun u ↦ by
      let w := (e (α x)).symm y
      let y' := ybeLeft r w u
      let z' := (e y').symm w
      have h3i := h3 x y' z'
      have hyz : ybeLeft r y' z' = w := (e y').apply_symm_apply w
      rw [c2 (α (ybeLeft r x y')) (ybeLeft r (ybeRight r y' x) (α z')), ← h2 x y' z',
        c2 y' z', hyz] at h3i
      have h3j : α (ybeLeft r x y') =
          ybeLeft r (α (ybeLeft r (α x) w))
            (ybeLeft r (ybeRight r w (α x)) (α ((e w).symm y'))) :=
        ((e (α (ybeLeft r (α x) w))).apply_symm_apply _).symm.trans
          (congr_arg (e (α (ybeLeft r (α x) w))) h3i)
      have hwy : ybeLeft r (α x) w = y := (e (α x)).apply_symm_apply y
      have hwu : (e w).symm y' = u := (e w).symm_apply_apply u
      rw [hwy, hwu, hR_symm c2 (α x) y] at h3j; exact h3j
    have hsq := hom_ybeLeft_eq_sq_of_c4_c5 hbij c4 c5
    have c6 : ∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm (α y)) =
        ybeLeft r y ∘ ybeLeft r ((e (α y)).symm (α x)) ∘ α := fun x₀ y₀ ↦ funext fun u ↦ by
      let z := e x₀ (e ((e (α x₀)).symm (α y₀)) u)
      let x := (e z).symm x₀
      let y := (e x).symm ((e (α z)).symm y₀)
      obtain ⟨hs1, hs2⟩ := hybe4_sides_of_bijective hbij c2 h2 hsq x y z
      have h4i := (hs1.symm.trans (h4 x y z)).trans hs2
      have hzx : e z x = x₀ := (e z).apply_symm_apply x₀
      have hxy : e (α z) (e x y) = y₀ := by
        dsimp only [y]; rw [(e x).apply_symm_apply, (e (α z)).apply_symm_apply]
      have hzu : (e ((e (α x₀)).symm (α y₀))).symm ((e x₀).symm z) = u := by
        dsimp only [z]
        rw [(e x₀).symm_apply_apply, (e ((e (α x₀)).symm (α y₀))).symm_apply_apply]
      rw [hzx, hxy, hzu] at h4i
      dsimp only [e, z] at h4i ⊢
      have step1 := congr_arg
        (Equiv.ofBijective _ (hbij y₀) ∘
          Equiv.ofBijective _ (hbij ((Equiv.ofBijective _ (hbij (α y₀))).symm (α x₀)))) h4i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply] using
        step1.symm
    exact ⟨c2, c3, c4, c5, c6⟩
  · rintro ⟨c2, c3, c4, c5, c6⟩
    have hinv : Function.Involutive r := (involutive_iff_ybeRight_of_bijective hbij).mpr c2
    have hsq := hom_ybeLeft_eq_sq_of_c4_c5 hbij c4 c5
    have h1 : ∀ x y : X, α (ybeLeft r x y) = ybeLeft r (α x) (α y) ∧
        α (ybeRight r x y) = ybeRight r (α x) (α y) := fun x y ↦
      ⟨congr_fun (c3 x) y, by
        have hLx : α (ybeLeft r y x) = ybeLeft r (α y) (α x) := congr_fun (c3 y) x
        rw [c2 y x, ← symm_hom_apply_of_bijective hbij c3, hLx, ← c2 (α y) (α x)]⟩
    have h2 : ∀ x y z : X, α (ybeLeft r (α x) (ybeLeft r y z)) =
        ybeLeft r (α (ybeLeft r x y)) (ybeLeft r (ybeRight r y x) (α z)) := fun x y z ↦ by
      have hz := congr_fun (c4 x (e x y)) z
      have hx : (e x).symm (e x y) = y := (e x).symm_apply_apply y
      simp only [Function.comp_apply, hx] at hz
      change _ =
        ybeLeft r (α (ybeLeft r x y)) (ybeLeft r ((e (ybeLeft r x y)).symm x) (α z)) at hz
      rwa [← c2 x y] at hz
    have h3 : ∀ x y z : X,
        ybeRight r (ybeLeft r (ybeRight r y x) (α z)) (α (ybeLeft r x y)) =
          ybeLeft r (ybeRight r (ybeLeft r y z) (α x)) (α (ybeRight r z y)) := fun x y z ↦ by
      have h2i := h2 (α x) (ybeLeft r y z) ((e (ybeLeft r y z)).symm y)
      have hyz : ybeLeft r (ybeLeft r y z) ((e (ybeLeft r y z)).symm y) = y :=
        (e (ybeLeft r y z)).apply_symm_apply y
      rw [hyz, ← hsq x y, ← c2 y z] at h2i
      rw [c2 (α (ybeLeft r x y)) (ybeLeft r (ybeRight r y x) (α z)), ← h2 x y z]
      exact (e (α (ybeLeft r (α x) (ybeLeft r y z)))).injective
        (((e (α (ybeLeft r (α x) (ybeLeft r y z)))).apply_symm_apply _).trans h2i)
    have h4 : ∀ x y z : X, α (ybeRight r (α y) (ybeRight r x z)) =
        ybeRight r (α (ybeRight r y x)) (ybeRight r (ybeLeft r x y) (α z)) := fun x y z ↦ by
      obtain ⟨hs1, hs2⟩ := hybe4_sides_of_bijective hbij c2 h2 hsq x y z
      rw [hs1, hs2]
      let u := e z x
      let v := e (α z) (e x y)
      let w := (e ((e (α u)).symm (α v))).symm ((e u).symm z)
      have hc6 :
          α (e u (e ((e (α u)).symm (α v)) w)) = e v (e ((e (α v)).symm (α u)) (α w)) :=
        congr_fun (c6 u v) w
      simp only [w, Equiv.apply_symm_apply] at hc6
      have step := congr_arg ((e ((e (α v)).symm (α u))).symm ∘ (e v).symm) hc6
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, u, v, w] using step.symm
    exact ⟨hbij, hinv, (isHYBESolution_iff_ybeLeft_ybeRight_forall r α).mpr ⟨h1, h2, h3, h4⟩⟩

/-- Six-condition permutation characterization of left non-degenerate involutive HYBE solutions in
terms of $\lambda_x \in \mathrm{Sym}(X)$, $\rho_y$, and $\alpha$. -/
theorem isLNDIHYBESolution_iff_six_perm (r : X × X → X × X) (α : X → X) :
    IsLNDIHYBESolution r α ↔
      ∃ e : X → Equiv.Perm X,
        (∀ x : X, ybeLeft r x = e x) ∧
        (∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) ∧
        (∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α) ∧
        (∀ x y : X, α ∘ ybeLeft r (α x) ∘ ybeLeft r ((e x).symm y) =
          ybeLeft r (α y) ∘ ybeLeft r ((e y).symm x) ∘ α) ∧
        (∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm y) =
          ybeLeft r (α y) ∘ ybeLeft r ((e y).symm (α x)) ∘ α) ∧
        (∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm (α y)) =
          ybeLeft r y ∘ ybeLeft r ((e (α y)).symm (α x)) ∘ α) := by
  constructor
  · exact fun h ↦ ⟨fun x ↦ Equiv.ofBijective (ybeLeft r x) (h.1 x), fun _ ↦ rfl,
      (isLNDIHYBESolution_iff_six_of_bijective α h.1).mp h⟩
  · rintro ⟨e, he, c2, c3, c4, c5, c6⟩
    have hbij : ∀ x : X, Function.Bijective (ybeLeft r x) := fun x ↦ he x ▸ (e x).bijective
    have heq := perm_eq_of_he he hbij
    refine (isLNDIHYBESolution_iff_six_of_bijective α hbij).mpr ?_
    dsimp only; simp only [heq]; exact ⟨c2, c3, c4, c5, c6⟩

/-- In any left non-degenerate involutive HYBE solution $(X, r, \alpha)$,
$\alpha \circ \lambda_x = \alpha \circ \lambda_{\alpha^2(x)}$ for every $x \in X$. -/
theorem IsLNDIHYBESolution.hom_comp_ybeLeft_eq_sq {r : X × X → X × X} {α : X → X}
    (h : IsLNDIHYBESolution r α) (x : X) :
    α ∘ ybeLeft r x = α ∘ ybeLeft r (α (α x)) := by
  rcases (isLNDIHYBESolution_iff_six_of_bijective α h.1).mp h with ⟨_, _, c4, c5, _⟩
  exact funext fun w ↦ hom_ybeLeft_eq_sq_of_c4_c5 h.1 c4 c5 x w

/-- In any left non-degenerate involutive HYBE solution $(X, r, \alpha)$,
$\lambda_x \circ \alpha = \lambda_{\alpha^2(x)} \circ \alpha$ for every $x \in X$. -/
theorem IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq {r : X × X → X × X} {α : X → X}
    (h : IsLNDIHYBESolution r α) (x : X) :
    ybeLeft r x ∘ α = ybeLeft r (α (α x)) ∘ α := by
  let e : X → Equiv.Perm X := fun u ↦ Equiv.ofBijective (ybeLeft r u) (h.1 u)
  rcases (isLNDIHYBESolution_iff_six_of_bijective α h.1).mp h with ⟨_, c3, _, c5, c6⟩
  refine funext fun y ↦ ?_
  let z := e x x
  let w := (e x).symm y
  have h56 : ybeLeft r x (ybeLeft r ((e (α x)).symm (α z)) (α w)) =
      ybeLeft r (α (α x)) (ybeLeft r ((e (α x)).symm (α z)) (α w)) :=
    congr_fun ((c6 z x).symm.trans (c5 z (α x))) w
  have hsub : ybeLeft r ((e (α x)).symm (α z)) (α w) = α y := by
    rw [symm_hom_apply_of_bijective h.1 c3 x z, ← Function.comp_apply (f := ybeLeft r _),
      ← c3 ((e x).symm z), Function.comp_apply]
    have hxz : (e x).symm z = x := (e x).symm_apply_apply x
    rw [hxz]; exact congr_arg α ((e x).apply_symm_apply y)
  rwa [hsub] at h56

/-- Pointwise form $\lambda_x(\alpha(y)) = \lambda_{\alpha^2(x)}(\alpha(y))$ for a left
non-degenerate involutive HYBE solution $(X, r, \alpha)$. -/
theorem IsLNDIHYBESolution.ybeLeft_comp_hom_eq_sq_apply {r : X × X → X × X} {α : X → X}
    (h : IsLNDIHYBESolution r α) (x y : X) :
    ybeLeft r x (α y) = ybeLeft r (α (α x)) (α y) :=
  congr_fun (h.ybeLeft_comp_hom_eq_sq x) y

/-- In any left non-degenerate involutive HYBE solution $(X, r, \alpha)$, every $\lambda_x$
commutes with $\alpha \circ \alpha$. -/
theorem IsLNDIHYBESolution.ybeLeft_comp_hom_comp_hom {r : X × X → X × X} {α : X → X}
    (h : IsLNDIHYBESolution r α) (x : X) :
    ybeLeft r x ∘ (α ∘ α) = (α ∘ α) ∘ ybeLeft r x := by
  rcases (isLNDIHYBESolution_iff_six_of_bijective α h.1).mp h with ⟨_, c3, _, _, _⟩
  calc ybeLeft r x ∘ (α ∘ α) = (ybeLeft r (α (α x)) ∘ α) ∘ α := by
        rw [← Function.comp_assoc, h.ybeLeft_comp_hom_eq_sq x]
    _ = α ∘ (ybeLeft r (α x) ∘ α) := by rw [← c3 (α x), Function.comp_assoc]
    _ = (α ∘ α) ∘ ybeLeft r x := by rw [← c3 x, ← Function.comp_assoc]

/-- In any left non-degenerate involutive HYBE solution $(X, r, \alpha)$, every $\lambda_x$
commutes with $\alpha^{[2]}$. -/
theorem IsLNDIHYBESolution.ybeLeft_comp_sq_comm {r : X × X → X × X} {α : X → X}
    (h : IsLNDIHYBESolution r α) (x : X) :
    ybeLeft r x ∘ α^[2] = α^[2] ∘ ybeLeft r x :=
  h.ybeLeft_comp_hom_comp_hom x

/-- Five-condition characterization of left non-degenerate involutive HYBE solutions given
bijectivity of all left translations $\lambda_x$. -/
theorem isLNDIHYBESolution_iff_five_of_bijective {r : X × X → X × X} (α : X → X)
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x)) :
    let e : X → Equiv.Perm X := fun x ↦ Equiv.ofBijective (ybeLeft r x) (hbij x)
    IsLNDIHYBESolution r α ↔
      (∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) ∧
      (∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α) ∧
      (∀ x : X, ybeLeft r x ∘ α = α ∘ ybeLeft r (α x)) ∧
      (∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((e y).symm (α x)) ∘ α) := by
  intro e
  constructor
  · intro h
    rcases (isLNDIHYBESolution_iff_six_of_bijective α hbij).mp h with ⟨c2, c3, _, c5, _⟩
    exact ⟨c2, c3, fun x ↦ (h.ybeLeft_comp_hom_eq_sq x).trans (c3 (α x)).symm, c5⟩
  · rintro ⟨d2, d3, d4, d5⟩
    have d3p : ∀ u v : X, α (ybeLeft r u v) = ybeLeft r (α u) (α v) :=
      fun u v ↦ congr_fun (d3 u) v
    have d4p : ∀ u v : X, ybeLeft r u (α v) = α (ybeLeft r (α u) v) :=
      fun u v ↦ congr_fun (d4 u) v
    have hsqR : ∀ u v : X, ybeLeft r (α (α u)) (α v) = ybeLeft r u (α v) :=
      fun u v ↦ (d3p (α u) v).symm.trans (d4p u v).symm
    have c4 : ∀ x y : X, α ∘ ybeLeft r (α x) ∘ ybeLeft r ((e x).symm y) =
        ybeLeft r (α y) ∘ ybeLeft r ((e y).symm x) ∘ α := fun x y ↦ funext fun z ↦ by
      calc α (ybeLeft r (α x) (ybeLeft r ((e x).symm y) z))
          = ybeLeft r (α (α x)) (α (ybeLeft r ((e x).symm y) z)) := d3p (α x) _
        _ = ybeLeft r (α (α x)) (ybeLeft r (α ((e x).symm y)) (α z)) := by rw [d3p ((e x).symm y) z]
        _ = ybeLeft r (α (α x)) (ybeLeft r ((e (α x)).symm (α y)) (α z)) := by
            rw [← symm_hom_apply_of_bijective hbij d3 x y]
        _ = α (ybeLeft r y (ybeLeft r ((e (α y)).symm (α x)) z)) :=
            (congr_fun (d5 y (α x)) z).symm
        _ = α (ybeLeft r y (ybeLeft r (α ((e y).symm x)) z)) := by
            rw [symm_hom_apply_of_bijective hbij d3 y x]
        _ = ybeLeft r (α y) (α (ybeLeft r (α ((e y).symm x)) z)) := d3p y _
        _ = ybeLeft r (α y) (ybeLeft r ((e y).symm x) (α z)) := by rw [← d4p ((e y).symm x) z]
    have c6 : ∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm (α y)) =
        ybeLeft r y ∘ ybeLeft r ((e (α y)).symm (α x)) ∘ α := fun x y ↦ funext fun z ↦ by
      let u := (e (α y)).symm (α x)
      calc α (ybeLeft r x (ybeLeft r ((e (α x)).symm (α y)) z))
          = ybeLeft r (α (α y)) (ybeLeft r u (α z)) := congr_fun (d5 x (α y)) z
        _ = ybeLeft r (α (α y)) (α (ybeLeft r (α u) z)) := by rw [d4p u z]
        _ = ybeLeft r y (α (ybeLeft r (α u) z)) := hsqR y (ybeLeft r (α u) z)
        _ = ybeLeft r y (ybeLeft r u (α z)) := by rw [← d4p u z]
    exact (isLNDIHYBESolution_iff_six_of_bijective α hbij).mpr ⟨d2, d3, c4, d5, c6⟩

/-- Five-condition permutation characterization of left non-degenerate involutive HYBE solutions:
bijectivity of $\lambda_x$, $\rho_y(x) = \lambda_{\lambda_x(y)}^{-1}(x)$,
$\alpha \circ \lambda_x = \lambda_{\alpha(x)} \circ \alpha$,
$\lambda_x \circ \alpha = \alpha \circ \lambda_{\alpha(x)}$, and
$\alpha \circ \lambda_x \circ \lambda_{\lambda_{\alpha(x)}^{-1}(y)} =
\lambda_{\alpha(y)} \circ \lambda_{\lambda_y^{-1}(\alpha(x))} \circ \alpha$. -/
theorem isLNDIHYBESolution_iff_five_perm (r : X × X → X × X) (α : X → X) :
    IsLNDIHYBESolution r α ↔
      ∃ e : X → Equiv.Perm X,
        (∀ x : X, ybeLeft r x = e x) ∧
        (∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) ∧
        (∀ x : X, α ∘ ybeLeft r x = ybeLeft r (α x) ∘ α) ∧
        (∀ x : X, ybeLeft r x ∘ α = α ∘ ybeLeft r (α x)) ∧
        (∀ x y : X, α ∘ ybeLeft r x ∘ ybeLeft r ((e (α x)).symm y) =
          ybeLeft r (α y) ∘ ybeLeft r ((e y).symm (α x)) ∘ α) := by
  constructor
  · exact fun h ↦ ⟨fun x ↦ Equiv.ofBijective (ybeLeft r x) (h.1 x), fun _ ↦ rfl,
      (isLNDIHYBESolution_iff_five_of_bijective α h.1).mp h⟩
  · rintro ⟨e, he, d2, d3, d4, d5⟩
    have hbij : ∀ x : X, Function.Bijective (ybeLeft r x) := fun x ↦ he x ▸ (e x).bijective
    have heq := perm_eq_of_he he hbij
    refine (isLNDIHYBESolution_iff_five_of_bijective α hbij).mpr ?_
    dsimp only; simp only [heq]; exact ⟨d2, d3, d4, d5⟩

/-- Specialization of the five-condition HYBE characterization at $\alpha = \mathrm{id}_X$ given
bijectivity of $\lambda_x$: $(X, r, \mathrm{id}_X)$ is a left non-degenerate involutive HYBE
solution (equivalently, $(X, r)$ is a left non-degenerate involutive YBE solution) if and only if
$r$ is involutive and $\lambda_x \circ \lambda_{\lambda_x^{-1}(y)} =
\lambda_y \circ \lambda_{\lambda_y^{-1}(x)}$ for all $x, y \in X$. -/
theorem isLNDIHYBESolution_id_iff_of_bijective {r : X × X → X × X}
    (hbij : ∀ x : X, Function.Bijective (ybeLeft r x)) :
    let e : X → Equiv.Perm X := fun x ↦ Equiv.ofBijective (ybeLeft r x) (hbij x)
    IsLNDIHYBESolution r id ↔
      Function.Involutive r ∧
      (∀ x y : X, ybeLeft r x ∘ ybeLeft r ((e x).symm y) =
        ybeLeft r y ∘ ybeLeft r ((e y).symm x)) := by
  dsimp only
  have h5 := isLNDIHYBESolution_iff_five_of_bijective (X := X) id hbij
  have hi := involutive_iff_ybeRight_of_bijective hbij
  dsimp only at h5 hi
  rw [h5, ← hi]
  simp only [Function.id_comp, Function.comp_id, id_eq, implies_true, true_and]

/-- Specialization of the five-condition permutation characterization at $\alpha = \mathrm{id}_X$:
$(X, r, \mathrm{id}_X)$ is a left non-degenerate involutive HYBE solution if and only if every
$\lambda_x$ is bijective, $r$ is involutive, and
$\lambda_x \circ \lambda_{\lambda_x^{-1}(y)} = \lambda_y \circ \lambda_{\lambda_y^{-1}(x)}$ for all
$x, y \in X$. -/
theorem isLNDIHYBESolution_id_iff (r : X × X → X × X) :
    IsLNDIHYBESolution r id ↔
      ∃ e : X → Equiv.Perm X,
        (∀ x : X, ybeLeft r x = e x) ∧
        Function.Involutive r ∧
        (∀ x y : X, ybeLeft r x ∘ ybeLeft r ((e x).symm y) =
          ybeLeft r y ∘ ybeLeft r ((e y).symm x)) := by
  constructor
  · exact fun h ↦ ⟨fun x ↦ Equiv.ofBijective (ybeLeft r x) (h.1 x), fun _ ↦ rfl,
      (isLNDIHYBESolution_id_iff_of_bijective h.1).mp h⟩
  · rintro ⟨e, he, hinv, hc⟩
    have hbij : ∀ x : X, Function.Bijective (ybeLeft r x) := fun x ↦ he x ▸ (e x).bijective
    have heq := perm_eq_of_he he hbij
    refine (isLNDIHYBESolution_id_iff_of_bijective hbij).mpr ⟨hinv, ?_⟩
    dsimp only; simp only [heq]; exact hc

/-- Constant-endomorphism characterization given bijectivity of $\lambda_x$: if
$\alpha(u) = \theta$ for all $u \in X$, then $(X, r, \alpha)$ is a left non-degenerate involutive
HYBE solution if and only if $\lambda_x(\theta) = \theta$ and
$\rho_y(x) = \lambda_{\lambda_x(y)}^{-1}(x)$ for all $x, y \in X$. -/
theorem isLNDIHYBESolution_of_const_iff_of_bijective {r : X × X → X × X} {α : X → X} {θ : X}
    (hα : ∀ u : X, α u = θ) (hbij : ∀ x : X, Function.Bijective (ybeLeft r x)) :
    let e : X → Equiv.Perm X := fun x ↦ Equiv.ofBijective (ybeLeft r x) (hbij x)
    IsLNDIHYBESolution r α ↔
      (∀ x : X, ybeLeft r x θ = θ) ∧
      (∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) := by
  dsimp only
  have h5 := isLNDIHYBESolution_iff_five_of_bijective α hbij
  dsimp only at h5
  rw [h5]
  refine ⟨fun ⟨d2, _, d4, _⟩ ↦ ⟨fun x ↦ ?_, d2⟩, fun ⟨hθ, d2⟩ ↦ ⟨d2, ?_, ?_, ?_⟩⟩
  · simpa only [Function.comp_apply, hα] using congr_fun (d4 x) θ
  · exact fun x ↦ funext fun y ↦ by simp only [Function.comp_apply, hα, hθ]
  · exact fun x ↦ funext fun y ↦ by simp only [Function.comp_apply, hα, hθ]
  · exact fun x y ↦ funext fun z ↦ by simp only [Function.comp_apply, hα, hθ]

/-- Constant-endomorphism permutation characterization: if $\alpha(u) = \theta$ for all $u \in X$,
then $(X, r, \alpha)$ is a left non-degenerate involutive HYBE solution if and only if every
$\lambda_x$ is a permutation fixing $\theta$ and $\rho_y(x) = \lambda_{\lambda_x(y)}^{-1}(x)$ for
all $x, y \in X$. -/
theorem isLNDIHYBESolution_of_const_iff {r : X × X → X × X} {α : X → X} {θ : X}
    (hα : ∀ u : X, α u = θ) :
    IsLNDIHYBESolution r α ↔
      ∃ e : X → Equiv.Perm X,
        (∀ x : X, ybeLeft r x = e x) ∧
        (∀ x : X, ybeLeft r x θ = θ) ∧
        (∀ x y : X, ybeRight r y x = (e (ybeLeft r x y)).symm x) := by
  constructor
  · exact fun h ↦ ⟨fun x ↦ Equiv.ofBijective (ybeLeft r x) (h.1 x), fun _ ↦ rfl,
      (isLNDIHYBESolution_of_const_iff_of_bijective hα h.1).mp h⟩
  · rintro ⟨e, he, hθ, hR⟩
    have hbij : ∀ x : X, Function.Bijective (ybeLeft r x) := fun x ↦ he x ▸ (e x).bijective
    have heq := perm_eq_of_he he hbij
    refine (isLNDIHYBESolution_of_const_iff_of_bijective hα hbij).mpr ⟨hθ, ?_⟩
    dsimp only; simp only [heq]; exact hR

end Characterizations

/-! ### Section 2: Nontrivial Positive and Negative Separation Witnesses -/

section SeparationWitnesses

private def fin3WitnessPerm (x : Fin 3) : Equiv.Perm (Fin 3) :=
  if x = 1 then Equiv.swap 1 2 else Equiv.refl (Fin 3)

private def fin3LNDIWitness (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (fin3WitnessPerm p.1 p.2, (fin3WitnessPerm (fin3WitnessPerm p.1 p.2)).symm p.1)

private def fin3ZeroHom : Fin 3 → Fin 3 := fun _ ↦ 0

private lemma isLNDIHYBESolution_fin3LNDIWitness :
    IsLNDIHYBESolution fin3LNDIWitness fin3ZeroHom :=
  (isLNDIHYBESolution_of_const_iff (θ := (0 : Fin 3)) (fun _ ↦ rfl)).mpr
    ⟨fin3WitnessPerm, fun _ ↦ rfl, by decide, fun _ _ ↦ rfl⟩

private lemma not_isYBESolution_fin3LNDIWitness : ¬ IsYBESolution fin3LNDIWitness := by
  rw [isYBESolution_iff_forall]; decide

private lemma not_isNDIHYBESolution_fin3LNDIWitness :
    ¬ IsNDIHYBESolution fin3LNDIWitness fin3ZeroHom := by
  intro h
  have hR2 : Function.Injective (ybeRight fin3LNDIWitness 2) :=
    (((isLeftRightNondegenerate_iff fin3LNDIWitness).mp
      ((isNDIHYBESolution_iff fin3LNDIWitness fin3ZeroHom).mp h).1).2 2).1
  have h12 : (1 : Fin 3) = 2 := hR2 (by decide :
    ybeRight fin3LNDIWitness 2 1 = ybeRight fin3LNDIWitness 2 2)
  revert h12; decide

/-- Positive separation witness on `Fin 3` exhibiting a left non-degenerate involutive HYBE
solution $(Y, r, \alpha)$ with $r \neq \mathrm{swap}$, $\alpha \neq \mathrm{id}$, and
$\neg\,\mathrm{YBE}(r)$. -/
theorem exists_nontrivial_isLNDIHYBESolution_nonSwap_nonId :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ r ≠ Prod.swap ∧ α ≠ id ∧
        IsLNDIHYBESolution r α ∧ ¬ IsYBESolution r := by
  refine ⟨Fin 3, fin3LNDIWitness, fin3ZeroHom, inferInstance, fun h ↦ ?_, fun h ↦ ?_,
    isLNDIHYBESolution_fin3LNDIWitness, not_isYBESolution_fin3LNDIWitness⟩
  · have h11 := congr_fun h (1, 1); revert h11; decide
  · have h1 := congr_fun h 1; revert h1; decide

/-- Negative separation witness on `Bool` exhibiting an involutive HYBE solution $(Y, r, \alpha)$
on a nontrivial carrier that fails `IsLNDIHYBESolution`. -/
theorem exists_nontrivial_not_isLNDIHYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ Function.Involutive r ∧ IsHYBESolution r α ∧
        ¬ IsLNDIHYBESolution r α :=
  ⟨Bool, id, id, inferInstance, involutive_id_prod, (isHYBESolution_id_left_iff id).mpr rfl,
   fun h ↦ not_forall_bijective_ybeLeft_id h.1⟩

/-- Separation witness on a finite nontrivial carrier (`Fin 3`) exhibiting a left non-degenerate
involutive HYBE solution that is not right non-degenerate, failing `IsNDIHYBESolution` in contrast
to Rump's theorem for finite classical Yang--Baxter solutions. -/
theorem exists_nontrivial_isLNDIHYBESolution_and_not_isNDIHYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ Finite Y ∧ IsLNDIHYBESolution r α ∧ ¬ IsNDIHYBESolution r α :=
  ⟨Fin 3, fin3LNDIWitness, fin3ZeroHom, inferInstance, inferInstance,
   isLNDIHYBESolution_fin3LNDIWitness, not_isNDIHYBESolution_fin3LNDIWitness⟩

/-- Positive witness on `Fin 3` for `IsNDIHYBESolution` with $r \neq \mathrm{swap}$ and
$\alpha \neq \mathrm{id}$. -/
theorem exists_nontrivial_isNDIHYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ r ≠ Prod.swap ∧ α ≠ id ∧ IsNDIHYBESolution r α := by
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨Fin 3, permQuad e e.symm, fin3ZeroHom, inferInstance, fun h ↦ ?_, fun h ↦ ?_,
    (isNDIHYBESolution_permQuad_perm_iff e e.symm fin3ZeroHom).mpr ⟨e, rfl, rfl, by decide⟩⟩
  · have h11 := congr_fun h (1, 1); revert h11; decide
  · have h1 := congr_fun h 1; revert h1; decide

/-- Negative witness on a nontrivial carrier for `IsNDIHYBESolution`. -/
theorem exists_nontrivial_not_isNDIHYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ ¬ IsNDIHYBESolution r α := by
  obtain ⟨Y, r, α, hY, _, _, hnot⟩ :=
    exists_nontrivial_isLNDIHYBESolution_and_not_isNDIHYBESolution
  exact ⟨Y, r, α, hY, hnot⟩

end SeparationWitnesses

end Papers.arxiv_2212_00274
