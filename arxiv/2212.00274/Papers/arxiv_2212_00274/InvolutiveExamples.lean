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

public import Papers.arxiv_2212_00274.Preliminaries

/-!
# Involutive HYBE Solutions: Invariance, Swap-Conjugation, and Examples

This module formalizes isomorphism invariance and swap-conjugation symmetry
$r \mapsto \tau \circ r \circ \tau$ for left non-degenerate and two-sided non-degenerate involutive
set-theoretic solutions of the Hom-Yang--Baxter equation (HYBE), together with concrete families of
solutions (identity, $(\alpha \times \alpha) \circ r$, coordinate swap, and permutation solutions
$(x, y) \mapsto (f(y), g(x))$), sharpness witnesses, and compiling counterexamples and sharp repairs
for two subtle claims in Section 3.

## Main declarations

- `IsNDIHYBESolution.isLNDIHYBESolution`, `HomQuadraticEquiv.isLNDIHYBESolution_iff`,
  `HomQuadraticEquiv.isNDIHYBESolution_iff`: implication between two-sided and left non-degenerate
  involutive HYBE solutions and invariance across `HomQuadraticEquiv`.
- `ybeLeft_swapConj`, `ybeRight_swapConj`, `swapConj_swapConj`, `isHomQuadratic_swapConj_iff`,
  `isHYBESolution_swapConj_iff`, `involutive_swapConj_iff`,
  `isLeftRightNondegenerate_swapConj_iff`, `isNDIHYBESolution_swapConj_iff`: swap-conjugation
  symmetry $\tau \circ r \circ \tau$.
- `involutive_id_prod`, `forall_bijective_ybeLeft_id_iff_subsingleton`,
  `forall_bijective_ybeRight_id_iff_subsingleton`, `not_forall_bijective_ybeLeft_id`,
  `not_forall_bijective_ybeRight_id`, `ex35_fin1_counterexample`, `IsHomQuadratic.prodMap_comp`,
  `IsHomQuadratic.isHYBESolution_prodMap_comp`,
  `IsHomQuadratic.isYBESolution_of_isHYBESolution_prodMap_comp`,
  `IsHomQuadratic.isHYBESolution_prodMap_comp_iff`,
  `exists_isHomQuadratic_isHYBESolution_prodMap_comp_not_isYBESolution`, `isNDIHYBESolution_swap`,
  `isLNDIHYBESolution_swap`: identity, twisted $(\alpha \times \alpha) \circ r$, and swap HYBE
  solutions with sharpness witnesses.
- `ybeLeft_permQuad`, `ybeRight_permQuad`, `isHYBESolution_permQuad_iff`,
  `ex38_fin4_counterexample`, `isHYBESolution_permQuad_iff_comm`,
  `isLNDIHYBESolution_permQuad_iff`, `isLNDIHYBESolution_permQuad_perm_iff`,
  `isNDIHYBESolution_permQuad_perm_iff`: permutation solutions $(x, y) \mapsto (f(y), g(x))$ and
  `Fin 4` counterexample.

## Source correspondence

References `20221201.tex` (`arXiv:2212.00274v1`):
- Section 2, line 186 and Section 4, lines 880--881 ($\tau r \tau$):
  `IsNDIHYBESolution.isLNDIHYBESolution`, `HomQuadraticEquiv.isLNDIHYBESolution_iff`,
  `HomQuadraticEquiv.isNDIHYBESolution_iff`, `isNDIHYBESolution_swapConj_iff`.
- Section 3, Examples 3.5--3.7 (lines 404--420):
  `involutive_id_prod`, `forall_bijective_ybeLeft_id_iff_subsingleton`,
  `forall_bijective_ybeRight_id_iff_subsingleton`, `not_forall_bijective_ybeLeft_id`,
  `not_forall_bijective_ybeRight_id`, `ex35_fin1_counterexample`,
  `IsHomQuadratic.isHYBESolution_prodMap_comp`,
  `IsHomQuadratic.isYBESolution_of_isHYBESolution_prodMap_comp`,
  `IsHomQuadratic.isHYBESolution_prodMap_comp_iff`,
  `exists_isHomQuadratic_isHYBESolution_prodMap_comp_not_isYBESolution`,
  `isNDIHYBESolution_swap`, `isLNDIHYBESolution_swap`.
- Section 3, Example 3.8 `\label{exPermutation}` (lines 422--425):
  `ybeLeft_permQuad`, `ybeRight_permQuad`, `isHYBESolution_permQuad_iff`,
  `ex38_fin4_counterexample`, `isHYBESolution_permQuad_iff_comm`,
  `isLNDIHYBESolution_permQuad_iff`, `isLNDIHYBESolution_permQuad_perm_iff`,
  `isNDIHYBESolution_permQuad_perm_iff`.

## Formalization notes

1. **Section 3, Example 3.5 (`20221201.tex:404-408`)**: The unguarded claim that
   $(X, \mathrm{id}_{X \times X}, \alpha)$ with $\alpha^2 = \alpha$ is "neither left nor right
   non-degenerate" does not hold on nonempty singleton sets such as $X = \mathrm{Fin}\,1$,
   $\alpha = \mathrm{id}$ (`ex35_fin1_counterexample`). Bijectivity of all $\lambda_x$ (or all
   $\rho_y$) is equivalent to `Subsingleton X`, so non-degeneracy fails iff `[Nontrivial X]`
   (`not_forall_bijective_ybeLeft_id`, `not_forall_bijective_ybeRight_id`).
2. **Section 3, Example 3.8 `\label{exPermutation}` (`20221201.tex:422-425`)**: The forward
   direction of "$r(x, y) = (f(y), g(x))$ is a solution to HYBE iff $\alpha, f, g$ commute" does
   not hold on $X = \mathrm{Fin}\,4$ with $f = (1\;2)$, $g = (2\;3)$, $\alpha \equiv 0$, where HYBE
   holds yet $f \circ g \neq g \circ f$ (`ex38_fin4_counterexample`). The exact unconditional
   criterion is $\alpha \circ f = f \circ \alpha$, $\alpha \circ g = g \circ \alpha$, and
   $\alpha \circ f \circ g = \alpha \circ g \circ f$ (`isHYBESolution_permQuad_iff`), reducing to
   pairwise commutation under `Function.Injective α ∨ Function.Surjective α`
   (`isHYBESolution_permQuad_iff_comm`).
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter

/-! ### Section 1: Invariance and Swap-Conjugation Symmetry -/

section PredicatesAndSwapConj
variable {X X' : Type*}

/-- Every two-sided non-degenerate involutive HYBE solution is left non-degenerate. -/
theorem IsNDIHYBESolution.isLNDIHYBESolution {r : X × X → X × X} {α : X → X}
    (h : IsNDIHYBESolution r α) : IsLNDIHYBESolution r α := by
  rcases (isNDIHYBESolution_iff r α).mp h with ⟨hnd, hinv, hhybe⟩
  exact ⟨((isLeftRightNondegenerate_iff r).mp hnd).1, hinv, hhybe⟩

namespace HomQuadraticEquiv
variable {r : X × X → X × X} {α : X → X} {r' : X' × X' → X' × X'} {α' : X' → X'}

private theorem bijective_ybeLeft_mp (e : HomQuadraticEquiv r α r' α')
    (h : ∀ x : X, Function.Bijective (ybeLeft r x)) (x' : X') :
    Function.Bijective (ybeLeft r' x') := by
  have hc : ybeLeft r' x' = e ∘ ybeLeft r (symm e x') ∘ symm e := funext fun y' ↦ by
    simpa only [ybeLeft_apply, Function.comp_apply, apply_symm_apply] using
      congr_arg Prod.fst (e.map_pair (symm e x') (symm e y'))
  rw [hc]
  exact (EquivLike.bijective e).comp ((h (symm e x')).comp (EquivLike.bijective (symm e)))

/-- Invariance of `IsLNDIHYBESolution` across `HomQuadraticEquiv`. -/
theorem isLNDIHYBESolution_iff (e : HomQuadraticEquiv r α r' α') :
    IsLNDIHYBESolution r α ↔ IsLNDIHYBESolution r' α' :=
  ⟨fun ⟨hb, hi, hh⟩ ↦ ⟨e.bijective_ybeLeft_mp hb, e.toSolEquiv.involutive_iff.mp hi,
    e.isHYBESolution_iff.mp hh⟩,
   fun ⟨hb, hi, hh⟩ ↦ ⟨e.symm.bijective_ybeLeft_mp hb, e.toSolEquiv.involutive_iff.mpr hi,
    e.isHYBESolution_iff.mpr hh⟩⟩

/-- Invariance of `IsNDIHYBESolution` across `HomQuadraticEquiv`. -/
theorem isNDIHYBESolution_iff (e : HomQuadraticEquiv r α r' α') :
    IsNDIHYBESolution r α ↔ IsNDIHYBESolution r' α' := by
  simp only [Papers.arxiv_2212_00274.isNDIHYBESolution_iff,
    e.toSolEquiv.isLeftRightNondegenerate_iff, e.toSolEquiv.involutive_iff, e.isHYBESolution_iff]

end HomQuadraticEquiv

/-- Left component maps of `swapConj r` equal the right component maps of $r$. -/
theorem ybeLeft_swapConj (r : X × X → X × X) (x : X) :
    ybeLeft (swapConj r) x = ybeRight r x := rfl

/-- Right component maps of `swapConj r` equal the left component maps of $r$. -/
theorem ybeRight_swapConj (r : X × X → X × X) (y : X) :
    ybeRight (swapConj r) y = ybeLeft r y := rfl

/-- Swap-conjugation is an involution on maps $X \times X \to X \times X$. -/
@[simp, grind =] theorem swapConj_swapConj (r : X × X → X × X) : swapConj (swapConj r) = r :=
  funext fun ⟨x, y⟩ ↦ by simp only [swapConj_apply, Prod.swap_swap]

/-- Swap-conjugation preserves `IsHomQuadratic`. -/
theorem isHomQuadratic_swapConj_iff (r : X × X → X × X) (α : X → X) :
    IsHomQuadratic (swapConj r) α ↔ IsHomQuadratic r α := by
  simp only [isHomQuadratic_iff_ybeLeft_ybeRight, ybeLeft_swapConj, ybeRight_swapConj]
  exact and_comm

private def revTriple (t : X × X × X) : X × X × X := (t.2.2, t.2.1, t.1)
private lemma revTriple_revTriple (t : X × X × X) : revTriple (revTriple t) = t := rfl
private lemma homMap12_swapConj (r : X × X → X × X) (α : X → X) (t : X × X × X) :
    homMap12 (swapConj r) α t = revTriple (homMap23 α r (revTriple t)) := by
  rcases t with ⟨_, _, _⟩; rfl
private lemma homMap23_swapConj (r : X × X → X × X) (α : X → X) (t : X × X × X) :
    homMap23 α (swapConj r) t = revTriple (homMap12 r α (revTriple t)) := by
  rcases t with ⟨_, _, _⟩; rfl

private theorem isHYBESolution_swapConj_of (r : X × X → X × X) (α : X → X)
    (h : IsHYBESolution r α) : IsHYBESolution (swapConj r) α := by
  rcases (isHYBESolution_iff r α).mp h with ⟨hq, hb⟩
  refine (isHYBESolution_iff (swapConj r) α).mpr
    ⟨(isHomQuadratic_swapConj_iff r α).mpr hq, funext fun t ↦ ?_⟩
  simp only [Function.comp_apply, homMap12_swapConj, homMap23_swapConj, revTriple_revTriple]
  exact congr_arg revTriple (congr_fun hb.symm (revTriple t))

/-- Swap-conjugation preserves `IsHYBESolution`, via conjugation on $X \times X \times X$
by $(x, y, z) \mapsto (z, y, x)$. -/
theorem isHYBESolution_swapConj_iff (r : X × X → X × X) (α : X → X) :
    IsHYBESolution (swapConj r) α ↔ IsHYBESolution r α :=
  ⟨fun h ↦ swapConj_swapConj r ▸ isHYBESolution_swapConj_of (swapConj r) α h,
   isHYBESolution_swapConj_of r α⟩

/-- Swap-conjugation preserves involutivity. -/
theorem involutive_swapConj_iff (r : X × X → X × X) :
    Function.Involutive (swapConj r) ↔ Function.Involutive r := by
  have haux : ∀ s : X × X → X × X, Function.Involutive s → Function.Involutive (swapConj s) :=
    fun s hs p ↦ by simp only [swapConj_def, Function.comp_apply, Prod.swap_swap, hs p.swap]
  exact ⟨fun h ↦ swapConj_swapConj r ▸ haux (swapConj r) h, haux r⟩

/-- Swap-conjugation preserves two-sided non-degeneracy. -/
theorem isLeftRightNondegenerate_swapConj_iff (r : X × X → X × X) :
    IsLeftRightNondegenerate (swapConj r) ↔ IsLeftRightNondegenerate r := by
  simp only [isLeftRightNondegenerate_iff, ybeLeft_swapConj, ybeRight_swapConj]; exact and_comm

/-- Swap-conjugation preserves two-sided non-degenerate involutive HYBE solutions. -/
theorem isNDIHYBESolution_swapConj_iff (r : X × X → X × X) (α : X → X) :
    IsNDIHYBESolution (swapConj r) α ↔ IsNDIHYBESolution r α := by
  simp only [isNDIHYBESolution_iff, isLeftRightNondegenerate_swapConj_iff, involutive_swapConj_iff,
    isHYBESolution_swapConj_iff]

end PredicatesAndSwapConj

/-! ### Section 2: Concrete Solution Families, Counterexamples, and Sharp Repairs -/

section ExamplesAndRepairs
variable {X : Type*}

/-- The identity map on $X \times X$ is involutive. -/
theorem involutive_id_prod : Function.Involutive (id : X × X → X × X) := fun _ ↦ rfl

/-- All left component maps of $\mathrm{id}_{X \times X}$ are bijective iff `Subsingleton X`. -/
theorem forall_bijective_ybeLeft_id_iff_subsingleton :
    (∀ x : X, Function.Bijective (ybeLeft (id : X × X → X × X) x)) ↔ Subsingleton X :=
  ⟨fun h ↦ ⟨fun a b ↦ (h a).1 (rfl : ybeLeft (id : X × X → X × X) a a = ybeLeft id a b)⟩,
   fun _ x ↦ ⟨fun a b _ ↦ Subsingleton.elim a b, fun y ↦ ⟨y, Subsingleton.elim x y⟩⟩⟩

/-- All right component maps of $\mathrm{id}_{X \times X}$ are bijective iff `Subsingleton X`. -/
theorem forall_bijective_ybeRight_id_iff_subsingleton :
    (∀ y : X, Function.Bijective (ybeRight (id : X × X → X × X) y)) ↔ Subsingleton X :=
  ⟨fun h ↦ ⟨fun a b ↦ (h a).1 (rfl : ybeRight (id : X × X → X × X) a a = ybeRight id a b)⟩,
   fun _ y ↦ ⟨fun a b _ ↦ Subsingleton.elim a b, fun x ↦ ⟨x, Subsingleton.elim y x⟩⟩⟩

/-- On any nontrivial type $X$, $\mathrm{id}_{X \times X}$ is not left non-degenerate. -/
theorem not_forall_bijective_ybeLeft_id [Nontrivial X] :
    ¬ ∀ x : X, Function.Bijective (ybeLeft (id : X × X → X × X) x) := by
  rw [forall_bijective_ybeLeft_id_iff_subsingleton]; exact not_subsingleton X

/-- On any nontrivial type $X$, $\mathrm{id}_{X \times X}$ is not right non-degenerate. -/
theorem not_forall_bijective_ybeRight_id [Nontrivial X] :
    ¬ ∀ y : X, Function.Bijective (ybeRight (id : X × X → X × X) y) := by
  rw [forall_bijective_ybeRight_id_iff_subsingleton]; exact not_subsingleton X

/-- Counterexample on the nonempty singleton set `Fin 1` showing that
$(\mathrm{Fin}\,1, \mathrm{id}, \mathrm{id})$ is an involutive HYBE solution that is simultaneously
left and right non-degenerate, refuting the unguarded claim without `[Nontrivial X]`. -/
theorem ex35_fin1_counterexample :
    Nonempty (Fin 1) ∧ IsHYBESolution (id : Fin 1 × Fin 1 → Fin 1 × Fin 1) id ∧
      Function.Involutive (id : Fin 1 × Fin 1 → Fin 1 × Fin 1) ∧
      (∀ x : Fin 1, Function.Bijective (ybeLeft (id : Fin 1 × Fin 1 → Fin 1 × Fin 1) x)) ∧
      (∀ y : Fin 1, Function.Bijective (ybeRight (id : Fin 1 × Fin 1 → Fin 1 × Fin 1) y)) :=
  ⟨inferInstance, (isHYBESolution_id_left_iff id).mpr rfl, involutive_id_prod,
   forall_bijective_ybeLeft_id_iff_subsingleton.mpr inferInstance,
   forall_bijective_ybeRight_id_iff_subsingleton.mpr inferInstance⟩

private def mapTriple (α : X → X) (t : X × X × X) : X × X × X := (α t.1, α t.2.1, α t.2.2)
private lemma homMap12_prodMap_comp (r : X × X → X × X) (α : X → X) (t : X × X × X) :
    homMap12 (Prod.map α α ∘ r) α t = mapTriple α (map12 r t) := by rcases t with ⟨_, _, _⟩; rfl
private lemma homMap23_prodMap_comp (r : X × X → X × X) (α : X → X) (t : X × X × X) :
    homMap23 α (Prod.map α α ∘ r) t = mapTriple α (map23 r t) := by rcases t with ⟨_, _, _⟩; rfl
private lemma map12_mapTriple {r : X × X → X × X} {α : X → X} (hα : IsHomQuadratic r α)
    (t : X × X × X) : map12 r (mapTriple α t) = mapTriple α (map12 r t) := by
  rcases t with ⟨x, y, z⟩
  simp only [mapTriple, map12_apply, (isHomQuadratic_iff_forall r α).mp hα x y]
private lemma map23_mapTriple {r : X × X → X × X} {α : X → X} (hα : IsHomQuadratic r α)
    (t : X × X × X) : map23 r (mapTriple α t) = mapTriple α (map23 r t) := by
  rcases t with ⟨x, y, z⟩
  simp only [mapTriple, map23_apply, (isHomQuadratic_iff_forall r α).mp hα y z]

/-- If $(X, r, \alpha)$ is Hom-quadratic, then $(X, (\alpha \times \alpha) \circ r, \alpha)$ is
also Hom-quadratic. -/
theorem IsHomQuadratic.prodMap_comp {r : X × X → X × X} {α : X → X} (hα : IsHomQuadratic r α) :
    IsHomQuadratic (Prod.map α α ∘ r) α := by
  rw [isHomQuadratic_iff_forall] at hα ⊢; intro x y; rw [Function.comp_apply, hα x y]; rfl

/-- If $(X, r, \alpha)$ is a Hom-quadratic set and $r$ is a Yang--Baxter solution, then
$((\alpha \times \alpha) \circ r, \alpha)$ is a set-theoretic HYBE solution. -/
theorem IsHomQuadratic.isHYBESolution_prodMap_comp {r : X × X → X × X} {α : X → X}
    (hα : IsHomQuadratic r α) (hr : IsYBESolution r) :
    IsHYBESolution (Prod.map α α ∘ r) α := by
  refine (isHYBESolution_iff _ α).mpr ⟨hα.prodMap_comp, funext fun t ↦ ?_⟩
  simp only [Function.comp_apply, homMap12_prodMap_comp, homMap23_prodMap_comp,
    map12_mapTriple hα, map23_mapTriple hα]
  exact congr_arg (fun s ↦ mapTriple α (mapTriple α (mapTriple α s)))
    ((congr_fun ((isYBESolution_iff r).mp hr) t).symm)

/-- Converse for $(\alpha \times \alpha) \circ r$: if $(X, r, \alpha)$ is Hom-quadratic, $\alpha$ is
injective or surjective, and $((\alpha \times \alpha) \circ r, \alpha)$ is a set-theoretic HYBE
solution, then $r$ is a set-theoretic Yang--Baxter solution. -/
theorem IsHomQuadratic.isYBESolution_of_isHYBESolution_prodMap_comp {r : X × X → X × X}
    {α : X → X} (hα : IsHomQuadratic r α) (h : Function.Injective α ∨ Function.Surjective α)
    (hr : IsHYBESolution (Prod.map α α ∘ r) α) : IsYBESolution r := by
  have hbr := ((isHYBESolution_iff _ α).mp hr).2
  rcases h with hinj | hsurj
  · have h3 : Function.Injective (mapTriple α) := fun ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ heq ↦ by
      rcases Prod.mk.inj heq with ⟨hx, hyz⟩; rcases Prod.mk.inj hyz with ⟨hy, hz⟩
      exact Prod.ext (hinj hx) (Prod.ext (hinj hy) (hinj hz))
    refine (isYBESolution_iff r).mpr (funext fun t ↦ ?_)
    have ht := congr_fun hbr t
    simp only [Function.comp_apply, homMap12_prodMap_comp, homMap23_prodMap_comp,
      map12_mapTriple hα, map23_mapTriple hα] at ht
    exact (h3 (h3 (h3 ht))).symm
  · have h3 : Function.Surjective (mapTriple α) := fun ⟨x, y, z⟩ ↦ by
      obtain ⟨x₀, rfl⟩ := hsurj x; obtain ⟨y₀, rfl⟩ := hsurj y; obtain ⟨z₀, rfl⟩ := hsurj z
      exact ⟨(x₀, y₀, z₀), rfl⟩
    refine (isYBESolution_iff r).mpr (funext fun t ↦ ?_)
    obtain ⟨t₁, rfl⟩ := h3 t; obtain ⟨t₂, rfl⟩ := h3 t₁; obtain ⟨t₀, rfl⟩ := h3 t₂
    have ht := congr_fun hbr t₀
    simp only [Function.comp_apply, homMap12_prodMap_comp, homMap23_prodMap_comp,
      map12_mapTriple hα, map23_mapTriple hα] at ht ⊢
    exact ht.symm

/-- For a Hom-quadratic set $(X, r, \alpha)$ with $\alpha$ injective or surjective,
$((\alpha \times \alpha) \circ r, \alpha)$ satisfies HYBE iff $r$ satisfies YBE. -/
theorem IsHomQuadratic.isHYBESolution_prodMap_comp_iff {r : X × X → X × X} {α : X → X}
    (hα : IsHomQuadratic r α) (h : Function.Injective α ∨ Function.Surjective α) :
    IsHYBESolution (Prod.map α α ∘ r) α ↔ IsYBESolution r :=
  ⟨hα.isYBESolution_of_isHYBESolution_prodMap_comp h, hα.isHYBESolution_prodMap_comp⟩

/-- Sharpness witness on `Fin 3` demonstrating that without injectivity or surjectivity of $\alpha$,
$((\alpha \times \alpha) \circ r, \alpha)$ can satisfy `IsHYBESolution` on a Hom-quadratic set
$(Y, r, \alpha)$ even when $r$ fails `YangBaxter.IsYBESolution`. -/
theorem exists_isHomQuadratic_isHYBESolution_prodMap_comp_not_isYBESolution :
    ∃ (Y : Type) (r : Y × Y → Y × Y) (α : Y → Y),
      Nontrivial Y ∧ IsHomQuadratic r α ∧
        IsHYBESolution (Prod.map α α ∘ r) α ∧ ¬ IsYBESolution r := by
  let r : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p ↦ if p.1 = 1 ∧ p.2 = 1 then (1, 0) else (0, 0)
  let α : Fin 3 → Fin 3 := fun _ ↦ 0
  refine ⟨Fin 3, r, α, inferInstance, ?_, ?_, ?_⟩
  · rw [isHomQuadratic_iff_forall]; decide
  · rw [isHYBESolution_iff_forall]; exact ⟨by decide, by decide⟩
  · rw [isYBESolution_iff_forall]; decide

/-- For any map $\alpha : X \to X$, the coordinate twist `Prod.swap` forms a two-sided
non-degenerate involutive HYBE solution $(X, \mathrm{swap}, \alpha)$. -/
theorem isNDIHYBESolution_swap (α : X → X) :
    IsNDIHYBESolution (Prod.swap : X × X → X × X) α :=
  ⟨(isLeftRightNondegenerate_iff Prod.swap).mpr
    ⟨fun x ↦ by rw [ybeLeft_swap x]; exact Function.bijective_id,
     fun y ↦ by rw [ybeRight_swap y]; exact Function.bijective_id⟩,
   Prod.swap_swap, isHYBESolution_swap α⟩

/-- For any map $\alpha : X \to X$, the coordinate twist `Prod.swap` forms a left non-degenerate
involutive HYBE solution $(X, \mathrm{swap}, \alpha)$. -/
theorem isLNDIHYBESolution_swap (α : X → X) :
    IsLNDIHYBESolution (Prod.swap : X × X → X × X) α :=
  (isNDIHYBESolution_swap α).isLNDIHYBESolution

/-- Left component maps of `permQuad f g` are constantly `f`. -/
@[simp, grind =] lemma ybeLeft_permQuad (f g : X → X) (x : X) : ybeLeft (permQuad f g) x = f := rfl

/-- Right component maps of `permQuad f g` are constantly `g`. -/
@[simp, grind =] lemma ybeRight_permQuad (f g : X → X) (y : X) :
    ybeRight (permQuad f g) y = g := rfl

/-- Exact unconditional characterization of when $r(x, y) = (f(y), g(x))$ forms a set-theoretic HYBE
solution with $\alpha : X \to X$: $\alpha$ commutes with $f$ and $g$, and
$\alpha \circ f \circ g = \alpha \circ g \circ f$. -/
theorem isHYBESolution_permQuad_iff (f g α : X → X) :
    IsHYBESolution (permQuad f g) α ↔
      α ∘ f = f ∘ α ∧ α ∘ g = g ∘ α ∧ α ∘ f ∘ g = α ∘ g ∘ f := by
  rw [isHYBESolution_iff_forall]
  constructor
  · rintro ⟨hq, hb⟩
    have hf : ∀ y : X, α (f y) = f (α y) := fun y ↦ (congr_arg Prod.fst (hq y y)).symm
    have hg : ∀ x : X, α (g x) = g (α x) := fun x ↦ (congr_arg Prod.snd (hq x x)).symm
    refine ⟨funext hf, funext hg, funext fun y ↦ ?_⟩
    have hy := congr_arg (fun t ↦ t.2.1) (hb y y y)
    simp only [homMap23_apply, homMap12_apply, permQuad_apply] at hy
    exact (hf (g y)).trans (hy.trans (hg (f y)).symm)
  · rintro ⟨hf, hg, hfg⟩
    have hfp : ∀ u : X, f (α u) = α (f u) := fun u ↦ (congr_fun hf u).symm
    have hgp : ∀ u : X, g (α u) = α (g u) := fun u ↦ (congr_fun hg u).symm
    refine ⟨fun x y ↦ Prod.ext (hfp y) (hgp x), fun x y z ↦ ?_⟩
    simp only [homMap23_apply, homMap12_apply, permQuad_apply, hfp, hgp]
    exact Prod.ext rfl (Prod.ext (congr_fun hfg y) rfl)

/-- Compiling counterexample on `Fin 4` refuting the forward implication of pairwise commutation of
$\alpha, f, g$ for permutation HYBE solutions: $f = (1\;2)$, $g = (2\;3)$, and $\alpha \equiv 0$
yield a valid HYBE solution with $\alpha \circ f = f \circ \alpha$ and
$\alpha \circ g = g \circ \alpha$, yet $f \circ g \neq g \circ f$. -/
theorem ex38_fin4_counterexample :
    let f : Fin 4 → Fin 4 := Equiv.swap (1 : Fin 4) 2
    let g : Fin 4 → Fin 4 := Equiv.swap (2 : Fin 4) 3
    let α : Fin 4 → Fin 4 := fun _ ↦ 0
    Nonempty (Fin 4) ∧ IsHYBESolution (permQuad f g) α ∧
      α ∘ f = f ∘ α ∧ α ∘ g = g ∘ α ∧ f ∘ g ≠ g ∘ f := by
  dsimp only
  refine ⟨inferInstance, (isHYBESolution_permQuad_iff _ _ _).mpr ⟨by decide, by decide, by decide⟩,
    by decide, by decide, fun h ↦ ?_⟩
  have h1 := congr_fun h 1; revert h1; decide

/-- When $\alpha : X \to X$ is injective or surjective, $r(x, y) = (f(y), g(x))$ forms a
set-theoretic HYBE solution with $\alpha$ if and only if $\alpha, f, g$ pairwise commute. -/
theorem isHYBESolution_permQuad_iff_comm {f g α : X → X}
    (hα : Function.Injective α ∨ Function.Surjective α) :
    IsHYBESolution (permQuad f g) α ↔ α ∘ f = f ∘ α ∧ α ∘ g = g ∘ α ∧ f ∘ g = g ∘ f := by
  rw [isHYBESolution_permQuad_iff]
  refine ⟨fun ⟨hf, hg, hfg⟩ ↦ ⟨hf, hg, ?_⟩,
    fun ⟨hf, hg, hfg⟩ ↦ ⟨hf, hg, congr_arg (α ∘ ·) hfg⟩⟩
  rcases hα with hinj | hsurj
  · exact funext fun x ↦ hinj (congr_fun hfg x)
  · refine funext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj y
    calc f (g (α x)) = f (α (g x)) := congr_arg f (congr_fun hg x).symm
      _ = α (f (g x)) := (congr_fun hf (g x)).symm
      _ = α (g (f x)) := congr_fun hfg x
      _ = g (α (f x)) := congr_fun hg (f x)
      _ = g (f (α x)) := congr_arg g (congr_fun hf x)

/-- Unconditional characterization of left non-degenerate involutive HYBE solutions of the form
$r(x, y) = (f(y), g(x))$: $\alpha$ commutes with $f$, $f$ is bijective, and $g$ is the two-sided
inverse of $f$. -/
theorem isLNDIHYBESolution_permQuad_iff (f g α : X → X) :
    IsLNDIHYBESolution (permQuad f g) α ↔
      α ∘ f = f ∘ α ∧ Function.Bijective f ∧ (∀ x : X, f (g x) = x ∧ g (f x) = x) := by
  rw [isLNDIHYBESolution_iff, isHYBESolution_permQuad_iff]
  constructor
  · rintro ⟨hbij, hinv, hf, _, _⟩
    have hbf : Function.Bijective f := by
      by_cases hX : Nonempty X
      · obtain ⟨x₀⟩ := hX; simpa only [ybeLeft_permQuad] using hbij x₀
      · have hE : IsEmpty X := not_nonempty_iff.mp hX
        exact ⟨fun x ↦ isEmptyElim x, fun y ↦ isEmptyElim y⟩
    exact ⟨hf, hbf, fun x ↦ Prod.mk.inj (hinv (x, x))⟩
  · rintro ⟨hf, hbf, hfg⟩
    have hg : α ∘ g = g ∘ α := funext fun x ↦ hbf.1 <|
      (congr_fun hf (g x)).symm.trans ((congr_arg α (hfg x).1).trans (hfg (α x)).1.symm)
    have hcomm : α ∘ f ∘ g = α ∘ g ∘ f :=
      funext fun x ↦ congr_arg α ((hfg x).1.trans (hfg x).2.symm)
    exact ⟨fun x ↦ by simpa only [ybeLeft_permQuad] using hbf,
      fun ⟨x, y⟩ ↦ Prod.ext (hfg x).1 (hfg y).2, hf, hg, hcomm⟩

/-- Permutation-group formulation of left non-degenerate involutive HYBE solutions of the form
$r(x, y) = (f(y), g(x))$: there exists $e \in \mathrm{Sym}(X)$ commuting with $\alpha$ such that
$f = e$ and $g = e^{-1}$. -/
theorem isLNDIHYBESolution_permQuad_perm_iff (f g α : X → X) :
    IsLNDIHYBESolution (permQuad f g) α ↔
      ∃ e : Equiv.Perm X, (f : X → X) = e ∧ (g : X → X) = e.symm ∧ α ∘ e = e ∘ α := by
  rw [isLNDIHYBESolution_permQuad_iff]
  exact ⟨fun ⟨hf, _, hfg⟩ ↦ ⟨⟨f, g, fun x ↦ (hfg x).2, fun x ↦ (hfg x).1⟩, rfl, rfl, hf⟩,
    fun ⟨e, hfe, hge, he⟩ ↦ hfe ▸ hge ▸
      ⟨he, e.bijective, fun x ↦ ⟨e.apply_symm_apply x, e.symm_apply_apply x⟩⟩⟩

/-- Every left non-degenerate involutive permutation HYBE solution $r(x, y) = (f(y), g(x))$ is
automatically two-sided non-degenerate. -/
theorem isNDIHYBESolution_permQuad_perm_iff (f g α : X → X) :
    IsNDIHYBESolution (permQuad f g) α ↔
      ∃ e : Equiv.Perm X, (f : X → X) = e ∧ (g : X → X) = e.symm ∧ α ∘ e = e ∘ α := by
  refine ⟨fun h ↦ (isLNDIHYBESolution_permQuad_perm_iff f g α).mp h.isLNDIHYBESolution, ?_⟩
  rintro ⟨e, rfl, rfl, he⟩
  have hlndi := (isLNDIHYBESolution_permQuad_perm_iff e e.symm α).mpr ⟨e, rfl, rfl, he⟩
  rcases (isLNDIHYBESolution_iff (permQuad e e.symm) α).mp hlndi with ⟨hL, hinv, hhybe⟩
  exact ⟨(isLeftRightNondegenerate_iff _).mpr
    ⟨hL, fun y ↦ by simpa only [ybeRight_permQuad] using e.symm.bijective⟩, hinv, hhybe⟩

end ExamplesAndRepairs

end Papers.arxiv_2212_00274
