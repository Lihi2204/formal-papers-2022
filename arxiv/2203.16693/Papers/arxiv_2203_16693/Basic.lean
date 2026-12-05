module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Castelli, "A characterization of
   finite simple set-theoretic solutions of the Yang-Baxter equation", arXiv:2203.16693,
   https://arxiv.org/abs/2203.16693, DOI: https://doi.org/10.1090/proc/16329. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.PrimeCycleSet
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Section 1: Basic Results on Cycle Sets, Solutions, and Left Braces

This module formalizes Section 1 (`Basic results`, `main.tex:127-280`) of Marco Castelli,
*A characterization of finite simple set-theoretic solutions of the Yang-Baxter equation*
(`arXiv:2203.16693`, DOI `10.1090/proc/16329`), on canonical `PaperLib` carriers, together
with reusable finite-example verification lemmas for Section 3.

## Section 1 correspondence

- `corrisp` (`main.tex:146-148`): `cycleSet_equiv_involutiveNondegenerateYBE`.
- `indirr` (`main.tex:187-189`): `simple_indecomposable_and_irretractable`.
- `esbrace` (`main.tex:205-207`): `associatedLeftBrace_mulEquiv`.
- `action` (`main.tex:215-221`): `lambda_action_prop`.
- Lemma 2 of Cedó–Jespers–Okniński (`main.tex:225-230`): `leftBrace_cycleSet_nondegenerate`.
- `soczero` (`main.tex:257-259`): `socle_permGroupBrace_eq_bot`.
- `isosocle` (`main.tex:263-265`): `quotientSocle_equiv_permGroupBrace`.
- `injtrans` (`main.tex:272-274`): `indecomposable_irretractable_transitiveCycleBase`.
- `prelicong` (`main.tex:278-280`): `rump_ideal_congruence_correspondence`.
-/

public section

namespace Papers.arxiv_2203_16693

open YangBaxter YangBaxter.CycleSet PaperLib.YangBaxter.CycleSet LeftBrace

/-! ### Section 1.1: Solutions of the Yang-Baxter Equation and Cycle Sets -/

/-- Proposition (`corrisp`, `main.tex:146-148`; Rump, Propositions 1–2):
There is a one-to-one correspondence between non-degenerate cycle sets `(X, ·)` and involutive
non-degenerate set-theoretic solutions `(X, r)` of the Yang-Baxter equation, given by
`r(x, y) = (σ_x⁻¹(y), σ_x⁻¹(y) · x)`. -/
noncomputable def cycleSet_equiv_involutiveNondegenerateYBE (X : Type*) :
    NondegenerateCycleSet X ≃ InvolutiveNondegenerateYBESolution X :=
  NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X

/-- Evaluation formula for `cycleSet_equiv_involutiveNondegenerateYBE` (`main.tex:147`). -/
@[simp]
theorem cycleSet_equiv_involutiveNondegenerateYBE_apply {X : Type*}
    (cs : NondegenerateCycleSet X) (x y : X) :
    cycleSet_equiv_involutiveNondegenerateYBE X cs (x, y) =
      ((@CycleSet.sigma X cs.toCycleSet x).symm y,
        @CycleSet.sigma X cs.toCycleSet ((@CycleSet.sigma X cs.toCycleSet x).symm y) x) := by
  let : CycleSet X := cs.toCycleSet
  rw [cycleSet_equiv_involutiveNondegenerateYBE,
    NondegenerateCycleSet.equivInvolutiveNondegenerateYBE_apply]
  exact CycleSet.toYBE_apply x y

/-- Proposition (`indirr`, `main.tex:187-189`; Cedó–Okniński, Lemma 4.1 and Proposition 4.2):
Let `X` be a finite simple cycle set. If `|X| > 2`, then `X` is indecomposable;
if `|X|` is not prime, then `X` is irretractable. -/
theorem simple_indecomposable_and_irretractable {X : Type*} [CycleSet X] [Finite X]
    (hsimp : CycleSet.IsSimple X) :
    (2 < Nat.card X → IsIndecomposable X) ∧
      (¬ (Nat.card X).Prime → IsIrretractable X) :=
  ⟨fun hgt ↦ hsimp.isIndecomposable hgt, fun hnp ↦ hsimp.isIrretractable_of_not_prime hnp⟩

/-! ### Section 1.2: Solutions of the Yang-Baxter Equation and Left Braces -/

/-- Example (`esbrace`, `main.tex:205-207`):
For any cycle set `X`, the associated permutation group `𝒢(X)` carries a canonical multiplicative
identification `PermGroupBrace X ≃* permGroup X` (which becomes a left brace when `X` is
non-degenerate). -/
def associatedLeftBrace_mulEquiv (X : Type*) [CycleSet X] :
    PermGroupBrace X ≃* permGroup X :=
  PermGroupBrace.mulEquiv

/-- Proposition (`action`, `main.tex:215-221`; Rump Prop. 2, Cedó–Jespers–Okniński Lemma 1):
In any left brace `A`, each `λ_a(b) = -a + a ∘ b` is an additive automorphism of `(A, +)`, and
`a ↦ λ_a` is a group homomorphism from `(A, ∘)` to `Aut(A, +)`. -/
theorem lambda_action_prop (A : Type*) [LeftBrace A] :
    (∀ a b : A, LeftBrace.lambda a b = -a + a * b) ∧
      (∀ a b c : A, LeftBrace.lambda a (b + c) = LeftBrace.lambda a b + LeftBrace.lambda a c) ∧
      (∀ a b c : A, LeftBrace.lambda (a * b) c = LeftBrace.lambda a (LeftBrace.lambda b c)) :=
  ⟨fun a b ↦ LeftBrace.lambda_apply a b,
    fun a b c ↦ map_add (LeftBrace.lambda a).toAdd b c,
    fun a b c ↦ LeftBrace.lambda_mul_apply a b c⟩

/-- Proposition (`main.tex:225-230`; Cedó–Jespers–Okniński, Lemma 2):
For any left brace `A`, the binary operation `a · b := λ_a⁻¹(b)` makes `A` a non-degenerate
cycle set. -/
theorem leftBrace_cycleSet_nondegenerate (A : Type*) [LeftBrace A] :
    IsNondegenerate A ∧ ∀ a b : A, sigma a b = LeftBrace.lambda a⁻¹ b :=
  ⟨LeftBrace.isNondegenerate_cycleSet A, fun a b ↦ LeftBrace.sigma_apply a b⟩

/-- Proposition (`soczero`, `main.tex:257-259`; Bachiller, Lemma 2.1):
If `X` is an irretractable non-degenerate cycle set, then `Soc(𝒢(X)) = {id_X}`. -/
theorem socle_permGroupBrace_eq_bot {X : Type*} [CycleSet X] [IsNondegenerate X]
    (hirr : IsIrretractable X) :
    LeftBrace.socle (PermGroupBrace X) = ⊥ :=
  PermGroupBrace.socle_eq_bot_of_isIrretractable hirr

/-- Proposition (`isosocle`, `main.tex:263-265`; Cedó–Okniński, Lemma 2.2):
For every left brace `A`, there is a canonical left brace isomorphism `A / Soc(A) ≅ 𝒢(A)`. -/
noncomputable def quotientSocle_equiv_permGroupBrace (A : Type*) [LeftBrace A] :
    LeftBraceEquiv (A ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle A))
      (PermGroupBrace A) :=
  LeftBrace.quotientSocleEquivPermGroupBrace A

/-- Proposition (`injtrans`, `main.tex:272-274`; Cedó–Okniński, Section 4):
If `X` is an indecomposable and irretractable non-degenerate cycle set, then `X` embeds as a
transitive cycle base of the associated left brace `𝒢(X)`. -/
theorem indecomposable_irretractable_transitiveCycleBase {X : Type*} [CycleSet X]
    [IsNondegenerate X] (hind : IsIndecomposable X) (hirr : IsIrretractable X) :
    ∃ (Y : Set (PermGroupBrace X)) (_ : LeftBrace.IsLambdaInvariant Y),
      LeftBrace.IsTransitiveCycleBase Y ∧ Nonempty (CycleSetEquiv X Y) :=
  ⟨Set.range (PermGroupBrace.ofSigmaInv (X := X)),
    instIsLambdaInvariantRangeOfSigmaInv,
    isTransitiveCycleBase_range_ofSigmaInv hind,
    ⟨equivRangeOfSigmaInv hirr⟩⟩

/-- Theorem (`prelicong`, `main.tex:278-280`; Rump 2006/2007, Theorem 1):
Let `A` be a finite left brace with `Soc(A) = {0}` and `X` a transitive cycle base of `A`.
Every ideal `I` of `A` induces a congruence on `X` via its orbits; conversely, for every
congruence `c` of `X`, the additive subgroup generated by `{x - y | x, y ∈ X, c x y}` is an
ideal of `A` whose induced orbit congruence refines `c`. -/
theorem rump_ideal_congruence_correspondence {A : Type*} [LeftBrace A] [Finite A]
    {X : Set A} [LeftBrace.IsLambdaInvariant X] (_hsoc : LeftBrace.socle A = ⊥)
    (hX : LeftBrace.IsTransitiveCycleBase X) :
    let hcb : LeftBrace.IsCycleBase X := (LeftBrace.isTransitiveCycleBase_iff.mp hX).1
    (∀ (I : Subgroup A) [LeftBrace.IsIdeal I],
      IsCongruence X (LeftBrace.idealOrbitSetoid I X)) ∧
    (∀ (c : Setoid X) [IsCongruence X c],
      LeftBrace.IsIdeal (LeftBrace.congruenceIdeal X hcb c) ∧
        LeftBrace.idealOrbitSetoid (LeftBrace.congruenceIdeal X hcb c) X ≤ c) :=
  ⟨fun I _ ↦ LeftBrace.isCongruence_idealOrbitSetoid I X,
    fun c _ ↦ ⟨LeftBrace.isIdeal_congruenceIdeal X
      (LeftBrace.isTransitiveCycleBase_iff.mp hX).1 c,
      LeftBrace.idealOrbitSetoid_congruenceIdeal_le X
        (LeftBrace.isTransitiveCycleBase_iff.mp hX).1 c⟩⟩

/-! ### Auxiliary Verification Toolkit for Finite Examples -/

/-- The basis elements `{e_x | x ∈ X}` generate the multiplicative group of `StructureBrace X`
for every non-degenerate cycle set `X`. -/
theorem structureBrace_subgroup_closure_range_single_eq_top {X : Type*} [CycleSet X]
    [IsNondegenerate X] :
    Subgroup.closure (Set.range (StructureBrace.single (X := X))) = ⊤ := by
  let H : Subgroup (StructureBrace X) :=
    Subgroup.closure (Set.range (StructureBrace.single (X := X)))
  have hneg_mem : ∀ x : X, -(StructureBrace.single x) ∈ H := by
    intro x
    let y : X := (sqEquiv X).symm x
    have hsq : -(StructureBrace.single y)⁻¹ = StructureBrace.single x := by
      have h1 : sqMap (StructureBrace X) (StructureBrace.single y) =
          -(StructureBrace.single y)⁻¹ :=
        LeftBrace.sqMap_eq_neg_inv (StructureBrace.single y)
      have h2 : sqMap (StructureBrace X) (StructureBrace.single y) =
          StructureBrace.single (sigma y y) := by
        rw [sqMap_apply, LeftBrace.sigma_apply, StructureBrace.lambda_apply_single,
          map_inv, StructureBrace.toPerm_single, Equiv.Perm.inv_def, Equiv.symm_symm]
      rw [← h1, h2]
      exact congrArg StructureBrace.single (sigma_sqEquiv_symm x)
    have hneg : -(StructureBrace.single x) = (StructureBrace.single y)⁻¹ := by
      rw [← hsq, neg_neg]
    rw [hneg]
    exact H.inv_mem (Subgroup.subset_closure ⟨y, rfl⟩)
  have hadd_pos : ∀ u ∈ H, ∀ x : X, u + StructureBrace.single x ∈ H := by
    intro u hu x
    rw [LeftBrace.add_eq_mul_lambda_inv, StructureBrace.lambda_apply_single]
    exact H.mul_mem hu (Subgroup.subset_closure ⟨_, rfl⟩)
  have hadd_neg : ∀ u ∈ H, ∀ x : X, u + -(StructureBrace.single x) ∈ H := by
    intro u hu x
    rw [LeftBrace.add_eq_mul_lambda_inv, map_neg, StructureBrace.lambda_apply_single]
    exact H.mul_mem hu (hneg_mem _)
  have hboth : ∀ a : StructureBrace X,
      a ∈ AddSubgroup.closure (Set.range (StructureBrace.single (X := X))) →
      ∀ u ∈ H, u + a ∈ H ∧ u + (-a) ∈ H := by
    intro a ha
    refine AddSubgroup.closure_induction
      (p := fun a _ ↦ ∀ u ∈ H, u + a ∈ H ∧ u + (-a) ∈ H) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, rfl⟩ u hu
      exact ⟨hadd_pos u hu x, hadd_neg u hu x⟩
    · intro u hu
      simpa using hu
    · intro b c _ _ ihb ihc u hu
      refine ⟨?_, ?_⟩
      · rw [← add_assoc]
        exact (ihc (u + b) (ihb u hu).1).1
      · rw [neg_add, ← add_assoc]
        exact (ihc (u + -b) (ihb u hu).2).2
    · intro b _ ihb u hu
      rw [neg_neg]
      exact ⟨(ihb u hu).2, (ihb u hu).1⟩
  rw [eq_top_iff]
  intro a _
  have ha : a ∈ AddSubgroup.closure (Set.range (StructureBrace.single (X := X))) := by
    rw [StructureBrace.addSubgroup_closure_range_single]
    exact True.intro
  have h0 : (0 : StructureBrace X) ∈ H := by
    rw [← LeftBrace.one_eq_zero]
    exact H.one_mem
  simpa using (hboth a ha 0 h0).1

/-- Any multiplicative group homomorphism `χ : PermGroupBrace X →* Multiplicative (ZMod p)`
sending every `ofSigma x` to `ofAdd 1` induces a surjective left brace homomorphism
`PermGroupBrace X → TrivialLeftBrace (ZMod p)` sending `ofSigmaInv x ↦ -1`. -/
noncomputable def zmodLeftBraceHom_of_mulHom {X : Type*} [CycleSet X] [IsNondegenerate X]
    {p : ℕ} (χ : PermGroupBrace X →* Multiplicative (ZMod p))
    (hχ : ∀ x : X, χ (PermGroupBrace.ofSigma x) = Multiplicative.ofAdd (1 : ZMod p)) :
    LeftBraceHom (PermGroupBrace X) (TrivialLeftBrace (ZMod p)) := by
  let f : CycleSetHom X (TrivialLeftBrace (ZMod p)) :=
    { toFun := fun _ ↦ TrivialLeftBrace.ofAdd (-1 : ZMod p)
      map_sigma' := fun _ _ ↦ by
        rw [LeftBrace.sigma_apply, LeftBrace.lambda_apply, TrivialLeftBrace.isTrivial]
        simp }
  let F : LeftBraceHom (StructureBrace X) (TrivialLeftBrace (ZMod p)) :=
    StructureBrace.liftToLeftBrace f
  let ψ : LeftBraceHom (StructureBrace X) (PermGroupBrace X) :=
    PermGroupBrace.structureToPermGroupBrace
  let toTriv : Multiplicative (ZMod p) →* TrivialLeftBrace (ZMod p) :=
    { toFun := fun z ↦ TrivialLeftBrace.ofAdd (Multiplicative.toAdd z)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hagree : ∀ a : StructureBrace X, F a = toTriv (χ (ψ a)) := by
    intro a
    have ha : a ∈ Subgroup.closure (Set.range (StructureBrace.single (X := X))) := by
      rw [structureBrace_subgroup_closure_range_single_eq_top]
      exact True.intro
    refine Subgroup.closure_induction (p := fun b _ ↦ F b = toTriv (χ (ψ b))) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, rfl⟩
      rw [StructureBrace.liftToLeftBrace_single, PermGroupBrace.structureToPermGroupBrace_single]
      change TrivialLeftBrace.ofAdd (-1 : ZMod p) =
        TrivialLeftBrace.ofAdd (Multiplicative.toAdd (χ (PermGroupBrace.ofSigmaInv x)))
      rw [PermGroupBrace.ofSigmaInv_def, map_inv, hχ x]
      rfl
    · rw [map_one, map_one, map_one, map_one]
    · intro b c _ _ ihb ihc
      rw [map_mul, map_mul, map_mul, map_mul, ihb, ihc]
    · intro b _ ihb
      rw [map_inv, map_inv, map_inv, map_inv, ihb]
  have hsurj : Function.Surjective ψ := PermGroupBrace.structureToPermGroupBrace_surjective
  let toFun : PermGroupBrace X → TrivialLeftBrace (ZMod p) := fun g ↦ toTriv (χ g)
  refine
    { toFun := toFun
      map_zero' := by
        change toTriv (χ 0) = 0
        rw [← LeftBrace.one_eq_zero, map_one, map_one]
        rfl
      map_add' := fun g₁ g₂ ↦ by
        rcases hsurj g₁ with ⟨a₁, rfl⟩
        rcases hsurj g₂ with ⟨a₂, rfl⟩
        change toTriv (χ (ψ a₁ + ψ a₂)) = toTriv (χ (ψ a₁)) + toTriv (χ (ψ a₂))
        rw [← map_add ψ, ← hagree (a₁ + a₂), ← hagree a₁, ← hagree a₂, map_add]
      map_one' := by
        change toTriv (χ 1) = 1
        rw [map_one, map_one]
      map_mul' := fun g₁ g₂ ↦ by
        change toTriv (χ (g₁ * g₂)) = toTriv (χ g₁) * toTriv (χ g₂)
        rw [map_mul, map_mul] }

/-- Evaluation of `zmodLeftBraceHom_of_mulHom` on `ofSigma x`. -/
theorem zmodLeftBraceHom_of_mulHom_ofSigma {X : Type*} [CycleSet X] [IsNondegenerate X]
    {p : ℕ} (χ : PermGroupBrace X →* Multiplicative (ZMod p))
    (hχ : ∀ x : X, χ (PermGroupBrace.ofSigma x) = Multiplicative.ofAdd (1 : ZMod p))
    (x : X) :
    zmodLeftBraceHom_of_mulHom χ hχ (PermGroupBrace.ofSigma x) =
      TrivialLeftBrace.ofAdd (1 : ZMod p) := by
  change TrivialLeftBrace.ofAdd (Multiplicative.toAdd (χ (PermGroupBrace.ofSigma x))) = _
  rw [hχ x]
  rfl

/-- `zmodLeftBraceHom_of_mulHom` is surjective onto `TrivialLeftBrace (ZMod p)`. -/
theorem zmodLeftBraceHom_of_mulHom_surjective {X : Type*} [CycleSet X] [IsNondegenerate X]
    {p : ℕ} [NeZero p] [Nonempty X]
    (χ : PermGroupBrace X →* Multiplicative (ZMod p))
    (hχ : ∀ x : X, χ (PermGroupBrace.ofSigma x) = Multiplicative.ofAdd (1 : ZMod p)) :
    Function.Surjective (zmodLeftBraceHom_of_mulHom χ hχ) := by
  intro y
  let x₀ : X := Classical.arbitrary X
  refine ⟨y.toAdd.val • PermGroupBrace.ofSigma x₀, ?_⟩
  rw [map_nsmul, zmodLeftBraceHom_of_mulHom_ofSigma]
  apply TrivialLeftBrace.ext
  have h1 : (y.toAdd.val • TrivialLeftBrace.ofAdd (1 : ZMod p)).toAdd =
      y.toAdd.val • (1 : ZMod p) := by
    induction y.toAdd.val with
    | zero => simp [TrivialLeftBrace.toAdd_zero]
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, TrivialLeftBrace.toAdd_add, ih]
  rw [h1, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Every element of `permGroup X` preserves every congruence of a finite cycle set `X`. -/
theorem permGroup_preserves_congruence {X : Type*} [CycleSet X] [Finite X]
    (c : Setoid X) [hc : IsCongruence X c] {g : Equiv.Perm X} (hg : g ∈ permGroup X)
    {u v : X} (huv : c u v) : c (g u) (g v) := by
  refine Subgroup.closure_induction
    (p := fun f _ ↦ ∀ a b : X, c a b → c (f a) (f b)) ?_ ?_ ?_ ?_ hg u v huv
  · rintro _ ⟨z, rfl⟩ a b hab
    exact hc.sigma_rel (c.refl z) hab
  · intro a b hab; exact hab
  · intro f₁ f₂ _ _ ih₁ ih₂ a b hab
    exact ih₁ _ _ (ih₂ _ _ hab)
  · intro f _ ih a b hab
    let qf : Quotient c → Quotient c :=
      Quotient.lift (fun w ↦ Quotient.mk c (f w)) (fun w₁ w₂ hw ↦ Quotient.sound (ih _ _ hw))
    have hsurj : Function.Surjective qf := fun q ↦ Quotient.inductionOn q fun w ↦
      ⟨Quotient.mk c (f⁻¹ w), by
        change Quotient.mk c (f (f.symm w)) = Quotient.mk c w
        rw [Equiv.apply_symm_apply]⟩
    have hinj : Function.Injective qf := Finite.injective_iff_surjective.mpr hsurj
    apply Quotient.exact
    apply hinj
    change Quotient.mk c (f (f.symm a)) = Quotient.mk c (f (f.symm b))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Quotient.sound hab

/-- Certificate computing the exact set of elements and cardinality of `permGroup X`
(and hence `PermGroupBrace X`) from a generating subset `gens : List X` and its right
action table `act` on `Fin N`. -/
theorem permGroup_range_and_card_of_genAct {X : Type*} {N : ℕ} [CycleSet X] [NeZero N]
    (el : Fin N → Equiv.Perm X) (h0 : el 0 = 1)
    (hinj : Function.Injective el)
    (hmem : ∀ i : Fin N, el i ∈ permGroup X)
    (gens : List X)
    (act : Fin N → Fin gens.length → Fin N)
    (hact : ∀ i : Fin N, ∀ k : Fin gens.length, el (act i k) = el i * sigma (gens.get k))
    (hgens_reach : ∀ i : Fin N, el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}))
    (idxOfSigma : X → Fin N)
    (hidx : ∀ x : X, el (idxOfSigma x) = sigma x) :
    (∀ g : Equiv.Perm X, g ∈ permGroup X ↔ ∃ i : Fin N, el i = g) ∧
      Nat.card (PermGroupBrace X) = N := by
  let H : Subgroup (Equiv.Perm X) := Subgroup.closure (sigma '' {x | x ∈ gens})
  have hright : ∀ h ∈ H, ∀ i : Fin N, ∃ j : Fin N, el j = el i * h := by
    intro h hh
    refine Subgroup.closure_induction
      (p := fun h _ ↦ ∀ i : Fin N, ∃ j : Fin N, el j = el i * h) ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨x, hx, rfl⟩ i
      rcases List.get_of_mem hx with ⟨k, rfl⟩
      exact ⟨act i k, hact i k⟩
    · intro i; exact ⟨i, by simp⟩
    · intro h₁ h₂ _ _ ih₁ ih₂ i
      rcases ih₁ i with ⟨j, hj⟩
      rcases ih₂ j with ⟨k, hk⟩
      exact ⟨k, by rw [hk, hj, mul_assoc]⟩
    · intro h _ ih i
      have hfun : ∀ u : Fin N, ∃ v : Fin N, el v = el u * h := ih
      choose φ hφ using hfun
      have hφ_inj : Function.Injective φ := by
        intro u v huv
        apply hinj
        have h1 := hφ u
        have h2 := hφ v
        rw [huv] at h1
        exact mul_right_cancel (h1.symm.trans h2)
      rcases (Finite.injective_iff_surjective.mp hφ_inj) i with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have h1 := hφ j
      rw [hj] at h1
      exact eq_mul_inv_of_mul_eq h1.symm
  have hH_le : H ≤ permGroup X := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    exact sigma_mem_permGroup x
  have hP_le : permGroup X ≤ H := by
    rw [permGroup_def, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [← hidx x]
    exact hgens_reach (idxOfSigma x)
  have hH_eq : H = permGroup X := le_antisymm hH_le hP_le
  have hiff : ∀ g : Equiv.Perm X, g ∈ permGroup X ↔ ∃ i : Fin N, el i = g := by
    intro g
    constructor
    · intro hg
      have hgH : g ∈ H := hH_eq ▸ hg
      rcases hright g hgH 0 with ⟨j, hj⟩
      rw [h0, one_mul] at hj
      exact ⟨j, hj⟩
    · rintro ⟨i, rfl⟩
      exact hmem i
  refine ⟨hiff, ?_⟩
  let e : Fin N ≃ permGroup X :=
    Equiv.ofBijective (fun i ↦ ⟨el i, hmem i⟩)
      ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
        rcases (hiff g).mp hg with ⟨i, hi⟩
        exact ⟨i, Subtype.ext hi⟩⟩
  calc
    Nat.card (PermGroupBrace X) = Nat.card (permGroup X) :=
      Nat.card_congr PermGroupBrace.mulEquiv.toEquiv
    _ = Nat.card (Fin N) := (Nat.card_congr e).symm
    _ = N := Nat.card_fin N

/-- Construct a multiplicative homomorphism `PermGroupBrace X →* Multiplicative (ZMod p)`
sending every `ofSigma x` to `ofAdd 1` from a labeling `val : Fin N → ZMod p` compatible with the
right action of generators. -/
noncomputable def permGroupMulHom_of_genAct {X : Type*} {N p : ℕ} [CycleSet X] [NeZero N]
    (el : Fin N → Equiv.Perm X) (h0 : el 0 = 1)
    (hinj : Function.Injective el)
    (hmem : ∀ i : Fin N, el i ∈ permGroup X)
    (gens : List X)
    (act : Fin N → Fin gens.length → Fin N)
    (hact : ∀ i : Fin N, ∀ k : Fin gens.length, el (act i k) = el i * sigma (gens.get k))
    (hgens_reach : ∀ i : Fin N, el i ∈ Subgroup.closure (sigma '' {x | x ∈ gens}))
    (idxOfSigma : X → Fin N)
    (hidx : ∀ x : X, el (idxOfSigma x) = sigma x)
    (val : Fin N → ZMod p) (hval0 : val 0 = 0)
    (hval_act : ∀ i : Fin N, ∀ k : Fin gens.length, val (act i k) = val i + 1)
    (hval_sig : ∀ x : X, val (idxOfSigma x) = 1) :
    { χ : PermGroupBrace X →* Multiplicative (ZMod p) //
        ∀ x : X, χ (PermGroupBrace.ofSigma x) = Multiplicative.ofAdd (1 : ZMod p) } := by
  have hiff := (permGroup_range_and_card_of_genAct el h0 hinj hmem gens act hact
    hgens_reach idxOfSigma hidx).1
  let e : Fin N ≃ permGroup X :=
    Equiv.ofBijective (fun i ↦ ⟨el i, hmem i⟩)
      ⟨fun i j h ↦ hinj (congrArg Subtype.val h), fun ⟨g, hg⟩ ↦ by
        rcases (hiff g).mp hg with ⟨i, hi⟩
        exact ⟨i, Subtype.ext hi⟩⟩
  let f : permGroup X → ZMod p := fun g ↦ val (e.symm g)
  have hf_el : ∀ i : Fin N, f ⟨el i, hmem i⟩ = val i := fun i ↦ by
    change val (e.symm (e i)) = val i
    rw [e.symm_apply_apply]
  have hf_one : f 1 = 0 := by
    have h1 : (1 : permGroup X) = ⟨el 0, hmem 0⟩ := Subtype.ext h0.symm
    rw [h1, hf_el, hval0]
  have hf_gen : ∀ (g : permGroup X) (k : Fin gens.length),
      f (g * ⟨sigma (gens.get k), sigma_mem_permGroup _⟩) = f g + 1 := by
    intro g k
    let i := e.symm g
    have hg : g = ⟨el i, hmem i⟩ := (e.apply_symm_apply g).symm
    have hmul : g * ⟨sigma (gens.get k), sigma_mem_permGroup _⟩ =
        ⟨el (act i k), hmem (act i k)⟩ := by
      apply Subtype.ext
      rw [hg]
      exact (hact i k).symm
    rw [hmul, hf_el, hval_act i k, hg, hf_el]
  let H : Subgroup (Equiv.Perm X) := Subgroup.closure (sigma '' {x | x ∈ gens})
  have hH_le : H ≤ permGroup X := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    exact sigma_mem_permGroup x
  have hP_le : permGroup X ≤ H := by
    rw [permGroup_def, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    rw [← hidx x]
    exact hgens_reach (idxOfSigma x)
  have hf_mul : ∀ (g h : permGroup X), f (g * h) = f g + f h := by
    intro g h
    have hh : h.1 ∈ H := hP_le h.2
    refine Subgroup.closure_induction
      (p := fun u hu ↦ ∀ g : permGroup X,
        f (g * ⟨u, hH_le hu⟩) = f g + f ⟨u, hH_le hu⟩) ?_ ?_ ?_ ?_ hh g
    · rintro _ ⟨x, hx, rfl⟩ g'
      rcases List.get_of_mem hx with ⟨k, rfl⟩
      rw [hf_gen g' k]
      have h1 := hf_gen 1 k
      rw [one_mul, hf_one, zero_add] at h1
      rw [h1]
    · intro g'
      change f (g' * 1) = f g' + f 1
      rw [mul_one, hf_one, add_zero]
    · intro u v hu hv ihu ihv g'
      have h1 : g' * ⟨u * v, hH_le (H.mul_mem hu hv)⟩ =
          (g' * ⟨u, hH_le hu⟩) * ⟨v, hH_le hv⟩ := by
        apply Subtype.ext; exact (mul_assoc g'.1 u v).symm
      rw [h1, ihv, ihu]
      have h2 : (⟨u * v, hH_le (H.mul_mem hu hv)⟩ : permGroup X) =
          ⟨u, hH_le hu⟩ * ⟨v, hH_le hv⟩ := rfl
      rw [h2, ihv ⟨u, hH_le hu⟩, add_assoc]
    · intro u hu ihu g'
      have hcancel : g' = (g' * ⟨u⁻¹, hH_le (H.inv_mem hu)⟩) * ⟨u, hH_le hu⟩ := by
        apply Subtype.ext; simp [mul_assoc]
      have h1 : f g' = f (g' * ⟨u⁻¹, hH_le (H.inv_mem hu)⟩) + f ⟨u, hH_le hu⟩ := by
        conv_lhs => rw [hcancel]
        exact ihu (g' * ⟨u⁻¹, hH_le (H.inv_mem hu)⟩)
      have h2 : f (1 : permGroup X) =
          f ⟨u⁻¹, hH_le (H.inv_mem hu)⟩ + f ⟨u, hH_le hu⟩ := by
        have hc : (1 : permGroup X) =
            ⟨u⁻¹, hH_le (H.inv_mem hu)⟩ * ⟨u, hH_le hu⟩ := by
          apply Subtype.ext; simp
        conv_lhs => rw [hc]
        exact ihu ⟨u⁻¹, hH_le (H.inv_mem hu)⟩
      rw [hf_one] at h2
      have hinv : f ⟨u⁻¹, hH_le (H.inv_mem hu)⟩ = -f ⟨u, hH_le hu⟩ :=
        eq_neg_of_add_eq_zero_left h2.symm
      rw [hinv, h1, add_neg_cancel_right]
  have h_one : (1 : PermGroupBrace X).toPermGroup = 1 :=
    Subtype.ext (by rw [← PermGroupBrace.toPerm_def, PermGroupBrace.toPerm_one]; rfl)
  have h_mul : ∀ g₁ g₂ : PermGroupBrace X,
      (g₁ * g₂).toPermGroup = g₁.toPermGroup * g₂.toPermGroup := fun g₁ g₂ ↦
    Subtype.ext (by
      rw [← PermGroupBrace.toPerm_def, PermGroupBrace.toPerm_mul,
        PermGroupBrace.toPerm_def, PermGroupBrace.toPerm_def]; rfl)
  let χ : PermGroupBrace X →* Multiplicative (ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (f g.toPermGroup)
      map_one' := by rw [h_one, hf_one]; rfl
      map_mul' := fun g₁ g₂ ↦ by rw [h_mul, hf_mul]; rfl }
  refine ⟨χ, fun x ↦ ?_⟩
  have h1 : (PermGroupBrace.ofSigma x).toPermGroup =
      ⟨el (idxOfSigma x), hmem (idxOfSigma x)⟩ :=
    Subtype.ext (by
      rw [← PermGroupBrace.toPerm_def, PermGroupBrace.toPerm_ofSigma, ← hidx x])
  change Multiplicative.ofAdd (f (PermGroupBrace.ofSigma x).toPermGroup) = Multiplicative.ofAdd 1
  rw [h1, hf_el, hval_sig x]

/-- Directed congruence-step edge on `Fin n` used to certify simplicity in `O(n)` steps. -/
@[expose] def congStepEdge {n : ℕ} (move : Fin n → Equiv.Perm (Fin n))
    [CycleSet (Fin n)] [NeZero n] (y : Fin n) (isLeft : Bool) (x : Fin n) : Fin n :=
  if isLeft then move (sigma 0 x) (sigma y x) else move (sigma x 0) (sigma x y)

/-- `O(n)` certificate proving `IsSimple (Fin n)` by showing every `y ≠ 0` reaches `1` and `1`
reaches every `z ≠ 0` under `congStepEdge`. -/
theorem isSimple_of_reach_one {n : ℕ} (hn : 2 ≤ n) [CycleSet (Fin n)] [NeZero n]
    (move : Fin n → Equiv.Perm (Fin n))
    (hmove_mem : ∀ u : Fin n, move u ∈ permGroup (Fin n))
    (hmove_zero : ∀ u : Fin n, move u u = 0)
    (toOneNext : Fin n → Fin n) (toOneKind : Fin n → Bool)
    (toOneX : Fin n → Fin n) (toOneDepth : Fin n → ℕ)
    (htoOne : ∀ y : Fin n, y ≠ 0 → y.val ≠ 1 →
      toOneDepth (toOneNext y) < toOneDepth y ∧
        congStepEdge move y (toOneKind y) (toOneX y) = toOneNext y ∧
        toOneNext y ≠ 0)
    (fromOnePrev : Fin n → Fin n) (fromOneKind : Fin n → Bool)
    (fromOneX : Fin n → Fin n) (fromOneDepth : Fin n → ℕ)
    (hfromOne : ∀ z : Fin n, z ≠ 0 → z.val ≠ 1 →
      fromOneDepth (fromOnePrev z) < fromOneDepth z ∧
        congStepEdge move (fromOnePrev z) (fromOneKind z) (fromOneX z) = z ∧
        fromOnePrev z ≠ 0) :
    CycleSet.IsSimple (Fin n) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let oneFin : Fin n := ⟨1, by omega⟩
  rw [CycleSet.isSimple_iff_congruence]
  refine ⟨inferInstance, fun c hc ↦ ?_⟩
  by_cases hbot : c = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ a b : Fin n, a ≠ b ∧ c a b := by
      by_contra hall
      push Not at hall
      apply hbot
      ext a b
      rw [Setoid.bot_def]
      constructor
      · intro hab
        by_contra hneq
        exact hall a b hneq hab
      · rintro rfl; exact c.refl a
    rcases hne with ⟨a, b, hab, hcab⟩
    have h0y : c 0 (move a b) := by
      have h1 := permGroup_preserves_congruence c (hmove_mem a) hcab
      rwa [hmove_zero a] at h1
    have hy0 : move a b ≠ 0 := by
      intro h0
      apply hab
      apply (move a).injective
      rw [hmove_zero a, h0]
    have hedge : ∀ (y : Fin n) (b : Bool) (x : Fin n),
        c 0 y → c 0 (congStepEdge move y b x) := by
      intro y b x hcy
      cases b
      · change c 0 (move (sigma x 0) (sigma x y))
        have h1 : c (sigma x 0) (sigma x y) := hc.sigma_rel (c.refl x) hcy
        have h2 := permGroup_preserves_congruence c (hmove_mem (sigma x 0)) h1
        rwa [hmove_zero (sigma x 0)] at h2
      · change c 0 (move (sigma 0 x) (sigma y x))
        have h1 : c (sigma 0 x) (sigma y x) := hc.sigma_rel hcy (c.refl x)
        have h2 := permGroup_preserves_congruence c (hmove_mem (sigma 0 x)) h1
        rwa [hmove_zero (sigma 0 x)] at h2
    have hreach1 : ∀ d : ℕ, ∀ y : Fin n, y ≠ 0 → toOneDepth y ≤ d → c 0 y → c 0 oneFin := by
      intro d
      induction d with
      | zero =>
        intro y hy0' hle hcy
        by_cases hy1 : y.val = 1
        · have heq : y = oneFin := Fin.ext hy1
          rwa [← heq]
        · have hlt := (htoOne y hy0' hy1).1
          omega
      | succ d ih =>
        intro y hy0' hle hcy
        by_cases hy1 : y.val = 1
        · have heq : y = oneFin := Fin.ext hy1
          rwa [← heq]
        · rcases htoOne y hy0' hy1 with ⟨hlt, hstep, hnext0⟩
          have hcn : c 0 (toOneNext y) := by
            rw [← hstep]
            exact hedge y (toOneKind y) (toOneX y) hcy
          exact ih (toOneNext y) hnext0 (by omega) hcn
    have hc01 : c 0 oneFin := hreach1 (toOneDepth (move a b)) (move a b) hy0 le_rfl h0y
    have hreachAll : ∀ d : ℕ, ∀ z : Fin n, z ≠ 0 → fromOneDepth z ≤ d → c 0 z := by
      intro d
      induction d with
      | zero =>
        intro z hz0 hle
        by_cases hz1 : z.val = 1
        · have heq : z = oneFin := Fin.ext hz1
          rwa [heq]
        · have hlt := (hfromOne z hz0 hz1).1
          omega
      | succ d ih =>
        intro z hz0 hle
        by_cases hz1 : z.val = 1
        · have heq : z = oneFin := Fin.ext hz1
          rwa [heq]
        · rcases hfromOne z hz0 hz1 with ⟨hlt, hstep, hprev0⟩
          have hcp : c 0 (fromOnePrev z) := ih (fromOnePrev z) hprev0 (by omega)
          rw [← hstep]
          exact hedge (fromOnePrev z) (fromOneKind z) (fromOneX z) hcp
    have hall0 : ∀ z : Fin n, c 0 z := by
      intro z
      by_cases hz0 : z = 0
      · subst hz0; exact c.refl 0
      · exact hreachAll (fromOneDepth z) z hz0 le_rfl
    ext u v
    simp only [Setoid.top_def]
    exact iff_true_intro (c.trans (c.symm (hall0 u)) (hall0 v))

/-- Build a `CycleSet (Fin n)` from an explicit table `f` and its inverse table `g`. -/
@[expose, instance_reducible]
def cycleSetOfTable {n : ℕ} (f g : Fin n → Fin n → Fin n)
    (hleft : ∀ x y : Fin n, g x (f x y) = y)
    (hright : ∀ x y : Fin n, f x (g x y) = y)
    (hcyc : ∀ x y z : Fin n, f (f x y) (f x z) = f (f y x) (f y z)) :
    CycleSet (Fin n) where
  sigma x := ⟨f x, g x, hleft x, hright x⟩
  cycle_eq := hcyc

/-- Symmetry reduction for verifying the cycle set axiom on `Fin n`:
it suffices to check `x < y`. -/
theorem cycle_eq_of_lt {n : ℕ} {f : Fin n → Fin n → Fin n}
    (hlt : ∀ x y : Fin n, x < y → ∀ z : Fin n, f (f x y) (f x z) = f (f y x) (f y z)) :
    ∀ x y z : Fin n, f (f x y) (f x z) = f (f y x) (f y z) := by
  intro x y z
  rcases lt_trichotomy x y with h | rfl | h
  · exact hlt x y h z
  · rfl
  · exact (hlt y x h z).symm

/-- Evaluate a list of generator elements as a product of `sigma` permutations in
`Equiv.Perm X`. -/
@[expose] def evalWordPerm {X : Type*} [CycleSet X] (w : List X) : Equiv.Perm X :=
  w.foldl (fun acc x ↦ acc * sigma x) 1

private lemma evalWordPerm_foldl_mem {X : Type*} [CycleSet X] (S : Set X)
    (w : List X) (hw : ∀ x ∈ w, x ∈ S)
    (acc : Equiv.Perm X) (hacc : acc ∈ Subgroup.closure (sigma '' S)) :
    w.foldl (fun p x ↦ p * sigma x) acc ∈ Subgroup.closure (sigma '' S) := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih (fun y hy ↦ hw y (List.mem_cons_of_mem x hy)) _ ?_
    exact (Subgroup.closure _).mul_mem hacc
      (Subgroup.subset_closure ⟨x, hw x (List.mem_cons_self), rfl⟩)

/-- If every letter of `w` lies in `gens`, then `evalWordPerm w` lies in the subgroup generated
by `sigma '' {x | x ∈ gens}`. -/
theorem evalWordPerm_mem_closure {X : Type*} [CycleSet X] (gens : List X)
    (w : List X) (hw : ∀ x ∈ w, x ∈ gens) :
    evalWordPerm w ∈ Subgroup.closure (sigma '' {x | x ∈ gens}) :=
  evalWordPerm_foldl_mem {x | x ∈ gens} w hw 1 (Subgroup.one_mem _)

/-- Every `evalWordPerm w` lies in `permGroup X`. -/
theorem evalWordPerm_mem_permGroup {X : Type*} [CycleSet X] (w : List X) :
    evalWordPerm w ∈ permGroup X := by
  have hle : Subgroup.closure (sigma '' {x : X | x ∈ w}) ≤ permGroup X := by
    rw [Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩
    exact sigma_mem_permGroup x
  exact hle (evalWordPerm_mem_closure w w fun _ hx ↦ hx)

/-- `O(n)` certificate proving `IsIndecomposable (Fin n)` from a table of words reaching every
element from `0`. -/
theorem isIndecomposable_of_reach0 {n N : ℕ} (el : Fin N → Equiv.Perm (Fin n))
    [CycleSet (Fin n)] [NeZero n]
    (hmem : ∀ i : Fin N, el i ∈ permGroup (Fin n))
    (reach0 : Fin n → Fin N) (hreach : ∀ z : Fin n, el (reach0 z) 0 = z) :
    IsIndecomposable (Fin n) := by
  rw [isIndecomposable_iff]
  refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
  let gx : permGroup (Fin n) := ⟨el (reach0 x), hmem (reach0 x)⟩
  let gy : permGroup (Fin n) := ⟨el (reach0 y), hmem (reach0 y)⟩
  refine ⟨gy * gx⁻¹, ?_⟩
  change gy.1 (gx.1.symm x) = y
  have hgx : gx.1.symm x = 0 := by
    apply gx.1.injective
    rw [Equiv.apply_symm_apply]
    exact (hreach x).symm
  rw [hgx]
  exact hreach y

/-- `O(N)` injectivity certificate on `Fin N` using a sorting permutation `ord` and its inverse
`inv` such that `key ∘ ord` is strictly increasing. -/
theorem fin_injective_of_sorted_keys {N : ℕ} (key : Fin N → ℕ)
    (ord inv : Fin N → Fin N)
    (hinv : ∀ i : Fin N, ord (inv i) = i)
    (hmono : ∀ i : Fin N, (h : i.val + 1 < N) → key (ord i) < key (ord ⟨i.val + 1, h⟩)) :
    Function.Injective key := by
  have hlt : ∀ (d : ℕ) (a : Fin N) (h : a.val + d + 1 < N),
      key (ord a) < key (ord ⟨a.val + d + 1, h⟩) := by
    intro d
    induction d with
    | zero => intro a h; exact hmono a h
    | succ d ih =>
      intro a h
      have h1 : a.val + d + 1 < N := by omega
      exact lt_trans (ih a h1) (hmono ⟨a.val + d + 1, h1⟩ h)
  have hstrict : StrictMono (fun i : Fin N ↦ key (ord i)) := fun a b hab ↦ by
    have hb : b = ⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hb]
    exact hlt (b.val - a.val - 1) a (by omega)
  intro a b hab
  have h1 : key (ord (inv a)) = key (ord (inv b)) := by rw [hinv a, hinv b, hab]
  have h2 : inv a = inv b := hstrict.injective h1
  rw [← hinv a, ← hinv b, h2]

/-- Split a universal statement on `Fin (a + b)` into `Fin a` and `Fin b` chunks. -/
theorem forall_fin_add {a b : ℕ} {P : Fin (a + b) → Prop}
    (ha : ∀ i : Fin a, P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)
    (hb : ∀ j : Fin b, P ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) :
    ∀ i : Fin (a + b), P i := fun i ↦
  if h : i.val < a then ha ⟨i.val, h⟩
  else by
    have hge : a ≤ i.val := Nat.not_lt.mp h
    have hlt : i.val - a < b := by omega
    simpa [Nat.add_sub_of_le hge] using hb ⟨i.val - a, hlt⟩

/-- Split a universal statement on `Fin (a * b)` into a nested `Fin a` and `Fin b` check. -/
theorem forall_fin_mul {a b : ℕ} {P : Fin (a * b) → Prop}
    (h : ∀ (q : Fin a) (r : Fin b), P ⟨q.val * b + r.val, by nlinarith [q.isLt, r.isLt]⟩) :
    ∀ i : Fin (a * b), P i := fun i ↦ by
  have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by
    have hi : i.val < a * 0 := hb0 ▸ i.isLt
    omega
  have hq : i.val / b < a :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm a b))
  have hr : i.val % b < b := Nat.mod_lt i.val hb
  have heq : (i.val / b) * b + i.val % b = i.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i.val b
  simpa [heq] using h ⟨i.val / b, hq⟩ ⟨i.val % b, hr⟩

end Papers.arxiv_2203_16693
