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

public import Papers.arxiv_2203_16693.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.TFAE

/-!
# Section 2: Simple Solutions and Left Braces

This module formalizes all results of Section 2 (`Simple solutions and left braces`,
`main.tex:284-365`) of Marco Castelli, *A characterization of finite simple set-theoretic solutions
of the Yang-Baxter equation* (`arXiv:2203.16693`, DOI `10.1090/proc/16329`):

- Lemma `prelcar` (`main.tex:288-295`): `permGroupBraceEquivOfTransitiveCycleBase`.
- Lemma `preid` (`main.tex:297-299`; Cedó–Okniński, Prop. 4.3):
  `unique_minimal_ideal_and_quotient_of_simple_not_prime`.
- Theorem `bracestransi` (`main.tex:313-326`): `isSimple_transitiveCycleBase_tfae`.
- Corollary `corcedo` (`main.tex:330-336`; Cedó–Okniński 2022, Thm. 5.1):
  `isSimple_of_simple_nontrivial_leftBrace`.
- Main characterization corollary (`main.tex:340-364`): `isSimple_of_card_two` and
  `isSimple_cycleSet_characterization_tfae`.
-/

public section

namespace Papers.arxiv_2203_16693

open YangBaxter YangBaxter.CycleSet PaperLib.YangBaxter.CycleSet LeftBrace

/-! ### Lemma `prelcar`: Isomorphism `𝒢(X) ≅ B` for a Transitive Cycle Base -/

/-- Lemma (`prelcar`, `main.tex:288-295`):
Let `B` be a finite left brace with `|B| > 1`, `Soc(B) = {0}`, and a transitive cycle base `X`.
Then there is a canonical left brace isomorphism `𝒢(X) ≅ B` sending `σ_x⁻¹ ↦ x`. -/
noncomputable def permGroupBraceEquivOfTransitiveCycleBase {B : Type*} [LeftBrace B] [Finite B]
    {X : Set B} [LeftBrace.IsLambdaInvariant X]
    (hsoc : LeftBrace.socle B = ⊥) (hX : LeftBrace.IsTransitiveCycleBase X) :
    LeftBraceEquiv (PermGroupBrace X) B := by
  have : Finite X := Subtype.finite
  let φ : LeftBraceHom (StructureBrace X) B :=
    StructureBrace.liftToLeftBrace (LeftBrace.subtypeCycleSetHom X)
  let ψ : LeftBraceHom (StructureBrace X) (PermGroupBrace X) :=
    PermGroupBrace.structureToPermGroupBrace
  have hψ_surj : Function.Surjective ψ := PermGroupBrace.structureToPermGroupBrace_surjective
  have hφ_surj : Function.Surjective φ := by
    intro b
    have hb : b ∈ AddSubgroup.closure X := by
      rw [(LeftBrace.isCycleBase_iff.mp (LeftBrace.isTransitiveCycleBase_iff.mp hX).1).2]
      exact True.intro
    refine AddSubgroup.closure_induction (p := fun c _ ↦ ∃ u : StructureBrace X, φ u = c)
      ?_ ?_ ?_ ?_ hb
    · intro x hx
      refine ⟨StructureBrace.single ⟨x, hx⟩, ?_⟩
      rw [StructureBrace.liftToLeftBrace_single, LeftBrace.subtypeCycleSetHom_apply]
    · exact ⟨0, map_zero φ⟩
    · rintro c d _ _ ⟨uc, rfl⟩ ⟨ud, rfl⟩
      exact ⟨uc + ud, map_add φ uc ud⟩
    · rintro c _ ⟨uc, rfl⟩
      exact ⟨-uc, map_neg φ uc⟩
  have hlam : ∀ (u : StructureBrace X) (y : X),
      LeftBrace.lambda (φ u) y.1 = (StructureBrace.toPerm u y).1 := by
    intro u y
    have h1 : φ (LeftBrace.lambda u (StructureBrace.single y)) =
        LeftBrace.lambda (φ u) (φ (StructureBrace.single y)) :=
      LeftBraceHom.map_lambda φ u (StructureBrace.single y)
    rw [StructureBrace.lambda_apply_single, StructureBrace.liftToLeftBrace_single,
      StructureBrace.liftToLeftBrace_single, LeftBrace.subtypeCycleSetHom_apply,
      LeftBrace.subtypeCycleSetHom_apply] at h1
    exact h1.symm
  have hker : ∀ u : StructureBrace X, φ u = 0 ↔ ψ u = 0 := by
    intro u
    constructor
    · intro hφ0
      have hφ1 : φ u = 1 := hφ0.trans LeftBrace.one_eq_zero.symm
      have hperm1 : StructureBrace.toPerm u = 1 := by
        ext y
        rw [← hlam u y, hφ1, LeftBrace.lambda_one_apply]
        rfl
      have hψ1 : ψ u = 1 := by
        apply PermGroupBrace.ext_toPerm
        rw [PermGroupBrace.toPerm_structureToPermGroupBrace, hperm1, PermGroupBrace.toPerm_one]
      exact hψ1.trans LeftBrace.one_eq_zero
    · intro hψ0
      have hψ1 : ψ u = 1 := hψ0.trans LeftBrace.one_eq_zero.symm
      have hperm1 : StructureBrace.toPerm u = 1 := by
        have h := congrArg PermGroupBrace.toPerm hψ1
        rwa [PermGroupBrace.toPerm_structureToPermGroupBrace, PermGroupBrace.toPerm_one] at h
      have hsoc_mem : φ u ∈ LeftBrace.socle B := by
        rw [LeftBrace.mem_socle_iff_lambda_apply]
        intro b
        have hb : b ∈ AddSubgroup.closure X := by
          rw [(LeftBrace.isCycleBase_iff.mp (LeftBrace.isTransitiveCycleBase_iff.mp hX).1).2]
          exact True.intro
        refine AddSubgroup.closure_induction
          (p := fun c _ ↦ LeftBrace.lambda (φ u) c = c) ?_ ?_ ?_ ?_ hb
        · intro x hx
          rw [hlam u ⟨x, hx⟩, hperm1]
          rfl
        · exact map_zero (LeftBrace.lambda (φ u)).toAdd
        · intro c d _ _ ihc ihd
          rw [map_add, ihc, ihd]
        · intro c _ ihc
          rw [map_neg, ihc]
      rw [hsoc, Subgroup.mem_bot] at hsoc_mem
      exact hsoc_mem.trans LeftBrace.one_eq_zero
  have hwd : ∀ u v : StructureBrace X, ψ u = ψ v → φ u = φ v := by
    intro u v huv
    have hsub0 : ψ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hφsub : φ (u - v) = 0 := (hker (u - v)).mpr hsub0
    rw [map_sub] at hφsub
    exact sub_eq_zero.mp hφsub
  let f : PermGroupBrace X → B := fun g ↦ φ (Function.surjInv hψ_surj g)
  have hf_comp : ∀ u : StructureBrace X, f (ψ u) = φ u := fun u ↦
    hwd _ u (Function.surjInv_eq hψ_surj (ψ u))
  have hf_bij : Function.Bijective f := by
    refine ⟨fun g₁ g₂ hfg ↦ ?_, fun b ↦ ?_⟩
    · rcases hψ_surj g₁ with ⟨u₁, rfl⟩
      rcases hψ_surj g₂ with ⟨u₂, rfl⟩
      rw [hf_comp, hf_comp] at hfg
      have hsub : φ (u₁ - u₂) = 0 := by rw [map_sub, hfg, sub_self]
      have hψsub : ψ (u₁ - u₂) = 0 := (hker (u₁ - u₂)).mp hsub
      rw [map_sub] at hψsub
      exact sub_eq_zero.mp hψsub
    · rcases hφ_surj b with ⟨u, rfl⟩
      exact ⟨ψ u, hf_comp u⟩
  exact
    { toEquiv := Equiv.ofBijective f hf_bij
      map_add' := fun g₁ g₂ ↦ by
        rcases hψ_surj g₁ with ⟨u₁, rfl⟩
        rcases hψ_surj g₂ with ⟨u₂, rfl⟩
        change f (ψ u₁ + ψ u₂) = f (ψ u₁) + f (ψ u₂)
        rw [← map_add ψ, hf_comp, hf_comp, hf_comp, map_add]
      map_mul' := fun g₁ g₂ ↦ by
        rcases hψ_surj g₁ with ⟨u₁, rfl⟩
        rcases hψ_surj g₂ with ⟨u₂, rfl⟩
        change f (ψ u₁ * ψ u₂) = f (ψ u₁) * f (ψ u₂)
        rw [← map_mul ψ, hf_comp, hf_comp, hf_comp, map_mul] }

/-- Evaluation of `permGroupBraceEquivOfTransitiveCycleBase` on `ofSigmaInv x`. -/
@[simp]
theorem permGroupBraceEquivOfTransitiveCycleBase_ofSigmaInv {B : Type*} [LeftBrace B] [Finite B]
    {X : Set B} [LeftBrace.IsLambdaInvariant X]
    (hsoc : LeftBrace.socle B = ⊥) (hX : LeftBrace.IsTransitiveCycleBase X) (x : X) :
    permGroupBraceEquivOfTransitiveCycleBase hsoc hX (PermGroupBrace.ofSigmaInv x) = x.1 := by
  have hψ_surj : Function.Surjective (PermGroupBrace.structureToPermGroupBrace (X := X)) :=
    PermGroupBrace.structureToPermGroupBrace_surjective
  have h1 : PermGroupBrace.structureToPermGroupBrace (StructureBrace.single x) =
      PermGroupBrace.ofSigmaInv x :=
    PermGroupBrace.structureToPermGroupBrace_single x
  have hφ : StructureBrace.liftToLeftBrace (LeftBrace.subtypeCycleSetHom X)
      (StructureBrace.single x) = x.1 := by
    rw [StructureBrace.liftToLeftBrace_single, LeftBrace.subtypeCycleSetHom_apply]
  change StructureBrace.liftToLeftBrace (LeftBrace.subtypeCycleSetHom X)
      (Function.surjInv hψ_surj (PermGroupBrace.ofSigmaInv x)) = x.1
  set u := Function.surjInv hψ_surj (PermGroupBrace.ofSigmaInv x)
  have hu : PermGroupBrace.structureToPermGroupBrace u =
      PermGroupBrace.structureToPermGroupBrace (StructureBrace.single x) := by
    rw [h1]
    exact Function.surjInv_eq hψ_surj (PermGroupBrace.ofSigmaInv x)
  -- Since `u` and `single x` have the same image under `structureToPermGroupBrace`, they have
  -- the same image under `liftToLeftBrace`.
  have hperm : StructureBrace.toPerm (u - StructureBrace.single x) = 1 := by
    have hsub : PermGroupBrace.structureToPermGroupBrace (u - StructureBrace.single x) = 1 := by
      rw [map_sub, hu, sub_self, LeftBrace.one_eq_zero]
    have htp := congrArg PermGroupBrace.toPerm hsub
    rwa [PermGroupBrace.toPerm_structureToPermGroupBrace, PermGroupBrace.toPerm_one] at htp
  let φ := StructureBrace.liftToLeftBrace (LeftBrace.subtypeCycleSetHom X)
  have hsoc_mem : φ (u - StructureBrace.single x) ∈ LeftBrace.socle B := by
    rw [LeftBrace.mem_socle_iff_lambda_apply]
    intro b
    have hb : b ∈ AddSubgroup.closure X := by
      rw [(LeftBrace.isCycleBase_iff.mp (LeftBrace.isTransitiveCycleBase_iff.mp hX).1).2]
      exact True.intro
    refine AddSubgroup.closure_induction
      (p := fun c _ ↦ LeftBrace.lambda (φ (u - StructureBrace.single x)) c = c) ?_ ?_ ?_ ?_ hb
    · intro y hy
      have hlam : φ (LeftBrace.lambda (u - StructureBrace.single x)
          (StructureBrace.single ⟨y, hy⟩)) =
          LeftBrace.lambda (φ (u - StructureBrace.single x)) y := by
        rw [LeftBraceHom.map_lambda, StructureBrace.liftToLeftBrace_single,
          LeftBrace.subtypeCycleSetHom_apply]
      rw [← hlam, StructureBrace.lambda_apply_single, hperm, Equiv.Perm.one_apply,
        StructureBrace.liftToLeftBrace_single, LeftBrace.subtypeCycleSetHom_apply]
    · exact map_zero (LeftBrace.lambda _).toAdd
    · intro c d _ _ ihc ihd; rw [map_add, ihc, ihd]
    · intro c _ ihc; rw [map_neg, ihc]
  rw [hsoc, Subgroup.mem_bot] at hsoc_mem
  have h0 : φ (u - StructureBrace.single x) = 0 := hsoc_mem.trans LeftBrace.one_eq_zero
  rw [map_sub] at h0
  exact (sub_eq_zero.mp h0).trans hφ

/-! ### Lemma `preid`: Unique Minimal Ideal of `𝒢(X)` (Cedó–Okniński, Prop. 4.3) -/

/-- For a finite non-degenerate simple cycle set `X` of non-prime cardinality, the canonical ideal
of `𝒢(X)` generated additively by `{σ_x - σ_y | x, y ∈ X}` (equivalently
`{σ_x⁻¹ - σ_y⁻¹ | x, y ∈ X}`). -/
noncomputable def minimalIdealOfSimple {X : Type*} [CycleSet X] [Finite X] [IsNondegenerate X]
    (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime) :
    Subgroup (PermGroupBrace X) :=
  have hgt2 : 2 < Nat.card X := by
    have : Nontrivial X := (CycleSet.isSimple_iff.mp hsimp).1
    have hgt1 : 1 < Nat.card X := Finite.one_lt_card
    by_contra hle
    have h2 : Nat.card X = 2 := by omega
    exact hnp (h2 ▸ Nat.prime_two)
  have hind : IsIndecomposable X := hsimp.isIndecomposable hgt2
  LeftBrace.congruenceIdeal (Set.range (PermGroupBrace.ofSigmaInv (X := X)))
    (LeftBrace.isTransitiveCycleBase_iff.mp (isTransitiveCycleBase_range_ofSigmaInv hind)).1 ⊤

/-- The underlying additive subgroup of `minimalIdealOfSimple` is generated by
`{σ_x - σ_y | x, y ∈ X}`. -/
theorem minimalIdealOfSimple_eq_closure_sub_ofSigma {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime) :
    (minimalIdealOfSimple hsimp hnp : Set (PermGroupBrace X)) =
      (AddSubgroup.closure
        {a : PermGroupBrace X |
          ∃ x y : X, a = PermGroupBrace.ofSigma x - PermGroupBrace.ofSigma y} :
        Set (PermGroupBrace X)) := by
  have hset :
      {a : PermGroupBrace X |
        ∃ x y : Set.range (PermGroupBrace.ofSigmaInv (X := X)),
          (⊤ : Setoid (Set.range (PermGroupBrace.ofSigmaInv (X := X)))) x y ∧ a = x.1 - y.1} =
      {a : PermGroupBrace X |
        ∃ x y : X, a = PermGroupBrace.ofSigma x - PermGroupBrace.ofSigma y} := by
    rw [PermGroupBrace.range_sub_ofSigma_eq_range_sub_ofSigmaInv]
    ext a
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, ⟨_, ⟨y, rfl⟩⟩, _, rfl⟩
      exact ⟨x, y, rfl⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨⟨PermGroupBrace.ofSigmaInv x, ⟨x, rfl⟩⟩,
        ⟨PermGroupBrace.ofSigmaInv y, ⟨y, rfl⟩⟩, True.intro, rfl⟩
  ext u
  simp only [SetLike.mem_coe, minimalIdealOfSimple, LeftBrace.mem_congruenceIdeal_iff,
    LeftBrace.congruenceAddSubgroup_def, hset]

/-- `minimalIdealOfSimple` is an ideal of `PermGroupBrace X`. -/
theorem isIdeal_minimalIdealOfSimple {X : Type*} [CycleSet X] [Finite X] [IsNondegenerate X]
    (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime) :
    LeftBrace.IsIdeal (minimalIdealOfSimple hsimp hnp) := by
  have hgt2 : 2 < Nat.card X := by
    have : Nontrivial X := (CycleSet.isSimple_iff.mp hsimp).1
    have hgt1 : 1 < Nat.card X := Finite.one_lt_card
    by_contra hle
    have h2 : Nat.card X = 2 := by omega
    exact hnp (h2 ▸ Nat.prime_two)
  exact LeftBrace.isIdeal_congruenceIdeal _
    (LeftBrace.isTransitiveCycleBase_iff.mp
      (isTransitiveCycleBase_range_ofSigmaInv (hsimp.isIndecomposable hgt2))).1 ⊤

/-- Lemma (`preid`, `main.tex:297-299`; Cedó–Okniński, Proposition 4.3):
Let `X` be a finite non-degenerate simple cycle set whose cardinality is not prime. Then
`I := minimalIdealOfSimple hsimp hnp` is the unique minimal ideal of `𝒢(X)`, equals the additive
subgroup generated by `{σ_x - σ_y | x, y ∈ X}`, is contained in every non-trivial ideal of `𝒢(X)`,
and the quotient `𝒢(X) / I` is a trivial cyclic left brace. -/
theorem unique_minimal_ideal_and_quotient_of_simple_not_prime {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime) :
    let I := minimalIdealOfSimple hsimp hnp
    have : LeftBrace.IsIdeal I := isIdeal_minimalIdealOfSimple hsimp hnp
    have : LeftBrace.IsLeftIdeal I := inferInstance
    have : I.Normal := inferInstance
    LeftBrace.IsMinimalIdeal I ∧
      (∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsIdeal J → J ≠ ⊥ → I ≤ J) ∧
      (∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal J → J = I) ∧
      (I : Set (PermGroupBrace X)) =
        (AddSubgroup.closure
          {a : PermGroupBrace X |
            ∃ x y : X, a = PermGroupBrace.ofSigma x - PermGroupBrace.ofSigma y} :
          Set (PermGroupBrace X)) ∧
      LeftBrace.IsTrivial (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) ∧
      IsAddCyclic (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) ∧
      IsCyclic (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) := by
  intro I
  have hI_ideal : LeftBrace.IsIdeal I := isIdeal_minimalIdealOfSimple hsimp hnp
  have : LeftBrace.IsLeftIdeal I := hI_ideal.toIsLeftIdeal
  have : I.Normal := hI_ideal.toNormal
  have : Nontrivial X := (CycleSet.isSimple_iff.mp hsimp).1
  have hgt2 : 2 < Nat.card X := by
    have hgt1 : 1 < Nat.card X := Finite.one_lt_card
    by_contra hle
    have h2 : Nat.card X = 2 := by omega
    exact hnp (h2 ▸ Nat.prime_two)
  have hind : IsIndecomposable X := hsimp.isIndecomposable hgt2
  have hirr : IsIrretractable X := hsimp.isIrretractable_of_not_prime hnp
  have hsoc : LeftBrace.socle (PermGroupBrace X) = ⊥ :=
    PermGroupBrace.socle_eq_bot_of_isIrretractable hirr
  let Y : Set (PermGroupBrace X) := Set.range (PermGroupBrace.ofSigmaInv (X := X))
  have hY : LeftBrace.IsTransitiveCycleBase Y := isTransitiveCycleBase_range_ofSigmaInv hind
  have hY_simp : CycleSet.IsSimple Y := hsimp.of_equiv (equivRangeOfSigmaInv hirr)
  have hI_ne_bot : I ≠ ⊥ := by
    rcases exists_pair_ne X with ⟨x, y, hxy⟩
    have hmem : PermGroupBrace.ofSigma x - PermGroupBrace.ofSigma y ∈ I := by
      have hset := minimalIdealOfSimple_eq_closure_sub_ofSigma hsimp hnp
      change _ ∈ (I : Set (PermGroupBrace X))
      rw [hset]
      exact AddSubgroup.subset_closure ⟨x, y, rfl⟩
    intro hbot
    rw [hbot, Subgroup.mem_bot, LeftBrace.one_eq_zero] at hmem
    have hsig : PermGroupBrace.ofSigma x = PermGroupBrace.ofSigma y := sub_eq_zero.mp hmem
    exact hxy (hirr (congrArg PermGroupBrace.toPerm hsig))
  have hI_le_all : ∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsIdeal J → J ≠ ⊥ → I ≤ J := by
    intro J hJ hJne
    have : LeftBrace.IsIdeal J := hJ
    have : IsCongruence Y (LeftBrace.idealOrbitSetoid J Y) :=
      LeftBrace.isCongruence_idealOrbitSetoid J Y
    rcases hY_simp.eq_bot_or_eq_top_of_isCongruence (LeftBrace.idealOrbitSetoid J Y) with
      hbot | htop
    · exfalso
      have hle : J ≤ LeftBrace.socle (PermGroupBrace X) :=
        LeftBrace.le_socle_of_idealOrbitSetoid_eq_bot
          (LeftBrace.isTransitiveCycleBase_iff.mp hY).1 hbot
      rw [hsoc] at hle
      exact hJne (le_antisymm hle bot_le)
    · have htrans : LeftBrace.IdealActsTransitively J Y :=
        (LeftBrace.idealOrbitSetoid_eq_top_iff J Y).mp htop
      intro u hu
      have hu' : u ∈ LeftBrace.congruenceAddSubgroup Y ⊤ :=
        (LeftBrace.mem_congruenceIdeal_iff _ _ _).mp hu
      have hsub_le :
          LeftBrace.congruenceAddSubgroup Y ⊤ ≤ LeftBrace.IsLeftIdeal.toAddSubgroup J := by
        rw [LeftBrace.congruenceAddSubgroup_def, AddSubgroup.closure_le]
        rintro _ ⟨a, b, _, rfl⟩
        rcases (LeftBrace.idealActsTransitively_iff.mp htrans) b.1 b.2 a.1 a.2 with ⟨w, hw, hwa⟩
        have hdiff : LeftBrace.lambda w b.1 - b.1 ∈ J :=
          (LeftBrace.IsLeftIdeal.isIdeal_iff_lambda_sub_mem J).mp hJ w hw b.1
        rw [hwa] at hdiff
        exact hdiff
      exact hsub_le hu'
  have hI_min : LeftBrace.IsMinimalIdeal I :=
    LeftBrace.isMinimalIdeal_iff.mpr
      ⟨hI_ideal, hI_ne_bot, fun J hJ hJne hJle ↦ le_antisymm hJle (hI_le_all J hJ hJne)⟩
  have hI_uniq : ∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal J → J = I := by
    intro J hJ
    rcases LeftBrace.isMinimalIdeal_iff.mp hJ with ⟨hJ1, hJ2, hJ3⟩
    exact (hJ3 I hI_ideal hI_ne_bot (hI_le_all J hJ1 hJ2)).symm
  -- Quotient `𝒢(X) / I` is trivial and cyclic
  let Q := PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I
  let q : LeftBraceHom (PermGroupBrace X) Q := LeftBrace.Quotient.mk I
  have hq_surj : Function.Surjective q := LeftBrace.Quotient.mk_surjective I
  let x₀ : X := Classical.arbitrary X
  have hq_eq : ∀ x : X, q (PermGroupBrace.ofSigmaInv x) = q (PermGroupBrace.ofSigmaInv x₀) := by
    intro x
    have hdiff : PermGroupBrace.ofSigmaInv x - PermGroupBrace.ofSigmaInv x₀ ∈ I := by
      dsimp only [I, minimalIdealOfSimple]
      rw [LeftBrace.mem_congruenceIdeal_iff, LeftBrace.congruenceAddSubgroup_def]
      exact AddSubgroup.subset_closure ⟨⟨PermGroupBrace.ofSigmaInv x, ⟨x, rfl⟩⟩,
        ⟨PermGroupBrace.ofSigmaInv x₀, ⟨x₀, rfl⟩⟩, True.intro, rfl⟩
    have h0 : q (PermGroupBrace.ofSigmaInv x - PermGroupBrace.ofSigmaInv x₀) = 0 :=
      (LeftBrace.Quotient.mk_eq_zero_iff I).mpr hdiff
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hq_addCyc : ∀ z : Q, z ∈ AddSubgroup.zmultiples (q (PermGroupBrace.ofSigmaInv x₀)) := by
    intro z
    rcases hq_surj z with ⟨a, rfl⟩
    have ha : a ∈ AddSubgroup.closure Y := by
      rw [(LeftBrace.isCycleBase_iff.mp (LeftBrace.isTransitiveCycleBase_iff.mp hY).1).2]
      exact True.intro
    refine AddSubgroup.closure_induction
      (p := fun b _ ↦ q b ∈ AddSubgroup.zmultiples (q (PermGroupBrace.ofSigmaInv x₀)))
      ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, rfl⟩
      rw [hq_eq x]
      exact AddSubgroup.mem_zmultiples _
    · rw [map_zero]
      exact AddSubgroup.zero_mem _
    · intro b c _ _ ihb ihc
      rw [map_add]
      exact AddSubgroup.add_mem _ ihb ihc
    · intro b _ ihb
      rw [map_neg]
      exact AddSubgroup.neg_mem _ ihb
  have hQ_addCyc : IsAddCyclic Q := ⟨⟨q (PermGroupBrace.ofSigmaInv x₀), hq_addCyc⟩⟩
  have hQ_triv : LeftBrace.IsTrivial Q := by
    rw [LeftBrace.isTrivial_iff_socle_eq_top, eq_top_iff]
    intro z _
    rcases hq_surj z with ⟨a, rfl⟩
    rw [LeftBrace.mem_socle_iff_lambda_apply]
    intro w
    rcases AddSubgroup.mem_zmultiples_iff.mp (hq_addCyc w) with ⟨k, rfl⟩
    rw [map_zsmul]
    congr 1
    rw [← LeftBraceHom.map_lambda q, PermGroupBrace.lambda_ofSigmaInv, hq_eq]
  have hQ_cyc : IsCyclic Q := by
    refine ⟨⟨q (PermGroupBrace.ofSigmaInv x₀), fun z ↦ ?_⟩⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp (hq_addCyc z) with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    have hpow : ∀ n : ℕ, (q (PermGroupBrace.ofSigmaInv x₀)) ^ n =
        n • q (PermGroupBrace.ofSigmaInv x₀) := by
      intro n
      induction n with
      | zero => rw [pow_zero, zero_nsmul, LeftBrace.one_eq_zero]
      | succ n ih =>
        rw [pow_succ, succ_nsmul, ih, LeftBrace.isTrivial_iff.mp hQ_triv]
    have hinv : ∀ u : Q, u⁻¹ = -u := fun u ↦ by
      have h1 : u * (-u) = 1 := by
        rw [LeftBrace.isTrivial_iff.mp hQ_triv, add_neg_cancel, LeftBrace.one_eq_zero]
      exact eq_inv_of_mul_eq_one_right h1 |>.symm
    cases k with
    | ofNat n =>
      simpa using hpow n
    | negSucc n =>
      dsimp only
      rw [zpow_negSucc, negSucc_zsmul, hpow (n + 1), hinv]
  exact ⟨hI_min, hI_le_all, hI_uniq, minimalIdealOfSimple_eq_closure_sub_ofSigma hsimp hnp,
    hQ_triv, hQ_addCyc, hQ_cyc⟩

/-! ### Ideal-Order Helpers Derived from Lemma `preid` for Section 3 -/

/-- For a finite non-degenerate simple cycle set `X` of non-prime size, the cardinality of the
quotient `𝒢(X) / I` divides `orderOf (sigma x)` for every `x : X`. -/
theorem quotient_minimalIdeal_card_dvd_orderOf {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime) (x : X) :
    let I := minimalIdealOfSimple hsimp hnp
    have : LeftBrace.IsIdeal I := isIdeal_minimalIdealOfSimple hsimp hnp
    Nat.card (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) ∣ orderOf (sigma x) := by
  intro I
  have hI_ideal : LeftBrace.IsIdeal I := isIdeal_minimalIdealOfSimple hsimp hnp
  have : LeftBrace.IsLeftIdeal I := hI_ideal.toIsLeftIdeal
  have : I.Normal := hI_ideal.toNormal
  rcases unique_minimal_ideal_and_quotient_of_simple_not_prime hsimp hnp with
    ⟨_, _, _, _, htriv, _, _⟩
  let Q := PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I
  let q : LeftBraceHom (PermGroupBrace X) Q := LeftBrace.Quotient.mk I
  have hgt2 : 2 < Nat.card X := by
    have : Nontrivial X := (CycleSet.isSimple_iff.mp hsimp).1
    have hgt1 : 1 < Nat.card X := Finite.one_lt_card
    by_contra hle
    have h2 : Nat.card X = 2 := by omega
    exact hnp (h2 ▸ Nat.prime_two)
  have hY : LeftBrace.IsTransitiveCycleBase (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
    isTransitiveCycleBase_range_ofSigmaInv (hsimp.isIndecomposable hgt2)
  have hq_eq : ∀ y : X, q (PermGroupBrace.ofSigmaInv y) = q (PermGroupBrace.ofSigmaInv x) := by
    intro y
    have hdiff : PermGroupBrace.ofSigmaInv y - PermGroupBrace.ofSigmaInv x ∈ I := by
      dsimp only [I, minimalIdealOfSimple]
      rw [LeftBrace.mem_congruenceIdeal_iff, LeftBrace.congruenceAddSubgroup_def]
      exact AddSubgroup.subset_closure ⟨⟨PermGroupBrace.ofSigmaInv y, ⟨y, rfl⟩⟩,
        ⟨PermGroupBrace.ofSigmaInv x, ⟨x, rfl⟩⟩, True.intro, rfl⟩
    have h0 : q (PermGroupBrace.ofSigmaInv y - PermGroupBrace.ofSigmaInv x) = 0 :=
      (LeftBrace.Quotient.mk_eq_zero_iff I).mpr hdiff
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hgen : Subgroup.zpowers (q (PermGroupBrace.ofSigmaInv x)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rcases LeftBrace.Quotient.mk_surjective I z with ⟨a, rfl⟩
    have ha : a ∈ AddSubgroup.closure (Set.range (PermGroupBrace.ofSigmaInv (X := X))) := by
      rw [(LeftBrace.isCycleBase_iff.mp (LeftBrace.isTransitiveCycleBase_iff.mp hY).1).2]
      exact True.intro
    have hz : q a ∈ AddSubgroup.zmultiples (q (PermGroupBrace.ofSigmaInv x)) := by
      refine AddSubgroup.closure_induction
        (p := fun b _ ↦ q b ∈ AddSubgroup.zmultiples (q (PermGroupBrace.ofSigmaInv x)))
        ?_ ?_ ?_ ?_ ha
      · rintro _ ⟨y, rfl⟩; rw [hq_eq y]; exact AddSubgroup.mem_zmultiples _
      · rw [map_zero]; exact AddSubgroup.zero_mem _
      · intro b c _ _ ihb ihc; rw [map_add]; exact AddSubgroup.add_mem _ ihb ihc
      · intro b _ ihb; rw [map_neg]; exact AddSubgroup.neg_mem _ ihb
    rcases AddSubgroup.mem_zmultiples_iff.mp hz with ⟨k, hk⟩
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨k, ?_⟩
    have hpow : ∀ n : ℕ, (q (PermGroupBrace.ofSigmaInv x)) ^ n =
        n • q (PermGroupBrace.ofSigmaInv x) := by
      intro n
      induction n with
      | zero => rw [pow_zero, zero_nsmul, LeftBrace.one_eq_zero]
      | succ n ih => rw [pow_succ, succ_nsmul, ih, LeftBrace.isTrivial_iff.mp htriv]
    have hinv : ∀ u : Q, u⁻¹ = -u := fun u ↦ by
      have h1 : u * (-u) = 1 := by
        rw [LeftBrace.isTrivial_iff.mp htriv, add_neg_cancel, LeftBrace.one_eq_zero]
      exact (eq_inv_of_mul_eq_one_right h1).symm
    cases k with
    | ofNat n => simpa [hpow n] using hk
    | negSucc n =>
      rw [zpow_negSucc, hpow (n + 1), hinv]
      simpa [negSucc_zsmul] using hk
  have hcardQ : Nat.card Q = orderOf (q (PermGroupBrace.ofSigmaInv x)) := by
    rw [← Nat.card_zpowers, hgen]
    exact (Nat.card_congr (Equiv.Set.univ Q)).symm
  change Nat.card Q ∣ orderOf (sigma x)
  rw [hcardQ]
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  have hpow1 : (PermGroupBrace.ofSigmaInv x) ^ orderOf (sigma x) = 1 := by
    apply PermGroupBrace.ext_toPerm
    have hto : ((PermGroupBrace.ofSigmaInv x) ^ orderOf (sigma x)).toPerm =
        (sigma x)⁻¹ ^ orderOf (sigma x) := by
      clear hgen hcardQ hq_eq hY htriv
      induction orderOf (sigma x) with
      | zero => rw [pow_zero, pow_zero, PermGroupBrace.toPerm_one]
      | succ n ih =>
        rw [pow_succ, pow_succ, PermGroupBrace.toPerm_mul, ih, PermGroupBrace.toPerm_ofSigmaInv]
        rfl
    rw [hto, inv_pow, pow_orderOf_eq_one, inv_one, PermGroupBrace.toPerm_one]
  rw [hpow1, map_one]

/-- If a finite non-degenerate simple cycle set `X` of non-prime size has two elements `x₁, x₂`
with coprime `orderOf (sigma x₁)` and `orderOf (sigma x₂)`, then `𝒢(X)` is a simple left brace. -/
theorem isSimple_permGroupBrace_of_coprime_orders {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime)
    {x₁ x₂ : X} (hcop : Nat.Coprime (orderOf (sigma x₁)) (orderOf (sigma x₂))) :
    LeftBrace.IsSimple (PermGroupBrace X) := by
  let I := minimalIdealOfSimple hsimp hnp
  have hI_ideal : LeftBrace.IsIdeal I := isIdeal_minimalIdealOfSimple hsimp hnp
  have : LeftBrace.IsLeftIdeal I := hI_ideal.toIsLeftIdeal
  have : I.Normal := hI_ideal.toNormal
  rcases unique_minimal_ideal_and_quotient_of_simple_not_prime hsimp hnp with
    ⟨hmin, hle_all, _, _, _, _, _⟩
  have h1 : Nat.card (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) ∣
      orderOf (sigma x₁) := quotient_minimalIdeal_card_dvd_orderOf hsimp hnp x₁
  have h2 : Nat.card (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) ∣
      orderOf (sigma x₂) := quotient_minimalIdeal_card_dvd_orderOf hsimp hnp x₂
  have hcard1 : Nat.card (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop h1 h2
  have hItop : I = ⊤ := by
    have : Subsingleton (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    rw [eq_top_iff]
    intro a _
    have h0 : LeftBrace.Quotient.mk I a = 0 := Subsingleton.elim _ _
    exact (LeftBrace.Quotient.mk_eq_zero_iff I).mp h0
  have : Nontrivial (PermGroupBrace X) := by
    have hne : I ≠ ⊥ := (LeftBrace.isMinimalIdeal_iff.mp hmin).2.1
    rw [hItop] at hne
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hne
    rw [eq_bot_iff]
    intro a _
    exact Subgroup.mem_bot.mpr (Subsingleton.elim a 1)
  rw [LeftBrace.isSimple_iff]
  refine ⟨inferInstance, fun J hJ ↦ ?_⟩
  by_cases hJbot : J = ⊥
  · exact Or.inl hJbot
  · right
    exact le_antisymm le_top (hItop ▸ hle_all J hJ hJbot)

/-- If a finite non-degenerate simple cycle set `X` of non-prime size admits a surjective left
brace homomorphism `𝒢(X) → TrivialLeftBrace (ZMod p)` (with `p` prime) sending every `ofSigma x`
to `1`, and some `x₀ : X` has `orderOf (sigma x₀) ∣ p`, then `I := minimalIdealOfSimple` is the
unique proper non-trivial ideal of `𝒢(X)` and has cardinality `|𝒢(X)| / p`. -/
theorem unique_proper_ideal_of_zmodHom {X : Type*} [CycleSet X] [Finite X] [IsNondegenerate X]
    {p : ℕ} (hp : p.Prime)
    (hsimp : CycleSet.IsSimple X) (hnp : ¬ (Nat.card X).Prime)
    (f : LeftBraceHom (PermGroupBrace X) (TrivialLeftBrace (ZMod p)))
    (hfsurj : Function.Surjective f)
    (hfsig : ∀ x : X, f (PermGroupBrace.ofSigma x) = TrivialLeftBrace.ofAdd (1 : ZMod p))
    (x₀ : X) (hord : orderOf (sigma x₀) ∣ p) :
    let I := minimalIdealOfSimple hsimp hnp
    LeftBrace.IsIdeal I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
      Nat.card I * p = Nat.card (PermGroupBrace X) ∧
      (∀ J : Subgroup (PermGroupBrace X),
        LeftBrace.IsIdeal J → J ≠ ⊥ → J ≠ ⊤ → J = I) := by
  intro I
  have hI_ideal : LeftBrace.IsIdeal I := isIdeal_minimalIdealOfSimple hsimp hnp
  have : LeftBrace.IsLeftIdeal I := hI_ideal.toIsLeftIdeal
  have : I.Normal := hI_ideal.toNormal
  rcases unique_minimal_ideal_and_quotient_of_simple_not_prime hsimp hnp with
    ⟨hmin, hle_all, _, hI_set, _, _, _⟩
  let K : Subgroup (PermGroupBrace X) := f.toMonoidHom.ker
  have hI_le_K : I ≤ K := by
    intro a ha
    have ha' : a ∈ AddSubgroup.closure
        {u : PermGroupBrace X |
          ∃ x y : X, u = PermGroupBrace.ofSigma x - PermGroupBrace.ofSigma y} := by
      have h1 : a ∈ (I : Set (PermGroupBrace X)) := ha
      rwa [hI_set] at h1
    change f a = 1
    rw [LeftBrace.one_eq_zero]
    refine AddSubgroup.closure_induction (p := fun u _ ↦ f u = 0) ?_ ?_ ?_ ?_ ha'
    · rintro _ ⟨x, y, rfl⟩
      rw [map_sub, hfsig x, hfsig y, sub_self]
    · exact map_zero f
    · intro u v _ _ ihu ihv; rw [map_add, ihu, ihv, add_zero]
    · intro u _ ihu; rw [map_neg, ihu, neg_zero]
  have hK_index : Nat.card K * p = Nat.card (PermGroupBrace X) := by
    have hmul := Subgroup.card_mul_index K
    have hidx : K.index = p := by
      have h1 : Nat.card (PermGroupBrace X ⧸ K) =
          Nat.card (TrivialLeftBrace (ZMod p)) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hfsurj).toEquiv
      have h2 : Nat.card (TrivialLeftBrace (ZMod p)) = p := by
        rw [Nat.card_congr (TrivialLeftBrace.equiv (ZMod p)), Nat.card_zmod]
      rw [Subgroup.index, h1, h2]
    rw [hidx] at hmul
    exact hmul
  have hQ_card : Nat.card (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) =
      I.index := by
    have hrel := LeftBrace.leftRel_eq_addLeftRel I
    have heq : (PermGroupBrace X ⧸ I) =
        (PermGroupBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup I) :=
      congrArg Quotient hrel
    rw [Subgroup.index, ← heq]
  have hI_idx_dvd : I.index ∣ p := by
    rw [← hQ_card]
    exact (quotient_minimalIdeal_card_dvd_orderOf hsimp hnp x₀).trans hord
  have hI_mul : Nat.card I * I.index = Nat.card (PermGroupBrace X) := Subgroup.card_mul_index I
  have hI_le_card : Nat.card I ≤ Nat.card K := by
    have : Fintype I := Fintype.ofFinite I
    have : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective (fun a : I ↦ (⟨a.1, hI_le_K a.2⟩ : K))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : K → PermGroupBrace X) h))
  have hI_idx_ge : p ≤ I.index := by
    have hpos : 0 < Nat.card I := Nat.card_pos
    nlinarith
  have hI_idx_eq : I.index = p := Nat.dvd_antisymm hI_idx_dvd
    (by
      rcases hp.eq_one_or_self_of_dvd I.index hI_idx_dvd with h1 | hp'
      · exfalso; have := hp.one_lt; omega
      · rw [hp'])
  have hI_card : Nat.card I * p = Nat.card (PermGroupBrace X) := by
    rwa [hI_idx_eq] at hI_mul
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hI_idx_eq
    exact hp.ne_one hI_idx_eq.symm
  refine ⟨hI_ideal, (LeftBrace.isMinimalIdeal_iff.mp hmin).2.1, hI_ne_top, hI_card,
    fun J hJ hJne hJnt ↦ ?_⟩
  have hI_le_J : I ≤ J := hle_all J hJ hJne
  have hJ_mul : Nat.card J * J.index = Nat.card (PermGroupBrace X) := Subgroup.card_mul_index J
  have hJ_idx_dvd : J.index ∣ p := by
    have hdvd := Subgroup.index_dvd_of_le hI_le_J
    rwa [hI_idx_eq] at hdvd
  rcases hp.eq_one_or_self_of_dvd J.index hJ_idx_dvd with h1 | hp'
  · exfalso
    exact hJnt (Subgroup.index_eq_one.mp h1)
  · have hcard_eq : Nat.card I = Nat.card J := by
      rw [hp'] at hJ_mul
      exact Nat.eq_of_mul_eq_mul_right hp.pos (hI_card.trans hJ_mul.symm)
    apply le_antisymm
    · intro a ha
      have : Fintype I := Fintype.ofFinite I
      have : Fintype J := Fintype.ofFinite J
      let ι : I → J := fun u ↦ ⟨u.1, hI_le_J u.2⟩
      have hι_inj : Function.Injective ι :=
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : J → PermGroupBrace X) h)
      have hι_surj : Function.Surjective ι :=
        ((Fintype.bijective_iff_injective_and_card ι).mpr
          ⟨hι_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_eq]⟩).2
      rcases hι_surj ⟨a, ha⟩ with ⟨⟨b, hb⟩, hab⟩
      have hba : b = a := congrArg Subtype.val hab
      exact hba ▸ hb
    · exact hI_le_J

/-! ### Theorem `bracestransi`: Characterization on a Left Brace with Transitive Cycle Base -/

/-- Auxiliary lemma: transporting `IsMinimalIdeal` along a `LeftBraceEquiv`. -/
private lemma leftBraceEquiv_map_isIdeal {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) {I : Subgroup A} (hI : LeftBrace.IsIdeal I) :
    LeftBrace.IsIdeal (I.map e.toMulEquiv.toMonoidHom) := by
  have : LeftBrace.IsIdeal I := hI
  have hleft : LeftBrace.IsLeftIdeal (I.map e.toMulEquiv.toMonoidHom) :=
    ⟨fun b x hx ↦ by
      rcases hx with ⟨a, ha, rfl⟩
      refine ⟨LeftBrace.lambda (e.symm b) a, LeftBrace.IsLeftIdeal.lambda_mem _ ha, ?_⟩
      change e.toLeftBraceHom (LeftBrace.lambda (e.symm b) a) = LeftBrace.lambda b (e a)
      rw [LeftBraceHom.map_lambda]
      simp⟩
  have : LeftBrace.IsLeftIdeal (I.map e.toMulEquiv.toMonoidHom) := hleft
  have hnorm : (I.map e.toMulEquiv.toMonoidHom).Normal :=
    ⟨fun x hx b ↦ by
      rcases hx with ⟨a, ha, rfl⟩
      refine ⟨e.symm b * a * (e.symm b)⁻¹, hI.toNormal.conj_mem a ha (e.symm b), ?_⟩
      change e (e.symm b * a * (e.symm b)⁻¹) = b * e a * b⁻¹
      simp⟩
  exact LeftBrace.IsIdeal.of_normal (I.map e.toMulEquiv.toMonoidHom)

/-- Auxiliary lemma: transporting `IsMinimalIdeal` along a `LeftBraceEquiv`. -/
private lemma leftBraceEquiv_map_isMinimalIdeal {A B : Type*} [LeftBrace A] [LeftBrace B]
    (e : LeftBraceEquiv A B) {I : Subgroup A} (hI : LeftBrace.IsMinimalIdeal I) :
    LeftBrace.IsMinimalIdeal (I.map e.toMulEquiv.toMonoidHom) := by
  rcases LeftBrace.isMinimalIdeal_iff.mp hI with ⟨hI1, hI2, hI3⟩
  rw [LeftBrace.isMinimalIdeal_iff]
  refine ⟨leftBraceEquiv_map_isIdeal e hI1, ?_, ?_⟩
  · intro hbot
    apply hI2
    rw [eq_bot_iff]
    intro a ha
    have hmem : e a ∈ I.map e.toMulEquiv.toMonoidHom := ⟨a, ha, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (e.toMulEquiv.injective (hmem.trans (map_one e.toMulEquiv).symm))
  · intro J hJ hJne hJle
    let J' : Subgroup A := J.map e.symm.toMulEquiv.toMonoidHom
    have hJ' : LeftBrace.IsIdeal J' := leftBraceEquiv_map_isIdeal e.symm hJ
    have hJ'ne : J' ≠ ⊥ := by
      intro hbot
      apply hJne
      rw [eq_bot_iff]
      intro b hb
      have hmem : e.symm b ∈ J' := ⟨b, hb, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.mpr
        (e.symm.toMulEquiv.injective (hmem.trans (map_one e.symm.toMulEquiv).symm))
    have hJ'le : J' ≤ I := by
      rintro a ⟨b, hb, rfl⟩
      rcases hJle hb with ⟨a', ha', heq⟩
      have h1 : e.symm b = a' := by
        rw [← heq]
        exact e.symm_apply_apply a'
      exact h1.symm ▸ ha'
    have hJ'eq : J' = I := hI3 J' hJ' hJ'ne hJ'le
    apply le_antisymm hJle
    rintro b ⟨a, ha, rfl⟩
    have ha' : a ∈ J' := hJ'eq.symm ▸ ha
    rcases ha' with ⟨b', hb', heq⟩
    have h1 : e a = b' := by
      rw [← heq]
      exact e.apply_symm_apply b'
    exact h1.symm ▸ hb'

/-- Every cycle base of a left brace with trivial socle is irretractable. -/
theorem isIrretractable_of_isCycleBase_socle_eq_bot {B : Type*} [LeftBrace B]
    {X : Set B} [LeftBrace.IsLambdaInvariant X]
    (hsoc : LeftBrace.socle B = ⊥) (hX : LeftBrace.IsCycleBase X) :
    IsIrretractable X := by
  intro x y hxy
  have hfix : ∀ z : X, LeftBrace.lambda (x.1⁻¹ * y.1) z.1 = z.1 := by
    intro z
    have h1 : sigma x ((sigma y).symm z) = z := by
      rw [hxy, Equiv.apply_symm_apply]
    have hval := congrArg Subtype.val h1
    rw [LeftBrace.sub_sigma_apply, LeftBrace.sub_sigma_symm_apply, ← LeftBrace.lambda_mul_apply]
      at hval
    exact hval
  have hsoc_mem : x.1⁻¹ * y.1 ∈ LeftBrace.socle B := by
    rw [LeftBrace.mem_socle_iff_lambda_apply]
    intro b
    have hb : b ∈ AddSubgroup.closure X := by
      rw [(LeftBrace.isCycleBase_iff.mp hX).2]; exact True.intro
    refine AddSubgroup.closure_induction
      (p := fun c _ ↦ LeftBrace.lambda (x.1⁻¹ * y.1) c = c) ?_ ?_ ?_ ?_ hb
    · intro z hz; exact hfix ⟨z, hz⟩
    · exact map_zero (LeftBrace.lambda _).toAdd
    · intro c d _ _ ihc ihd; rw [map_add, ihc, ihd]
    · intro c _ ihc; rw [map_neg, ihc]
  rw [hsoc, Subgroup.mem_bot] at hsoc_mem
  exact Subtype.ext (inv_mul_eq_one.mp hsoc_mem)

/-- Theorem (`bracestransi`, `main.tex:313-326`):
Let `B` be a finite left brace with `|B| > 1`, `Soc(B) = {0}`, and a transitive cycle base `X`.
Then the following are equivalent:
1. `X` is a simple cycle set;
2. every non-trivial ideal of `B` acts transitively on `X`;
3. `B` has a unique minimal ideal `I` and `I` acts transitively on `X`. -/
theorem isSimple_transitiveCycleBase_tfae {B : Type*} [LeftBrace B] [Finite B] [Nontrivial B]
    {X : Set B} [LeftBrace.IsLambdaInvariant X]
    (hsoc : LeftBrace.socle B = ⊥) (hX : LeftBrace.IsTransitiveCycleBase X) :
    List.TFAE
      [ CycleSet.IsSimple X,
        ∀ I : Subgroup B, LeftBrace.IsIdeal I → I ≠ ⊥ → LeftBrace.IdealActsTransitively I X,
        ∃ I : Subgroup B, LeftBrace.IsMinimalIdeal I ∧
          (∀ J : Subgroup B, LeftBrace.IsMinimalIdeal J → J = I) ∧
          LeftBrace.IdealActsTransitively I X ] := by
  have h12 : CycleSet.IsSimple X →
      ∀ I : Subgroup B, LeftBrace.IsIdeal I → I ≠ ⊥ → LeftBrace.IdealActsTransitively I X := by
    intro hsimp I hI hIne
    have : LeftBrace.IsIdeal I := hI
    have : IsCongruence X (LeftBrace.idealOrbitSetoid I X) :=
      LeftBrace.isCongruence_idealOrbitSetoid I X
    rcases hsimp.eq_bot_or_eq_top_of_isCongruence (LeftBrace.idealOrbitSetoid I X) with
      hbot | htop
    · exfalso
      have hle : I ≤ LeftBrace.socle B :=
        LeftBrace.le_socle_of_idealOrbitSetoid_eq_bot
          (LeftBrace.isTransitiveCycleBase_iff.mp hX).1 hbot
      rw [hsoc] at hle
      exact hIne (le_antisymm hle bot_le)
    · exact (LeftBrace.idealOrbitSetoid_eq_top_iff I X).mp htop
  have h21 : (∀ I : Subgroup B, LeftBrace.IsIdeal I → I ≠ ⊥ →
        LeftBrace.IdealActsTransitively I X) → CycleSet.IsSimple X := by
    intro hall
    have : Nontrivial X := hX.nontrivial_of_socle_eq_bot hsoc
    rw [CycleSet.isSimple_iff_congruence]
    refine ⟨inferInstance, fun c hc ↦ ?_⟩
    by_cases hbot : c = ⊥
    · exact Or.inl hbot
    · right
      let I : Subgroup B :=
        LeftBrace.congruenceIdeal X (LeftBrace.isTransitiveCycleBase_iff.mp hX).1 c
      have hI : LeftBrace.IsIdeal I :=
        LeftBrace.isIdeal_congruenceIdeal X (LeftBrace.isTransitiveCycleBase_iff.mp hX).1 c
      have hIne : I ≠ ⊥ := by
        have hne : ∃ x y : X, x ≠ y ∧ c x y := by
          by_contra hnone
          push Not at hnone
          apply hbot
          ext x y
          rw [Setoid.bot_def]
          exact ⟨fun h ↦ by_contra fun hneq ↦ hnone x y hneq h, fun h ↦ h ▸ c.refl x⟩
        rcases hne with ⟨x, y, hxy, hcxy⟩
        have hmem : x.1 - y.1 ∈ I := by
          rw [LeftBrace.mem_congruenceIdeal_iff, LeftBrace.congruenceAddSubgroup_def]
          exact AddSubgroup.subset_closure ⟨x, y, hcxy, rfl⟩
        intro hIbot
        rw [hIbot, Subgroup.mem_bot, LeftBrace.one_eq_zero] at hmem
        exact hxy (Subtype.ext (sub_eq_zero.mp hmem))
      have htrans : LeftBrace.IdealActsTransitively I X := hall I hI hIne
      have htop : LeftBrace.idealOrbitSetoid I X = ⊤ :=
        (LeftBrace.idealOrbitSetoid_eq_top_iff I X).mpr htrans
      have href : LeftBrace.idealOrbitSetoid I X ≤ c :=
        LeftBrace.idealOrbitSetoid_congruenceIdeal_le X
          (LeftBrace.isTransitiveCycleBase_iff.mp hX).1 c
      rw [htop] at href
      exact le_antisymm le_top href
  have h13 : CycleSet.IsSimple X →
      ∃ I : Subgroup B, LeftBrace.IsMinimalIdeal I ∧
        (∀ J : Subgroup B, LeftBrace.IsMinimalIdeal J → J = I) ∧
        LeftBrace.IdealActsTransitively I X := by
    intro hsimp
    have : Finite X := Subtype.finite
    have hind : IsIndecomposable X := hX.isIndecomposable
    have hirr : IsIrretractable X :=
      isIrretractable_of_isCycleBase_socle_eq_bot hsoc
        (LeftBrace.isTransitiveCycleBase_iff.mp hX).1
    have hnp : ¬ (Nat.card X).Prime := fun hp ↦
      (isRetractable_iff.mp (isRetractable_of_isIndecomposable_of_prime hind hp)) hirr
    rcases unique_minimal_ideal_and_quotient_of_simple_not_prime hsimp hnp with
      ⟨hI0_min, _, hI0_uniq, _, _, _, _⟩
    let e : LeftBraceEquiv (PermGroupBrace X) B :=
      permGroupBraceEquivOfTransitiveCycleBase hsoc hX
    let I : Subgroup B := (minimalIdealOfSimple hsimp hnp).map e.toMulEquiv.toMonoidHom
    have hI_min : LeftBrace.IsMinimalIdeal I := leftBraceEquiv_map_isMinimalIdeal e hI0_min
    refine ⟨I, hI_min, fun J hJ ↦ ?_,
      h12 hsimp I (LeftBrace.isMinimalIdeal_iff.mp hI_min).1
        (LeftBrace.isMinimalIdeal_iff.mp hI_min).2.1⟩
    have hJ0_min : LeftBrace.IsMinimalIdeal (J.map e.symm.toMulEquiv.toMonoidHom) :=
      leftBraceEquiv_map_isMinimalIdeal e.symm hJ
    have hJ0_eq : J.map e.symm.toMulEquiv.toMonoidHom = minimalIdealOfSimple hsimp hnp :=
      hI0_uniq _ hJ0_min
    ext b
    constructor
    · intro hb
      have hb0 : e.symm b ∈ minimalIdealOfSimple hsimp hnp := hJ0_eq ▸ ⟨b, hb, rfl⟩
      exact ⟨e.symm b, hb0, e.apply_symm_apply b⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ J.map e.symm.toMulEquiv.toMonoidHom := hJ0_eq.symm ▸ ha
      rcases ha' with ⟨b', hb', heq⟩
      have h1 : e a = b' := by
        rw [← heq]
        exact e.apply_symm_apply b'
      exact h1.symm ▸ hb'
  have h32 : (∃ I : Subgroup B, LeftBrace.IsMinimalIdeal I ∧
        (∀ J : Subgroup B, LeftBrace.IsMinimalIdeal J → J = I) ∧
        LeftBrace.IdealActsTransitively I X) →
      ∀ J : Subgroup B, LeftBrace.IsIdeal J → J ≠ ⊥ → LeftBrace.IdealActsTransitively J X := by
    rintro ⟨I, _, hIuniq, hItrans⟩ J hJ hJne
    rcases LeftBrace.exists_isMinimalIdeal_le hJ hJne with ⟨K, hKmin, hKle⟩
    have hKI : K = I := hIuniq K hKmin
    rw [LeftBrace.idealActsTransitively_iff]
    intro x hx y hy
    rcases (LeftBrace.idealActsTransitively_iff.mp hItrans) x hx y hy with ⟨u, hu, hux⟩
    exact ⟨u, hKle (hKI.symm ▸ hu), hux⟩
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish

/-! ### Corollary `corcedo`: Simple Non-Trivial Left Braces Yield Simple Cycle Sets -/

/-- Corollary (`corcedo`, `main.tex:330-336`; Cedó–Okniński 2022, Theorem 5.1):
Let `B` be a finite simple non-trivial left brace having a transitive cycle base `X`.
Then `X` is a simple cycle set. -/
theorem isSimple_of_simple_nontrivial_leftBrace {B : Type*} [LeftBrace B] [Finite B]
    (hBsimp : LeftBrace.IsSimple B) (hBntriv : ¬ LeftBrace.IsTrivial B)
    {X : Set B} [LeftBrace.IsLambdaInvariant X] (hX : LeftBrace.IsTransitiveCycleBase X) :
    CycleSet.IsSimple X := by
  have : Nontrivial B := (LeftBrace.isSimple_iff.mp hBsimp).1
  have hsoc : LeftBrace.socle B = ⊥ := by
    rcases (LeftBrace.isSimple_iff.mp hBsimp).2 (LeftBrace.socle B) inferInstance with
      hbot | htop
    · exact hbot
    · exact (hBntriv ((LeftBrace.isTrivial_iff_socle_eq_top (A := B)).mpr htop)).elim
  have htfae := isSimple_transitiveCycleBase_tfae hsoc hX
  refine (htfae.out 1 2).mpr ?_
  intro I hI hIne
  have hItop : I = ⊤ := by
    rcases (LeftBrace.isSimple_iff.mp hBsimp).2 I hI with hbot | htop
    · exact (hIne hbot).elim
    · exact htop
  rw [LeftBrace.idealActsTransitively_iff]
  intro x hx y hy
  rcases (LeftBrace.isTransitiveCycleBase_iff.mp hX).2.2 x hx y hy with ⟨a, ha⟩
  exact ⟨a, hItop.symm ▸ Subgroup.mem_top a, ha⟩

/-! ### Main Characterization Corollary (`main.tex:340-364`) -/

/-- First part of the main characterization corollary (`main.tex:340-341`):
Every cycle set of size `2` is simple. -/
theorem isSimple_of_card_two {X : Type*} [CycleSet X] (hcard : Nat.card X = 2) :
    CycleSet.IsSimple X :=
  CycleSet.isSimple_of_natCard_eq_two hcard

/-- Equivalence between `I` acting transitively on `X` as permutations and `I` acting transitively
via `λ` on the transitive cycle base `{σ_x⁻¹ | x ∈ X}` when `X` is irretractable. -/
theorem permAction_transitive_iff_idealActsTransitively {X : Type*} [CycleSet X]
    [IsNondegenerate X] (hirr : IsIrretractable X) (I : Subgroup (PermGroupBrace X)) :
    (∀ x y : X, ∃ g ∈ I, g.toPerm x = y) ↔
      LeftBrace.IdealActsTransitively I (Set.range (PermGroupBrace.ofSigmaInv (X := X))) := by
  rw [LeftBrace.idealActsTransitively_iff]
  constructor
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rcases h x y with ⟨g, hg, hgx⟩
    refine ⟨g, hg, ?_⟩
    rw [PermGroupBrace.lambda_ofSigmaInv, hgx]
  · intro h x y
    rcases h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ with ⟨g, hg, hgx⟩
    rw [PermGroupBrace.lambda_ofSigmaInv] at hgx
    refine ⟨g, hg, hirr ?_⟩
    have h1 : (sigma (g.toPerm x)).symm = (sigma y).symm := by
      have h0 := congrArg PermGroupBrace.toPerm hgx
      rwa [PermGroupBrace.toPerm_ofSigmaInv, PermGroupBrace.toPerm_ofSigmaInv] at h0
    exact inv_injective (show (sigma (g.toPerm x))⁻¹ = (sigma y)⁻¹ from h1)

/-- Main characterization corollary (`main.tex:340-364`):
Let `X` be a finite non-degenerate cycle set with `|X| > 2`. Then the following are equivalent:
1. `X` is a simple cycle set;
2. `X` is the unique indecomposable cycle set of prime size `p` (isomorphic to `ZMod p` for some
   prime `p`), or `X` is irretractable and indecomposable and every non-trivial ideal of `𝒢(X)`
   acts transitively on `X`;
3. `X` is the unique indecomposable cycle set of prime size `p` (isomorphic to `ZMod p` for some
   prime `p`), or `X` is irretractable and indecomposable and `𝒢(X)` has a unique minimal ideal `I`
   that acts transitively on `X`. -/
theorem isSimple_cycleSet_characterization_tfae {X : Type*} [CycleSet X] [Finite X]
    [IsNondegenerate X] (hcard : 2 < Nat.card X) :
    List.TFAE
      [ CycleSet.IsSimple X,
        (∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
          (IsIrretractable X ∧ IsIndecomposable X ∧
            ∀ I : Subgroup (PermGroupBrace X), LeftBrace.IsIdeal I → I ≠ ⊥ →
              ∀ x y : X, ∃ g ∈ I, g.toPerm x = y),
        (∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
          (IsIrretractable X ∧ IsIndecomposable X ∧
            ∃ I : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal I ∧
              (∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal J → J = I) ∧
              ∀ x y : X, ∃ g ∈ I, g.toPerm x = y) ] := by
  have h12 : CycleSet.IsSimple X →
      (∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
        (IsIrretractable X ∧ IsIndecomposable X ∧
          ∀ I : Subgroup (PermGroupBrace X), LeftBrace.IsIdeal I → I ≠ ⊥ →
            ∀ x y : X, ∃ g ∈ I, g.toPerm x = y) := by
    intro hsimp
    have hind : IsIndecomposable X := hsimp.isIndecomposable hcard
    by_cases hp : (Nat.card X).Prime
    · left
      exact ⟨Nat.card X, hp, nonempty_equiv_zmod_of_isIndecomposable_of_prime hind hp⟩
    · right
      have hirr : IsIrretractable X := hsimp.isIrretractable_of_not_prime hp
      have hsoc : LeftBrace.socle (PermGroupBrace X) = ⊥ :=
        PermGroupBrace.socle_eq_bot_of_isIrretractable hirr
      have hY : LeftBrace.IsTransitiveCycleBase
          (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
        isTransitiveCycleBase_range_ofSigmaInv hind
      have hYsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
        hsimp.of_equiv (equivRangeOfSigmaInv hirr)
      have : Nontrivial (PermGroupBrace X) := by
        have : Nontrivial X := (CycleSet.isSimple_iff.mp hsimp).1
        rcases exists_pair_ne X with ⟨x, y, hxy⟩
        refine ⟨⟨PermGroupBrace.ofSigma x, PermGroupBrace.ofSigma y, fun h ↦ ?_⟩⟩
        exact hxy (hirr (congrArg PermGroupBrace.toPerm h))
      have htfae := isSimple_transitiveCycleBase_tfae hsoc hY
      have hall := (htfae.out 1 2).mp hYsimp
      exact ⟨hirr, hind, fun I hI hIne ↦
        (permAction_transitive_iff_idealActsTransitively hirr I).mpr (hall I hI hIne)⟩
  have h13 : CycleSet.IsSimple X →
      (∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
        (IsIrretractable X ∧ IsIndecomposable X ∧
          ∃ I : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal I ∧
            (∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal J → J = I) ∧
            ∀ x y : X, ∃ g ∈ I, g.toPerm x = y) := by
    intro hsimp
    have hind : IsIndecomposable X := hsimp.isIndecomposable hcard
    by_cases hp : (Nat.card X).Prime
    · left
      exact ⟨Nat.card X, hp, nonempty_equiv_zmod_of_isIndecomposable_of_prime hind hp⟩
    · right
      have hirr : IsIrretractable X := hsimp.isIrretractable_of_not_prime hp
      have hsoc : LeftBrace.socle (PermGroupBrace X) = ⊥ :=
        PermGroupBrace.socle_eq_bot_of_isIrretractable hirr
      have hY : LeftBrace.IsTransitiveCycleBase
          (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
        isTransitiveCycleBase_range_ofSigmaInv hind
      have hYsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
        hsimp.of_equiv (equivRangeOfSigmaInv hirr)
      have : Nontrivial (PermGroupBrace X) := by
        have : Nontrivial X := (CycleSet.isSimple_iff.mp hsimp).1
        rcases exists_pair_ne X with ⟨x, y, hxy⟩
        refine ⟨⟨PermGroupBrace.ofSigma x, PermGroupBrace.ofSigma y, fun h ↦ ?_⟩⟩
        exact hxy (hirr (congrArg PermGroupBrace.toPerm h))
      have htfae := isSimple_transitiveCycleBase_tfae hsoc hY
      rcases (htfae.out 1 3).mp hYsimp with ⟨I, hImin, hIuniq, hItrans⟩
      exact ⟨hirr, hind, I, hImin, hIuniq,
        (permAction_transitive_iff_idealActsTransitively hirr I).mpr hItrans⟩
  have h21 :
      ((∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
        (IsIrretractable X ∧ IsIndecomposable X ∧
          ∀ I : Subgroup (PermGroupBrace X), LeftBrace.IsIdeal I → I ≠ ⊥ →
            ∀ x y : X, ∃ g ∈ I, g.toPerm x = y)) → CycleSet.IsSimple X := by
    rintro (⟨p, hp, ⟨e⟩⟩ | ⟨hirr, hind, hall⟩)
    · exact (@CycleSet.isSimple_congr X _ (ZMod p) (CycleSet.zmod p) e).mpr
        (isSimple_zmod_of_prime hp)
    · have hsoc : LeftBrace.socle (PermGroupBrace X) = ⊥ :=
        PermGroupBrace.socle_eq_bot_of_isIrretractable hirr
      have hY : LeftBrace.IsTransitiveCycleBase
          (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
        isTransitiveCycleBase_range_ofSigmaInv hind
      have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have : Nontrivial (PermGroupBrace X) := by
        rcases exists_pair_ne X with ⟨x, y, hxy⟩
        refine ⟨⟨PermGroupBrace.ofSigma x, PermGroupBrace.ofSigma y, fun h ↦ ?_⟩⟩
        exact hxy (hirr (congrArg PermGroupBrace.toPerm h))
      have htfae := isSimple_transitiveCycleBase_tfae hsoc hY
      have hYsimp : CycleSet.IsSimple (Set.range (PermGroupBrace.ofSigmaInv (X := X))) :=
        (htfae.out 1 2).mpr fun I hI hIne ↦
          (permAction_transitive_iff_idealActsTransitively hirr I).mp (hall I hI hIne)
      exact (CycleSet.isSimple_congr (equivRangeOfSigmaInv hirr)).mpr hYsimp
  have h32 :
      ((∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
        (IsIrretractable X ∧ IsIndecomposable X ∧
          ∃ I : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal I ∧
            (∀ J : Subgroup (PermGroupBrace X), LeftBrace.IsMinimalIdeal J → J = I) ∧
            ∀ x y : X, ∃ g ∈ I, g.toPerm x = y)) →
      ((∃ p : ℕ, p.Prime ∧ Nonempty (@CycleSetEquiv X (ZMod p) _ (CycleSet.zmod p))) ∨
        (IsIrretractable X ∧ IsIndecomposable X ∧
          ∀ I : Subgroup (PermGroupBrace X), LeftBrace.IsIdeal I → I ≠ ⊥ →
            ∀ x y : X, ∃ g ∈ I, g.toPerm x = y)) := by
    rintro (hprime | ⟨hirr, hind, I, _, hIuniq, hItrans⟩)
    · exact Or.inl hprime
    · right
      refine ⟨hirr, hind, fun J hJ hJne ↦ ?_⟩
      rcases LeftBrace.exists_isMinimalIdeal_le hJ hJne with ⟨K, hKmin, hKle⟩
      have hKI : K = I := hIuniq K hKmin
      intro x y
      rcases hItrans x y with ⟨g, hg, hgx⟩
      exact ⟨g, hKle (hKI.symm ▸ hg), hgx⟩
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish

/-! ### Functoriality of `PermGroupBrace` and Obstruction to Simple Left Braces -/

/-- A cycle set isomorphism `e : X ≃ Y` induces a canonical left brace isomorphism
`𝒢(X) ≅ 𝒢(Y)` sending `σ_x⁻¹ ↦ σ_{e x}⁻¹`. -/
noncomputable def permGroupBraceEquivOfCycleSetEquiv {X Y : Type*} [CycleSet X] [CycleSet Y]
    [IsNondegenerate X] [IsNondegenerate Y] (e : CycleSetEquiv X Y) :
    LeftBraceEquiv (PermGroupBrace X) (PermGroupBrace Y) := by
  let f : CycleSetHom X (PermGroupBrace Y) :=
    { toFun := fun x ↦ PermGroupBrace.ofSigmaInv (e x)
      map_sigma' := fun x y ↦ by
        rw [e.map_sigma, LeftBrace.sigma_apply, PermGroupBrace.inv_ofSigmaInv,
          PermGroupBrace.lambda_ofSigmaInv, PermGroupBrace.toPerm_ofSigma] }
  let Φ : LeftBraceHom (StructureBrace X) (PermGroupBrace Y) :=
    StructureBrace.liftToLeftBrace f
  let ψ : LeftBraceHom (StructureBrace X) (PermGroupBrace X) :=
    PermGroupBrace.structureToPermGroupBrace
  have hψ_surj : Function.Surjective ψ := PermGroupBrace.structureToPermGroupBrace_surjective
  let conjPerm : Equiv.Perm X →* Equiv.Perm Y :=
    { toFun := fun p ↦ e.toEquiv.symm.trans (p.trans e.toEquiv)
      map_one' := by ext y; simp
      map_mul' := fun p q ↦ by ext y; simp }
  have htoPerm : ∀ u : StructureBrace X,
      (Φ u).toPerm = conjPerm (StructureBrace.toPerm u) := by
    intro u
    have hu : u ∈ Subgroup.closure (Set.range (StructureBrace.single (X := X))) := by
      rw [structureBrace_subgroup_closure_range_single_eq_top]
      exact True.intro
    refine Subgroup.closure_induction
      (p := fun v _ ↦ (Φ v).toPerm = conjPerm (StructureBrace.toPerm v)) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩
      rw [StructureBrace.liftToLeftBrace_single, StructureBrace.toPerm_single]
      ext y
      change (sigma (e x)).symm y = e ((sigma x).symm (e.symm y))
      apply (sigma (e x)).injective
      rw [Equiv.apply_symm_apply, ← e.map_sigma, Equiv.apply_symm_apply, e.apply_symm_apply]
    · rw [map_one, PermGroupBrace.toPerm_one, map_one, map_one]
    · intro v w _ _ ihv ihw
      rw [map_mul, PermGroupBrace.toPerm_mul, map_mul, map_mul, ihv, ihw]
    · intro v _ ihv
      rw [map_inv, PermGroupBrace.toPerm_inv, map_inv, map_inv, ihv]
  have hker : ∀ u : StructureBrace X, Φ u = 0 ↔ ψ u = 0 := by
    intro u
    constructor
    · intro hΦ0
      have hΦ1 : Φ u = 1 := hΦ0.trans LeftBrace.one_eq_zero.symm
      have hp1 : conjPerm (StructureBrace.toPerm u) = 1 := by
        rw [← htoPerm u, hΦ1, PermGroupBrace.toPerm_one]
      have htp : StructureBrace.toPerm u = 1 := by
        ext x
        have h1 := Equiv.congr_fun hp1 (e x)
        change e (StructureBrace.toPerm u (e.symm (e x))) = e x at h1
        rw [e.symm_apply_apply] at h1
        exact e.injective h1
      have hψ1 : ψ u = 1 := by
        apply PermGroupBrace.ext_toPerm
        rw [PermGroupBrace.toPerm_structureToPermGroupBrace, htp, PermGroupBrace.toPerm_one]
      exact hψ1.trans LeftBrace.one_eq_zero
    · intro hψ0
      have hψ1 : ψ u = 1 := hψ0.trans LeftBrace.one_eq_zero.symm
      have htp : StructureBrace.toPerm u = 1 := by
        have h := congrArg PermGroupBrace.toPerm hψ1
        rwa [PermGroupBrace.toPerm_structureToPermGroupBrace, PermGroupBrace.toPerm_one] at h
      have hΦ1 : Φ u = 1 := by
        apply PermGroupBrace.ext_toPerm
        rw [htoPerm u, htp, map_one, PermGroupBrace.toPerm_one]
      exact hΦ1.trans LeftBrace.one_eq_zero
  have hΦ_surj : Function.Surjective Φ := by
    intro g
    have hg : g ∈ AddSubgroup.closure (Set.range (PermGroupBrace.ofSigmaInv (X := Y))) := by
      rw [PermGroupBrace.addSubgroup_closure_range_ofSigmaInv]
      exact True.intro
    refine AddSubgroup.closure_induction
      (p := fun h _ ↦ ∃ u : StructureBrace X, Φ u = h) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨y, rfl⟩
      refine ⟨StructureBrace.single (e.symm y), ?_⟩
      rw [StructureBrace.liftToLeftBrace_single]
      change PermGroupBrace.ofSigmaInv (e (e.symm y)) = PermGroupBrace.ofSigmaInv y
      rw [e.apply_symm_apply]
    · exact ⟨0, map_zero Φ⟩
    · rintro h₁ h₂ _ _ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      exact ⟨u₁ + u₂, map_add Φ u₁ u₂⟩
    · rintro h _ ⟨u, rfl⟩
      exact ⟨-u, map_neg Φ u⟩
  have hwd : ∀ u v : StructureBrace X, ψ u = ψ v → Φ u = Φ v := by
    intro u v huv
    have hsub0 : ψ (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hΦsub : Φ (u - v) = 0 := (hker (u - v)).mpr hsub0
    rw [map_sub] at hΦsub
    exact sub_eq_zero.mp hΦsub
  let F : PermGroupBrace X → PermGroupBrace Y := fun g ↦ Φ (Function.surjInv hψ_surj g)
  have hF_comp : ∀ u : StructureBrace X, F (ψ u) = Φ u := fun u ↦
    hwd _ u (Function.surjInv_eq hψ_surj (ψ u))
  have hF_bij : Function.Bijective F := by
    refine ⟨fun g₁ g₂ hfg ↦ ?_, fun y ↦ ?_⟩
    · rcases hψ_surj g₁ with ⟨u₁, rfl⟩
      rcases hψ_surj g₂ with ⟨u₂, rfl⟩
      rw [hF_comp, hF_comp] at hfg
      have hsub : Φ (u₁ - u₂) = 0 := by rw [map_sub, hfg, sub_self]
      have hψsub : ψ (u₁ - u₂) = 0 := (hker (u₁ - u₂)).mp hsub
      rw [map_sub] at hψsub
      exact sub_eq_zero.mp hψsub
    · rcases hΦ_surj y with ⟨u, rfl⟩
      exact ⟨ψ u, hF_comp u⟩
  exact
    { toEquiv := Equiv.ofBijective F hF_bij
      map_add' := fun g₁ g₂ ↦ by
        rcases hψ_surj g₁ with ⟨u₁, rfl⟩
        rcases hψ_surj g₂ with ⟨u₂, rfl⟩
        change F (ψ u₁ + ψ u₂) = F (ψ u₁) + F (ψ u₂)
        rw [← map_add ψ, hF_comp, hF_comp, hF_comp, map_add]
      map_mul' := fun g₁ g₂ ↦ by
        rcases hψ_surj g₁ with ⟨u₁, rfl⟩
        rcases hψ_surj g₂ with ⟨u₂, rfl⟩
        change F (ψ u₁ * ψ u₂) = F (ψ u₁) * F (ψ u₂)
        rw [← map_mul ψ, hF_comp, hF_comp, hF_comp, map_mul] }

/-- If `𝒢(C)` is not a simple left brace (e.g., it possesses a proper non-trivial ideal), then `C`
is not isomorphic to any transitive cycle base of any finite simple non-trivial left brace `B`
(used in the final remark, `main.tex:616-618`). -/
theorem not_equiv_transitiveCycleBase_of_simple_leftBrace {C : Type*} [CycleSet C]
    [IsNondegenerate C] (hnotSimp : ¬ LeftBrace.IsSimple (PermGroupBrace C))
    {B : Type*} [LeftBrace B] [Finite B] (hBsimp : LeftBrace.IsSimple B)
    (hBntriv : ¬ LeftBrace.IsTrivial B) {X : Set B} [LeftBrace.IsLambdaInvariant X]
    (hX : LeftBrace.IsTransitiveCycleBase X) :
    IsEmpty (CycleSetEquiv C X) := by
  refine ⟨fun e ↦ hnotSimp ?_⟩
  have : Nontrivial B := (LeftBrace.isSimple_iff.mp hBsimp).1
  have : Finite X := Subtype.finite
  have hsoc : LeftBrace.socle B = ⊥ := by
    rcases (LeftBrace.isSimple_iff.mp hBsimp).2 (LeftBrace.socle B) inferInstance with
      hbot | htop
    · exact hbot
    · exact (hBntriv ((LeftBrace.isTrivial_iff_socle_eq_top (A := B)).mpr htop)).elim
  let e1 : LeftBraceEquiv (PermGroupBrace C) (PermGroupBrace X) :=
    permGroupBraceEquivOfCycleSetEquiv e
  let e2 : LeftBraceEquiv (PermGroupBrace X) B :=
    permGroupBraceEquivOfTransitiveCycleBase hsoc hX
  let eB : LeftBraceEquiv (PermGroupBrace C) B := e1.trans e2
  rw [LeftBrace.isSimple_iff]
  refine ⟨eB.toEquiv.nontrivial_congr.mpr inferInstance, fun I hI ↦ ?_⟩
  have hImap : LeftBrace.IsIdeal (I.map eB.toMulEquiv.toMonoidHom) :=
    leftBraceEquiv_map_isIdeal eB hI
  rcases (LeftBrace.isSimple_iff.mp hBsimp).2 _ hImap with hbot | htop
  · left
    rw [eq_bot_iff]
    intro a ha
    have hmem : eB a ∈ I.map eB.toMulEquiv.toMonoidHom := ⟨a, ha, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (eB.toMulEquiv.injective (hmem.trans (map_one eB.toMulEquiv).symm))
  · right
    rw [eq_top_iff]
    intro a _
    have hmem : eB a ∈ I.map eB.toMulEquiv.toMonoidHom := htop ▸ Subgroup.mem_top (eB a)
    rcases hmem with ⟨a', ha', heq⟩
    have haa : a' = a := eB.injective heq
    exact haa ▸ ha'

end Papers.arxiv_2203_16693
