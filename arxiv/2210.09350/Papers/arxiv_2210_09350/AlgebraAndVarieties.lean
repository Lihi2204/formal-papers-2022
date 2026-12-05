module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri, "Some
   results on pseudo MV-algebras with square roots", arXiv:2210.09350v1,
   https://arxiv.org/abs/2210.09350v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09350.SquareRootProps
public import Papers.arxiv_2210_09350.SquareRootBounds
public import PaperLib.Algebra.PseudoMVAlgebra.SquareRoot.Basic

import PaperLib.Algebra.PseudoMVAlgebra.Ideal.Prime

/-!
# Ideal Theory, Decompositions, Equational Varieties, and Image Algebras (`arxiv-2210.09350`)

Formalizes Section 3.2 (Part B) of Anatolij Dvurečenskij and Omid Zahiri, *"Some results on pseudo
MV-algebras with square roots"* (`arXiv:2210.09350`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- `thm_3_5`, `prop_Homo`, `cor_corHom_i`, `cor_corHom_ii`: Boolean characterization and
  quotient/image square roots (Theorem 3.8, Proposition 3.9, Corollary 3.10).
- `realUnitInterval_prime_bot_not_rInvariant`, `refute_prime_ideal_r_invariant`, `prop_invIdeal`:
  standard-Lean-axioms disproof of prime-ideal `r`-invariance (`P = ⊥` on
  `UnitIntervalPseudoMV ℝ 1`) and normal Boolean-ideal characterization (Proposition 3.11).
- `rmk_3_6_decomposition`, `rmk_3_6`: Boolean factor decomposition (Remark 3.12).
- `pmvSQClass_isEquationalVariety`, `pmvWSQClass_isEquationalVariety`, `thm_variety`, and
  `not_isEquationalVariety_pmvHasSquareRootClass`,
  `not_isEquationalVariety_pmvHasWeakSquareRootClass`: Birkhoff variety theorem in
  `pmvRootLanguage` and pure-`pmvLanguage` subalgebra counterexample (Theorem 3.13).
- `thm_corHome`, `lem_3_9`, `SquareRootImage`, `squareRootImageEquiv`, `restrictedSquareRoot`,
  `thm_intv1`: homomorphism/isomorphism preservation, unique Boolean complement of `r 0`, and
  image algebra `[r 0, 1]` (Theorem 3.14, Lemma 3.15, Theorem 3.16).
-/

namespace Papers.arxiv_2210_09350

open PseudoMVAlgebra FirstOrder FirstOrder.Language CategoryTheory

public section

section IdealsAndHomomorphicImages

/-- **Theorem 3.8**: a pseudo MV-algebra `M` with a square root `r` is a Boolean algebra
(`∀ x : M, IsBooleanElement x`) if and only if `r 0 = 0`. -/
theorem thm_3_5 {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    (∀ x : M, IsBooleanElement x) ↔ r 0 = 0 :=
  hr.apply_zero_eq_zero_iff_forall_isBooleanElement.symm

/-- **Proposition 3.9**: for any `PseudoMVHom M₁ M₂` and square root `r` on `M₁`, the
induced map `descendSquareRootMap r f.surjective_rangeRestrict` is a square root on `f.range`
sending `f x` to `f (r x)`. -/
theorem prop_Homo {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    (f : PseudoMVHom M₁ M₂) {r : M₁ → M₁} (hr : IsSquareRoot r) :
    IsSquareRoot (descendSquareRootMap r f.surjective_rangeRestrict) ∧
      ∀ x : M₁, descendSquareRootMap r f.surjective_rangeRestrict ⟨f x, ⟨x, rfl⟩⟩ =
        ⟨f (r x), ⟨r x, rfl⟩⟩ :=
  ⟨hr.isSquareRoot_descendSquareRootMap f.surjective_rangeRestrict,
    fun x ↦ hr.descendSquareRootMap_apply_map f.surjective_rangeRestrict x⟩

/-- **Corollary 3.10 (i)**: for a normal ideal `I` of `M` and square root `r` on `M`, the
descended map `descendSquareRootMap r I.quotientMkHom_surjective` is a square root on
`I.Quotient` satisfying `r_I (I.quotientMk x) = I.quotientMk (r x)`. -/
theorem cor_corHom_i {M : Type*} [PseudoMVAlgebra M] (I : PseudoMVIdeal M) [I.IsNormalClass]
    {r : M → M} (hr : IsSquareRoot r) :
    IsSquareRoot (descendSquareRootMap r I.quotientMkHom_surjective) ∧
      ∀ x : M, descendSquareRootMap r I.quotientMkHom_surjective (I.quotientMk x) =
        I.quotientMk (r x) :=
  ⟨hr.isSquareRoot_descendSquareRootMap I.quotientMkHom_surjective,
    fun x ↦ hr.descendSquareRootMap_apply_map I.quotientMkHom_surjective x⟩

/-- **Corollary 3.10 (ii)**: for a normal ideal `I` and square root `r` on `M`, if
`x ⊙ y^- ∈ I` and `y ⊙ x^- ∈ I`, then `r x ⊙ (r y)^- ∈ I` and `r y ⊙ (r x)^- ∈ I`. -/
theorem cor_corHom_ii {M : Type*} [PseudoMVAlgebra M] (I : PseudoMVIdeal M) [I.IsNormalClass]
    {r : M → M} (hr : IsSquareRoot r) {x y : M}
    (hxy : pMul x (pNegL y) ∈ I) (hyx : pMul y (pNegL x) ∈ I) :
    pMul (r x) (pNegL (r y)) ∈ I ∧ pMul (r y) (pNegL (r x)) ∈ I := by
  have hq : I.quotientMk x = I.quotientMk y :=
    (I.quotientMk_eq_iff).mpr
      ⟨by simpa only [pSubL_def] using hxy, by simpa only [pSubL_def] using hyx⟩
  have hrq : I.quotientMk (r x) = I.quotientMk (r y) := by
    rw [← (cor_corHom_i I hr).2 x, ← (cor_corHom_i I hr).2 y, hq]
  simpa only [pSubL_def] using (I.quotientMk_eq_iff).mp hrq

/-- Witness refuting general `r`-invariance of prime ideals: on `UnitIntervalPseudoMV ℝ (1 : ℝ)`
with `realSquareRoot`, the zero ideal `⊥` is prime, yet `0 ∈ ⊥` and `realSquareRoot 0 ∉ ⊥`. -/
theorem realUnitInterval_prime_bot_not_rInvariant :
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    IsSquareRoot (UnitIntervalPseudoMV.realSquareRoot) ∧
      (⊥ : PseudoMVIdeal (UnitIntervalPseudoMV ℝ (1 : ℝ))).IsPrime ∧
      ¬ IsRInvariantIdeal UnitIntervalPseudoMV.realSquareRoot
        (⊥ : PseudoMVIdeal (UnitIntervalPseudoMV ℝ (1 : ℝ))) := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  refine ⟨UnitIntervalPseudoMV.isStrictSquareRoot_realSquareRoot.isSquareRoot, ?_, ?_⟩
  · rw [PseudoMVIdeal.isPrime_iff_of_inf_eq_zero]
    refine ⟨fun htop ↦ ?_, fun x y hxy ↦ ?_⟩
    · have h1 : (1 : UnitIntervalPseudoMV ℝ (1 : ℝ)) = 0 :=
        (PseudoMVIdeal.mem_bot).mp (htop ▸ PseudoMVIdeal.mem_top 1)
      have hval := congr_arg UnitIntervalPseudoMV.val h1
      rw [UnitIntervalPseudoMV.val_one, UnitIntervalPseudoMV.val_zero] at hval
      norm_num at hval
    · have hmin : min x.val y.val = 0 := by
        simpa only [UnitIntervalPseudoMV.val_inf, UnitIntervalPseudoMV.val_zero] using
          congr_arg UnitIntervalPseudoMV.val hxy
      rcases le_total x.val y.val with hle | hle
      · left
        rw [PseudoMVIdeal.mem_bot]
        exact UnitIntervalPseudoMV.ext (by rwa [min_eq_left hle] at hmin)
      · right
        rw [PseudoMVIdeal.mem_bot]
        exact UnitIntervalPseudoMV.ext (by rwa [min_eq_right hle] at hmin)
  · intro hinv
    rw [isRInvariantIdeal_iff] at hinv
    have h0 : UnitIntervalPseudoMV.realSquareRoot 0 = 0 :=
      (PseudoMVIdeal.mem_bot).mp (hinv 0 (zero_mem _))
    have hval := congr_arg UnitIntervalPseudoMV.val h0
    rw [UnitIntervalPseudoMV.val_realSquareRoot, UnitIntervalPseudoMV.val_zero] at hval
    norm_num at hval

/-- Literal refutation of the source claim that every prime ideal of a pseudo MV-algebra with a
square root is `r`-invariant (`realUnitInterval_prime_bot_not_rInvariant`). -/
theorem refute_prime_ideal_r_invariant :
    ¬ ∀ {M : Type} [PseudoMVAlgebra M] [Nontrivial M] {r : M → M}, IsSquareRoot r →
      ∀ P : PseudoMVIdeal M, P.IsPrime → IsRInvariantIdeal r P := by
  intro h
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  obtain ⟨hr, hp, hnot⟩ := realUnitInterval_prime_bot_not_rInvariant
  exact hnot (@h _ _ inferInstance _ hr ⊥ hp)

/-- **Proposition 3.11**: a normal ideal `I` of a pseudo MV-algebra `M` with a square root
`r` is `r`-invariant if and only if `I` is a Boolean ideal. -/
theorem prop_invIdeal {M : Type*} [PseudoMVAlgebra M] (I : PseudoMVIdeal M) [I.IsNormalClass]
    {r : M → M} (hr : IsSquareRoot r) :
    IsRInvariantIdeal r I ↔ IsBooleanIdeal I := by
  let rI := descendSquareRootMap r I.quotientMkHom_surjective
  have hrI := cor_corHom_i I hr
  rw [isRInvariantIdeal_iff, isBooleanIdeal_iff_forall_isBooleanElement_quotientMk]
  refine ⟨fun hinv x ↦ ?_, fun hbool x hx ↦ ?_⟩
  · have hrI0 : rI 0 = 0 := by
      dsimp only [rI]
      nth_rw 1 [← I.quotientMk_zero]
      rw [hrI.2 0, I.quotientMk_eq_zero_iff]
      exact hinv 0 (zero_mem I)
    exact ((thm_3_5 hrI.1).mpr hrI0) (I.quotientMk x)
  · have hq : ∀ q : I.Quotient, IsBooleanElement q := fun q ↦ by
      induction q using PseudoMVIdeal.quotient_induction_on with | _ y => exact hbool y
    have hid : rI = id :=
      hrI.1.eq_of_isSquareRoot (isSquareRoot_id_iff_forall_isBooleanElement.mpr hq)
    rw [← I.quotientMk_eq_zero_iff, ← hrI.2 x]
    change rI (I.quotientMk x) = 0
    rw [hid, id_eq, I.quotientMk_eq_zero_iff]; exact hx

end IdealsAndHomomorphicImages

section DirectDecomposition

/-- **Remark 3.12 (factor properties)**: if `a ∈ B(M) \ {0, 1}`, then `[0, a]` and `[0, a^-]`
are nontrivial proper subsets of `M` whose product `IntervalZero M a × IntervalZero M (pNegL a)`
is isomorphic to `M`, so `M` is not directly indecomposable. -/
theorem rmk_3_6_decomposition {M : Type*} [PseudoMVAlgebra M] {a : M}
    (ha : IsBooleanElement a) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    Nontrivial (IntervalZero M a) ∧ Nontrivial (IntervalZero M (pNegL a)) ∧
      Set.Iic a ≠ Set.univ ∧ Set.Iic (pNegL a) ≠ Set.univ ∧
      Set.range (IntervalZero.val : IntervalZero M a → M) ≠ Set.univ ∧
      Set.range (IntervalZero.val : IntervalZero M (pNegL a) → M) ≠ Set.univ ∧
      Nonempty (PseudoMVEquiv M (IntervalZero M a × IntervalZero M (pNegL a))) ∧
      ¬ IsDirectlyIndecomposable M := by
  have hba0 : pNegL a ≠ 0 := fun h ↦ ha1 ((pNegL_eq_zero_iff a).mp h)
  have hba1 : pNegL a ≠ 1 := fun h ↦ ha0 ((pNegL_eq_one_iff a).mp h)
  have hna : Nontrivial (IntervalZero M a) :=
    ⟨⟨0, 1, fun h ↦ ha0 (congr_arg IntervalZero.val h).symm⟩⟩
  have hnb : Nontrivial (IntervalZero M (pNegL a)) :=
    ⟨⟨0, 1, fun h ↦ hba0 (congr_arg IntervalZero.val h).symm⟩⟩
  have hia : Set.Iic a ≠ Set.univ := fun h ↦
    ha1 (le_antisymm (le_one a) (by rw [← Set.mem_Iic, h]; trivial))
  have hib : Set.Iic (pNegL a) ≠ Set.univ := fun h ↦
    hba1 (le_antisymm (le_one (pNegL a)) (by rw [← Set.mem_Iic, h]; trivial))
  have hra : Set.range (IntervalZero.val : IntervalZero M a → M) ≠ Set.univ := fun h ↦
    hia (Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy⟩ := h.symm ▸ Set.mem_univ x; exact hy ▸ y.val_le)
  have hrb : Set.range (IntervalZero.val : IntervalZero M (pNegL a) → M) ≠ Set.univ := fun h ↦
    hib (Set.eq_univ_of_forall fun x ↦ by
      obtain ⟨y, hy⟩ := h.symm ▸ Set.mem_univ x; exact hy ▸ y.val_le)
  have hnd : ¬ IsDirectlyIndecomposable M := by
    rw [isDirectlyIndecomposable_iff_forall_isBooleanElement]; push Not; exact ⟨a, ha, ha0, ha1⟩
  exact ⟨hna, hnb, hia, hib, hra, hrb, ⟨ha.prodIntervalZeroEquiv⟩, hnd⟩

/-- **Remark 3.12**: for `a ∈ B(M) \ {0, 1}` and any square root `r` on `M`, `M` is not directly
indecomposable and `ha.prodIntervalZeroEquiv` intertwines `r` with the product of the induced
square roots `intervalSquareRoot r a` and `intervalSquareRoot r (pNegL a)`. -/
theorem rmk_3_6 {M : Type*} [PseudoMVAlgebra M] {a : M} (ha : IsBooleanElement a)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) {r : M → M} (hr : IsSquareRoot r) :
    ¬ IsDirectlyIndecomposable M ∧
      IsSquareRoot (intervalSquareRoot r a) ∧
      IsSquareRoot (intervalSquareRoot r (pNegL a)) ∧
      ∀ x : M, ha.prodIntervalZeroEquiv (r x) =
        Prod.map (intervalSquareRoot r a) (intervalSquareRoot r (pNegL a))
          (ha.prodIntervalZeroEquiv x) := by
  have hb : IsBooleanElement (pNegL a) := ha.pNegL
  refine ⟨(rmk_3_6_decomposition ha ha0 ha1).2.2.2.2.2.2.2,
    prop_3_2_13 hr ha, prop_3_2_13 hr hb, fun x ↦ Prod.ext (IntervalZero.ext ?_)
      (IntervalZero.ext ?_)⟩
  · change (ha.prodIntervalZeroEquiv (r x)).1.val =
      (intervalSquareRoot r a (ha.prodIntervalZeroEquiv x).1).val
    rw [ha.fst_val_prodIntervalZeroEquiv, intervalSquareRoot_apply,
      ha.fst_val_prodIntervalZeroEquiv, ha.pMul_eq_inf_right,
      hr.isWeakSquareRoot.apply_inf, inf_assoc, inf_eq_right.mpr (hr.isWeakSquareRoot.le_apply a)]
  · change (ha.prodIntervalZeroEquiv (r x)).2.val =
      (intervalSquareRoot r (pNegL a) (ha.prodIntervalZeroEquiv x).2).val
    rw [ha.snd_val_prodIntervalZeroEquiv, intervalSquareRoot_apply,
      ha.snd_val_prodIntervalZeroEquiv, hb.pMul_eq_inf_right,
      hr.isWeakSquareRoot.apply_inf, inf_assoc,
      inf_eq_right.mpr (hr.isWeakSquareRoot.le_apply (pNegL a))]

end DirectDecomposition

section Varieties

universe w

/-- The class `pmvSQClass` of pseudo MV-algebras with square roots in `pmvRootLanguage` is an
equational variety. -/
theorem pmvSQClass_isEquationalVariety : IsEquationalVariety pmvSQClass.{w} :=
  isEquationalVariety_modelsFinEquations pmvRootSQEquations

/-- The class `pmvWSQClass` of pseudo MV-algebras with weak square roots in `pmvRootLanguage` is
an equational variety. -/
theorem pmvWSQClass_isEquationalVariety : IsEquationalVariety pmvWSQClass.{w} :=
  isEquationalVariety_modelsFinEquations pmvRootWSQEquations

/-- Tarski-Birkhoff `K = HSP(K)` equality for `pmvSQClass`. -/
theorem pmvSQClass_eq_classHSP : pmvSQClass.{w} = classHSP pmvSQClass.{w} :=
  isEquationalVariety_iff_eq_classHSP.mp pmvSQClass_isEquationalVariety

/-- Tarski-Birkhoff `K = HSP(K)` equality for `pmvWSQClass`. -/
theorem pmvWSQClass_eq_classHSP : pmvWSQClass.{w} = classHSP pmvWSQClass.{w} :=
  isEquationalVariety_iff_eq_classHSP.mp pmvWSQClass_isEquationalVariety

/-- **Theorem 3.13**: both `pmvSQClass` and `pmvWSQClass` in `pmvRootLanguage` are
equational varieties, coincide with their `HSP`-closures, and characterize pseudo MV-algebras
with square roots and weak square roots respectively. -/
theorem thm_variety :
    IsEquationalVariety pmvSQClass.{w} ∧
      IsEquationalVariety pmvWSQClass.{w} ∧
      pmvSQClass.{w} = classHSP pmvSQClass.{w} ∧
      pmvWSQClass.{w} = classHSP pmvWSQClass.{w} ∧
      (∀ A : Bundled.{w} pmvRootLanguage.Structure,
        A ∈ pmvSQClass.{w} ↔
          ∃ (inst : PseudoMVAlgebra A) (r : A → A),
            @IsSquareRoot A inst r ∧ @pmvRootStructureOfPseudoMV A inst r = A.str) ∧
      (∀ A : Bundled.{w} pmvRootLanguage.Structure,
        A ∈ pmvWSQClass.{w} ↔
          ∃ (inst : PseudoMVAlgebra A) (r : A → A),
            @IsWeakSquareRoot A inst r ∧ @pmvRootStructureOfPseudoMV A inst r = A.str) :=
  ⟨pmvSQClass_isEquationalVariety, pmvWSQClass_isEquationalVariety,
    pmvSQClass_eq_classHSP, pmvWSQClass_eq_classHSP,
    fun _ ↦ mem_pmvSQClass_iff, fun _ ↦ mem_pmvWSQClass_iff⟩

/-- Class of bundled `pmvLanguage`-structures admitting a compatible `PseudoMVAlgebra` instance
with a weak square root (without `r` in the signature). -/
@[expose]
def pmvHasWeakSquareRootClass : Set (Bundled.{w} pmvLanguage.Structure) :=
  {A : Bundled.{w} pmvLanguage.Structure |
    ∃ inst : PseudoMVAlgebra A,
      @pmvStructureOfPseudoMV A inst = A.str ∧ @HasWeakSquareRoot A inst}

/-- Definitional equality for `pmvHasWeakSquareRootClass`. -/
lemma pmvHasWeakSquareRootClass_def :
    pmvHasWeakSquareRootClass.{w} =
      {A : Bundled.{w} pmvLanguage.Structure |
        ∃ inst : PseudoMVAlgebra A,
          @pmvStructureOfPseudoMV A inst = A.str ∧ @HasWeakSquareRoot A inst} := rfl

/-- Membership characterization for `pmvHasWeakSquareRootClass`. -/
@[simp]
lemma mem_pmvHasWeakSquareRootClass_iff {A : Bundled.{w} pmvLanguage.Structure} :
    A ∈ pmvHasWeakSquareRootClass.{w} ↔
      ∃ inst : PseudoMVAlgebra A,
        @pmvStructureOfPseudoMV A inst = A.str ∧ @HasWeakSquareRoot A inst := Iff.rfl

/-- Class of bundled `pmvLanguage`-structures admitting a compatible `PseudoMVAlgebra` instance
with a square root (without `r` in the signature). -/
@[expose]
def pmvHasSquareRootClass : Set (Bundled.{w} pmvLanguage.Structure) :=
  {A : Bundled.{w} pmvLanguage.Structure |
    ∃ inst : PseudoMVAlgebra A,
      @pmvStructureOfPseudoMV A inst = A.str ∧ @HasSquareRoot A inst}

/-- Definitional equality for `pmvHasSquareRootClass`. -/
lemma pmvHasSquareRootClass_def :
    pmvHasSquareRootClass.{w} =
      {A : Bundled.{w} pmvLanguage.Structure |
        ∃ inst : PseudoMVAlgebra A,
          @pmvStructureOfPseudoMV A inst = A.str ∧ @HasSquareRoot A inst} := rfl

/-- Membership characterization for `pmvHasSquareRootClass`. -/
@[simp]
lemma mem_pmvHasSquareRootClass_iff {A : Bundled.{w} pmvLanguage.Structure} :
    A ∈ pmvHasSquareRootClass.{w} ↔
      ∃ inst : PseudoMVAlgebra A,
        @pmvStructureOfPseudoMV A inst = A.str ∧ @HasSquareRoot A inst := Iff.rfl

private lemma hasWeakSquareRoot_congr_structure {A : Type*} (inst₁ inst₂ : PseudoMVAlgebra A)
    (hstr : @pmvStructureOfPseudoMV A inst₁ = @pmvStructureOfPseudoMV A inst₂)
    (h : @HasWeakSquareRoot A inst₁) : @HasWeakSquareRoot A inst₂ := by
  have hadd (x y : A) :
      (@HAdd.hAdd A A A (@instHAdd A inst₁.toAddMonoid.toAdd) x y) =
        (@HAdd.hAdd A A A (@instHAdd A inst₂.toAddMonoid.toAdd) x y) :=
    congr_arg (fun s : pmvLanguage.Structure A ↦ s.funMap PMVFunc.add ![x, y]) hstr
  have hnegL (x : A) : @pNegL A inst₁ x = @pNegL A inst₂ x :=
    congr_arg (fun s : pmvLanguage.Structure A ↦ s.funMap PMVFunc.pNegL ![x]) hstr
  have hnegR (x : A) : @pNegR A inst₁ x = @pNegR A inst₂ x :=
    congr_arg (fun s : pmvLanguage.Structure A ↦ s.funMap PMVFunc.pNegR ![x]) hstr
  have hone :
      @OfNat.ofNat A 1 (@One.toOfNat1 A inst₁.toOne) =
        @OfNat.ofNat A 1 (@One.toOfNat1 A inst₂.toOne) :=
    congr_arg (fun s : pmvLanguage.Structure A ↦ s.funMap PMVFunc.one Fin.elim0) hstr
  have hmul (x y : A) : @pMul A inst₁ x y = @pMul A inst₂ x y := by
    rw [@pMul_def A inst₁ x y, @pMul_def A inst₂ x y, hnegL y, hnegL x, hadd, hnegR]
  have hle (x y : A) :
      @LE.le A inst₁.toDistribLattice.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE
        x y ↔
      @LE.le A inst₂.toDistribLattice.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE
        x y := by
    rw [@PseudoMVAlgebra.le_iff_pNegL_add_eq_one A inst₁ x y,
      @PseudoMVAlgebra.le_iff_pNegL_add_eq_one A inst₂ x y, hnegL x, hadd, hone]
  obtain ⟨r, hr⟩ := h
  refine ⟨r, (@isWeakSquareRoot_iff A inst₂ r).mpr ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · rw [← hmul]; exact @IsWeakSquareRoot.pMul_self A inst₁ r hr x
  · rw [← hle]
    exact @IsWeakSquareRoot.le_of_pMul_self_le A inst₁ r hr x y
      (hmul y y ▸ (hle _ _).mpr hxy)

private lemma unitIntTwo_mem_classS_pmvHasSquareRootClass :
    let _ : Fact ((0 : ℤ) ≤ 2) := ⟨by decide⟩
    pmvBundledOfPseudoMV (UnitIntervalPseudoMV ℤ (2 : ℤ)) ∈
      classS pmvHasSquareRootClass.{0} := by
  let _ : Fact ((0 : ℤ) ≤ 2) := ⟨by decide⟩
  let _ : Fact ((0 : ℚ) ≤ 1) := ⟨zero_le_one⟩
  let M₁ := UnitIntervalPseudoMV ℤ (2 : ℤ)
  let M₂ := UnitIntervalPseudoMV ℚ (1 : ℚ)
  let e : pmvBundledOfPseudoMV M₁ ↪[pmvLanguage] pmvBundledOfPseudoMV M₂ :=
    { toFun := fun x ↦ ⟨(x.val : ℚ) / 2,
        div_nonneg (Int.cast_nonneg x.val_nonneg) (by norm_num),
        (div_le_one (by norm_num)).mpr (by exact_mod_cast x.val_le_unit)⟩
      inj' := fun x y h ↦ UnitIntervalPseudoMV.ext <| by
        have hq := congr_arg UnitIntervalPseudoMV.val h
        have hq' : (x.val : ℚ) = (y.val : ℚ) := by linarith
        exact Int.cast_inj.mp hq'
      map_fun' := fun {n} f v ↦ by
        cases f
        · apply UnitIntervalPseudoMV.ext
          change (((min ((v 0).val + (v 1).val) 2 : ℤ) : ℚ) / 2) =
            min (((v 0).val : ℚ) / 2 + ((v 1).val : ℚ) / 2) 1
          rcases le_total ((v 0).val + (v 1).val) 2 with hle | hle
          · have hle' : ((v 0).val : ℚ) / 2 + ((v 1).val : ℚ) / 2 ≤ 1 := by
              have hq : ((v 0).val : ℚ) + ((v 1).val : ℚ) ≤ 2 := by exact_mod_cast hle
              linarith
            rw [min_eq_left hle, min_eq_left hle']; push_cast; ring
          · have hle' : (1 : ℚ) ≤ ((v 0).val : ℚ) / 2 + ((v 1).val : ℚ) / 2 := by
              have hq : (2 : ℚ) ≤ ((v 0).val : ℚ) + ((v 1).val : ℚ) := by exact_mod_cast hle
              linarith
            rw [min_eq_right hle, min_eq_right hle']; norm_num
        · apply UnitIntervalPseudoMV.ext
          change (((2 - (v 0).val : ℤ) : ℚ) / 2) = 1 - ((v 0).val : ℚ) / 2; push_cast; ring
        · apply UnitIntervalPseudoMV.ext
          change (((-(v 0).val + 2 : ℤ) : ℚ) / 2) = -(((v 0).val : ℚ) / 2) + 1; push_cast; ring
        · apply UnitIntervalPseudoMV.ext; change ((0 : ℤ) : ℚ) / 2 = (0 : ℚ); norm_num
        · apply UnitIntervalPseudoMV.ext; change ((2 : ℤ) : ℚ) / 2 = (1 : ℚ); norm_num
      map_rel' := fun {_} r ↦ Empty.elim r }
  have hM₂_sq : HasSquareRoot M₂ :=
    ⟨UnitIntervalPseudoMV.halfSquareRoot (fun q : ℚ ↦ q / 2) (fun q ↦ by ring)
        (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith),
      (UnitIntervalPseudoMV.isStrictSquareRoot_halfSquareRoot (fun q : ℚ ↦ q / 2)
        (fun q ↦ by ring) (fun _ _ h ↦ by simp only [two_nsmul] at h; linarith)
        (AddSubgroup.mem_center_iff.mpr fun q ↦ add_comm q _)).isSquareRoot⟩
  let instM₂ : PseudoMVAlgebra M₂ := inferInstance
  exact mem_classS_of_embedding
    ((mem_pmvHasSquareRootClass_iff (A := pmvBundledOfPseudoMV M₂)).mpr
      ⟨instM₂, rfl, hM₂_sq⟩) e

/-- Subalgebra closure fails for `pmvHasWeakSquareRootClass` in `pmvLanguage` via the embedding
`UnitIntervalPseudoMV ℤ 2 ↪ UnitIntervalPseudoMV ℚ 1`. -/
theorem not_classS_pmvHasWeakSquareRootClass :
    ¬ classS pmvHasWeakSquareRootClass.{0} ⊆ pmvHasWeakSquareRootClass.{0} := by
  intro hS
  let _ : Fact ((0 : ℤ) ≤ 2) := ⟨by decide⟩
  have hsub : pmvHasSquareRootClass.{0} ⊆ pmvHasWeakSquareRootClass.{0} := fun _ ⟨inst, hs, hsq⟩ ↦
    ⟨inst, hs, hsq.hasWeakSquareRoot⟩
  have hmem : pmvBundledOfPseudoMV (UnitIntervalPseudoMV ℤ (2 : ℤ)) ∈
      pmvHasWeakSquareRootClass.{0} :=
    hS (classS_mono hsub unitIntTwo_mem_classS_pmvHasSquareRootClass)
  obtain ⟨inst, hstr, hw⟩ := mem_pmvHasWeakSquareRootClass_iff.mp hmem
  let inst' : PseudoMVAlgebra (UnitIntervalPseudoMV ℤ (2 : ℤ)) := inst
  let hw' : @HasWeakSquareRoot (UnitIntervalPseudoMV ℤ (2 : ℤ)) inst' := hw
  exact UnitIntervalPseudoMV.not_hasWeakSquareRoot_int_of_two_le (n := (2 : ℤ)) (by decide)
    (hasWeakSquareRoot_congr_structure inst' UnitIntervalPseudoMV.instPseudoMVAlgebraFact hstr
      hw')

/-- In pure `pmvLanguage` (without `r`), the class of pseudo MV-algebras admitting a weak square
root is not an equational variety. -/
theorem not_isEquationalVariety_pmvHasWeakSquareRootClass :
    ¬ IsEquationalVariety pmvHasWeakSquareRootClass.{0} := fun h ↦
  not_classS_pmvHasWeakSquareRootClass ((isEquationalVariety_iff_closed.{0, 0, 0}.mp h).2.1)

/-- Subalgebra closure fails for `pmvHasSquareRootClass` in `pmvLanguage` via the embedding
`UnitIntervalPseudoMV ℤ 2 ↪ UnitIntervalPseudoMV ℚ 1`. -/
theorem not_classS_pmvHasSquareRootClass :
    ¬ classS pmvHasSquareRootClass.{0} ⊆ pmvHasSquareRootClass.{0} := by
  intro hS
  let _ : Fact ((0 : ℤ) ≤ 2) := ⟨by decide⟩
  have hmem : pmvBundledOfPseudoMV (UnitIntervalPseudoMV ℤ (2 : ℤ)) ∈
      pmvHasSquareRootClass.{0} :=
    hS unitIntTwo_mem_classS_pmvHasSquareRootClass
  obtain ⟨inst, hstr, hsq⟩ := mem_pmvHasSquareRootClass_iff.mp hmem
  let inst' : PseudoMVAlgebra (UnitIntervalPseudoMV ℤ (2 : ℤ)) := inst
  let hsq' : @HasSquareRoot (UnitIntervalPseudoMV ℤ (2 : ℤ)) inst' := hsq
  exact UnitIntervalPseudoMV.not_hasWeakSquareRoot_int_of_two_le (n := (2 : ℤ)) (by decide)
    (hasWeakSquareRoot_congr_structure inst' UnitIntervalPseudoMV.instPseudoMVAlgebraFact hstr
      hsq'.hasWeakSquareRoot)

/-- In pure `pmvLanguage` (without `r`), the class of pseudo MV-algebras admitting a square root
is not an equational variety. -/
theorem not_isEquationalVariety_pmvHasSquareRootClass :
    ¬ IsEquationalVariety pmvHasSquareRootClass.{0} := fun h ↦
  not_classS_pmvHasSquareRootClass ((isEquationalVariety_iff_closed.{0, 0, 0}.mp h).2.1)

end Varieties

section HomomorphismsAndIsomorphisms

/-- **Theorem 3.14 (1)**: for square roots `r₁` on `M₁` and `r₂` on `M₂`, a homomorphism
`f : PseudoMVHom M₁ M₂` preserves square roots if and only if `f.range` is closed under `r₂`. -/
theorem thm_corHome_one {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    {r₁ : M₁ → M₁} {r₂ : M₂ → M₂} (hr₁ : IsSquareRoot r₁) (hr₂ : IsSquareRoot r₂)
    (f : PseudoMVHom M₁ M₂) :
    PreservesSquareRoots f r₁ r₂ ↔ ∀ y ∈ f.range, r₂ y ∈ f.range := by
  rw [preservesSquareRoots_iff]
  refine ⟨fun h y hy ↦ ?_, fun hclosed x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := f.mem_range.mp hy
    exact f.mem_range.mpr ⟨r₁ x, h x⟩
  · let r₂Res : f.range → f.range := fun y ↦ ⟨r₂ y.1, hclosed y.1 y.2⟩
    have hr0 : f.range.subtypeHom (r₂Res 0) = r₂ 0 := congrArg r₂ (map_zero f.range.subtypeHom)
    have hr₂Res : IsSquareRoot r₂Res := by
      rw [isSquareRoot_iff, isWeakSquareRoot_iff]
      refine ⟨⟨fun y ↦ Subtype.ext (hr₂.pMul_self y.1), fun {y z} hyz ↦ ?_⟩, fun y ↦ ⟨?_, ?_⟩⟩
      · exact hr₂.isWeakSquareRoot.le_of_pMul_self_le
          (by simpa only [PseudoMVSubalgebra.coe_pMul] using Subtype.coe_le_coe.mpr hyz)
      · apply Subtype.ext
        rw [← f.range.subtypeHom_apply (pImpL _ _), map_pImpL, hr0, f.range.subtypeHom_apply]
        dsimp only [r₂Res]; rw [PseudoMVSubalgebra.coe_pNegL]; exact hr₂.apply_pNegL y.1
      · apply Subtype.ext
        rw [← f.range.subtypeHom_apply (pImpR _ _), map_pImpR, hr0, f.range.subtypeHom_apply]
        dsimp only [r₂Res]; rw [PseudoMVSubalgebra.coe_pNegR]; exact hr₂.apply_pNegR y.1
    have heq : descendSquareRootMap r₁ f.surjective_rangeRestrict = r₂Res :=
      (prop_Homo f hr₁).1.eq_of_isSquareRoot hr₂Res
    exact congr_arg Subtype.val
      (((prop_Homo f hr₁).2 x).symm.trans (congr_fun heq ⟨f x, ⟨x, rfl⟩⟩))

/-- **Theorem 3.14 (2) (weak square root)**: conjugating a weak square root `r₁` along a
`PseudoMVEquiv M₁ M₂` yields a weak square root `e ∘ r₁ ∘ e.symm` on `M₂`. -/
theorem thm_corHome_two_weak {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    {r₁ : M₁ → M₁} (hr₁ : IsWeakSquareRoot r₁) (e : PseudoMVEquiv M₁ M₂) :
    IsWeakSquareRoot (e ∘ r₁ ∘ e.symm) := by
  rw [isWeakSquareRoot_iff]
  refine ⟨fun z ↦ ?_, fun {z w} hzw ↦ ?_⟩
  · dsimp only [Function.comp_apply]
    rw [← map_pMul, hr₁.pMul_self, e.apply_symm_apply]
  · have h' : pMul (e.symm w) (e.symm w) ≤ e.symm z := by
      simpa only [← map_pMul] using e.symm.map_le_map_iff.mpr hzw
    simpa only [Function.comp_apply, e.apply_symm_apply] using
      e.map_le_map_iff.mpr (hr₁.le_of_pMul_self_le h')

/-- **Theorem 3.14 (2)**: conjugating a square root `r₁` along a `PseudoMVEquiv M₁ M₂`
yields a square root `e ∘ r₁ ∘ e.symm` on `M₂`. -/
theorem thm_corHome_two {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂]
    {r₁ : M₁ → M₁} (hr₁ : IsSquareRoot r₁) (e : PseudoMVEquiv M₁ M₂) :
    IsSquareRoot (e ∘ r₁ ∘ e.symm) := by
  rw [isSquareRoot_iff]
  refine ⟨thm_corHome_two_weak hr₁.isWeakSquareRoot e, fun z ↦ ⟨?_, ?_⟩⟩
  · dsimp only [Function.comp_apply]
    rw [map_pNegL e.symm, hr₁.apply_pNegL, map_pImpL, map_zero e.symm]
  · dsimp only [Function.comp_apply]
    rw [map_pNegR e.symm, hr₁.apply_pNegR, map_pImpR, map_zero e.symm]

/-- **Theorem 3.14**: full combination of homomorphism preservation and isomorphism
conjugation for (weak) square roots. -/
theorem thm_corHome {M₁ M₂ : Type*} [PseudoMVAlgebra M₁] [PseudoMVAlgebra M₂] :
    (∀ {r₁ : M₁ → M₁} {r₂ : M₂ → M₂}, IsSquareRoot r₁ → IsSquareRoot r₂ →
      ∀ f : PseudoMVHom M₁ M₂, PreservesSquareRoots f r₁ r₂ ↔ ∀ y ∈ f.range, r₂ y ∈ f.range) ∧
    (∀ {r₁ : M₁ → M₁} (e : PseudoMVEquiv M₁ M₂),
      (IsWeakSquareRoot r₁ → IsWeakSquareRoot (e ∘ r₁ ∘ e.symm)) ∧
        (IsSquareRoot r₁ → IsSquareRoot (e ∘ r₁ ∘ e.symm))) :=
  ⟨fun hr₁ hr₂ f ↦ thm_corHome_one hr₁ hr₂ f,
    fun e ↦ ⟨fun h ↦ thm_corHome_two_weak h e, fun h ↦ thm_corHome_two h e⟩⟩

end HomomorphismsAndIsomorphisms

section Lemma39AndImageAlgebra

/-- **Lemma 3.15**: for any square root `r` on `M`, `pNegL (r 0) = pNegR (r 0)` and there exists
a unique Boolean element `u` (namely `booleanSquareRootPart r`) such that
`u ⊔ r 0 = pNegL (r 0)`. -/
theorem lem_3_9 {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    pNegL (r 0) = pNegR (r 0) ∧
      ∃! u : M, IsBooleanElement u ∧ u ⊔ r 0 = pNegL (r 0) := by
  refine ⟨hr.isWeakSquareRoot.pNegL_apply_zero_eq_pNegR, booleanSquareRootPart r,
    ⟨hr.isBooleanElement_booleanSquareRootPart, ?_⟩, fun v ⟨hv, hvsup⟩ ↦ ?_⟩
  · rw [← hr.isBooleanElement_booleanSquareRootPart.add_eq_sup_left (r 0)]
    exact hr.booleanSquareRootPart_add_apply_zero
  · have hrv : r v = pNegL (r 0) := by
      rw [(isBooleanElement_iff_apply_eq_sup hr v).mp hv, hvsup]
    exact hr.isWeakSquareRoot.injective (hrv.trans hr.apply_booleanSquareRootPart.symm)

section SquareRootImageDef

/-- Carrier structure for the upper interval `[r 0, 1] = {y : M | r 0 ≤ y}` equipped with the
square-root-image pseudo MV-algebra structure of Theorem 3.16. -/
structure SquareRootImage (M : Type*) [PseudoMVAlgebra M] (r : M → M) (hr : IsSquareRoot r) where
  /-- Underlying element of `M`. -/
  val : M
  /-- Proof that `r 0 ≤ val`. -/
  apply_zero_le : r 0 ≤ val

namespace SquareRootImage

variable {M : Type*} [PseudoMVAlgebra M] {r : M → M} {hr : IsSquareRoot r}

attribute [local simp] apply_zero_le

/-- Extensionality for `SquareRootImage M r hr`. -/
@[ext] lemma ext {u v : SquareRootImage M r hr} (h : u.val = v.val) : u = v := by
  cases u; cases v; subst h; rfl

/-- Distributive lattice structure on `SquareRootImage M r hr` inherited from `M`. -/
instance instDistribLattice : DistribLattice (SquareRootImage M r hr) where
  le u v := u.val ≤ v.val
  le_refl u := le_refl u.val
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := ext (le_antisymm h1 h2)
  sup u v := ⟨u.val ⊔ v.val, le_sup_of_le_left u.apply_zero_le⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf u v := ⟨u.val ⊓ v.val, le_inf u.apply_zero_le v.apply_zero_le⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf u v w := le_sup_inf (x := u.val) (y := v.val) (z := w.val)

/-- Order comparison on `SquareRootImage M r hr` is inherited from `M`. -/
@[simp, grind =] lemma le_def {u v : SquareRootImage M r hr} : u ≤ v ↔ u.val ≤ v.val := Iff.rfl

/-- Underlying value of a join in `SquareRootImage M r hr`. -/
@[simp, grind =] lemma val_sup (u v : SquareRootImage M r hr) :
    (u ⊔ v).val = u.val ⊔ v.val := rfl

/-- Underlying value of a meet in `SquareRootImage M r hr`. -/
@[simp, grind =] lemma val_inf (u v : SquareRootImage M r hr) :
    (u ⊓ v).val = u.val ⊓ v.val := rfl

/-- Canonical `PseudoMVAlgebra` instance on `[r 0, 1]` from `hr : IsSquareRoot r` via the
Theorem 3.16 operations `r(x) ⊞ r(y) = r(x ⊕ y)`, `y' = y^- ⊕ r(0)`, `y^* = y^\sim ⊕ r(0)`,
`0 = r(0)`, and `1 = 1`. -/
instance instPseudoMVAlgebra : PseudoMVAlgebra (SquareRootImage M r hr) :=
  let zeroElt : SquareRootImage M r hr := ⟨r 0, le_rfl⟩
  let oneElt : SquareRootImage M r hr := ⟨1, le_one (r 0)⟩
  let f (x : M) : SquareRootImage M r hr := ⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩
  let g (u : SquareRootImage M r hr) : M := pMul u.val u.val
  let addFn (u v : SquareRootImage M r hr) : SquareRootImage M r hr := f (g u + g v)
  let negLFn (u : SquareRootImage M r hr) : SquareRootImage M r hr :=
    ⟨pNegL u.val + r 0, le_add_left _ _⟩
  let negRFn (u : SquareRootImage M r hr) : SquareRootImage M r hr :=
    ⟨pNegR u.val + r 0, le_add_left _ _⟩
  have hgf (x : M) : g (f x) = x := hr.pMul_self x
  have hfg (u : SquareRootImage M r hr) : f (g u) = u :=
    ext (hr.apply_pMul_self_of_apply_zero_le u.apply_zero_le)
  have hf1 : f 1 = oneElt := ext hr.isWeakSquareRoot.apply_one
  have hnegL (u : SquareRootImage M r hr) : negLFn u = f (pNegL (g u)) := ext <| by
    change pNegL u.val + r 0 = r (pNegL (pMul u.val u.val))
    rw [hr.apply_pNegL, hr.apply_pMul_self_of_apply_zero_le u.apply_zero_le, pImpL_def]
  have hnegR (u : SquareRootImage M r hr) : negRFn u = f (pNegR (g u)) := ext <| by
    change pNegR u.val + r 0 = r (pNegR (pMul u.val u.val))
    rw [hr.apply_pNegR, hr.apply_pMul_self_of_apply_zero_le u.apply_zero_le, pImpR_def,
      hr.add_apply_zero_comm]
  have hf_inj : Function.Injective f := fun x y h ↦ by
    have hg := congr_arg g h; rwa [hgf, hgf] at hg
  let addMon : AddMonoid (SquareRootImage M r hr) :=
    { add := addFn
      zero := zeroElt
      add_assoc u v w := by
        change f (g (f (g u + g v)) + g w) = f (g u + g (f (g v + g w)))
        rw [hgf, hgf, add_assoc]
      zero_add u := by change f (g (f 0) + g u) = u; rw [hgf, zero_add, hfg]
      add_zero u := by change f (g u + g (f 0)) = u; rw [hgf, add_zero, hfg]
      nsmul := @nsmulRec _ ⟨zeroElt⟩ ⟨addFn⟩
      nsmul_zero _ := rfl
      nsmul_succ _ _ := rfl }
  { toAddMonoid := addMon
    toDistribLattice := inferInstance
    one := oneElt
    bot := zeroElt
    top := oneElt
    le_top u := le_one u.val
    bot_le u := u.apply_zero_le
    pNegL := negLFn
    pNegR := negRFn
    add_one u := by
      change f (g u + g oneElt) = oneElt; rw [← hf1, hgf, PseudoMVAlgebra.add_one_eq_one]
    one_add u := by
      change f (g oneElt + g u) = oneElt; rw [← hf1, hgf, PseudoMVAlgebra.one_add_eq_one]
    pNegL_one := by
      change negLFn oneElt = zeroElt; rw [hnegL, ← hf1, hgf, PseudoMVAlgebra.pNegL_one_eq_zero]
    pNegR_one := by
      change negRFn oneElt = zeroElt; rw [hnegR, ← hf1, hgf, PseudoMVAlgebra.pNegR_one_eq_zero]
    pNegR_pNegL_add u v := by
      change negRFn (f (g (negLFn u) + g (negLFn v))) = negLFn (f (g (negRFn u) + g (negRFn v)))
      simp only [hnegL, hnegR, hgf]; rw [PseudoMVAlgebra.pNegR_pNegL_add]
    lukasiewicz_sup_comm u v := by
      change f (g u + g (negRFn (f (g (negLFn v) + g (negLFn (negRFn u)))))) =
        f (g v + g (negRFn (f (g (negLFn u) + g (negLFn (negRFn v))))))
      simp only [hnegL, hnegR, hgf]; rw [PseudoMVAlgebra.lukasiewicz_sup_comm]
    lukasiewicz_sup_bridge u v := by
      change f (g u + g (negRFn (f (g (negLFn v) + g (negLFn (negRFn u)))))) =
        f (g (negRFn (f (g (negLFn (negLFn v)) + g (negLFn u)))) + g v)
      simp only [hnegL, hnegR, hgf]; rw [PseudoMVAlgebra.lukasiewicz_sup_bridge]
    lukasiewicz_inf u v := by
      change negRFn (f (g (negLFn (f (g (negLFn u) + g v))) + g (negLFn u))) =
        negRFn (f (g (negLFn v) + g (negLFn (f (g u + g (negRFn v))))))
      simp only [hnegL, hnegR, hgf]; rw [PseudoMVAlgebra.lukasiewicz_inf]
    pNegR_pNegL u := by rw [hnegL, hnegR, hgf, PseudoMVAlgebra.pNegR_pNegL_eq, hfg]
    le_iff_pNegL_add_eq_one u v := by
      rw [le_def]
      change u.val ≤ v.val ↔ f (g (negLFn u) + g v) = oneElt
      rw [hnegL, hgf, ← hf1, hf_inj.eq_iff, ← PseudoMVAlgebra.le_iff_pNegL_add_eq_one]
      refine ⟨fun h ↦ pMul_mono h h, fun h ↦ ?_⟩
      have hm := hr.isWeakSquareRoot.monotone h
      rwa [hr.apply_pMul_self_of_apply_zero_le u.apply_zero_le,
        hr.apply_pMul_self_of_apply_zero_le v.apply_zero_le] at hm }

/-- Underlying value of `0` in `SquareRootImage M r hr` is `r 0`. -/
@[simp, grind =] lemma val_zero : (0 : SquareRootImage M r hr).val = r 0 := rfl

/-- Underlying value of `1` in `SquareRootImage M r hr` is `1`. -/
@[simp, grind =] lemma val_one : (1 : SquareRootImage M r hr).val = 1 := rfl

/-- Underlying value of `u + v` in `SquareRootImage M r hr`. -/
@[simp, grind =] lemma val_add (u v : SquareRootImage M r hr) :
    (u + v).val = r (pMul u.val u.val + pMul v.val v.val) := rfl

/-- Underlying value of left negation in `SquareRootImage M r hr` is `pNegL u.val + r 0`. -/
@[simp, grind =]
lemma val_pNegL (u : SquareRootImage M r hr) : (pNegL u).val = pNegL u.val + r 0 := rfl

/-- Underlying value of right negation in `SquareRootImage M r hr` is `pNegR u.val + r 0`. -/
@[simp, grind =]
lemma val_pNegR (u : SquareRootImage M r hr) : (pNegR u).val = pNegR u.val + r 0 := rfl

/-- Underlying value of strong conjunction `pMul u v` in `SquareRootImage M r hr`. -/
@[simp, grind =] lemma val_pMul (u v : SquareRootImage M r hr) :
    (pMul u v).val = r (pMul (pMul u.val u.val) (pMul v.val v.val)) := by
  have hL (w : SquareRootImage M r hr) : (pNegL w).val = r (pNegL (pMul w.val w.val)) := by
    rw [val_pNegL]
    conv_lhs => rw [← hr.apply_pMul_self_of_apply_zero_le w.apply_zero_le]
    rw [← pImpL_def, ← hr.apply_pNegL]
  rw [PseudoMVAlgebra.pMul_def, val_pNegR, val_add, hL u, hL v, hr.pMul_self, hr.pMul_self,
    hr.add_apply_zero_comm, ← pImpR_def, ← hr.apply_pNegR, ← PseudoMVAlgebra.pMul_def]

/-- Addition on `SquareRootImage M r hr` satisfies `r x ⊞ r y = r (x + y)`. -/
lemma apply_add (hr : IsSquareRoot r) (x y : M) :
    (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ +
      ⟨r y, hr.isWeakSquareRoot.apply_zero_le y⟩ :
        SquareRootImage M r hr).val = r (x + y) := by
  rw [val_add, hr.pMul_self, hr.pMul_self]

/-- Left negation on `SquareRootImage M r hr` satisfies
`(r x)' = pNegL (r x) + r 0 = r (pNegL x)`. -/
lemma apply_pNegL_add_zero (hr : IsSquareRoot r) (x : M) :
    (pNegL (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ :
        SquareRootImage M r hr)).val = pNegL (r x) + r 0 ∧
      (pNegL (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ :
        SquareRootImage M r hr)).val = r (pNegL x) :=
  ⟨rfl, by rw [val_pNegL, ← pImpL_def, hr.apply_pNegL]⟩

/-- Right negation on `SquareRootImage M r hr` satisfies
`(r x)^* = pNegR (r x) + r 0 = r (pNegR x)`. -/
lemma apply_pNegR_add_zero (hr : IsSquareRoot r) (x : M) :
    (pNegR (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ :
        SquareRootImage M r hr)).val = pNegR (r x) + r 0 ∧
      (pNegR (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ :
        SquareRootImage M r hr)).val = r (pNegR x) :=
  ⟨rfl, by rw [val_pNegR, hr.add_apply_zero_comm, ← pImpR_def, hr.apply_pNegR]⟩

end SquareRootImage
attribute [local simp] SquareRootImage.apply_zero_le

end SquareRootImageDef
attribute [local simp] SquareRootImage.apply_zero_le

/-- Canonical pseudo MV-algebra isomorphism `M ≃ SquareRootImage M r hr` sending `x ↦ ⟨r x, _⟩`
with inverse `u ↦ u.val ⊙ u.val`. -/
@[expose]
def squareRootImageEquiv {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    PseudoMVEquiv M (SquareRootImage M r hr) where
  toFun x := ⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩
  invFun u := pMul u.val u.val
  left_inv x := hr.pMul_self x
  right_inv u := SquareRootImage.ext (hr.apply_pMul_self_of_apply_zero_le u.apply_zero_le)
  map_add' x y := SquareRootImage.ext (SquareRootImage.apply_add hr x y).symm
  map_pNegL' x := SquareRootImage.ext (SquareRootImage.apply_pNegL_add_zero hr x).2.symm
  map_pNegR' x := SquareRootImage.ext (SquareRootImage.apply_pNegR_add_zero hr x).2.symm

/-- Underlying element of `squareRootImageEquiv hr x` is `r x`. -/
@[simp, grind =]
lemma squareRootImageEquiv_apply {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (x : M) :
    (squareRootImageEquiv hr x).val = r x := rfl

/-- Evaluation of `(squareRootImageEquiv hr).symm u` is `pMul u.val u.val`. -/
@[simp, grind =]
lemma squareRootImageEquiv_symm_apply {M : Type*} [PseudoMVAlgebra M] {r : M → M}
    (hr : IsSquareRoot r) (u : SquareRootImage M r hr) :
    (squareRootImageEquiv hr).symm u = pMul u.val u.val := rfl

/-- Restriction of a square root `r : M → M` onto `SquareRootImage M r hr`. -/
@[expose]
def restrictedSquareRoot {M : Type*} [PseudoMVAlgebra M] (r : M → M) (hr : IsSquareRoot r)
    (u : SquareRootImage M r hr) : SquareRootImage M r hr :=
  ⟨r u.val, hr.isWeakSquareRoot.apply_zero_le u.val⟩

/-- Underlying element of `restrictedSquareRoot r hr u` is `r u.val`. -/
@[simp, grind =]
lemma restrictedSquareRoot_apply {M : Type*} [PseudoMVAlgebra M] (r : M → M)
    (hr : IsSquareRoot r) (u : SquareRootImage M r hr) :
    (restrictedSquareRoot r hr u).val = r u.val := rfl

/-- Definitional formula for `restrictedSquareRoot r hr`. -/
lemma restrictedSquareRoot_def {M : Type*} [PseudoMVAlgebra M] (r : M → M)
    (hr : IsSquareRoot r) :
    restrictedSquareRoot r hr = fun u ↦ ⟨r u.val, hr.isWeakSquareRoot.apply_zero_le u.val⟩ := rfl

/-- **Theorem 3.16**: for any square root `r` on `M`, `Set.range r = Set.Icc (r 0) 1`,
`SquareRootImage M r hr` forms a pseudo MV-algebra under the operations
`r(x) ⊞ r(y) = r(x ⊕ y)`, `y' = y^- ⊕ r(0)`, `y^* = y^\sim ⊕ r(0)`, `0' = r(0)`, `1' = 1`, `M`
is isomorphic to `SquareRootImage M r hr` via `x ↦ r x`, and `restrictedSquareRoot r hr` is a
square root on `SquareRootImage M r hr`. -/
theorem thm_intv1 {M : Type*} [PseudoMVAlgebra M] {r : M → M} (hr : IsSquareRoot r) :
    Set.range r = Set.Icc (r 0) 1 ∧
      (∀ x y : M,
        (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ +
          ⟨r y, hr.isWeakSquareRoot.apply_zero_le y⟩ : SquareRootImage M r hr).val = r (x + y) ∧
        (pNegL (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ : SquareRootImage M r hr)).val =
          pNegL (r x) + r 0 ∧
        (pNegR (⟨r x, hr.isWeakSquareRoot.apply_zero_le x⟩ : SquareRootImage M r hr)).val =
          pNegR (r x) + r 0) ∧
      Nonempty (PseudoMVEquiv M (SquareRootImage M r hr)) ∧
      IsSquareRoot (restrictedSquareRoot r hr) := by
  refine ⟨prop_3_2_11_c_range hr,
    fun x y ↦ ⟨SquareRootImage.apply_add hr x y,
      (SquareRootImage.apply_pNegL_add_zero hr x).1,
      (SquareRootImage.apply_pNegR_add_zero hr x).1⟩,
    ⟨squareRootImageEquiv hr⟩, ?_⟩
  have hconj : restrictedSquareRoot r hr =
      (squareRootImageEquiv hr) ∘ r ∘ (squareRootImageEquiv hr).symm :=
    funext fun u ↦ SquareRootImage.ext <| by
      dsimp only [Function.comp_apply]
      rw [restrictedSquareRoot_apply, squareRootImageEquiv_apply, squareRootImageEquiv_symm_apply,
        hr.apply_pMul_self_of_apply_zero_le u.apply_zero_le]
  rw [hconj]
  exact thm_corHome_two hr (squareRootImageEquiv hr)

end Lemma39AndImageAlgebra

end

end Papers.arxiv_2210_09350
