module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03629.Defs
public import Papers.arxiv_2206_03629.AltDefs
public import PaperLib.Algebra.NonAssociative.Alternative

/-!
# Alternative, Pre-Alternative, and Post-Alternative Algebras

Formalization under standard Lean axioms of the Section 3 theory of alternative,
pre-alternative, and post-alternative algebras, alternative bimodule algebras, semidirect products,
and weighted alternative $\mathcal{O}$-operators and Rota–Baxter operators from Harrathi, Mabrouk,
Ncib, and Silvestrov (`arXiv:2206.03629v1`), covering polarized associators and Malcev
admissibility, `PreAltTotal`, `IsAltBimodule.isMalcevRep_sub`, `PreAltToPreMalcev`,
`AltSemidirect`, `PostAltZeroDot`, `PostAltDot`, `PostAltAssoc`, `WeightedAltOOpCarrier`,
`AltRotaBaxterPostAlt`, and explicit split-octonion counterexamples to
`SatisfiesLiteralPostAltEight` and `SatisfiesLiteralPreAltTwo`.

## Main declarations

- `Papers.arxiv_2206_03629.isAlternative_iff_associator_add_swap`, `IsMalcevAdmissible`,
  `alt_isMalcevAdmissible`, `leftSuccEnd`, `rightPrecEnd`, `PreAltTotal.instIsAlternative`,
  `PreAltTotal.isAltBimodule`, `IsAltBimodule.isMalcevRep_sub`, `PreAltToPreMalcev`,
  `PreMalcevRing.ofPreAlt`, `AltSemidirect.isAlternative_iff`, `isAltBimoduleAlgebra_regular`,
  `PostAltZeroDot`, `PostAltDot.instIsAlternative`, `PostAltAssoc.instIsAlternative`,
  `PostAltRing.isAltBimoduleAlgebra`, `WeightedAltOOpCarrier`, `AltRotaBaxterPostAlt`,
  `not_satisfiesLiteralPostAltEight_octonion`, `not_satisfiesLiteralPreAltTwo_truncOctonion`,
  `exists_isAlternative_preAltTotal_nonassoc`

## Source correspondence

- `main.tex`: Section 3.1, Remark 3.1 (Eqs. (3.2)–(3.3)),
  Example 3.1, Propositions 3.1–3.2; Section 3.2, Proposition 3.3,
  Remark 3.2, Theorems 3.1–3.2 (Eq. (3.30)), and Corollary 3.1.
-/

public section

namespace Papers.arxiv_2206_03629
universe u v w

/-! ### 1. Alternative algebras, polarized associators, and Malcev admissibility -/

private lemma eq_zero_of_add_self_eq_zero_of_invertible_two {R M : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup M] [Module R M] {u : M} (hu : u + u = 0) : u = 0 := by
  have h2 : (2 : R) • u = 0 := by simpa only [two_smul] using hu
  calc u = (⅟(2 : R) * (2 : R)) • u := by rw [invOf_mul_self, one_smul]
    _ = ⅟(2 : R) • ((2 : R) • u) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]

private lemma eq_zero_of_add_self_eq_zero_of_isAddTorsionFree {M : Type*} [AddCommGroup M]
    [IsAddTorsionFree M] {u : M} (hu : u + u = 0) : u = 0 :=
  eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.zero_right _)
    (by rw [two_nsmul, hu, smul_zero])

/-- Polarized associator swap identities on any alternative ring. -/
theorem isAlternative_associator_add_swap (A : Type*) [NonUnitalNonAssocRing A]
    [IsAlternative A] :
    (∀ x y z : A, associator x y z + associator y x z = 0) ∧
    (∀ x y z : A, associator z x y + associator z y x = 0) :=
  ⟨associator_add_swap_left, fun x y z ↦ associator_add_swap_right z x y⟩

/-- For `2` invertible in `R`, alternativity equals the two polarized associator laws. -/
theorem isAlternative_iff_associator_add_swap (R A : Type*) [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] :
    IsAlternative A ↔
      (∀ x y z : A, associator x y z + associator y x z = 0) ∧
      (∀ x y z : A, associator z x y + associator z y x = 0) := by
  refine ⟨fun _ ↦ isAlternative_associator_add_swap A, fun ⟨hL, hR⟩ ↦ ?_⟩
  rw [isAlternative_iff_associator_eq_zero]
  exact ⟨fun x y ↦ eq_zero_of_add_self_eq_zero_of_invertible_two (R := R) (hL x x y),
    fun x y ↦ eq_zero_of_add_self_eq_zero_of_invertible_two (R := R) (hR y y x)⟩

/-- For additive-torsion-free rings, alternativity equals the two polarized associator laws. -/
theorem isAlternative_iff_associator_add_swap_of_isAddTorsionFree (A : Type*)
    [NonUnitalNonAssocRing A] [IsAddTorsionFree A] :
    IsAlternative A ↔
      (∀ x y z : A, associator x y z + associator y x z = 0) ∧
      (∀ x y z : A, associator z x y + associator z y x = 0) := by
  refine ⟨fun _ ↦ isAlternative_associator_add_swap A, fun ⟨hL, hR⟩ ↦ ?_⟩
  rw [isAlternative_iff_associator_eq_zero]
  exact ⟨fun x y ↦ eq_zero_of_add_self_eq_zero_of_isAddTorsionFree (hL x x y),
    fun x y ↦ eq_zero_of_add_self_eq_zero_of_isAddTorsionFree (hR y y x)⟩

/-- Predicate asserting that a non-unital ring `A` is *Malcev admissible*. -/
@[expose] def IsMalcevAdmissible (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  ∀ x y z : AltMalcev A, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆

theorem isMalcevAdmissible_def (A : Type*) [NonUnitalNonAssocRing A] :
    IsMalcevAdmissible A =
      ∀ x y z : AltMalcev A, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ := rfl
@[simp, grind =] theorem isMalcevAdmissible_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsMalcevAdmissible A ↔
      ∀ x y z : AltMalcev A, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ := Iff.rfl

/-- Constructs `MalcevRing (AltMalcev A)` from `IsMalcevAdmissible A`. -/
@[expose, instance_reducible]
def IsMalcevAdmissible.toMalcevRing {A : Type*} [NonUnitalNonAssocRing A]
    (h : IsMalcevAdmissible A) : MalcevRing (AltMalcev A) where
  add_lie x y z := by
    simp only [AltMalcev.lie_def, AltMalcev.toRing_add, ← AltMalcev.of_add]
    exact congrArg AltMalcev.of (by simp only [add_mul, mul_add]; abel)
  lie_add x y z := by
    simp only [AltMalcev.lie_def, AltMalcev.toRing_add, ← AltMalcev.of_add]
    exact congrArg AltMalcev.of (by simp only [add_mul, mul_add]; abel)
  lie_self x := by rw [AltMalcev.lie_def, sub_self, AltMalcev.of_zero]
  malcev_jacobi := h

/-- Constructs `MalcevAlgebra R (AltMalcev A)` from `IsMalcevAdmissible A`. -/
@[expose, instance_reducible]
def IsMalcevAdmissible.toMalcevAlgebra (R : Type u) {A : Type v} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (h : IsMalcevAdmissible A) : @MalcevAlgebra R (AltMalcev A) _ (h.toMalcevRing) :=
  let _ : MalcevRing (AltMalcev A) := h.toMalcevRing
  { toModule := AltMalcev.instModule
    smul_lie := fun r x y ↦ by
      simp only [AltMalcev.lie_def, AltMalcev.toRing_smul, ← AltMalcev.of_smul]
      exact congrArg AltMalcev.of (by rw [smul_mul_assoc, mul_smul_comm, smul_sub])
    lie_smul := fun r x y ↦ by
      simp only [AltMalcev.lie_def, AltMalcev.toRing_smul, ← AltMalcev.of_smul]
      exact congrArg AltMalcev.of (by rw [mul_smul_comm, smul_mul_assoc, smul_sub]) }

/-- Every non-unital alternative ring `A` is Malcev admissible. -/
theorem alt_isMalcevAdmissible (A : Type*) [NonUnitalNonAssocRing A] [IsAlternative A] :
    IsMalcevAdmissible A := MalcevRing.malcev_jacobi
/-- Commutator bracket formula on `AltMalcev A`. -/
theorem altMalcev_lie_eq {A : Type*} [NonUnitalNonAssocRing A] (x y : A) :
    ⁅AltMalcev.of x, AltMalcev.of y⁆ = AltMalcev.of (x * y - y * x) := rfl

/-! ### 2. Pre-alternative algebras, total alternative algebras, and pre-Malcev algebras -/

private lemma preAltTotal_eq_zero_iff {A : Type*} [AddCommGroup A] (x : PreAltTotal A) :
    x = 0 ↔ x.toPreAlt = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← PreAltTotal.of_toPreAlt x, h]; rfl⟩

/-- Left `succ`-multiplication operator `PreAltTotal A →ₗ[R] Module.End R (PreAltTotal A)`. -/
@[expose] def leftSuccEnd (R A : Type*) [CommRing R] [PreAltRing A] [PreAltAlgebra R A] :
    PreAltTotal A →ₗ[R] Module.End R (PreAltTotal A) where
  toFun x :=
    ⟨⟨fun y ↦ PreAltTotal.of (PreAltRing.succ x.toPreAlt y.toPreAlt),
      fun y z ↦ congrArg PreAltTotal.of (PreAltRing.succ_add x.toPreAlt y.toPreAlt z.toPreAlt)⟩,
     fun r y ↦ congrArg PreAltTotal.of (PreAltAlgebra.succ_smul r x.toPreAlt y.toPreAlt)⟩
  map_add' x y := LinearMap.ext fun z ↦
    congrArg PreAltTotal.of (PreAltRing.add_succ x.toPreAlt y.toPreAlt z.toPreAlt)
  map_smul' r x := LinearMap.ext fun z ↦
    congrArg PreAltTotal.of (PreAltAlgebra.smul_succ r x.toPreAlt z.toPreAlt)

theorem leftSuccEnd_def (R A : Type*) [CommRing R] [PreAltRing A] [PreAltAlgebra R A]
    (x : PreAltTotal A) :
    ⇑(leftSuccEnd R A x) = fun y ↦ PreAltTotal.of (PreAltRing.succ x.toPreAlt y.toPreAlt) := rfl
@[simp, grind =] theorem leftSuccEnd_apply (R A : Type*) [CommRing R] [PreAltRing A]
    [PreAltAlgebra R A] (x y : PreAltTotal A) :
    leftSuccEnd R A x y = PreAltTotal.of (PreAltRing.succ x.toPreAlt y.toPreAlt) := rfl

/-- Right `prec`-multiplication operator `PreAltTotal A →ₗ[R] Module.End R (PreAltTotal A)`. -/
@[expose] def rightPrecEnd (R A : Type*) [CommRing R] [PreAltRing A] [PreAltAlgebra R A] :
    PreAltTotal A →ₗ[R] Module.End R (PreAltTotal A) where
  toFun x :=
    ⟨⟨fun y ↦ PreAltTotal.of (PreAltRing.prec y.toPreAlt x.toPreAlt),
      fun y z ↦ congrArg PreAltTotal.of (PreAltRing.add_prec y.toPreAlt z.toPreAlt x.toPreAlt)⟩,
     fun r y ↦ congrArg PreAltTotal.of (PreAltAlgebra.smul_prec r y.toPreAlt x.toPreAlt)⟩
  map_add' x y := LinearMap.ext fun z ↦
    congrArg PreAltTotal.of (PreAltRing.prec_add z.toPreAlt x.toPreAlt y.toPreAlt)
  map_smul' r x := LinearMap.ext fun z ↦
    congrArg PreAltTotal.of (PreAltAlgebra.prec_smul r z.toPreAlt x.toPreAlt)

theorem rightPrecEnd_def (R A : Type*) [CommRing R] [PreAltRing A] [PreAltAlgebra R A]
    (x : PreAltTotal A) :
    ⇑(rightPrecEnd R A x) = fun y ↦ PreAltTotal.of (PreAltRing.prec y.toPreAlt x.toPreAlt) := rfl
@[simp, grind =] theorem rightPrecEnd_apply (R A : Type*) [CommRing R] [PreAltRing A]
    [PreAltAlgebra R A] (x y : PreAltTotal A) :
    rightPrecEnd R A x y = PreAltTotal.of (PreAltRing.prec y.toPreAlt x.toPreAlt) := rfl

namespace PreAltTotal
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PreAltTotal A) := inferInstanceAs (IsAddTorsionFree A)

/-- Polarized left alternativity on `PreAltTotal A` (characteristic-free). -/
theorem associator_add_swap_left {A : Type v} [PreAltRing A] (x y z : PreAltTotal A) :
    associator x y z + associator y x z = 0 := by
  rw [preAltTotal_eq_zero_iff]
  let a := x.toPreAlt; let b := y.toPreAlt; let c := z.toPreAlt
  let p := PreAltRing.prec (A := A); let s := PreAltRing.succ (A := A)
  let m := PreAltRing.totalMul (A := A)
  have hsum : (associator x y z + associator y x z).toPreAlt =
      (p (s a b) c - s a (p b c) + p (p b a) c - p b (m a c)) +
      (p (s b a) c - s b (p a c) + p (p a b) c - p a (m b c)) +
      (s (m a b) c - s a (s b c) + s (m b a) c - s b (s a c)) := by
    change (m (m a b) c - m a (m b c)) + (m (m b a) c - m b (m a c)) = _
    simp only [m, p, s, PreAltRing.totalMul_def, PreAltRing.add_prec, PreAltRing.prec_add,
      PreAltRing.add_succ, PreAltRing.succ_add]; abel
  rw [hsum, PreAltRing.preAlt_one_eq, PreAltRing.preAlt_one_eq, PreAltRing.preAlt_three_eq]; simp

/-- Polarized right alternativity on `PreAltTotal A` (characteristic-free). -/
theorem associator_add_swap_right {A : Type v} [PreAltRing A] (x y z : PreAltTotal A) :
    associator z x y + associator z y x = 0 := by
  rw [preAltTotal_eq_zero_iff]
  let a := x.toPreAlt; let b := y.toPreAlt; let c := z.toPreAlt
  let p := PreAltRing.prec (A := A); let s := PreAltRing.succ (A := A)
  let m := PreAltRing.totalMul (A := A)
  have hsum : (associator z x y + associator z y x).toPreAlt =
      (p (s c b) a - s c (p b a) + s (m c a) b - s c (s a b)) +
      (p (s c a) b - s c (p a b) + s (m c b) a - s c (s b a)) +
      (p (p c a) b - p c (m a b) + p (p c b) a - p c (m b a)) := by
    change (m (m c a) b - m c (m a b)) + (m (m c b) a - m c (m b a)) = _
    simp only [m, p, s, PreAltRing.totalMul_def, PreAltRing.add_prec, PreAltRing.prec_add,
      PreAltRing.add_succ, PreAltRing.succ_add]; abel
  rw [hsum, PreAltRing.preAlt_two_eq, PreAltRing.preAlt_two_eq, PreAltRing.preAlt_four_eq]; simp

/-- An additive-torsion-free pre-alternative ring is alternative under its total product. -/
instance instIsAlternative {A : Type v} [PreAltRing A] [IsAddTorsionFree A] :
    IsAlternative (PreAltTotal A) :=
  (isAlternative_iff_associator_add_swap_of_isAddTorsionFree (PreAltTotal A)).mpr
    ⟨associator_add_swap_left, associator_add_swap_right⟩

/-- When `2` is invertible in `R`, `PreAltTotal A` is an alternative `R`-algebra. -/
theorem isAlternativeOfInvertibleTwo (R : Type u) {A : Type v} [CommRing R] [Invertible (2 : R)]
    [PreAltRing A] [PreAltAlgebra R A] : IsAlternative (PreAltTotal A) :=
  (isAlternative_iff_associator_add_swap R (PreAltTotal A)).mpr
    ⟨associator_add_swap_left, associator_add_swap_right⟩

/-- `(leftSuccEnd R A, rightPrecEnd R A)` forms an alternative bimodule of `PreAltTotal A`. -/
theorem isAltBimodule (R A : Type*) [CommRing R] [PreAltRing A] [PreAltAlgebra R A] :
    IsAltBimodule R (leftSuccEnd R A) (rightPrecEnd R A) := by
  refine ⟨fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_,
    fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_⟩
  all_goals
    have hsub (u v : PreAltTotal A) : (u - v).toPreAlt = u.toPreAlt - v.toPreAlt := rfl
    have hadd (u v : PreAltTotal A) : (u + v).toPreAlt = u.toPreAlt + v.toPreAlt := rfl
    have hof (a : A) : (PreAltTotal.of a).toPreAlt = a := rfl
    have hm (u v : PreAltTotal A) :
        (u * v).toPreAlt = PreAltRing.totalMul u.toPreAlt v.toPreAlt := rfl
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, leftSuccEnd_apply, rightPrecEnd_apply, preAltTotal_eq_zero_iff,
      hsub, hadd, hof, hm]
  · rw [← PreAltRing.preAlt_four_eq x.toPreAlt y.toPreAlt z.toPreAlt]; abel
  · rw [← PreAltRing.preAlt_three_eq x.toPreAlt y.toPreAlt z.toPreAlt]; abel
  · rw [← PreAltRing.preAlt_two_eq x.toPreAlt z.toPreAlt y.toPreAlt]; abel
  · rw [← PreAltRing.preAlt_one_eq x.toPreAlt z.toPreAlt y.toPreAlt]; abel

end PreAltTotal

private lemma add_fn_sub {α β : Type*} [AddCommGroup α] [AddCommGroup β] (f : α → β)
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : α) : f (x - y) = f x - f y := by
  have h0 : f 0 = 0 := add_left_cancel (by rw [← hf 0 0, zero_add, add_zero])
  have hn : f (-y) = -f y := eq_neg_of_add_eq_zero_left (by rw [← hf (-y) y, neg_add_cancel, h0])
  rw [sub_eq_add_neg, hf, hn, ← sub_eq_add_neg]

private lemma biadd_bimodule_sub_malcev_id {A V : Type*} [NonUnitalNonAssocRing A]
    [AddCommGroup V] (l r : A → V → V)
    (hl_addL : ∀ x y v, l (x + y) v = l x v + l y v)
    (hl_addR : ∀ x u v, l x (u + v) = l x u + l x v)
    (hr_addL : ∀ x y v, r (x + y) v = r x v + r y v)
    (hr_addR : ∀ x u v, r x (u + v) = r x u + r x v)
    (h1 : ∀ x y v, l (x * y) v + l (y * x) v - l x (l y v) - l y (l x v) = 0)
    (h2 : ∀ x y v, r x (r y v) + r y (r x v) - r (x * y) v - r (y * x) v = 0)
    (h3 : ∀ x y v, l (x * y) v + r y (l x v) - l x (l y v) - l x (r y v) = 0)
    (h4 : ∀ x y v, r y (l x v) + r y (r x v) - l x (r y v) - r (x * y) v = 0)
    (x y z : A) (t : V) :
    let rho := fun u v ↦ l u v - r u v; let c := fun u v ↦ u * v - v * u
    rho (c y z) (rho x t) + rho (c (c x y) z) t + rho y (rho (c x z) t) -
      rho x (rho y (rho z t)) + rho z (rho x (rho y t)) = 0 := by
  have hl0R a : l a 0 = 0 := add_left_cancel (by rw [← hl_addR a 0 0, zero_add, add_zero])
  have hr0R a : r a 0 = 0 := add_left_cancel (by rw [← hr_addR a 0 0, zero_add, add_zero])
  have hl_subL a b v := add_fn_sub (fun w ↦ l w v) (fun u w ↦ hl_addL u w v) a b
  have hl_subR a := add_fn_sub (l a) (hl_addR a)
  have hr_subL a b v := add_fn_sub (fun w ↦ r w v) (fun u w ↦ hr_addL u w v) a b
  have hr_subR a := add_fn_sub (r a) (hr_addR a)
  let b1 a b v := l (a * b) v + l (b * a) v - l a (l b v) - l b (l a v)
  let b2 a b v := r a (r b v) + r b (r a v) - r (a * b) v - r (b * a) v
  let b3 a b v := l (a * b) v + r b (l a v) - l a (l b v) - l a (r b v)
  let b4 a b v := r b (l a v) + r b (r a v) - l a (r b v) - r (a * b) v
  let piece : V := (4 : ℤ) • b1 (x * y) z t + (2 : ℤ) • b1 (y * x) z t -
    (4 : ℤ) • b1 x y (l z t) - (2 : ℤ) • b1 x y (r z t) - (5 : ℤ) • b1 y z (l x t) -
    b1 y z (r x t) - b2 (x * y) z t + b2 (y * x) z t + b2 x y (l z t) - b2 x y (r z t) +
    (2 : ℤ) • b2 y z (l x t) - (2 : ℤ) • b2 y z (r x t) - (3 : ℤ) • b3 (x * y) z t -
    (3 : ℤ) • b3 (y * x) z t + (5 : ℤ) • b3 x y (l z t) + b3 x y (r z t) +
    (3 : ℤ) • b3 y x (l z t) - (3 : ℤ) • b3 y x (r z t) + (6 : ℤ) • b3 y z (l x t) -
    (5 : ℤ) • b3 z (x * y) t - b3 z (y * x) t + (4 : ℤ) • b3 z y (l x t) +
    (2 : ℤ) • b3 z y (r x t) + (2 : ℤ) • b4 (x * y) z t - (2 : ℤ) • b4 (y * x) z t -
    (6 : ℤ) • b4 x y (l z t) - (2 : ℤ) • b4 y x (l z t) + (2 : ℤ) • b4 y x (r z t) -
    b4 y z (l x t) + b4 y z (r x t) - (3 : ℤ) • b4 z y (l x t) + (3 : ℤ) • b4 z y (r x t) -
    (5 : ℤ) • l y (b1 x z t) + (2 : ℤ) • l y (b2 x z t) + (6 : ℤ) • l y (b3 x z t) +
    (4 : ℤ) • l y (b3 z x t) - l y (b4 x z t) - (3 : ℤ) • l y (b4 z x t) +
    (3 : ℤ) • l z (b1 x y t) - (4 : ℤ) • l z (b3 x y t) - (2 : ℤ) • l z (b3 y x t) +
    (5 : ℤ) • l z (b4 x y t) + l z (b4 y x t) - r y (b1 x z t) - (2 : ℤ) • r y (b2 x z t) +
    (2 : ℤ) • r y (b3 z x t) + r y (b4 x z t) + (3 : ℤ) • r y (b4 z x t) +
    (3 : ℤ) • r z (b1 x y t) - (2 : ℤ) • r z (b3 x y t) + (2 : ℤ) • r z (b3 y x t) +
    r z (b4 x y t) - r z (b4 y x t)
  have hpiece : piece = 0 := by
    simp only [piece, b1, b2, b3, b4, h1, h2, h3, h4, hl0R, hr0R, zsmul_zero, add_zero, sub_zero]
  have hid : (l (y * z - z * y) (l x t - r x t) - r (y * z - z * y) (l x t - r x t)) +
      (l ((x * y - y * x) * z - z * (x * y - y * x)) t -
        r ((x * y - y * x) * z - z * (x * y - y * x)) t) +
      (l y (l (x * z - z * x) t - r (x * z - z * x) t) -
        r y (l (x * z - z * x) t - r (x * z - z * x) t)) -
      (l x (l y (l z t - r z t) - r y (l z t - r z t)) -
        r x (l y (l z t - r z t) - r y (l z t - r z t))) +
      (l z (l x (l y t - r y t) - r x (l y t - r y t)) -
        r z (l x (l y t - r y t) - r x (l y t - r y t))) = piece := by
    simp only [piece, b1, b2, b3, b4, sub_mul, mul_sub, hl_subL, hl_subR, hr_subL, hr_subR,
      hl_addR, hr_addR, zsmul_add, zsmul_sub]; abel
  simpa only [hid] using hpiece

/-- Characteristic-free Malcev representation identity for `(l - r)` of any alternative
bimodule `(l, r)`. -/
theorem IsAltBimodule.sub_malcevRep_id {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [AddCommGroup V] [Module R V] {l r : A →ₗ[R] Module.End R V}
    (h : IsAltBimodule R l r) (x y z : A) (t : V) :
    (l - r) ((x * y - y * x) * z - z * (x * y - y * x)) t =
      (l - r) x ((l - r) y ((l - r) z t)) - (l - r) z ((l - r) x ((l - r) y t)) +
        (l - r) y ((l - r) (z * x - x * z) t) - (l - r) (y * z - z * y) ((l - r) x t) := by
  have hmain := biadd_bimodule_sub_malcev_id (fun a v ↦ l a v) (fun a v ↦ r a v)
    (fun a b v ↦ by rw [map_add, LinearMap.add_apply]) (fun a u v ↦ map_add (l a) u v)
    (fun a b v ↦ by rw [map_add, LinearMap.add_apply]) (fun a u v ↦ map_add (r a) u v)
    h.left_alt_apply h.right_alt_apply h.left_right_one_apply h.left_right_two_apply x y z t
  have hskew : (l - r) (z * x - x * z) t = -((l - r) (x * z - z * x) t) := by
    rw [← neg_sub (x * z) (z * x), map_neg, LinearMap.neg_apply]
  rw [hskew, ← sub_eq_zero]; simp only [LinearMap.sub_apply, map_neg] at hmain ⊢
  rw [← hmain]; abel

/-- Any alternative bimodule `(l, r)` induces a Malcev representation `l - r` of `AltMalcev A` on
`V` (characteristic-free). -/
theorem IsAltBimodule.isMalcevRep_sub {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A]
    [AddCommGroup V] [Module R V] {l r : A →ₗ[R] Module.End R V} (h : IsAltBimodule R l r) :
    IsMalcevRep R (A := AltMalcev A)
      ⟨⟨fun x ↦ (l - r) x.toRing, fun _ _ ↦ map_add (l - r) _ _⟩,
       fun s _ ↦ map_smul (l - r) s _⟩ := by
  rw [isMalcevRep_iff_apply]; intro x y z v
  simp only [AltMalcev.lie_def, AltMalcev.toRing_of]
  exact h.sub_malcevRep_id x.toRing y.toRing z.toRing v

/-- Type wrapper equipping a `PreAltRing A` with `x ▷ y = x ≻ y - y ≺ x`. -/
@[expose] def PreAltToPreMalcev (A : Type v) : Type v := A

namespace PreAltToPreMalcev

/-- Wraps an element of `A` into `PreAltToPreMalcev A`. -/
@[expose] def of {A : Type v} (x : A) : PreAltToPreMalcev A := x
/-- Extracts the underlying element of `A` from `PreAltToPreMalcev A`. -/
@[expose] def toPreAlt {A : Type v} (x : PreAltToPreMalcev A) : A := x

@[simp] theorem toPreAlt_of {A : Type v} (x : A) : toPreAlt (of x) = x := rfl
@[simp] theorem of_toPreAlt {A : Type v} (x : PreAltToPreMalcev A) : of (toPreAlt x) = x := rfl
instance instNonempty {A : Type v} [Nonempty A] : Nonempty (PreAltToPreMalcev A) := ‹_›
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (PreAltToPreMalcev A) := ‹_›
instance instInhabited {A : Type v} [Inhabited A] : Inhabited (PreAltToPreMalcev A) := ‹_›
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PreAltToPreMalcev A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PreAltToPreMalcev A) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PreAltToPreMalcev A) := inferInstanceAs (IsAddTorsionFree A)

@[simp] theorem of_zero {A : Type v} [AddCommGroup A] : of (0 : A) = 0 := rfl
@[simp] theorem of_add {A : Type v} [AddCommGroup A] (x y : A) : of (x + y) = of x + of y := rfl
@[simp] theorem toPreAlt_add {A : Type v} [AddCommGroup A] (x y : PreAltToPreMalcev A) :
    toPreAlt (x + y) = toPreAlt x + toPreAlt y := rfl
@[simp] theorem of_sub {A : Type v} [AddCommGroup A] (x y : A) : of (x - y) = of x - of y := rfl
@[simp] theorem of_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : A) : of (r • x) = r • of x := rfl
@[simp] theorem toPreAlt_smul {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A]
    (r : R) (x : PreAltToPreMalcev A) : toPreAlt (r • x) = r • toPreAlt x := rfl

private lemma totalMul_eq_totalMul_of_preAlt {A : Type v} [PreAltRing A] (x y : A) :
    (PreAltRing.succ x y - PreAltRing.prec y x) - (PreAltRing.succ y x - PreAltRing.prec x y) =
      PreAltRing.totalMul x y - PreAltRing.totalMul y x := by
  rw [PreAltRing.totalMul_def, PreAltRing.totalMul_def]; abel

/-- Characteristic-free pre-Malcev ring instance on `PreAltToPreMalcev A`. -/
instance instPreMalcevRing {A : Type v} [PreAltRing A] : PreMalcevRing (PreAltToPreMalcev A) where
  tri x y := of (PreAltRing.succ x.toPreAlt y.toPreAlt - PreAltRing.prec y.toPreAlt x.toPreAlt)
  add_tri x y z := by
    rw [← of_add]; apply congrArg of
    simp only [toPreAlt_add, PreAltRing.add_succ, PreAltRing.prec_add]; abel
  tri_add x y z := by
    rw [← of_add]; apply congrArg of
    simp only [toPreAlt_add, PreAltRing.succ_add, PreAltRing.add_prec]; abel
  preMalcev_id x y z t := by
    let _ : NonUnitalNonAssocRing (PreAltTotal A) := inferInstance
    let l : PreAltTotal A → A → A := fun a b ↦ PreAltRing.succ a.toPreAlt b
    let r : PreAltTotal A → A → A := fun a b ↦ PreAltRing.prec b a.toPreAlt
    have hm (u v : PreAltTotal A) :
        (u * v).toPreAlt = PreAltRing.totalMul u.toPreAlt v.toPreAlt := rfl
    have hid := biadd_bimodule_sub_malcev_id l r
      (fun a b v ↦ PreAltRing.add_succ a.toPreAlt b.toPreAlt v)
      (fun a u v ↦ PreAltRing.succ_add a.toPreAlt u v)
      (fun a b v ↦ PreAltRing.prec_add v a.toPreAlt b.toPreAlt)
      (fun a u v ↦ PreAltRing.add_prec u v a.toPreAlt)
      (fun a b v ↦ by
        dsimp only [l]; rw [hm, hm, ← PreAltRing.preAlt_three_eq a.toPreAlt b.toPreAlt v]; abel)
      (fun a b v ↦ by
        dsimp only [r]; rw [hm, hm, ← PreAltRing.preAlt_four_eq a.toPreAlt b.toPreAlt v]; abel)
      (fun a b v ↦ by
        dsimp only [l, r]; rw [hm, ← PreAltRing.preAlt_two_eq a.toPreAlt v b.toPreAlt]; abel)
      (fun a b v ↦ by
        dsimp only [l, r]; rw [hm, ← PreAltRing.preAlt_one_eq a.toPreAlt v b.toPreAlt]; abel)
      (PreAltTotal.of x.toPreAlt) (PreAltTotal.of y.toPreAlt)
      (PreAltTotal.of z.toPreAlt) t.toPreAlt
    dsimp only [l, r] at hid
    have hs2 (u v : PreAltTotal A) : (u - v).toPreAlt = u.toPreAlt - v.toPreAlt := rfl
    simp only [hs2, hm, PreAltTotal.toPreAlt_of, ← totalMul_eq_totalMul_of_preAlt] at hid
    dsimp only; simp only [toPreAlt_of, ← of_add, ← of_sub]
    rw [hid, of_zero]

@[simp, grind =] theorem tri_def {A : Type v} [PreAltRing A] (x y : PreAltToPreMalcev A) :
    PreMalcevRing.tri x y =
      of (PreAltRing.succ x.toPreAlt y.toPreAlt - PreAltRing.prec y.toPreAlt x.toPreAlt) := rfl

/-- The pre-Malcev commutator on `PreAltToPreMalcev A` agrees with the total commutator. -/
theorem preComm_eq {A : Type v} [PreAltRing A] (x y : PreAltToPreMalcev A) :
    PreMalcevRing.preComm x y =
      of (PreAltRing.totalMul x.toPreAlt y.toPreAlt -
        PreAltRing.totalMul y.toPreAlt x.toPreAlt) := by
  rw [PreMalcevRing.preComm_def, tri_def, tri_def, ← of_sub, totalMul_eq_totalMul_of_preAlt]

/-- Pre-Malcev `R`-algebra instance on `PreAltToPreMalcev A`. -/
instance instPreMalcevAlgebra {R : Type u} {A : Type v} [CommRing R] [PreAltRing A]
    [PreAltAlgebra R A] : PreMalcevAlgebra R (PreAltToPreMalcev A) where
  smul_tri r x y := by
    change of _ = r • of _
    rw [toPreAlt_smul, ← of_smul, PreAltAlgebra.smul_succ, PreAltAlgebra.prec_smul, smul_sub]
  tri_smul r x y := by
    change of _ = r • of _
    rw [toPreAlt_smul, ← of_smul, PreAltAlgebra.succ_smul, PreAltAlgebra.smul_prec, smul_sub]

end PreAltToPreMalcev

/-- Explicit `PreMalcevRing` constructor from any `PreAltRing A`. -/
@[expose, instance_reducible] def PreMalcevRing.ofPreAlt (A : Type v) [PreAltRing A] :
    PreMalcevRing (PreAltToPreMalcev A) := inferInstance

/-- Explicit `PreMalcevAlgebra R` constructor from any `PreAltAlgebra R A`. -/
@[expose, instance_reducible] def PreMalcevAlgebra.ofPreAlt (R : Type u) (A : Type v) [CommRing R]
    [PreAltRing A] [PreAltAlgebra R A] : PreMalcevAlgebra R (PreAltToPreMalcev A) := inferInstance

/-! ### 3. $A$-bimodule alternative algebras and semidirect products -/

namespace AltSemidirect
section SemidirectEquiv
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [NonUnitalNonAssocRing V] [Module R V] {l r : A →ₗ[R] Module.End R V}

private lemma associator_add_swap_left_fst (p q s : AltSemidirect l r) :
    (associator p q s + associator q p s).fst =
      associator p.fst q.fst s.fst + associator q.fst p.fst s.fst := by
  simp only [associator_apply, add_fst, sub_fst, mul_fst]

private lemma associator_add_swap_left_snd (p q s : AltSemidirect l r) :
    (associator p q s + associator q p s).snd =
      (associator p.snd q.snd s.snd + associator q.snd p.snd s.snd) +
      (l (p.fst * q.fst) s.snd + l (q.fst * p.fst) s.snd - l p.fst (l q.fst s.snd) -
        l q.fst (l p.fst s.snd)) +
      (r s.fst (l p.fst q.snd) + r s.fst (r p.fst q.snd) - l p.fst (r s.fst q.snd) -
        r (p.fst * s.fst) q.snd) +
      (r s.fst (l q.fst p.snd) + r s.fst (r q.fst p.snd) - l q.fst (r s.fst p.snd) -
        r (q.fst * s.fst) p.snd) +
      (r s.fst (p.snd * q.snd) - p.snd * r s.fst q.snd + r s.fst (q.snd * p.snd) -
        q.snd * r s.fst p.snd) +
      (l q.fst p.snd * s.snd - p.snd * l q.fst s.snd + r q.fst p.snd * s.snd -
        l q.fst (p.snd * s.snd)) +
      (l p.fst q.snd * s.snd - q.snd * l p.fst s.snd + r p.fst q.snd * s.snd -
        l p.fst (q.snd * s.snd)) := by
  simp only [associator_apply, add_snd, sub_snd, mul_snd, mul_fst, map_add, left_distrib,
    right_distrib]; abel

private lemma associator_add_swap_right_fst (p q s : AltSemidirect l r) :
    (associator s p q + associator s q p).fst =
      associator s.fst p.fst q.fst + associator s.fst q.fst p.fst := by
  simp only [associator_apply, add_fst, sub_fst, mul_fst]

private lemma associator_add_swap_right_snd (p q s : AltSemidirect l r) :
    (associator s p q + associator s q p).snd =
      (associator s.snd p.snd q.snd + associator s.snd q.snd p.snd) +
      (r p.fst (r q.fst s.snd) + r q.fst (r p.fst s.snd) - r (p.fst * q.fst) s.snd -
        r (q.fst * p.fst) s.snd) +
      (l (s.fst * p.fst) q.snd + r p.fst (l s.fst q.snd) - l s.fst (l p.fst q.snd) -
        l s.fst (r p.fst q.snd)) +
      (l (s.fst * q.fst) p.snd + r q.fst (l s.fst p.snd) - l s.fst (l q.fst p.snd) -
        l s.fst (r q.fst p.snd)) +
      (l s.fst p.snd * q.snd - l s.fst (p.snd * q.snd) + l s.fst q.snd * p.snd -
        l s.fst (q.snd * p.snd)) +
      (r p.fst s.snd * q.snd - s.snd * l p.fst q.snd + r p.fst (s.snd * q.snd) -
        s.snd * r p.fst q.snd) +
      (r q.fst s.snd * p.snd - s.snd * l q.fst p.snd + r q.fst (s.snd * p.snd) -
        s.snd * r q.fst p.snd) := by
  simp only [associator_apply, add_snd, sub_snd, mul_snd, mul_fst, map_add, left_distrib,
    right_distrib]; abel

/-- Componentwise characterization of the left polarized associator swap law on
`AltSemidirect l r`. -/
theorem associator_add_swap_left_iff :
    (∀ p q s : AltSemidirect l r, associator p q s + associator q p s = 0) ↔
      (∀ x y z : A, associator x y z + associator y x z = 0) ∧
      (∀ a b c : V, associator a b c + associator b a c = 0) ∧
      (∀ x y : A, l (x * y) + l (y * x) - l x ∘ₗ l y - l y ∘ₗ l x = 0) ∧
      (∀ x y : A, r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r y - r (x * y) = 0) ∧
      (∀ (x : A) (a b : V), r x (a * b) - a * r x b + r x (b * a) - b * r x a = 0) ∧
      (∀ (x : A) (a b : V), l x a * b - a * l x b + r x a * b - l x (a * b) = 0) := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun ⟨hA, hV, hL, hLR2, hRmul, hM1⟩ p q s ↦ ?_⟩
  · intro x y z; simpa only [inl_fst, zero_fst] using
      (associator_add_swap_left_fst _ _ _).symm.trans
        (congrArg fst (h (inl l r x) (inl l r y) (inl l r z)))
  · intro a b c; simpa only [inr_fst, inr_snd, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, sub_zero, zero_add, zero_snd] using
      (associator_add_swap_left_snd _ _ _).symm.trans
        (congrArg snd (h (inr l r a) (inr l r b) (inr l r c)))
  · intro x y; refine LinearMap.ext fun c ↦ ?_; simpa only [inl_fst, inl_snd, inr_fst, inr_snd,
      zero_mul, mul_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd,
      associator_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
      (associator_add_swap_left_snd _ _ _).symm.trans
        (congrArg snd (h (inl l r x) (inl l r y) (inr l r c)))
  · intro x y; refine LinearMap.ext fun b ↦ ?_; simpa only [inl_fst, inl_snd, inr_fst, inr_snd,
      zero_mul, mul_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd,
      associator_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
      (associator_add_swap_left_snd _ _ _).symm.trans
        (congrArg snd (h (inl l r x) (inr l r b) (inl l r y)))
  · intro x a b; simpa only [inl_fst, inl_snd, inr_fst, inr_snd, zero_mul, mul_zero, map_zero,
      LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd, associator_apply] using
      (associator_add_swap_left_snd _ _ _).symm.trans
        (congrArg snd (h (inr l r a) (inr l r b) (inl l r x)))
  · intro x a b; simpa only [inl_fst, inl_snd, inr_fst, inr_snd, zero_mul, mul_zero, map_zero,
      LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd, associator_apply] using
      (associator_add_swap_left_snd _ _ _).symm.trans
        (congrArg snd (h (inr l r a) (inl l r x) (inr l r b)))
  · ext
    · rw [associator_add_swap_left_fst, zero_fst]; exact hA p.fst q.fst s.fst
    · rw [associator_add_swap_left_snd, zero_snd]
      have hL' u v w : l (u * v) w + l (v * u) w - l u (l v w) - l v (l u w) = 0 := by
        simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.zero_apply] using congrArg (fun f : Module.End R V ↦ f w) (hL u v)
      have hLR2' u v w : r v (l u w) + r v (r u w) - l u (r v w) - r (u * v) w = 0 := by
        simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.zero_apply] using congrArg (fun f : Module.End R V ↦ f w) (hLR2 u v)
      rw [hV p.snd q.snd s.snd, hL' p.fst q.fst s.snd, hLR2' p.fst s.fst q.snd,
        hLR2' q.fst s.fst p.snd, hRmul s.fst p.snd q.snd, hM1 q.fst p.snd s.snd,
        hM1 p.fst q.snd s.snd]; simp only [add_zero]

/-- Componentwise characterization of the right polarized associator swap law on
`AltSemidirect l r`. -/
theorem associator_add_swap_right_iff :
    (∀ p q s : AltSemidirect l r, associator s p q + associator s q p = 0) ↔
      (∀ x y z : A, associator z x y + associator z y x = 0) ∧
      (∀ a b c : V, associator c a b + associator c b a = 0) ∧
      (∀ x y : A, r x ∘ₗ r y + r y ∘ₗ r x - r (x * y) - r (y * x) = 0) ∧
      (∀ x y : A, l (x * y) + r y ∘ₗ l x - l x ∘ₗ l y - l x ∘ₗ r y = 0) ∧
      (∀ (x : A) (a b : V), l x a * b - l x (a * b) + l x b * a - l x (b * a) = 0) ∧
      (∀ (x : A) (a b : V), r x a * b - a * l x b + r x (a * b) - a * r x b = 0) := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun ⟨hA, hV, hR, hLR1, hLmul, hM2⟩ p q s ↦ ?_⟩
  · intro x y z; simpa only [inl_fst, zero_fst] using
      (associator_add_swap_right_fst _ _ _).symm.trans
        (congrArg fst (h (inl l r x) (inl l r y) (inl l r z)))
  · intro a b c; simpa only [inr_fst, inr_snd, zero_mul, mul_zero, map_zero, LinearMap.zero_apply,
      add_zero, sub_zero, zero_add, zero_snd] using
      (associator_add_swap_right_snd _ _ _).symm.trans
        (congrArg snd (h (inr l r a) (inr l r b) (inr l r c)))
  · intro x y; refine LinearMap.ext fun c ↦ ?_; simpa only [inl_fst, inl_snd, inr_fst, inr_snd,
      zero_mul, mul_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd,
      associator_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
      (associator_add_swap_right_snd _ _ _).symm.trans
        (congrArg snd (h (inl l r x) (inl l r y) (inr l r c)))
  · intro x y; refine LinearMap.ext fun b ↦ ?_; simpa only [inl_fst, inl_snd, inr_fst, inr_snd,
      zero_mul, mul_zero, map_zero, LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd,
      associator_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
      (associator_add_swap_right_snd _ _ _).symm.trans
        (congrArg snd (h (inl l r y) (inr l r b) (inl l r x)))
  · intro x a b; simpa only [inl_fst, inl_snd, inr_fst, inr_snd, zero_mul, mul_zero, map_zero,
      LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd, associator_apply] using
      (associator_add_swap_right_snd _ _ _).symm.trans
        (congrArg snd (h (inr l r a) (inr l r b) (inl l r x)))
  · intro x a b; simpa only [inl_fst, inl_snd, inr_fst, inr_snd, zero_mul, mul_zero, map_zero,
      LinearMap.zero_apply, add_zero, sub_zero, zero_add, zero_snd, associator_apply] using
      (associator_add_swap_right_snd _ _ _).symm.trans
        (congrArg snd (h (inl l r x) (inr l r b) (inr l r a)))
  · ext
    · rw [associator_add_swap_right_fst, zero_fst]; exact hA p.fst q.fst s.fst
    · rw [associator_add_swap_right_snd, zero_snd]
      have hR' u v w : r u (r v w) + r v (r u w) - r (u * v) w - r (v * u) w = 0 := by
        simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.zero_apply] using congrArg (fun f : Module.End R V ↦ f w) (hR u v)
      have hLR1' u v w : l (u * v) w + r v (l u w) - l u (l v w) - l u (r v w) = 0 := by
        simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.zero_apply] using congrArg (fun f : Module.End R V ↦ f w) (hLR1 u v)
      rw [hV p.snd q.snd s.snd, hR' p.fst q.fst s.snd, hLR1' s.fst p.fst q.snd,
        hLR1' s.fst q.fst p.snd, hLmul s.fst p.snd q.snd, hM2 p.fst s.snd q.snd,
        hM2 q.fst s.snd p.snd]; simp only [add_zero]

/-- Polarized left associator identity on `AltSemidirect l r` (characteristic-free). -/
theorem associator_add_swap_left [IsAlternative A] [IsAlternative V]
    (hV : IsAltBimoduleAlgebra R l r) (p q s : AltSemidirect l r) :
    associator p q s + associator q p s = 0 :=
  associator_add_swap_left_iff.mpr
    ⟨_root_.associator_add_swap_left, _root_.associator_add_swap_left, hV.isAltBimodule.left_alt,
      hV.isAltBimodule.left_right_two, hV.right_mul_comm_sum, hV.mixed_mul_one⟩ p q s

/-- Polarized right associator identity on `AltSemidirect l r` (characteristic-free). -/
theorem associator_add_swap_right [IsAlternative A] [IsAlternative V]
    (hV : IsAltBimoduleAlgebra R l r) (p q s : AltSemidirect l r) :
    associator s p q + associator s q p = 0 :=
  associator_add_swap_right_iff.mpr
    ⟨fun x y z ↦ _root_.associator_add_swap_right z x y,
      fun a b c ↦ _root_.associator_add_swap_right c a b, hV.isAltBimodule.right_alt,
      hV.isAltBimodule.left_right_one, hV.left_mul_comm_sum, hV.mixed_mul_two⟩ p q s

instance instIsAddTorsionFree [IsAddTorsionFree A] [IsAddTorsionFree V] :
    IsAddTorsionFree (AltSemidirect l r) :=
  ⟨by intro n hn p q _ h; ext
      · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg fst h)
      · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg snd h)⟩

/-- Constructs `IsAlternative (AltSemidirect l r)` when `A` and `V` are additive-torsion-free. -/
theorem isAlternativeOfIsAddTorsionFree [IsAlternative A] [IsAlternative V]
    [IsAddTorsionFree A] [IsAddTorsionFree V] (hV : IsAltBimoduleAlgebra R l r) :
    IsAlternative (AltSemidirect l r) :=
  (isAlternative_iff_associator_add_swap_of_isAddTorsionFree (AltSemidirect l r)).mpr
    ⟨associator_add_swap_left hV, associator_add_swap_right hV⟩

/-- Constructs `IsAlternative (AltSemidirect l r)` when `2` is invertible in `R`. -/
theorem isAlternativeOfInvertibleTwo [Invertible (2 : R)] [IsAlternative A] [IsAlternative V]
    (hV : IsAltBimoduleAlgebra R l r) : IsAlternative (AltSemidirect l r) :=
  (isAlternative_iff_associator_add_swap R (AltSemidirect l r)).mpr
    ⟨associator_add_swap_left hV, associator_add_swap_right hV⟩

private lemma isAltBimoduleAlgebra_of_swap
    (hL : ∀ p q s : AltSemidirect l r, associator p q s + associator q p s = 0)
    (hR : ∀ p q s : AltSemidirect l r, associator s p q + associator s q p = 0) :
    IsAltBimoduleAlgebra R l r := by
  have ⟨_, _, h1, h2, h3, h4⟩ := associator_add_swap_left_iff.mp hL
  have ⟨_, _, h5, h6, h7, h8⟩ := associator_add_swap_right_iff.mp hR
  exact ⟨⟨h5, h1, h6, h2⟩, h3, h7, h4, h8⟩

/-- Over `R` with `2` invertible, `(V, l, r)` is an $A$-bimodule alternative algebra iff
`AltSemidirect l r` is alternative. -/
theorem isAlternative_iff [Invertible (2 : R)] [IsAlternative A] [IsAlternative V] :
    IsAltBimoduleAlgebra R l r ↔ IsAlternative (AltSemidirect l r) :=
  ⟨fun hV ↦ isAlternativeOfInvertibleTwo hV, fun hAlt ↦
    have ⟨hL, hR⟩ := (isAlternative_iff_associator_add_swap R (AltSemidirect l r)).mp hAlt
    isAltBimoduleAlgebra_of_swap hL hR⟩

/-- Additive-torsion-free counterpart of `AltSemidirect.isAlternative_iff`. -/
theorem isAlternative_iff_of_isAddTorsionFree [IsAlternative A] [IsAlternative V]
    [IsAddTorsionFree A] [IsAddTorsionFree V] :
    IsAltBimoduleAlgebra R l r ↔ IsAlternative (AltSemidirect l r) :=
  ⟨fun hV ↦ isAlternativeOfIsAddTorsionFree hV, fun hAlt ↦
    have ⟨hL, hR⟩ :=
      (isAlternative_iff_associator_add_swap_of_isAddTorsionFree (AltSemidirect l r)).mp hAlt
    isAltBimoduleAlgebra_of_swap hL hR⟩

end SemidirectEquiv

end AltSemidirect

/-- Every non-unital alternative `R`-algebra `A` is an $A$-bimodule alternative algebra over
itself via `(leftMulEnd R A, rightMulEnd R A)` (characteristic-free). -/
theorem isAltBimoduleAlgebra_regular (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsAlternative A] :
    IsAltBimoduleAlgebra R (leftMulEnd R A) (rightMulEnd R A) := by
  refine ⟨⟨fun x y ↦ LinearMap.ext fun v ↦ ?_, fun x y ↦ LinearMap.ext fun v ↦ ?_,
      fun x y ↦ LinearMap.ext fun v ↦ ?_, fun x y ↦ LinearMap.ext fun v ↦ ?_⟩,
      fun x a b ↦ ?_, fun x a b ↦ ?_, fun x a b ↦ ?_, fun x a b ↦ ?_⟩
  all_goals simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, leftMulEnd_apply, rightMulEnd_apply]
  · have h := associator_add_swap_right v y x; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_left x y v; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_right x y v; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_left x v y; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_left a b x; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_right x a b; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_left x a b; simp only [associator_apply] at h; rw [← h]; abel
  · have h := associator_add_swap_right a x b; simp only [associator_apply] at h; rw [← h]; abel

/-! ### 4. Post-alternative algebras and associated alternative algebras -/

/-- Type wrapper equipping a `PostAltRing A` with `dot = 0` with its `PreAltRing` structure. -/
@[expose] def PostAltZeroDot (A : Type v) : Type v := A

namespace PostAltZeroDot
/-- Wraps an element of `A` into `PostAltZeroDot A`. -/
@[expose] def of {A : Type v} (x : A) : PostAltZeroDot A := x
/-- Extracts the underlying element of `A` from `PostAltZeroDot A`. -/
@[expose] def toPostAlt {A : Type v} (x : PostAltZeroDot A) : A := x
@[simp] theorem toPostAlt_of {A : Type v} (x : A) : toPostAlt (of x) = x := rfl
@[simp] theorem of_toPostAlt {A : Type v} (x : PostAltZeroDot A) : of (toPostAlt x) = x := rfl
instance instNonempty {A : Type v} [Nonempty A] : Nonempty (PostAltZeroDot A) := ‹_›
instance instNontrivial {A : Type v} [Nontrivial A] : Nontrivial (PostAltZeroDot A) := ‹_›
instance instInhabited {A : Type v} [Inhabited A] : Inhabited (PostAltZeroDot A) := ‹_›
instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PostAltZeroDot A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PostAltZeroDot A) := inferInstanceAs (Module R A)
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PostAltZeroDot A) := inferInstanceAs (IsAddTorsionFree A)
@[simp] theorem of_zero {A : Type v} [AddCommGroup A] : of (0 : A) = 0 := rfl
@[simp] theorem of_add {A : Type v} [AddCommGroup A] (x y : A) : of (x + y) = of x + of y := rfl
@[simp] theorem toPostAlt_add {A : Type v} [AddCommGroup A] (x y : PostAltZeroDot A) :
    toPostAlt (x + y) = toPostAlt x + toPostAlt y := rfl
@[simp] theorem of_sub {A : Type v} [AddCommGroup A] (x y : A) : of (x - y) = of x - of y := rfl
@[simp] theorem toPostAlt_sub {A : Type v} [AddCommGroup A] (x y : PostAltZeroDot A) :
    toPostAlt (x - y) = toPostAlt x - toPostAlt y := rfl
private lemma eq_zero_iff {A : Type v} [AddCommGroup A] (x : PostAltZeroDot A) :
    x = 0 ↔ x.toPostAlt = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← of_toPostAlt x, h]; rfl⟩

/-- When `PostAltRing.dot = 0` on `A`, `(PostAltZeroDot A, prec, succ)` is a `PreAltRing`. -/
@[expose, instance_reducible] def toPreAltRing {A : Type v} [PostAltRing A]
    (hd : ∀ x y : A, PostAltRing.dot x y = 0) : PreAltRing (PostAltZeroDot A) where
  prec x y := of (PostAltRing.prec x.toPostAlt y.toPostAlt)
  succ x y := of (PostAltRing.succ x.toPostAlt y.toPostAlt)
  add_prec x y z := congrArg of (PostAltRing.add_prec x.toPostAlt y.toPostAlt z.toPostAlt)
  prec_add x y z := congrArg of (PostAltRing.prec_add x.toPostAlt y.toPostAlt z.toPostAlt)
  add_succ x y z := congrArg of (PostAltRing.add_succ x.toPostAlt y.toPostAlt z.toPostAlt)
  succ_add x y z := congrArg of (PostAltRing.succ_add x.toPostAlt y.toPostAlt z.toPostAlt)
  preAlt_one x y z := by
    rw [eq_zero_iff]; have h := PostAltRing.postAlt_seven_eq x.toPostAlt y.toPostAlt z.toPostAlt
    simp only [PostAltRing.assocMul_def, hd, add_zero] at h; exact h
  preAlt_two x y z := by
    rw [eq_zero_iff]; have h := PostAltRing.postAlt_eight_eq x.toPostAlt y.toPostAlt z.toPostAlt
    simp only [PostAltRing.assocMul_def, hd, add_zero] at h; exact h
  preAlt_three x y z := by
    rw [eq_zero_iff]; have h := PostAltRing.postAlt_nine_eq x.toPostAlt y.toPostAlt z.toPostAlt
    simp only [PostAltRing.assocMul_def, hd, add_zero] at h; exact h
  preAlt_four x y z := by
    rw [eq_zero_iff]; have h := PostAltRing.postAlt_ten_eq x.toPostAlt y.toPostAlt z.toPostAlt
    simp only [PostAltRing.assocMul_def, hd, add_zero] at h; exact h
@[simp, grind =] theorem prec_def {A : Type v} [PostAltRing A]
    (hd : ∀ x y : A, PostAltRing.dot x y = 0) (x y : PostAltZeroDot A) :
    @PreAltRing.prec _ (toPreAltRing hd) x y = of (PostAltRing.prec x.toPostAlt y.toPostAlt) := rfl
@[simp, grind =] theorem succ_def {A : Type v} [PostAltRing A]
    (hd : ∀ x y : A, PostAltRing.dot x y = 0) (x y : PostAltZeroDot A) :
    @PreAltRing.succ _ (toPreAltRing hd) x y = of (PostAltRing.succ x.toPostAlt y.toPostAlt) := rfl
/-- When `PostAltRing.dot = 0` on `A`, `(PostAltZeroDot A, prec, succ)` is a `PreAltAlgebra R`. -/
@[expose, instance_reducible]
def toPreAltAlgebra (R : Type u) {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] (hd : ∀ x y : A, PostAltRing.dot x y = 0) :
    @PreAltAlgebra R (PostAltZeroDot A) _ (toPreAltRing hd) :=
  let _ : PreAltRing (PostAltZeroDot A) := toPreAltRing hd
  { toModule := instModule
    smul_prec := fun r x y ↦ congrArg of (PostAltAlgebra.smul_prec r x.toPostAlt y.toPostAlt)
    prec_smul := fun r x y ↦ congrArg of (PostAltAlgebra.prec_smul r x.toPostAlt y.toPostAlt)
    smul_succ := fun r x y ↦ congrArg of (PostAltAlgebra.smul_succ r x.toPostAlt y.toPostAlt)
    succ_smul := fun r x y ↦ congrArg of (PostAltAlgebra.succ_smul r x.toPostAlt y.toPostAlt) }
end PostAltZeroDot

/-- A post-alternative `R`-algebra with `dot = 0` restricts to `PreAltAlgebra R`. -/
theorem PostAltRing.zero_dot_isPreAlt (R : Type u) (A : Type v) [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] (hd : ∀ x y : A, PostAltRing.dot x y = 0) :
    Nonempty (@PreAltAlgebra R (PostAltZeroDot A) _ (PostAltZeroDot.toPreAltRing hd)) :=
  ⟨PostAltZeroDot.toPreAltAlgebra R hd⟩

private lemma postAltDot_eq_zero_iff {A : Type*} [AddCommGroup A] (x : PostAltDot A) :
    x = 0 ↔ x.toPostAlt = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← PostAltDot.of_toPostAlt x, h]; rfl⟩

namespace PostAltDot
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PostAltDot A) := inferInstanceAs (IsAddTorsionFree A)

/-- Polarized left alternativity on `PostAltDot A` (characteristic-free). -/
theorem associator_add_swap_left {A : Type v} [PostAltRing A] (x y z : PostAltDot A) :
    associator x y z + associator y x z = 0 := by
  rw [postAltDot_eq_zero_iff]; change _ - _ + (_ - _) = 0
  rw [← PostAltRing.postAlt_one_eq x.toPostAlt y.toPostAlt z.toPostAlt]; abel

/-- Polarized right alternativity on `PostAltDot A` (characteristic-free). -/
theorem associator_add_swap_right {A : Type v} [PostAltRing A] (x y z : PostAltDot A) :
    associator z x y + associator z y x = 0 := by
  rw [postAltDot_eq_zero_iff]; change _ - _ + (_ - _) = 0
  rw [← PostAltRing.postAlt_two_eq x.toPostAlt y.toPostAlt z.toPostAlt]; abel

/-- Every additive-torsion-free post-alternative ring has an alternative `dot` product. -/
instance instIsAlternative {A : Type v} [PostAltRing A] [IsAddTorsionFree A] :
    IsAlternative (PostAltDot A) :=
  (isAlternative_iff_associator_add_swap_of_isAddTorsionFree (PostAltDot A)).mpr
    ⟨associator_add_swap_left, associator_add_swap_right⟩

/-- When `2` is invertible in `R`, `PostAltDot A` is an alternative `R`-algebra. -/
theorem isAlternativeOfInvertibleTwo (R : Type u) {A : Type v} [CommRing R] [Invertible (2 : R)]
    [PostAltRing A] [PostAltAlgebra R A] : IsAlternative (PostAltDot A) :=
  (isAlternative_iff_associator_add_swap R (PostAltDot A)).mpr
    ⟨associator_add_swap_left, associator_add_swap_right⟩
end PostAltDot

private lemma postAltAssoc_eq_zero_iff {A : Type*} [AddCommGroup A] (x : PostAltAssoc A) :
    x = 0 ↔ x.toPostAlt = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← PostAltAssoc.of_toPostAlt x, h]; rfl⟩

namespace PostAltAssoc
instance instIsAddTorsionFree {A : Type v} [AddCommGroup A] [IsAddTorsionFree A] :
    IsAddTorsionFree (PostAltAssoc A) := inferInstanceAs (IsAddTorsionFree A)

/-- Polarized left alternativity on `PostAltAssoc A` (characteristic-free). -/
theorem associator_add_swap_left {A : Type v} [PostAltRing A] (x y z : PostAltAssoc A) :
    associator x y z + associator y x z = 0 := by
  rw [postAltAssoc_eq_zero_iff]
  let a := x.toPostAlt; let b := y.toPostAlt; let c := z.toPostAlt
  let p := PostAltRing.prec (A := A); let s := PostAltRing.succ (A := A)
  let d := PostAltRing.dot (A := A); let m := PostAltRing.assocMul (A := A)
  have hsum : (associator x y z + associator y x z).toPostAlt =
      (d (d a b) c - d a (d b c) + d (d b a) c - d b (d a c)) +
      (p (d a b) c - d a (p b c) + p (d b a) c - d b (p a c)) +
      (d (s b a) c - d a (s b c) + d (p a b) c - s b (d a c)) +
      (d (s a b) c - d b (s a c) + d (p b a) c - s a (d b c)) +
      (p (s a b) c - s a (p b c) + p (p b a) c - p b (m a c)) +
      (p (s b a) c - s b (p a c) + p (p a b) c - p a (m b c)) +
      (s (m a b) c - s a (s b c) + s (m b a) c - s b (s a c)) := by
    change (m (m a b) c - m a (m b c)) + (m (m b a) c - m b (m a c)) = _
    simp only [m, p, s, d, PostAltRing.assocMul_def, PostAltRing.add_prec, PostAltRing.prec_add,
      PostAltRing.add_succ, PostAltRing.succ_add, PostAltRing.add_dot, PostAltRing.dot_add]; abel
  rw [hsum, PostAltRing.postAlt_one_eq, PostAltRing.postAlt_three_eq, PostAltRing.postAlt_five_eq,
    PostAltRing.postAlt_five_eq, PostAltRing.postAlt_seven_eq, PostAltRing.postAlt_seven_eq,
    PostAltRing.postAlt_nine_eq]; simp only [add_zero]

/-- Polarized right alternativity on `PostAltAssoc A` (characteristic-free). -/
theorem associator_add_swap_right {A : Type v} [PostAltRing A] (x y z : PostAltAssoc A) :
    associator z x y + associator z y x = 0 := by
  rw [postAltAssoc_eq_zero_iff]
  let a := x.toPostAlt; let b := y.toPostAlt; let c := z.toPostAlt
  let p := PostAltRing.prec (A := A); let s := PostAltRing.succ (A := A)
  let d := PostAltRing.dot (A := A); let m := PostAltRing.assocMul (A := A)
  have hsum : (associator z x y + associator z y x).toPostAlt =
      (d (d c a) b - d c (d a b) + d (d c b) a - d c (d b a)) +
      (d (s c a) b - s c (d a b) + d (s c b) a - s c (d b a)) +
      (d (p c a) b - d c (s a b) + p (d c b) a - d c (p b a)) +
      (d (p c b) a - d c (s b a) + p (d c a) b - d c (p a b)) +
      (p (s c a) b - s c (p a b) + s (m c b) a - s c (s b a)) +
      (p (s c b) a - s c (p b a) + s (m c a) b - s c (s a b)) +
      (p (p c a) b - p c (m a b) + p (p c b) a - p c (m b a)) := by
    change (m (m c a) b - m c (m a b)) + (m (m c b) a - m c (m b a)) = _
    simp only [m, p, s, d, PostAltRing.assocMul_def, PostAltRing.add_prec, PostAltRing.prec_add,
      PostAltRing.add_succ, PostAltRing.succ_add, PostAltRing.add_dot, PostAltRing.dot_add]; abel
  rw [hsum, PostAltRing.postAlt_two_eq, PostAltRing.postAlt_four_eq, PostAltRing.postAlt_six_eq,
    PostAltRing.postAlt_six_eq, PostAltRing.postAlt_eight_eq, PostAltRing.postAlt_eight_eq,
    PostAltRing.postAlt_ten_eq]; simp only [add_zero]

/-- An additive-torsion-free post-alternative ring is alternative under `PostAltAssoc A`. -/
instance instIsAlternative {A : Type v} [PostAltRing A] [IsAddTorsionFree A] :
    IsAlternative (PostAltAssoc A) :=
  (isAlternative_iff_associator_add_swap_of_isAddTorsionFree (PostAltAssoc A)).mpr
    ⟨associator_add_swap_left, associator_add_swap_right⟩

/-- When `2` is invertible in `R`, `PostAltAssoc A` is an alternative `R`-algebra. -/
theorem isAlternativeOfInvertibleTwo (R : Type u) {A : Type v} [CommRing R] [Invertible (2 : R)]
    [PostAltRing A] [PostAltAlgebra R A] : IsAlternative (PostAltAssoc A) :=
  (isAlternative_iff_associator_add_swap R (PostAltAssoc A)).mpr
    ⟨associator_add_swap_left, associator_add_swap_right⟩
end PostAltAssoc

namespace PostAltRing

/-- Left `succ`-multiplication operator `PostAltAssoc A →ₗ[R] Module.End R (PostAltDot A)`. -/
@[expose] def leftSuccEnd (R A : Type*) [CommRing R] [PostAltRing A] [PostAltAlgebra R A] :
    PostAltAssoc A →ₗ[R] Module.End R (PostAltDot A) where
  toFun x :=
    ⟨⟨fun y ↦ PostAltDot.of (succ x.toPostAlt y.toPostAlt),
      fun y z ↦ congrArg PostAltDot.of (PostAltRing.succ_add x.toPostAlt y.toPostAlt z.toPostAlt)⟩,
     fun r y ↦ congrArg PostAltDot.of (PostAltAlgebra.succ_smul r x.toPostAlt y.toPostAlt)⟩
  map_add' x y := LinearMap.ext fun z ↦
    congrArg PostAltDot.of (PostAltRing.add_succ x.toPostAlt y.toPostAlt z.toPostAlt)
  map_smul' r x := LinearMap.ext fun z ↦
    congrArg PostAltDot.of (PostAltAlgebra.smul_succ r x.toPostAlt z.toPostAlt)

theorem leftSuccEnd_def (R A : Type*) [CommRing R] [PostAltRing A] [PostAltAlgebra R A]
    (x : PostAltAssoc A) :
    ⇑(leftSuccEnd R A x) = fun y ↦ PostAltDot.of (succ x.toPostAlt y.toPostAlt) := rfl
@[simp, grind =] theorem leftSuccEnd_apply (R A : Type*) [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] (x : PostAltAssoc A) (y : PostAltDot A) :
    leftSuccEnd R A x y = PostAltDot.of (succ x.toPostAlt y.toPostAlt) := rfl

/-- Right `prec`-multiplication operator `PostAltAssoc A →ₗ[R] Module.End R (PostAltDot A)`. -/
@[expose] def rightPrecEnd (R A : Type*) [CommRing R] [PostAltRing A] [PostAltAlgebra R A] :
    PostAltAssoc A →ₗ[R] Module.End R (PostAltDot A) where
  toFun x :=
    ⟨⟨fun y ↦ PostAltDot.of (prec y.toPostAlt x.toPostAlt),
      fun y z ↦ congrArg PostAltDot.of (PostAltRing.add_prec y.toPostAlt z.toPostAlt x.toPostAlt)⟩,
     fun r y ↦ congrArg PostAltDot.of (PostAltAlgebra.smul_prec r y.toPostAlt x.toPostAlt)⟩
  map_add' x y := LinearMap.ext fun z ↦
    congrArg PostAltDot.of (PostAltRing.prec_add z.toPostAlt x.toPostAlt y.toPostAlt)
  map_smul' r x := LinearMap.ext fun z ↦
    congrArg PostAltDot.of (PostAltAlgebra.prec_smul r z.toPostAlt x.toPostAlt)

theorem rightPrecEnd_def (R A : Type*) [CommRing R] [PostAltRing A] [PostAltAlgebra R A]
    (x : PostAltAssoc A) :
    ⇑(rightPrecEnd R A x) = fun y ↦ PostAltDot.of (prec y.toPostAlt x.toPostAlt) := rfl
@[simp, grind =] theorem rightPrecEnd_apply (R A : Type*) [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] (x : PostAltAssoc A) (y : PostAltDot A) :
    rightPrecEnd R A x y = PostAltDot.of (prec y.toPostAlt x.toPostAlt) := rfl

/-- `(PostAltDot A, leftSuccEnd, rightPrecEnd)` is an $A$-bimodule alternative algebra over
`PostAltAssoc A`. -/
theorem isAltBimoduleAlgebra (R A : Type*) [CommRing R] [PostAltRing A] [PostAltAlgebra R A] :
    IsAltBimoduleAlgebra R (PostAltRing.leftSuccEnd R A) (PostAltRing.rightPrecEnd R A) := by
  refine ⟨⟨fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_,
      fun x y ↦ LinearMap.ext fun z ↦ ?_, fun x y ↦ LinearMap.ext fun z ↦ ?_⟩,
    fun x a b ↦ by rw [postAltDot_eq_zero_iff]; exact postAlt_three_eq _ _ _,
    fun x a b ↦ by rw [postAltDot_eq_zero_iff]; exact postAlt_four_eq _ _ _,
    fun x a b ↦ by rw [postAltDot_eq_zero_iff]; exact postAlt_five_eq _ _ _,
    fun x a b ↦ by rw [postAltDot_eq_zero_iff]; exact postAlt_six_eq _ _ _⟩
  all_goals
    have hsub (u v : PostAltDot A) : (u - v).toPostAlt = u.toPostAlt - v.toPostAlt := rfl
    have hadd (u v : PostAltDot A) : (u + v).toPostAlt = u.toPostAlt + v.toPostAlt := rfl
    have hof (a : A) : (PostAltDot.of a).toPostAlt = a := rfl
    have hm (u v : PostAltAssoc A) : (u * v).toPostAlt = assocMul u.toPostAlt v.toPostAlt := rfl
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, leftSuccEnd_apply, rightPrecEnd_apply, postAltDot_eq_zero_iff,
      hsub, hadd, hof, hm]
  · rw [← postAlt_ten_eq x.toPostAlt y.toPostAlt z.toPostAlt]; abel
  · rw [← postAlt_nine_eq x.toPostAlt y.toPostAlt z.toPostAlt]; abel
  · rw [← postAlt_eight_eq x.toPostAlt z.toPostAlt y.toPostAlt]; abel
  · rw [← postAlt_seven_eq x.toPostAlt z.toPostAlt y.toPostAlt]; abel
end PostAltRing

/-! ### 5. Weighted $\mathcal{O}$-operators and Rota–Baxter operators on alternative algebras -/

/-- Type wrapper equipping an $A$-bimodule alternative algebra `V` with the post-alternative
operations induced by a `wt`-weighted alternative $\mathcal{O}$-operator `T : V →ₗ[R] A`. -/
@[expose]
def WeightedAltOOpCarrier {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing V] [Module R V] (_l _r : A →ₗ[R] Module.End R V) (_wt : R)
    (_T : V →ₗ[R] A) : Type _ := V
namespace WeightedAltOOpCarrier
section Core
variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [NonUnitalNonAssocRing V] [Module R V] {l r : A →ₗ[R] Module.End R V} {wt : R}
variable {T : V →ₗ[R] A}
/-- Wraps an element of `V` into `WeightedAltOOpCarrier l r wt T`. -/
@[expose] def of (l r : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A) (v : V) :
    WeightedAltOOpCarrier l r wt T := v
/-- Extracts the underlying element of `V` from `WeightedAltOOpCarrier l r wt T`. -/
@[expose] def toMod (x : WeightedAltOOpCarrier l r wt T) : V := x
@[simp] theorem toMod_of (v : V) : toMod (of l r wt T v) = v := rfl
@[simp] theorem of_toMod (x : WeightedAltOOpCarrier l r wt T) : of l r wt T (toMod x) = x := rfl
instance instNonempty [Nonempty V] : Nonempty (WeightedAltOOpCarrier l r wt T) := ‹_›
instance instNontrivial [Nontrivial V] : Nontrivial (WeightedAltOOpCarrier l r wt T) := ‹_›
instance instInhabited [Inhabited V] : Inhabited (WeightedAltOOpCarrier l r wt T) := ‹_›
instance instAddCommGroup : AddCommGroup (WeightedAltOOpCarrier l r wt T) :=
  inferInstanceAs (AddCommGroup V)
instance instModule : Module R (WeightedAltOOpCarrier l r wt T) := inferInstanceAs (Module R V)
instance instIsAddTorsionFree [IsAddTorsionFree V] :
    IsAddTorsionFree (WeightedAltOOpCarrier l r wt T) := inferInstanceAs (IsAddTorsionFree V)
@[simp] theorem of_zero : of l r wt T (0 : V) = 0 := rfl
@[simp] theorem toMod_zero : toMod (0 : WeightedAltOOpCarrier l r wt T) = 0 := rfl
@[simp] theorem of_add (u v : V) : of l r wt T (u + v) = of l r wt T u + of l r wt T v := rfl
@[simp] theorem toMod_add (x y : WeightedAltOOpCarrier l r wt T) :
    toMod (x + y) = toMod x + toMod y := rfl
@[simp] theorem of_sub (u v : V) : of l r wt T (u - v) = of l r wt T u - of l r wt T v := rfl
@[simp] theorem toMod_sub (x y : WeightedAltOOpCarrier l r wt T) :
    toMod (x - y) = toMod x - toMod y := rfl
@[simp] theorem of_smul (s : R) (v : V) : of l r wt T (s • v) = s • of l r wt T v := rfl
@[simp] theorem toMod_smul (s : R) (x : WeightedAltOOpCarrier l r wt T) :
    toMod (s • x) = s • toMod x := rfl

private lemma eq_zero_iff (x : WeightedAltOOpCarrier l r wt T) : x = 0 ↔ x.toMod = 0 :=
  ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by rw [← of_toMod x, h]; rfl⟩
private lemma hT_s (hT : IsWeightedAltOOp l r wt T) (u v : V) :
    T (r (T v) u + l (T u) v + wt • (u * v)) = T u * T v := by
  rw [add_comm (r (T v) u) (l (T u) v)]; exact (hT u v).symm
end Core
section PostAlt

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [NonUnitalNonAssocRing V] [Module R V] [IsScalarTower R V V] [SMulCommClass R V V]
variable {l r : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A}

/-- A `wt`-weighted alternative $\mathcal{O}$-operator `T` induces a `PostAltRing` structure on
`WeightedAltOOpCarrier l r wt T`. -/
@[expose, instance_reducible] def toPostAltRing [IsAlternative V] (hV : IsAltBimoduleAlgebra R l r)
    (hT : IsWeightedAltOOp l r wt T) : PostAltRing (WeightedAltOOpCarrier l r wt T) where
  prec a b := of l r wt T (r (T b.toMod) a.toMod)
  succ a b := of l r wt T (l (T a.toMod) b.toMod)
  dot a b := of l r wt T (wt • (a.toMod * b.toMod))
  add_prec a b c := by simp only [← of_add, toMod_add, map_add]
  prec_add a b c := by simp only [← of_add, toMod_add, map_add, LinearMap.add_apply]
  add_succ a b c := by simp only [← of_add, toMod_add, map_add, LinearMap.add_apply]
  succ_add a b c := by simp only [← of_add, toMod_add, map_add]
  add_dot a b c := by simp only [← of_add, toMod_add, right_distrib, smul_add]
  dot_add a b c := by simp only [← of_add, toMod_add, left_distrib, smul_add]
  postAlt_one x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, toMod_of, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← smul_sub, ← smul_add]
    have h := _root_.associator_add_swap_left x.toMod y.toMod z.toMod
    simp only [associator_apply] at h; rw [← smul_zero (wt * wt), ← h]; congr 1; abel
  postAlt_two x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, toMod_of, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← smul_sub, ← smul_add]
    have h := _root_.associator_add_swap_right z.toMod x.toMod y.toMod
    simp only [associator_apply] at h; rw [← smul_zero (wt * wt), ← h]; congr 1; abel
  postAlt_three x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, toMod_of, map_smul, ← smul_sub, ← smul_add,
      hV.right_mul_comm_sum (T z.toMod) x.toMod y.toMod, smul_zero]
  postAlt_four x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, toMod_of, map_smul, ← smul_sub, ← smul_add,
      hV.left_mul_comm_sum (T x.toMod) y.toMod z.toMod, smul_zero]
  postAlt_five x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, toMod_of, map_smul, ← smul_sub, ← smul_add,
      hV.mixed_mul_one (T y.toMod) x.toMod z.toMod, smul_zero]
  postAlt_six x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, toMod_of, map_smul, ← smul_sub, ← smul_add,
      hV.mixed_mul_two (T x.toMod) z.toMod y.toMod, smul_zero]
  postAlt_seven x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, ← of_add, toMod_of, hT_s hT]
    rw [← hV.isAltBimodule.left_right_two_apply (T x.toMod) (T z.toMod) y.toMod]; abel
  postAlt_eight x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, ← of_add, toMod_of, hT_s hT]
    rw [← hV.isAltBimodule.left_right_one_apply (T x.toMod) (T z.toMod) y.toMod]; abel
  postAlt_nine x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, ← of_add, toMod_of, hT_s hT]
    rw [← hV.isAltBimodule.left_alt_apply (T x.toMod) (T y.toMod) z.toMod]; abel
  postAlt_ten x y z := by
    rw [eq_zero_iff]; simp only [toMod_sub, toMod_add, ← of_add, toMod_of, hT_s hT]
    rw [← hV.isAltBimodule.right_alt_apply (T x.toMod) (T y.toMod) z.toMod]; abel

/-- A `wt`-weighted $\mathcal{O}$-operator `T` induces a `PostAltAlgebra R` structure. -/
@[expose, instance_reducible]
def toPostAltAlgebra [IsAlternative V] (hV : IsAltBimoduleAlgebra R l r)
    (hT : IsWeightedAltOOp l r wt T) :
    @PostAltAlgebra R (WeightedAltOOpCarrier l r wt T) _ (toPostAltRing hV hT) :=
  let _ : PostAltRing (WeightedAltOOpCarrier l r wt T) := toPostAltRing hV hT
  { toModule := instModule
    smul_prec := fun s a b ↦ by
      change of l r wt T _ = s • of l r wt T _; rw [toMod_smul, ← of_smul, map_smul]
    prec_smul := fun s a b ↦ by
      change of l r wt T _ = s • of l r wt T _
      rw [toMod_smul, ← of_smul, map_smul, map_smul, LinearMap.smul_apply]
    smul_succ := fun s a b ↦ by
      change of l r wt T _ = s • of l r wt T _
      rw [toMod_smul, ← of_smul, map_smul, map_smul, LinearMap.smul_apply]
    succ_smul := fun s a b ↦ by
      change of l r wt T _ = s • of l r wt T _; rw [toMod_smul, ← of_smul, map_smul]
    smul_dot := fun s a b ↦ by
      change of l r wt T _ = s • of l r wt T _
      rw [toMod_smul, ← of_smul, smul_mul_assoc, smul_comm wt s]
    dot_smul := fun s a b ↦ by
      change of l r wt T _ = s • of l r wt T _
      rw [toMod_smul, ← of_smul, mul_smul_comm, smul_comm wt s] }

section SimpOps
variable [IsAlternative V] (hV : IsAltBimoduleAlgebra R l r) (hT : IsWeightedAltOOp l r wt T)
@[simp] theorem prec_apply (a b : WeightedAltOOpCarrier l r wt T) :
    @PostAltRing.prec _ (toPostAltRing hV hT) a b = of l r wt T (r (T b.toMod) a.toMod) := rfl
@[simp] theorem succ_apply (a b : WeightedAltOOpCarrier l r wt T) :
    @PostAltRing.succ _ (toPostAltRing hV hT) a b = of l r wt T (l (T a.toMod) b.toMod) := rfl
@[simp] theorem dot_apply (a b : WeightedAltOOpCarrier l r wt T) :
    @PostAltRing.dot _ (toPostAltRing hV hT) a b = of l r wt T (wt • (a.toMod * b.toMod)) := rfl

theorem assocMul_apply (a b : WeightedAltOOpCarrier l r wt T) :
    @PostAltRing.assocMul _ (toPostAltRing hV hT) a b =
      of l r wt T (l (T a.toMod) b.toMod + r (T b.toMod) a.toMod + wt • (a.toMod * b.toMod)) := by
  let _ := toPostAltRing hV hT
  rw [PostAltRing.assocMul_def, prec_apply, succ_apply, dot_apply, ← of_add, ← of_add,
    add_comm (r (T b.toMod) a.toMod)]

/-- The `wt`-weighted $\mathcal{O}$-operator `T` lifts to `→ₙₐ[R]`. -/
@[expose] def toAlgHom :
    let _ : PostAltRing (WeightedAltOOpCarrier l r wt T) := toPostAltRing hV hT
    let _ : PostAltAlgebra R (WeightedAltOOpCarrier l r wt T) := toPostAltAlgebra hV hT
    PostAltAssoc (WeightedAltOOpCarrier l r wt T) →ₙₐ[R] A :=
  let _ : PostAltRing (WeightedAltOOpCarrier l r wt T) := toPostAltRing hV hT
  let _ : PostAltAlgebra R (WeightedAltOOpCarrier l r wt T) := toPostAltAlgebra hV hT
  { toFun := fun x ↦ T x.toPostAlt.toMod
    map_zero' := by
      change T (0 : WeightedAltOOpCarrier l r wt T).toMod = 0; rw [toMod_zero, map_zero]
    map_add' := fun x y ↦ map_add T x.toPostAlt.toMod y.toPostAlt.toMod
    map_smul' := fun r x ↦ map_smul T r x.toPostAlt.toMod
    map_mul' := fun x y ↦ by
      rw [PostAltAssoc.mul_def, PostAltAssoc.toPostAlt_of, assocMul_apply hV hT, toMod_of]
      exact (hT x.toPostAlt.toMod y.toPostAlt.toMod).symm }

@[simp] theorem toAlgHom_apply (x : PostAltAssoc (WeightedAltOOpCarrier l r wt T)) :
    toAlgHom hV hT x = T x.toPostAlt.toMod := rfl
end SimpOps
end PostAlt
end WeightedAltOOpCarrier
/-- Packaging statement for a `wt`-weighted alternative $\mathcal{O}$-operator `T` on an
alternative `R`-algebra `A`: the induced operations form a post-alternative `R`-algebra and `T`
defines an `R`-algebra homomorphism from the associated alternative algebra to `A`. -/
theorem weightedAltOOp_postAlt {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [NonUnitalNonAssocRing V] [Module R V] [IsScalarTower R V V]
    [SMulCommClass R V V] [IsAlternative V] {l r : A →ₗ[R] Module.End R V} {wt : R}
    {T : V →ₗ[R] A} (hV : IsAltBimoduleAlgebra R l r) (hT : IsWeightedAltOOp l r wt T) :
    Nonempty (@PostAltAlgebra R (WeightedAltOOpCarrier l r wt T) _
      (WeightedAltOOpCarrier.toPostAltRing hV hT)) ∧
    (let _ := WeightedAltOOpCarrier.toPostAltRing hV hT
      let _ := WeightedAltOOpCarrier.toPostAltAlgebra hV hT
      ∃ f : PostAltAssoc (WeightedAltOOpCarrier l r wt T) →ₙₐ[R] A,
        ∀ x, f x = T x.toPostAlt.toMod) :=
  ⟨⟨WeightedAltOOpCarrier.toPostAltAlgebra hV hT⟩,
    ⟨WeightedAltOOpCarrier.toAlgHom hV hT, WeightedAltOOpCarrier.toAlgHom_apply hV hT⟩⟩
/-- Specialization of `WeightedAltOOpCarrier` to a `wt`-weighted Rota–Baxter operator `P`. -/
abbrev AltRotaBaxterPostAlt {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (wt : R) (P : A →ₗ[R] A) : Type _ :=
  WeightedAltOOpCarrier (leftMulEnd R A) (rightMulEnd R A) wt P
namespace AltRotaBaxterPostAlt
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [IsScalarTower R A A] [SMulCommClass R A A] {wt : R} {P : A →ₗ[R] A}

/-- Wraps `x : A` into `AltRotaBaxterPostAlt wt P`. -/
abbrev of (wt : R) (P : A →ₗ[R] A) (x : A) : AltRotaBaxterPostAlt wt P :=
  WeightedAltOOpCarrier.of (leftMulEnd R A) (rightMulEnd R A) wt P x
/-- Extracts the underlying element of `A` from `AltRotaBaxterPostAlt wt P`. -/
abbrev toAlg (x : AltRotaBaxterPostAlt wt P) : A := WeightedAltOOpCarrier.toMod x
/-- A `wt`-weighted Rota–Baxter operator `P` induces a `PostAltRing` structure. -/
@[expose, instance_reducible] def toPostAltRing [IsAlternative A] (hP : IsAltRotaBaxterOp wt P) :
    PostAltRing (AltRotaBaxterPostAlt wt P) :=
  WeightedAltOOpCarrier.toPostAltRing (isAltBimoduleAlgebra_regular R A)
    ((isAltRotaBaxterOp_iff_isWeightedAltOOp wt P).mp hP)
/-- A `wt`-weighted Rota–Baxter operator `P` induces a `PostAltAlgebra R` structure. -/
@[expose, instance_reducible] def toPostAltAlgebra [IsAlternative A] (hP : IsAltRotaBaxterOp wt P) :
    @PostAltAlgebra R (AltRotaBaxterPostAlt wt P) _ (toPostAltRing hP) :=
  WeightedAltOOpCarrier.toPostAltAlgebra (isAltBimoduleAlgebra_regular R A)
    ((isAltRotaBaxterOp_iff_isWeightedAltOOp wt P).mp hP)
theorem prec_apply [IsAlternative A] (hP : IsAltRotaBaxterOp wt P)
    (x y : AltRotaBaxterPostAlt wt P) :
    @PostAltRing.prec _ (toPostAltRing hP) x y = of wt P (x.toAlg * P y.toAlg) := rfl
theorem succ_apply [IsAlternative A] (hP : IsAltRotaBaxterOp wt P)
    (x y : AltRotaBaxterPostAlt wt P) :
    @PostAltRing.succ _ (toPostAltRing hP) x y = of wt P (P x.toAlg * y.toAlg) := rfl
@[simp] theorem dot_apply [IsAlternative A] (hP : IsAltRotaBaxterOp wt P)
    (x y : AltRotaBaxterPostAlt wt P) :
    @PostAltRing.dot _ (toPostAltRing hP) x y = of wt P (wt • (x.toAlg * y.toAlg)) := rfl
/-- The `wt`-weighted Rota–Baxter operator `P` lifts to `→ₙₐ[R]`. -/
@[expose] def toAlgHom [IsAlternative A] (hP : IsAltRotaBaxterOp wt P) :
    let _ : PostAltRing (AltRotaBaxterPostAlt wt P) := toPostAltRing hP
    let _ : PostAltAlgebra R (AltRotaBaxterPostAlt wt P) := toPostAltAlgebra hP
    PostAltAssoc (AltRotaBaxterPostAlt wt P) →ₙₐ[R] A :=
  WeightedAltOOpCarrier.toAlgHom (isAltBimoduleAlgebra_regular R A)
    ((isAltRotaBaxterOp_iff_isWeightedAltOOp wt P).mp hP)
end AltRotaBaxterPostAlt

/-! ### 6. Concrete split-octonion realizations and literal-axiom counterexamples -/

/-- The identity linear map on any `R`-algebra is a `(-1)`-weighted Rota–Baxter operator. -/
theorem id_isAltRotaBaxterOp_neg_one (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] : IsAltRotaBaxterOp (-1 : R) (LinearMap.id : A →ₗ[R] A) := by
  rw [isAltRotaBaxterOp_iff]; intro x y; simp only [LinearMap.id_apply, neg_one_smul]; abel
/-- `Invertible (2 : ℚ)` witness used for explicit rational octonion counterexamples. -/
@[expose, instance_reducible]
def invTwoRat : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
/-- `PostAltRing` instance on `AltRotaBaxterPostAlt (-1) LinearMap.id` over `TauCeti.Octonion ℚ`. -/
@[expose, instance_reducible] noncomputable def octonionNegOneRBPostAltRing :
    PostAltRing (AltRotaBaxterPostAlt (-1 : ℚ)
      (LinearMap.id : TauCeti.Octonion ℚ →ₗ[ℚ] TauCeti.Octonion ℚ)) :=
  AltRotaBaxterPostAlt.toPostAltRing (id_isAltRotaBaxterOp_neg_one ℚ (TauCeti.Octonion ℚ))
/-- `PostAltAlgebra ℚ` on `AltRotaBaxterPostAlt (-1) LinearMap.id` over `TauCeti.Octonion ℚ`. -/
@[expose, instance_reducible] noncomputable def octonionNegOneRBPostAltAlgebra :
    @PostAltAlgebra ℚ
      (AltRotaBaxterPostAlt (-1 : ℚ)
        (LinearMap.id : TauCeti.Octonion ℚ →ₗ[ℚ] TauCeti.Octonion ℚ))
      _ octonionNegOneRBPostAltRing :=
  AltRotaBaxterPostAlt.toPostAltAlgebra (id_isAltRotaBaxterOp_neg_one ℚ (TauCeti.Octonion ℚ))
private def octX : TauCeti.Octonion ℚ := ⟨0, 0, ![1, 0, 0], 0⟩
private def octY : TauCeti.Octonion ℚ := ⟨0, 0, 0, ![1, 0, 0]⟩
private def octZ : TauCeti.Octonion ℚ := ⟨0, 0, ![0, 1, 0], 0⟩
private lemma oct_assoc_v1 : (associator octX octY octZ).v 1 = (1 : ℚ) := by
  simp only [octX, octY, octZ, associator_apply, TauCeti.Octonion.sub_v, TauCeti.Octonion.mul_v,
    TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_w, mul_zero,
    Matrix.dotProduct_cons, Matrix.head_cons, Matrix.tail_cons, Matrix.dotProduct_of_isEmpty,
    mul_one, add_zero, zero_add, one_smul, zero_smul, smul_zero, Pi.zero_apply,
    LinearMap.zero_apply, map_zero, sub_zero, Pi.sub_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero]
private lemma oct_assoc_sum_ne_zero
    (h : associator octX octY octZ + associator octZ octX octY = 0) : False := by
  rw [associator_cycle_right octX octY octZ] at h
  have hv := congrArg (fun w : TauCeti.Octonion ℚ ↦ w.v 1) h
  simp only [TauCeti.Octonion.add_v, Pi.add_apply, TauCeti.Octonion.zero_v, Pi.zero_apply] at hv
  rw [oct_assoc_v1] at hv; norm_num at hv
/-- On the valid 8-dimensional `PostAltAlgebra ℚ` induced by the `(-1)`-weighted Rota–Baxter
identity operator on `TauCeti.Octonion ℚ`, the literal eighth post-alternative equation fails. -/
theorem not_satisfiesLiteralPostAltEight_octonion :
    ¬ SatisfiesLiteralPostAltEight
        (@PostAltRing.prec _ octonionNegOneRBPostAltRing)
        (@PostAltRing.succ _ octonionNegOneRBPostAltRing)
        (@PostAltRing.dot _ octonionNegOneRBPostAltRing) := by
  let _ := octonionNegOneRBPostAltRing; rw [satisfiesLiteralPostAltEight_iff]; intro h
  let mk (u : TauCeti.Octonion ℚ) : AltRotaBaxterPostAlt (-1 : ℚ)
      (LinearMap.id : TauCeti.Octonion ℚ →ₗ[ℚ] TauCeti.Octonion ℚ) :=
    AltRotaBaxterPostAlt.of (-1 : ℚ) _ u
  have hx := congrArg WeightedAltOOpCarrier.toMod (h (mk octX) (mk octY) (mk octZ))
  rw [WeightedAltOOpCarrier.toMod_zero] at hx
  apply oct_assoc_sum_ne_zero; rw [← hx]
  change associator octX octY octZ + associator octZ octX octY = ((octX * octY) * octZ -
    octX * (octY * octZ) + (octZ * octX + octZ * octX + (-1 : ℚ) • (octZ * octX)) * octY -
    octZ * (octX * octY))
  simp only [neg_one_smul, add_mul, neg_mul, associator_apply]; abel
/-- Existence of a non-associative post-alternative `ℚ`-algebra violating
`SatisfiesLiteralPostAltEight`. -/
theorem exists_postAltAlgebra_not_satisfiesLiteralPostAltEight :
    ∃ (A : Type) (hR : PostAltRing A),
      Nonempty (@PostAltAlgebra ℚ A _ hR) ∧
      ¬ SatisfiesLiteralPostAltEight (@PostAltRing.prec A hR) (@PostAltRing.succ A hR)
        (@PostAltRing.dot A hR) :=
  ⟨_, octonionNegOneRBPostAltRing, ⟨octonionNegOneRBPostAltAlgebra⟩,
    not_satisfiesLiteralPostAltEight_octonion⟩
/-- Witness that `PostAltAssoc` on a post-alternative `ℚ`-algebra is alternative yet
non-associative. -/
theorem exists_postAltAssoc_nonassoc :
    ∃ (A : Type) (hR : PostAltRing A),
      let _ := hR
      IsAlternative (PostAltAssoc A) ∧
      ¬ Std.Associative (· * · : PostAltAssoc A → PostAltAssoc A → PostAltAssoc A) := by
  let _ := octonionNegOneRBPostAltRing; let _ := octonionNegOneRBPostAltAlgebra
  let _ := invTwoRat
  refine ⟨_, octonionNegOneRBPostAltRing, PostAltAssoc.isAlternativeOfInvertibleTwo ℚ, ?_⟩
  intro ⟨hassoc⟩
  let C := AltRotaBaxterPostAlt (-1 : ℚ) (LinearMap.id : TauCeti.Octonion ℚ →ₗ[ℚ] _)
  let mk (u : TauCeti.Octonion ℚ) : PostAltAssoc C :=
    PostAltAssoc.of (AltRotaBaxterPostAlt.of (-1 : ℚ) _ u)
  have hxyz := congrArg (fun w : PostAltAssoc C ↦ w.toPostAlt.toMod.v 1)
    (hassoc (mk octX) (mk octY) (mk octZ))
  have hmul (a b : PostAltAssoc C) :
      (a * b).toPostAlt.toMod = a.toPostAlt.toMod * b.toPostAlt.toMod := by
    change a.toPostAlt.toMod * b.toPostAlt.toMod + a.toPostAlt.toMod * b.toPostAlt.toMod +
      (-1 : ℚ) • (a.toPostAlt.toMod * b.toPostAlt.toMod) = _; rw [neg_one_smul]; abel
  simp only [hmul, PostAltAssoc.toPostAlt_of, WeightedAltOOpCarrier.toMod_of, mk] at hxyz
  have heq : (associator octX octY octZ).v 1 = 0 := by
    rw [associator_apply, TauCeti.Octonion.sub_v, Pi.sub_apply, hxyz, sub_self]
  rw [oct_assoc_v1] at heq; exact one_ne_zero heq
/-- Truncated polynomial algebra `A[t]/(t^3)` over a non-unital non-associative ring `A`. -/
@[ext] structure TruncPoly3 (A : Type v) where
  /-- Constant coefficient. -/ c0 : A
  /-- Linear coefficient (`t`). -/ c1 : A
  /-- Quadratic coefficient (`t^2`). -/ c2 : A
namespace TruncPoly3
section Ops
variable {R : Type u} {A : Type v}
instance instZero [Zero A] : Zero (TruncPoly3 A) := ⟨⟨0, 0, 0⟩⟩
instance instInhabited [Zero A] : Inhabited (TruncPoly3 A) := ⟨0⟩
instance instAdd [Add A] : Add (TruncPoly3 A) := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance instNeg [Neg A] : Neg (TruncPoly3 A) := ⟨fun x ↦ ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance instSub [Sub A] : Sub (TruncPoly3 A) := ⟨fun x y ↦ ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance instSMul {S : Type*} [SMul S A] : SMul S (TruncPoly3 A) :=
  ⟨fun s x ↦ ⟨s • x.c0, s • x.c1, s • x.c2⟩⟩
instance instMul [Add A] [Mul A] : Mul (TruncPoly3 A) :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩⟩
@[simp] theorem zero_c0 [Zero A] : (0 : TruncPoly3 A).c0 = 0 := rfl
@[simp] theorem zero_c1 [Zero A] : (0 : TruncPoly3 A).c1 = 0 := rfl
@[simp] theorem zero_c2 [Zero A] : (0 : TruncPoly3 A).c2 = 0 := rfl
@[simp, grind =] theorem add_c0 [Add A] (x y : TruncPoly3 A) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp, grind =] theorem add_c1 [Add A] (x y : TruncPoly3 A) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp, grind =] theorem add_c2 [Add A] (x y : TruncPoly3 A) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp, grind =] theorem sub_c0 [Sub A] (x y : TruncPoly3 A) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp, grind =] theorem sub_c1 [Sub A] (x y : TruncPoly3 A) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp, grind =] theorem sub_c2 [Sub A] (x y : TruncPoly3 A) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp, grind =] theorem smul_c0 {S : Type*} [SMul S A] (s : S) (x : TruncPoly3 A) :
    (s • x).c0 = s • x.c0 := rfl
@[simp, grind =] theorem smul_c1 {S : Type*} [SMul S A] (s : S) (x : TruncPoly3 A) :
    (s • x).c1 = s • x.c1 := rfl
@[simp, grind =] theorem smul_c2 {S : Type*} [SMul S A] (s : S) (x : TruncPoly3 A) :
    (s • x).c2 = s • x.c2 := rfl
@[simp, grind =] theorem mul_c0 [Add A] [Mul A] (x y : TruncPoly3 A) :
    (x * y).c0 = x.c0 * y.c0 := rfl
@[simp, grind =] theorem mul_c1 [Add A] [Mul A] (x y : TruncPoly3 A) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp, grind =] theorem mul_c2 [Add A] [Mul A] (x y : TruncPoly3 A) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl

instance instNonUnitalNonAssocRing [NonUnitalNonAssocRing A] :
    NonUnitalNonAssocRing (TruncPoly3 A) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z x := ⟨z • x.c0, z • x.c1, z • x.c2⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2, left_distrib] <;> abel
  right_distrib _ _ _ := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, add_c0, add_c1, add_c2, right_distrib] <;> abel

instance instIsAddTorsionFree [NonUnitalNonAssocRing A] [IsAddTorsionFree A] :
    IsAddTorsionFree (TruncPoly3 A) :=
  ⟨by intro n hn x y _ h; ext
      · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg c0 h)
      · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg c1 h)
      · exact eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg c2 h)⟩

instance instModule [Semiring R] [NonUnitalNonAssocRing A] [Module R A] :
    Module R (TruncPoly3 A) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul s t _ := by ext <;> exact mul_smul s t _
  smul_zero s := by ext <;> simp [smul_zero]
  smul_add s _ _ := by ext <;> simp [smul_add]
  add_smul s t _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp [zero_smul]

instance instIsScalarTower [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] : IsScalarTower R (TruncPoly3 A) (TruncPoly3 A) where
  smul_assoc s x y := by
    change (s • x) * y = s • (x * y)
    ext <;> simp only [mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2, smul_add, smul_mul_assoc]

instance instSMulCommClass [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] : SMulCommClass R (TruncPoly3 A) (TruncPoly3 A) where
  smul_comm s x y := by
    change s • (x * y) = x * (s • y)
    ext <;> simp only [mul_c0, mul_c1, mul_c2, smul_c0, smul_c1, smul_c2, smul_add, mul_smul_comm]

/-- `TruncPoly3 A` (`A[t]/(t^3)`) is alternative whenever `A` is alternative. -/
instance instIsAlternative [NonUnitalNonAssocRing A] [IsAlternative A] :
    IsAlternative (TruncPoly3 A) where
  left_alt x y := by
    ext
    · exact IsLeftAlternative.left_alt x.c0 y.c0
    · apply sub_eq_zero.mp; have hs : (x * x * y - x * (x * y)).c1 = associator x.c0 x.c0 y.c1 +
          (associator x.c0 x.c1 y.c0 + associator x.c1 x.c0 y.c0) := by
        simp only [sub_c1, mul_c1, mul_c0, associator_apply, left_distrib, right_distrib]; abel
      rw [← sub_c1, hs, associator_self_left, _root_.associator_add_swap_left, add_zero]
    · apply sub_eq_zero.mp; have hs : (x * x * y - x * (x * y)).c2 = associator x.c0 x.c0 y.c2 +
          (associator x.c0 x.c1 y.c1 + associator x.c1 x.c0 y.c1) +
          (associator x.c0 x.c2 y.c0 + associator x.c2 x.c0 y.c0) + associator x.c1 x.c1 y.c0 := by
        simp only [sub_c2, mul_c2, mul_c1, mul_c0, associator_apply, left_distrib, right_distrib]
        abel
      rw [← sub_c2, hs, associator_self_left, _root_.associator_add_swap_left,
        _root_.associator_add_swap_left, associator_self_left, add_zero, add_zero, add_zero]
  right_alt x y := by
    ext
    · exact IsRightAlternative.right_alt x.c0 y.c0
    · apply sub_eq_zero.mp; have hs : (x * y * y - x * (y * y)).c1 =
          (associator x.c0 y.c0 y.c1 + associator x.c0 y.c1 y.c0) + associator x.c1 y.c0 y.c0 := by
        simp only [sub_c1, mul_c1, mul_c0, associator_apply, left_distrib, right_distrib]; abel
      rw [← sub_c1, hs, _root_.associator_add_swap_right, associator_self_right, zero_add]
    · apply sub_eq_zero.mp; have hs : (x * y * y - x * (y * y)).c2 =
          (associator x.c0 y.c0 y.c2 + associator x.c0 y.c2 y.c0) + associator x.c0 y.c1 y.c1 +
          (associator x.c1 y.c0 y.c1 + associator x.c1 y.c1 y.c0) + associator x.c2 y.c0 y.c0 := by
        simp only [sub_c2, mul_c2, mul_c1, mul_c0, associator_apply, left_distrib, right_distrib]
        abel
      rw [← sub_c2, hs, _root_.associator_add_swap_right, associator_self_right,
        _root_.associator_add_swap_right, associator_self_right, add_zero, add_zero, add_zero]

/-- Formal integration operator `f ↦ t * ∫ f dt` on `TruncPoly3 A`. -/
@[expose] def integOp (R A : Type*) [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A]
    [Module R A] : TruncPoly3 A →ₗ[R] TruncPoly3 A where
  toFun x := ⟨0, x.c0, ⅟(2 : R) • x.c1⟩
  map_add' x y := by
    ext
    · exact (add_zero (0 : A)).symm
    · rfl
    · exact smul_add (⅟(2 : R) : R) x.c1 y.c1
  map_smul' r x := by
    ext
    · exact (smul_zero r).symm
    · rfl
    · change (⅟(2 : R) : R) • (r • x.c1) = r • ((⅟(2 : R) : R) • x.c1); rw [smul_comm]

@[simp] theorem integOp_c0 {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (x : TruncPoly3 A) : (integOp R A x).c0 = 0 := rfl
@[simp] theorem integOp_c1 {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (x : TruncPoly3 A) : (integOp R A x).c1 = x.c0 := rfl
@[simp] theorem integOp_c2 {R A : Type*} [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] (x : TruncPoly3 A) :
    (integOp R A x).c2 = ⅟(2 : R) • x.c1 := rfl

/-- The formal integration operator `integOp R A` is a weight-0 Rota–Baxter operator. -/
theorem integOp_isAltRotaBaxterOp (R A : Type*) [CommRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing A] [Module R A] :
    IsAltRotaBaxterOp (0 : R) (integOp R A) := by
  rw [isAltRotaBaxterOp_iff]; intro x y; ext
  · simp
  · simp
  · simp only [zero_smul, add_zero, integOp_c2, add_c1, mul_c1, mul_c2, integOp_c0, integOp_c1,
      zero_mul, mul_zero, zero_add]
    rw [← two_smul R (x.c0 * y.c0), smul_smul, invOf_mul_self, one_smul]
end Ops
end TruncPoly3

/-- Weight-0 Rota–Baxter integration operator on `TruncPoly3 (TauCeti.Octonion ℚ)`. -/
noncomputable abbrev truncOctonionIntegOp :
    TruncPoly3 (TauCeti.Octonion ℚ) →ₗ[ℚ] TruncPoly3 (TauCeti.Octonion ℚ) :=
  @TruncPoly3.integOp ℚ (TauCeti.Octonion ℚ) _ invTwoRat _ _
/-- `PostAltRing` instance on `AltRotaBaxterPostAlt 0 truncOctonionIntegOp`. -/
@[expose, instance_reducible] noncomputable def truncOctonionRBPostAltRing :
    PostAltRing (AltRotaBaxterPostAlt (0 : ℚ) truncOctonionIntegOp) :=
  AltRotaBaxterPostAlt.toPostAltRing
    (@TruncPoly3.integOp_isAltRotaBaxterOp ℚ (TauCeti.Octonion ℚ) _ invTwoRat _ _)
/-- Zero-dot property of `truncOctonionRBPostAltRing`. -/
theorem truncOctonionRB_dot_eq_zero :
    ∀ x y : AltRotaBaxterPostAlt (0 : ℚ) truncOctonionIntegOp,
      @PostAltRing.dot _ truncOctonionRBPostAltRing x y = 0 := fun _ _ ↦ by
  simp only [AltRotaBaxterPostAlt.dot_apply, zero_smul, WeightedAltOOpCarrier.of_zero]
/-- `PreAltRing` instance on `PostAltZeroDot (AltRotaBaxterPostAlt 0 truncOctonionIntegOp)`. -/
@[expose, instance_reducible] noncomputable def truncOctonionPreAltRing :
    PreAltRing (PostAltZeroDot (AltRotaBaxterPostAlt (0 : ℚ) truncOctonionIntegOp)) :=
  @PostAltZeroDot.toPreAltRing _ truncOctonionRBPostAltRing truncOctonionRB_dot_eq_zero
/-- `PreAltAlgebra ℚ` on `PostAltZeroDot (AltRotaBaxterPostAlt 0 truncOctonionIntegOp)`. -/
@[expose, instance_reducible] noncomputable def truncOctonionPreAltAlgebra :
    @PreAltAlgebra ℚ (PostAltZeroDot (AltRotaBaxterPostAlt (0 : ℚ) truncOctonionIntegOp))
      _ truncOctonionPreAltRing :=
  let _ := truncOctonionRBPostAltRing
  let _ : @PostAltAlgebra ℚ _ _ truncOctonionRBPostAltRing :=
    AltRotaBaxterPostAlt.toPostAltAlgebra
      (@TruncPoly3.integOp_isAltRotaBaxterOp ℚ (TauCeti.Octonion ℚ) _ invTwoRat _ _)
  PostAltZeroDot.toPreAltAlgebra ℚ truncOctonionRB_dot_eq_zero
private abbrev truncPreCarrier := PostAltZeroDot (AltRotaBaxterPostAlt (0 : ℚ) truncOctonionIntegOp)
private noncomputable def truncMk (u : TauCeti.Octonion ℚ) : truncPreCarrier :=
  PostAltZeroDot.of (AltRotaBaxterPostAlt.of (0 : ℚ) _ ⟨u, 0, 0⟩)
/-- `PreAltTotal` on a genuine 24-dimensional pre-alternative `ℚ`-algebra is alternative yet
non-associative. -/
theorem exists_isAlternative_preAltTotal_nonassoc :
    ∃ (A : Type) (hP : PreAltRing A),
      let _ := hP
      IsAlternative (PreAltTotal A) ∧
      ¬ Std.Associative (· * · : PreAltTotal A → PreAltTotal A → PreAltTotal A) := by
  let _ := truncOctonionPreAltRing; let _ := truncOctonionPreAltAlgebra; let _ := invTwoRat
  refine ⟨_, truncOctonionPreAltRing, PreAltTotal.isAlternativeOfInvertibleTwo ℚ, ?_⟩
  intro ⟨hassoc⟩; let m u := PreAltTotal.of (truncMk u)
  have hm (a b : PreAltTotal truncPreCarrier) : (a * b).toPreAlt.toPostAlt.toMod =
      a.toPreAlt.toPostAlt.toMod * truncOctonionIntegOp b.toPreAlt.toPostAlt.toMod +
      truncOctonionIntegOp a.toPreAlt.toPostAlt.toMod * b.toPreAlt.toPostAlt.toMod := rfl
  have h2 u v : (m u * m v).toPreAlt.toPostAlt.toMod = ⟨0, u * v + u * v, 0⟩ := by
    rw [hm]; ext <;> simp [m, truncMk, truncOctonionIntegOp]
  have h3 : (3 : ℚ) = 1 + 1 + 1 := by norm_num
  have hhi (w : TauCeti.Octonion ℚ) : ⅟(2 : ℚ) • (w + w) = w := by
    rw [← two_smul ℚ w, smul_smul, invOf_mul_self, one_smul]
  have hc2L : ((m octX * m octY) * m octZ).toPreAlt.toPostAlt.toMod.c2 =
      (3 : ℚ) • ((octX * octY) * octZ) := by
    rw [hm, h2]; simp only [truncOctonionIntegOp, TruncPoly3.add_c2, TruncPoly3.mul_c2,
      TruncPoly3.integOp_c0, TruncPoly3.integOp_c1, TruncPoly3.integOp_c2, PreAltTotal.toPreAlt_of,
      PostAltZeroDot.toPostAlt_of, WeightedAltOOpCarrier.toMod_of, m, truncMk, zero_mul, mul_zero,
      zero_add, add_zero]
    rw [hhi, add_mul, h3, add_smul, add_smul, one_smul]
  have hc2R : (m octX * (m octY * m octZ)).toPreAlt.toPostAlt.toMod.c2 =
      (3 : ℚ) • (octX * (octY * octZ)) := by
    rw [hm, h2]; simp only [truncOctonionIntegOp, TruncPoly3.add_c2, TruncPoly3.mul_c2,
      TruncPoly3.integOp_c0, TruncPoly3.integOp_c1, TruncPoly3.integOp_c2, PreAltTotal.toPreAlt_of,
      PostAltZeroDot.toPostAlt_of, WeightedAltOOpCarrier.toMod_of, m, truncMk, mul_zero, zero_add,
      add_zero]
    rw [hhi, mul_add, h3, add_smul, add_smul, one_smul]; abel
  have hxyz := congrArg (fun w : PreAltTotal _ ↦ w.toPreAlt.toPostAlt.toMod.c2.v 1)
    (hassoc (m octX) (m octY) (m octZ))
  rw [hc2L, hc2R, TauCeti.Octonion.smul_v, TauCeti.Octonion.smul_v, Pi.smul_apply, Pi.smul_apply]
    at hxyz
  have hv : (3 : ℚ) • (associator octX octY octZ).v 1 = 0 := by
    rw [associator_apply, TauCeti.Octonion.sub_v, Pi.sub_apply, smul_sub, hxyz, sub_self]
  rw [oct_assoc_v1] at hv; norm_num at hv

/-- On the valid 24-dimensional `PreAltAlgebra ℚ` induced by `truncOctonionIntegOp`, the literal
second pre-alternative equation fails. -/
theorem not_satisfiesLiteralPreAltTwo_truncOctonion :
    ¬ SatisfiesLiteralPreAltTwo (@PreAltRing.prec _ truncOctonionPreAltRing)
        (@PreAltRing.succ _ truncOctonionPreAltRing) := by
  let _ := truncOctonionPreAltRing; let _ := invTwoRat
  rw [satisfiesLiteralPreAltTwo_iff]; intro h
  let p := @PreAltRing.prec _ truncOctonionPreAltRing
  let s := @PreAltRing.succ _ truncOctonionPreAltRing; let m := truncMk
  have hx := h (m octX) (m octY) (m octZ); dsimp only at hx
  have hp (a b : truncPreCarrier) :
      (p a b).toPostAlt.toMod = a.toPostAlt.toMod * truncOctonionIntegOp b.toPostAlt.toMod := rfl
  have hs (a b : truncPreCarrier) :
      (s a b).toPostAlt.toMod = truncOctonionIntegOp a.toPostAlt.toMod * b.toPostAlt.toMod := rfl
  have hhi (w : TauCeti.Octonion ℚ) : ⅟(2 : ℚ) • (w + w) = w := by
    rw [← two_smul ℚ w, smul_smul, invOf_mul_self, one_smul]
  have hcalc : (p (s (m octX) (m octY)) (m octZ) - s (m octX) (p (m octY) (m octZ)) +
      s (p (m octZ) (m octX) + s (m octZ) (m octX)) (m octY) -
      s (m octZ) (s (m octX) (m octY))).toPostAlt.toMod.c2 =
      associator octX octY octZ + associator octZ octX octY := by
    simp only [truncOctonionIntegOp, PostAltZeroDot.toPostAlt_sub, PostAltZeroDot.toPostAlt_add,
      WeightedAltOOpCarrier.toMod_sub, WeightedAltOOpCarrier.toMod_add, hp, hs, m, truncMk,
      PostAltZeroDot.toPostAlt_of, WeightedAltOOpCarrier.toMod_of, TruncPoly3.sub_c2,
      TruncPoly3.add_c2, TruncPoly3.mul_c2, TruncPoly3.mul_c1, TruncPoly3.mul_c0,
      TruncPoly3.add_c1, TruncPoly3.integOp_c0, TruncPoly3.integOp_c1, TruncPoly3.integOp_c2,
      zero_mul, mul_zero, add_zero, zero_add]
    rw [hhi, associator_apply, associator_apply]; abel
  apply oct_assoc_sum_ne_zero; rw [← hcalc, hx]; rfl

/-- Existence of a genuine pre-alternative `ℚ`-algebra violating `SatisfiesLiteralPreAltTwo`. -/
theorem exists_preAltAlgebra_not_satisfiesLiteralPreAltTwo :
    ∃ (A : Type) (hP : PreAltRing A),
      Nonempty (@PreAltAlgebra ℚ A _ hP) ∧
      ¬ SatisfiesLiteralPreAltTwo (@PreAltRing.prec A hP) (@PreAltRing.succ A hP) :=
  ⟨_, truncOctonionPreAltRing, ⟨truncOctonionPreAltAlgebra⟩,
    not_satisfiesLiteralPreAltTwo_truncOctonion⟩

end Papers.arxiv_2206_03629
