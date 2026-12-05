module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Lamiaux, Axel Ljungström, Anders
   Mörtberg, "Computing Cohomology Rings in Cubical Agda", arXiv:2212.04182 (v1),
   https://arxiv.org/abs/2212.04182, DOI: https://doi.org/10.1145/3573105.3575677. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2212_04182.DirectSumGraded

/-!
# Polynomial Models as Graded Direct Sums (`arXiv:2212.04182v1`, Section 4)

This module formalizes Section 4 of Lamiaux, Ljungström, and Mörtberg,
*"Computing Cohomology Rings in Cubical Agda"* (`arXiv:2212.04182v1`):

1. **Section 4.1 (`PolyFun` and `PolyHIT`)**: Univariate polynomials over a commutative ring `R`
   represented via the function-subtype direct sum `OplusFun (fun _ : ℕ ↦ R)` and the higher
   inductive direct sum `OplusHIT ℕ (fun _ : ℕ ↦ R)` without any decidable-equality assumption on
   `R`, structural polynomial evaluation `PolyHIT.eval`, sparse monomial identities (`2 X^3 + X^100`
   and `base 3 2 + base 3 3 = base 3 5`), and equivalences `PolyHIT R ≃ₐ[R] Polynomial R` and
   `PolyFun R ≃+* Polynomial R`.
2. **Section 4.2 (`ListPoly` and Decidable Normalization)**: Quotient `ListPoly R` of coefficient
   lists modulo trailing zeroes (`dropZero : [0] ~ []`), arbitrary zero-padding invariance
   `ListPoly.mk_append_replicate_zero`, the equivalence `ListPoly R ≃ PolyFun R` and induced
   `CommRing (ListPoly R)` structure (via the Section 2.2 Structure Identity transport) without
   `[DecidableEq R]`, the constructive decidability implication
   `DecidableEq (PolyHIT R) → DecidableEq R`, and for discrete rings `[DecidableEq R]` the
   trailing-zero normal form `NormalizedListPoly R` with `ListPoly R ≃ NormalizedListPoly R` and
   computable degree and leading coefficient.
3. **Section 4.3 (`MvPolyHIT` and Augmentation Quotient)**: Multivariate polynomials
   `MvPolyHIT n R := OplusHIT (Fin n → ℕ) (fun _ ↦ R)` indexed directly by `Fin n → ℕ` without
   iterating univariate polynomial rings, the `R`-algebra isomorphism
   `MvPolyHIT n R ≃ₐ[R] MvPolynomial (Fin n) R`, and the augmentation quotient isomorphism
   `R[X₁, …, Xₙ] / (X₁, …, Xₙ) ≃+* R` proved directly by `OplusHIT.indProp` structural induction on
   `MvPolyHIT n R` as well as on `MvPolynomial (Fin n) R`.
-/

@[expose] public section

namespace Papers.arxiv_2212_04182

universe u

/-! ### Section 4.1: Univariate polynomials `PolyFun R` and `PolyHIT R` -/

section UnivariatePolynomials

/-- Function-subtype univariate polynomial model `⊕Fun ℕ (λ _ → R)`, carrying `CommRing (PolyFun R)`
without any `[DecidableEq R]` assumption. -/
abbrev PolyFun (R : Type u) [CommRing R] : Type u :=
  OplusFun (fun _ : ℕ ↦ R)

/-- Higher-inductive univariate polynomial model `⊕HIT ℕ (λ _ → R)`, carrying `CommRing (PolyHIT R)`
and `Algebra R (PolyHIT R)` without any `[DecidableEq R]` assumption. -/
abbrev PolyHIT (R : Type u) [CommRing R] : Type u :=
  OplusHIT ℕ (fun _ : ℕ ↦ R)

/-- Monomial `c X^n` in `PolyHIT R`, encoded directly as `OplusHIT.base n c`. -/
def PolyHIT.monomial {R : Type u} [CommRing R] (n : ℕ) (c : R) : PolyHIT R :=
  OplusHIT.base n c

/-- Indeterminate `X = base 1 1` in `PolyHIT R`. -/
def PolyHIT.X {R : Type u} [CommRing R] : PolyHIT R :=
  OplusHIT.base 1 1

/-- Constant-polynomial ring homomorphism `R →+* PolyHIT R` (`c ↦ base 0 c`). -/
def PolyHIT.C {R : Type u} [CommRing R] : R →+* PolyHIT R :=
  algebraMap R (PolyHIT R)

theorem PolyHIT.C_apply {R : Type u} [CommRing R] (r : R) :
    PolyHIT.C r = OplusHIT.base 0 r := by
  rfl

@[simp]
theorem PolyHIT.X_pow {R : Type u} [CommRing R] (n : ℕ) :
    (PolyHIT.X : PolyHIT R) ^ n = OplusHIT.base n 1 := by
  induction n with
  | zero => rw [pow_zero, OplusHIT.one_def]; rfl
  | succ k ih =>
      rw [pow_succ, ih, PolyHIT.X, OplusHIT.base_mul_base]
      exact congrArg (OplusHIT.base (k + 1)) (mul_one (1 : R))

theorem PolyHIT.smul_X_pow {R : Type u} [CommRing R] (n : ℕ) (c : R) :
    c • (PolyHIT.X : PolyHIT R) ^ n = OplusHIT.base n c := by
  rw [PolyHIT.X_pow, OplusHIT.smul_base, smul_eq_mul, mul_one]

theorem PolyHIT.C_mul_X_pow {R : Type u} [CommRing R] (n : ℕ) (c : R) :
    PolyHIT.C c * PolyHIT.X ^ n = OplusHIT.base n c := by
  rw [PolyHIT.C_apply, PolyHIT.X_pow, OplusHIT.base_mul_base, zero_add]
  exact congrArg (OplusHIT.base n) (mul_one c)

/-- Structural polynomial evaluation `PolyHIT R →+* R` at `r : R`, defined directly via
`OplusHIT.liftRingHom` (`base n c ↦ c * r ^ n`) without referencing support bounds or decidable
equality (`paper.tex:1128–1133`). -/
def PolyHIT.eval {R : Type u} [CommRing R] (r : R) : PolyHIT R →+* R :=
  OplusHIT.liftRingHom
    (fun n : ℕ ↦ AddMonoidHom.mk' (fun c : R ↦ c * r ^ n) (fun a b ↦ add_mul a b (r ^ n)))
    (by change (1 : R) * r ^ 0 = 1; rw [pow_zero, mul_one])
    (fun {i j} a b ↦ by
      change (a * b) * r ^ (i + j) = (a * r ^ i) * (b * r ^ j)
      rw [pow_add]
      ring)

@[simp]
theorem PolyHIT.eval_base {R : Type u} [CommRing R] (r : R) (n : ℕ) (c : R) :
    PolyHIT.eval r (OplusHIT.base n c) = c * r ^ n := by
  exact OplusHIT.liftRingHom_base (G := fun _ : ℕ ↦ R) _ _ _ n c

@[simp]
theorem PolyHIT.eval_X {R : Type u} [CommRing R] (r : R) :
    PolyHIT.eval r PolyHIT.X = r := by
  rw [PolyHIT.X, PolyHIT.eval_base, pow_one, one_mul]

@[simp]
theorem PolyHIT.eval_C {R : Type u} [CommRing R] (r c : R) :
    PolyHIT.eval r (PolyHIT.C c) = c := by
  rw [PolyHIT.C_apply, PolyHIT.eval_base, pow_zero, mul_one]

/-- Sparse polynomial identity `2 X^3 + X^100 = base 3 2 + base 100 1` (`paper.tex:1143–1148`). -/
theorem PolyHIT.sparse_two_X_cube_add_X_pow_hundred {R : Type u} [CommRing R] :
    (2 : R) • (PolyHIT.X : PolyHIT R) ^ 3 + PolyHIT.X ^ 100 =
      OplusHIT.base 3 2 + OplusHIT.base 100 1 := by
  rw [PolyHIT.smul_X_pow, PolyHIT.X_pow]

/-- Homogeneous monomial normalization `base 3 2 + base 3 3 = base 3 5` (`paper.tex:1164–1169`). -/
theorem PolyHIT.base_three_two_add_three {R : Type u} [CommRing R] :
    (OplusHIT.base 3 2 : PolyHIT R) + OplusHIT.base 3 3 = OplusHIT.base 3 5 :=
  (OplusHIT.base_add (G := fun _ : ℕ ↦ R) 3 (2 : R) 3).trans
    (congrArg (OplusHIT.base (G := fun _ : ℕ ↦ R) 3) (by norm_num : (2 : R) + 3 = 5))

/-- Ring isomorphism `PolyHIT R ≃+* PolyFun R` inherited from `oplusHITNatRingEquivOplusFun`. -/
noncomputable def polyHITRingEquivPolyFun (R : Type u) [CommRing R] :
    PolyHIT R ≃+* PolyFun R :=
  oplusHITNatRingEquivOplusFun (fun _ : ℕ ↦ R)

/-- Canonical `R`-algebra isomorphism `PolyHIT R ≃ₐ[R] Polynomial R` without any `[DecidableEq R]`
assumption. -/
noncomputable def polyHITAlgEquivPolynomial (R : Type u) [CommRing R] :
    PolyHIT R ≃ₐ[R] Polynomial R :=
  let φ : PolyHIT R →ₐ[R] Polynomial R :=
    OplusHIT.liftAlgHom (fun n : ℕ ↦ Polynomial.monomial n)
      Polynomial.monomial_zero_one
      (fun {i j} a b ↦ (Polynomial.monomial_mul_monomial i j a b).symm)
  let ψ : Polynomial R →ₐ[R] PolyHIT R := Polynomial.aeval (PolyHIT.X : PolyHIT R)
  AlgEquiv.ofAlgHom φ ψ
    (Polynomial.algHom_ext'
      (AlgHom.ext fun r ↦ by
        dsimp [φ, ψ]
        rw [Polynomial.CAlgHom_apply, Polynomial.aeval_C, ← Polynomial.algebraMap_eq, φ.commutes])
      (by
        dsimp [φ, ψ]
        rw [Polynomial.aeval_X, PolyHIT.X,
          OplusHIT.liftAlgHom_base (G := fun _ : ℕ ↦ R), Polynomial.X]))
    (AlgHom.toRingHom_injective (OplusHIT.ringHom_ext fun n c ↦ by
      dsimp [φ, ψ]
      rw [OplusHIT.liftAlgHom_base (G := fun _ : ℕ ↦ R), ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      exact PolyHIT.C_mul_X_pow n c))

@[simp]
theorem polyHITAlgEquivPolynomial_base {R : Type u} [CommRing R] (n : ℕ) (c : R) :
    polyHITAlgEquivPolynomial R (OplusHIT.base n c) = Polynomial.monomial n c := by
  exact OplusHIT.liftAlgHom_base (G := fun _ : ℕ ↦ R) (fun m : ℕ ↦ Polynomial.monomial m)
    Polynomial.monomial_zero_one
    (fun {i j} a b ↦ (Polynomial.monomial_mul_monomial i j a b).symm) n c

@[simp]
theorem polyHITAlgEquivPolynomial_X {R : Type u} [CommRing R] :
    polyHITAlgEquivPolynomial R PolyHIT.X = Polynomial.X := by
  rw [PolyHIT.X, polyHITAlgEquivPolynomial_base, Polynomial.X]

@[simp]
theorem polyHITAlgEquivPolynomial_symm_X {R : Type u} [CommRing R] :
    (polyHITAlgEquivPolynomial R).symm Polynomial.X = PolyHIT.X := by
  apply (polyHITAlgEquivPolynomial R).injective
  rw [AlgEquiv.apply_symm_apply, polyHITAlgEquivPolynomial_X]

/-- Canonical ring isomorphism `PolyFun R ≃+* Polynomial R` without any `[DecidableEq R]`
assumption. -/
noncomputable def polyFunRingEquivPolynomial (R : Type u) [CommRing R] :
    PolyFun R ≃+* Polynomial R :=
  (polyHITRingEquivPolyFun R).symm.trans (polyHITAlgEquivPolynomial R).toRingEquiv

@[simp]
theorem polyFunRingEquivPolynomial_single {R : Type u} [CommRing R] (n : ℕ) (c : R) :
    polyFunRingEquivPolynomial R (OplusFun.single (G := fun _ : ℕ ↦ R) n c) =
      Polynomial.monomial n c := by
  simp [polyFunRingEquivPolynomial, polyHITRingEquivPolyFun]

end UnivariatePolynomials

/-! ### Section 4.2: `ListPoly R`, trailing zeroes, and decidable normalization -/

section ListPolynomials

/-- Congruence on `List R` generated by the trailing-zero rule `dropZero : [0] ~ []` (`drop0` in
`Section4.tex`). -/
inductive ListPolyRel (R : Type u) [Zero R] : List R → List R → Prop
  | dropZero : ListPolyRel R [0] []
  | refl (xs : List R) : ListPolyRel R xs xs
  | symm {xs ys : List R} : ListPolyRel R xs ys → ListPolyRel R ys xs
  | trans {xs ys zs : List R} :
      ListPolyRel R xs ys → ListPolyRel R ys zs → ListPolyRel R xs zs
  | cons_congr (x : R) {xs ys : List R} :
      ListPolyRel R xs ys → ListPolyRel R (x :: xs) (x :: ys)

/-- Setoid on `List R` identifying coefficient lists up to trailing zeroes. -/
def listPolySetoid (R : Type u) [Zero R] : Setoid (List R) where
  r := ListPolyRel R
  iseqv := ⟨ListPolyRel.refl, ListPolyRel.symm, ListPolyRel.trans⟩

/-- List-based polynomial model `ListPoly R` obtained by quotienting `List R` by `dropZero : [0] ~
[]` (`paper.tex:1184`, `Section4.tex`). -/
def ListPoly (R : Type u) [Zero R] : Type u :=
  Quotient (listPolySetoid R)

/-- Equivalence class of a coefficient list `xs : List R` in `ListPoly R`. -/
def ListPoly.mk {R : Type u} [Zero R] (xs : List R) : ListPoly R :=
  Quotient.mk (listPolySetoid R) xs

/-- Empty coefficient list `[]` in `ListPoly R`. -/
def ListPoly.nil {R : Type u} [Zero R] : ListPoly R :=
  ListPoly.mk []

/-- Cons constructor `x :: p` on `ListPoly R`. -/
def ListPoly.cons {R : Type u} [Zero R] (x : R) (p : ListPoly R) : ListPoly R :=
  Quotient.map (sa := listPolySetoid R) (sb := listPolySetoid R) (x :: ·)
    (fun _ _ h ↦ ListPolyRel.cons_congr x h) p

@[simp]
theorem ListPoly.cons_mk {R : Type u} [Zero R] (x : R) (xs : List R) :
    ListPoly.cons x (ListPoly.mk xs) = ListPoly.mk (x :: xs) := by
  rfl

/-- Defining path relation `0 :: [] = []` in `ListPoly R` (`drop0` in `Section4.tex`). -/
theorem ListPoly.dropZero {R : Type u} [Zero R] :
    ListPoly.cons (0 : R) ListPoly.nil = ListPoly.nil :=
  Quotient.sound (s := listPolySetoid R) ListPolyRel.dropZero

theorem ListPolyRel.nil_replicate_zero {R : Type u} [Zero R] (n : ℕ) :
    ListPolyRel R [] (List.replicate n (0 : R)) := by
  induction n with
  | zero => exact .refl []
  | succ k ih =>
      exact .trans (.symm .dropZero) (.cons_congr 0 ih)

theorem ListPolyRel.append_replicate_zero {R : Type u} [Zero R] (xs : List R) (n : ℕ) :
    ListPolyRel R xs (xs ++ List.replicate n (0 : R)) := by
  induction xs with
  | nil =>
      rw [List.nil_append]
      exact ListPolyRel.nil_replicate_zero n
  | cons x xs ih =>
      rw [List.cons_append]
      exact .cons_congr x ih

/-- Appending arbitrarily many trailing zeroes leaves the `ListPoly R` class unchanged
(`paper.tex:1186–1189`). -/
theorem ListPoly.mk_append_replicate_zero {R : Type u} [Zero R] (xs : List R) (n : ℕ) :
    ListPoly.mk xs = ListPoly.mk (xs ++ List.replicate n (0 : R)) :=
  Quotient.sound (ListPolyRel.append_replicate_zero xs n)

/-- Degree-`n` coefficient lookup on a raw list `xs : List R`, returning `0` past `xs.length`. -/
def listCoeff {R : Type u} [Zero R] : List R → ℕ → R
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listCoeff xs n

theorem listCoeff_eq_zero_of_length_le {R : Type u} [Zero R] :
    ∀ (xs : List R) (n : ℕ), xs.length ≤ n → listCoeff xs n = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, n + 1, h => listCoeff_eq_zero_of_length_le xs n (Nat.le_of_succ_le_succ h)

theorem listCoeff_eq_of_rel {R : Type u} [Zero R] {xs ys : List R}
    (h : ListPolyRel R xs ys) : ∀ n : ℕ, listCoeff xs n = listCoeff ys n := by
  induction h with
  | dropZero =>
      intro n
      cases n <;> rfl
  | refl _ => intro _; rfl
  | symm _ ih => intro n; exact (ih n).symm
  | trans _ _ ih₁ ih₂ => intro n; exact (ih₁ n).trans (ih₂ n)
  | cons_congr x _ ih =>
      intro n
      cases n with
      | zero => rfl
      | succ m => exact ih m

/-- Coefficient slice `[g start, g (start + 1), …, g (start + len - 1)]` of length `len`. -/
def seqToList {R : Type u} (g : ℕ → R) : ℕ → ℕ → List R
  | _, 0 => []
  | start, len + 1 => g start :: seqToList g (start + 1) len

theorem listCoeff_seqToList {R : Type u} [Zero R] (g : ℕ → R) :
    ∀ (len start n : ℕ),
      listCoeff (seqToList g start len) n = if n < len then g (start + n) else 0
  | 0, _, _ => by simp [seqToList, listCoeff]
  | len + 1, start, 0 => by simp [seqToList, listCoeff]
  | len + 1, start, n + 1 => by
      simp only [seqToList, listCoeff, listCoeff_seqToList g len (start + 1) n,
        Nat.succ_lt_succ_iff]
      by_cases h : n < len
      · simp [h, Nat.add_right_comm, Nat.add_assoc]
      · simp [h]

theorem seqToList_shift {R : Type u} (g : ℕ → R) :
    ∀ (len start s : ℕ), seqToList (fun k ↦ g (start + k)) s len = seqToList g (start + s) len
  | 0, _, _ => rfl
  | len + 1, start, s => by
      simp only [seqToList]
      congr 1
      rw [seqToList_shift g len start (s + 1), ← Nat.add_assoc]

theorem seqToList_listCoeff {R : Type u} [Zero R] :
    ∀ xs : List R, seqToList (listCoeff xs) 0 xs.length = xs
  | [] => rfl
  | x :: xs => by
      simp only [List.length_cons, seqToList, listCoeff]
      congr 1
      have h1 : seqToList (listCoeff (x :: xs)) 1 xs.length =
          seqToList (fun k ↦ listCoeff (x :: xs) (1 + k)) 0 xs.length :=
        (seqToList_shift (listCoeff (x :: xs)) xs.length 1 0).symm
      have h2 : (fun k ↦ listCoeff (x :: xs) (1 + k)) = listCoeff xs :=
        funext fun k ↦ by rw [Nat.add_comm 1 k]; rfl
      rw [h1, h2]
      exact seqToList_listCoeff xs

theorem seqToList_rel_succ_of_vanish {R : Type u} [Zero R] (g : ℕ → R) :
    ∀ (len start : ℕ), (∀ n : ℕ, start + len ≤ n → g n = 0) →
      ListPolyRel R (seqToList g start (len + 1)) (seqToList g start len)
  | 0, start, hvan => by
      simp only [seqToList]
      rw [hvan start (Nat.le_refl _)]
      exact .dropZero
  | len + 1, start, hvan => by
      simp only [seqToList]
      refine .cons_congr (g start) (seqToList_rel_succ_of_vanish g len (start + 1) fun n hn ↦ ?_)
      exact hvan n (by omega)

theorem mk_seqToList_eq_of_le {R : Type u} [Zero R] (g : ℕ → R) {m M : ℕ}
    (hvan : ∀ n : ℕ, m ≤ n → g n = 0) (hmM : m ≤ M) :
    ListPoly.mk (seqToList g 0 M) = ListPoly.mk (seqToList g 0 m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmM
  induction d with
  | zero => rfl
  | succ d ih =>
      refine (Quotient.sound (seqToList_rel_succ_of_vanish g (m + d) 0 fun n hn ↦ ?_)).trans
        (ih (Nat.le_add_right m d))
      exact hvan n (by omega)

/-- Forward map `ListPoly R → PolyFun R` evaluating coefficients via `listCoeff`. -/
def listPolyToPolyFun {R : Type u} [CommRing R] : ListPoly R → PolyFun R :=
  Quotient.lift
    (fun xs : List R ↦
      ⟨listCoeff xs, xs.length, fun n hn ↦ listCoeff_eq_zero_of_length_le xs n (Nat.le_of_lt hn)⟩)
    (fun _ _ h ↦ OplusFun.ext (listCoeff_eq_of_rel h))

/-- Inverse map `PolyFun R → ListPoly R` slicing `f` up to a vanishing bound. -/
noncomputable def polyFunToListPoly {R : Type u} [CommRing R] (f : PolyFun R) : ListPoly R :=
  ListPoly.mk (seqToList f 0 (f.2.choose + 1))

/-- Explicit equivalence `ListPoly R ≃ PolyFun R` without any `[DecidableEq R]` assumption
(`paper.tex:1189–1192`). -/
noncomputable def listPolyEquivPolyFun (R : Type u) [CommRing R] : ListPoly R ≃ PolyFun R where
  toFun := listPolyToPolyFun
  invFun := polyFunToListPoly
  left_inv p := by
    refine Quotient.inductionOn p fun xs ↦ ?_
    let f : PolyFun R := listPolyToPolyFun (ListPoly.mk xs)
    change ListPoly.mk (seqToList f 0 (f.2.choose + 1)) = ListPoly.mk xs
    have hf_choose : ∀ n : ℕ, f.2.choose + 1 ≤ n → f n = 0 := fun n hn ↦
      f.2.choose_spec n (by omega)
    have hf_len : ∀ n : ℕ, xs.length ≤ n → f n = 0 := fun n hn ↦
      listCoeff_eq_zero_of_length_le xs n hn
    let M := max (f.2.choose + 1) xs.length
    calc
      ListPoly.mk (seqToList f 0 (f.2.choose + 1))
        = ListPoly.mk (seqToList f 0 M) :=
          (mk_seqToList_eq_of_le f hf_choose (Nat.le_max_left _ _)).symm
      _ = ListPoly.mk (seqToList f 0 xs.length) :=
          mk_seqToList_eq_of_le f hf_len (Nat.le_max_right _ _)
      _ = ListPoly.mk xs := congrArg ListPoly.mk (seqToList_listCoeff xs)
  right_inv f := by
    ext n
    change listCoeff (seqToList f 0 (f.2.choose + 1)) n = f n
    rw [listCoeff_seqToList]
    by_cases hn : n < f.2.choose + 1
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact (f.2.choose_spec n (by omega)).symm

@[simp]
theorem listPolyEquivPolyFun_mk_apply {R : Type u} [CommRing R] (xs : List R) (n : ℕ) :
    listPolyEquivPolyFun R (ListPoly.mk xs) n = listCoeff xs n := by
  rfl

/-- Zero element `[]` of `ListPoly R`. -/
instance ListPoly.instZero {R : Type u} [CommRing R] : Zero (ListPoly R) where
  zero := ListPoly.nil

/-- Multiplicative identity `[1]` of `ListPoly R`. -/
noncomputable instance ListPoly.instOne {R : Type u} [CommRing R] : One (ListPoly R) where
  one := (listPolyEquivPolyFun R).symm 1

/-- Addition on `ListPoly R` transported across `listPolyEquivPolyFun R`. -/
noncomputable instance ListPoly.instAdd {R : Type u} [CommRing R] : Add (ListPoly R) where
  add p q := (listPolyEquivPolyFun R).symm (listPolyEquivPolyFun R p + listPolyEquivPolyFun R q)

/-- Negation on `ListPoly R` transported across `listPolyEquivPolyFun R`. -/
noncomputable instance ListPoly.instNeg {R : Type u} [CommRing R] : Neg (ListPoly R) where
  neg p := (listPolyEquivPolyFun R).symm (-listPolyEquivPolyFun R p)

/-- Multiplication on `ListPoly R` transported across `listPolyEquivPolyFun R`. -/
noncomputable instance ListPoly.instMul {R : Type u} [CommRing R] : Mul (ListPoly R) where
  mul p q := (listPolyEquivPolyFun R).symm (listPolyEquivPolyFun R p * listPolyEquivPolyFun R q)

/-- `(listPolyEquivPolyFun R).symm : PolyFun R ≃ ListPoly R` preserves the raw ring operations
`(0, 1, +, -, *)`. -/
theorem isRawRingEquiv_polyFunEquivListPoly (R : Type u) [CommRing R] :
    IsRawRingEquiv (PolyFun R) (ListPoly R) (listPolyEquivPolyFun R).symm where
  map_zero := by
    apply (listPolyEquivPolyFun R).injective
    rw [Equiv.apply_symm_apply]
    ext n
    rfl
  map_one := rfl
  map_add f g := by
    change (listPolyEquivPolyFun R).symm (f + g) = (listPolyEquivPolyFun R).symm
      (listPolyEquivPolyFun R ((listPolyEquivPolyFun R).symm f) +
        listPolyEquivPolyFun R ((listPolyEquivPolyFun R).symm g))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  map_neg f := by
    change (listPolyEquivPolyFun R).symm (-f) = (listPolyEquivPolyFun R).symm
      (-listPolyEquivPolyFun R ((listPolyEquivPolyFun R).symm f))
    rw [Equiv.apply_symm_apply]
  map_mul f g := by
    change (listPolyEquivPolyFun R).symm (f * g) = (listPolyEquivPolyFun R).symm
      (listPolyEquivPolyFun R ((listPolyEquivPolyFun R).symm f) *
        listPolyEquivPolyFun R ((listPolyEquivPolyFun R).symm g))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `CommRing` structure on `ListPoly R` induced via the Section 2.2 Structure Identity transport
`IsRawRingEquiv.inducedCommRing` without any `[DecidableEq R]` assumption. -/
noncomputable instance ListPoly.instCommRing {R : Type u} [CommRing R] :
    CommRing (ListPoly R) :=
  (isRawRingEquiv_polyFunEquivListPoly R).inducedCommRing

/-- Ring isomorphism `ListPoly R ≃+* PolyFun R`. -/
noncomputable def listPolyRingEquivPolyFun (R : Type u) [CommRing R] :
    ListPoly R ≃+* PolyFun R :=
  (isRawRingEquiv_polyFunEquivListPoly R).ringEquiv.symm

/-- Ring isomorphism `ListPoly R ≃+* PolyHIT R`. -/
noncomputable def listPolyRingEquivPolyHIT (R : Type u) [CommRing R] :
    ListPoly R ≃+* PolyHIT R :=
  (listPolyRingEquivPolyFun R).trans (polyHITRingEquivPolyFun R).symm

/-- Ring isomorphism `ListPoly R ≃+* Polynomial R`. -/
noncomputable def listPolyRingEquivPolynomial (R : Type u) [CommRing R] :
    ListPoly R ≃+* Polynomial R :=
  (listPolyRingEquivPolyFun R).trans (polyFunRingEquivPolynomial R)

/-- Constructive decidability obstacle (`paper.tex:1198–1207`): decidable equality on `PolyHIT R`
implies decidable equality on the coefficient ring `R`. -/
def decidableEq_of_decidableEq_polyHIT {R : Type u} [CommRing R]
    (h : DecidableEq (PolyHIT R)) : DecidableEq R :=
  fun a b ↦
    match h (OplusHIT.base 0 a) (OplusHIT.base 0 b) with
    | isTrue hp => isTrue (by simpa using congrArg (PolyHIT.eval (0 : R)) hp)
    | isFalse hn => isFalse fun hab ↦ hn (congrArg (OplusHIT.base 0) hab)

/-- Decidable equality on `ListPoly R` likewise implies decidable equality on `R`. -/
def decidableEq_of_decidableEq_listPoly {R : Type u} [CommRing R]
    (h : DecidableEq (ListPoly R)) : DecidableEq R :=
  fun a b ↦
    match h (ListPoly.mk [a]) (ListPoly.mk [b]) with
    | isTrue hp => isTrue (congrArg (fun p ↦ listPolyToPolyFun p 0) hp)
    | isFalse hn => isFalse fun hab ↦ hn (congrArg (fun c ↦ ListPoly.mk [c]) hab)

/-! #### Discrete normal form `NormalizedListPoly R` (`paper.tex:1212–1235`) -/

/-- Canonical list normal form for univariate polynomials over a discrete ring: coefficient lists
whose last entry (whenever nonempty) is nonzero (`paper.tex:1215–1220`). -/
def NormalizedListPoly (R : Type u) [Zero R] : Type u :=
  { xs : List R // ∀ h : xs ≠ [], xs.getLast h ≠ 0 }

@[ext]
theorem NormalizedListPoly.ext {R : Type u} [Zero R] {p q : NormalizedListPoly R}
    (h : p.1 = q.1) : p = q :=
  Subtype.ext h

/-- Prepend a coefficient `x : R` to a normalized polynomial list, collapsing `0 :: []` to `[]` to
preserve the nonzero-last-element invariant. -/
def consNormalized {R : Type u} [Zero R] [DecidableEq R] (x : R)
    (p : NormalizedListPoly R) : NormalizedListPoly R :=
  if hp : p.1 = [] then
    if hx : x = 0 then ⟨[], fun h ↦ absurd rfl h⟩
    else ⟨[x], fun _ ↦ hx⟩
  else
    ⟨x :: p.1, fun _ ↦ by
      rw [List.getLast_cons hp]
      exact p.2 hp⟩

/-- Computable normalization `List R → NormalizedListPoly R` stripping all trailing zeroes when `R`
has decidable equality (`paper.tex:1221–1224`). -/
def dropTrailingZeros {R : Type u} [Zero R] [DecidableEq R] : List R → NormalizedListPoly R
  | [] => ⟨[], fun h ↦ absurd rfl h⟩
  | x :: xs => consNormalized x (dropTrailingZeros xs)

theorem dropTrailingZeros_respects {R : Type u} [Zero R] [DecidableEq R] {xs ys : List R}
    (h : ListPolyRel R xs ys) : dropTrailingZeros xs = dropTrailingZeros ys := by
  induction h with
  | dropZero =>
      ext
      simp [dropTrailingZeros, consNormalized]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons_congr x _ ih => exact congrArg (consNormalized x) ih

theorem mk_consNormalized {R : Type u} [Zero R] [DecidableEq R] (x : R)
    (p : NormalizedListPoly R) :
    ListPoly.mk (consNormalized x p).1 = ListPoly.cons x (ListPoly.mk p.1) := by
  by_cases hp : p.1 = []
  · by_cases hx : x = 0
    · simp only [consNormalized, hp, hx, ↓reduceDIte, ListPoly.cons_mk]
      exact ListPoly.dropZero.symm
    · simp [consNormalized, hp, hx]
  · simp [consNormalized, hp]

theorem mk_dropTrailingZeros {R : Type u} [Zero R] [DecidableEq R] :
    ∀ xs : List R, ListPoly.mk (dropTrailingZeros xs).1 = ListPoly.mk xs
  | [] => rfl
  | x :: xs => by
      rw [dropTrailingZeros, mk_consNormalized, mk_dropTrailingZeros xs, ListPoly.cons_mk]

theorem dropTrailingZeros_normalized {R : Type u} [Zero R] [DecidableEq R]
    (p : NormalizedListPoly R) : dropTrailingZeros p.1 = p := by
  rcases p with ⟨xs, hxs⟩
  ext1
  induction xs with
  | nil => rfl
  | cons x ys ih =>
      by_cases hys : ys = []
      · subst hys
        have hx : x ≠ 0 := hxs (List.cons_ne_nil x [])
        simp [dropTrailingZeros, consNormalized, hx]
      · have hys_norm : ∀ h : ys ≠ [], ys.getLast h ≠ 0 := fun h ↦ by
          have hlast := hxs (List.cons_ne_nil x ys)
          rwa [List.getLast_cons h] at hlast
        have ih' : (dropTrailingZeros ys).1 = ys := ih hys_norm
        simp [dropTrailingZeros, consNormalized, ih', hys]

/-- Constructive equivalence `ListPoly R ≃ NormalizedListPoly R` when `R` is discrete
(`[DecidableEq R]`, `paper.tex:1221–1225`). -/
def listPolyEquivNormalizedListPoly (R : Type u) [Zero R] [DecidableEq R] :
    ListPoly R ≃ NormalizedListPoly R where
  toFun := Quotient.lift dropTrailingZeros fun _ _ h ↦ dropTrailingZeros_respects h
  invFun p := ListPoly.mk p.1
  left_inv p := Quotient.inductionOn p fun xs ↦ mk_dropTrailingZeros xs
  right_inv := dropTrailingZeros_normalized

@[simp]
theorem listPolyEquivNormalizedListPoly_mk {R : Type u} [Zero R] [DecidableEq R] (xs : List R) :
    listPolyEquivNormalizedListPoly R (ListPoly.mk xs) = dropTrailingZeros xs := by
  rfl

/-- Computable degree in `WithBot ℕ` of a normalized list polynomial (`⊥` on `[]`). -/
def NormalizedListPoly.degree {R : Type u} [Zero R] (p : NormalizedListPoly R) : WithBot ℕ :=
  match p.1 with
  | [] => ⊥
  | _ :: xs => (xs.length : WithBot ℕ)

/-- Computable natural degree `ℕ` of a normalized list polynomial (`0` on `[]` and constants). -/
def NormalizedListPoly.natDegree {R : Type u} [Zero R] (p : NormalizedListPoly R) : ℕ :=
  p.1.length - 1

/-- Computable leading coefficient of a normalized list polynomial (`0` on `[]`, and guaranteed
nonzero whenever `p.1 ≠ []`). -/
def NormalizedListPoly.leadingCoeff {R : Type u} [Zero R] (p : NormalizedListPoly R) : R :=
  if h : p.1 = [] then 0 else p.1.getLast h

/-- Every nonempty `NormalizedListPoly R` has a nonzero leading coefficient. -/
theorem NormalizedListPoly.leadingCoeff_ne_zero {R : Type u} [Zero R]
    {p : NormalizedListPoly R} (hp : p.1 ≠ []) : p.leadingCoeff ≠ 0 := by
  unfold NormalizedListPoly.leadingCoeff
  split
  · next h => exact absurd h hp
  · next h => exact p.2 h

/-- Normalization equivalence `PolyHIT R ≃ NormalizedListPoly R` for discrete commutative rings `R`
(`paper.tex:1223–1225`). -/
noncomputable def polyHITEquivNormalizedListPoly (R : Type u) [CommRing R] [DecidableEq R] :
    PolyHIT R ≃ NormalizedListPoly R :=
  (listPolyRingEquivPolyHIT R).symm.toEquiv.trans (listPolyEquivNormalizedListPoly R)

end ListPolynomials

/-! ### Section 4.3: Multivariate polynomials `MvPolyHIT n R` and augmentation quotient -/

section MultivariatePolynomials

/-- Direct multivariate polynomial model `⊕HIT (Fin n → ℕ) (λ _ → R)`, carrying
`CommRing (MvPolyHIT n R)` and `Algebra R (MvPolyHIT n R)` without iterating univariate polynomials
or assuming `[DecidableEq R]` (`paper.tex:1253–1262`). -/
abbrev MvPolyHIT (n : ℕ) (R : Type u) [CommRing R] : Type u :=
  OplusHIT (Fin n → ℕ) (fun _ ↦ R)

/-- Multivariate monomial `c X₁^{e 0} ⋯ Xₙ^{e (n - 1)}` in `MvPolyHIT n R`. -/
def MvPolyHIT.monomial {n : ℕ} {R : Type u} [CommRing R] (e : Fin n → ℕ) (c : R) :
    MvPolyHIT n R :=
  OplusHIT.base e c

/-- `i`-th indeterminate `Xᵢ = base (Pi.single i 1) 1` in `MvPolyHIT n R`. -/
def MvPolyHIT.X {n : ℕ} {R : Type u} [CommRing R] (i : Fin n) : MvPolyHIT n R :=
  OplusHIT.base (Pi.single i 1) 1

/-- Constant-polynomial homomorphism `R →+* MvPolyHIT n R`. -/
def MvPolyHIT.C {n : ℕ} {R : Type u} [CommRing R] : R →+* MvPolyHIT n R :=
  algebraMap R (MvPolyHIT n R)

theorem MvPolyHIT.C_apply {n : ℕ} {R : Type u} [CommRing R] (r : R) :
    (MvPolyHIT.C r : MvPolyHIT n R) = OplusHIT.base 0 r := by
  rfl

@[simp]
theorem MvPolyHIT.X_pow {n : ℕ} {R : Type u} [CommRing R] (i : Fin n) (k : ℕ) :
    (MvPolyHIT.X i : MvPolyHIT n R) ^ k = OplusHIT.base (Pi.single i k) 1 := by
  induction k with
  | zero =>
      rw [pow_zero, Pi.single_zero, OplusHIT.one_def]
      rfl
  | succ m ih =>
      rw [pow_succ, ih, MvPolyHIT.X, OplusHIT.base_mul_base, ← Pi.single_add]
      exact congrArg (OplusHIT.base (G := fun _ : Fin n → ℕ ↦ R) (Pi.single i (m + 1)))
        (mul_one (1 : R))

/-- Concrete 3-variable monomial identity `a X₁^4 X₃^3 = base ![4, 0, 3] a` in `MvPolyHIT 3 R`
(`paper.tex:1257–1258`). -/
theorem MvPolyHIT.monomial_three_example {R : Type u} [CommRing R] (a : R) :
    a • ((MvPolyHIT.X 0 : MvPolyHIT 3 R) ^ 4 * MvPolyHIT.X 2 ^ 3) =
      OplusHIT.base ![4, 0, 3] a := by
  rw [MvPolyHIT.X_pow, MvPolyHIT.X_pow, OplusHIT.base_mul_base, OplusHIT.smul_base]
  have hexp : (Pi.single (0 : Fin 3) 4 + Pi.single 2 3 : Fin 3 → ℕ) = ![4, 0, 3] := by
    funext j
    match j with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  rw [hexp]
  exact congrArg (OplusHIT.base (G := fun _ : Fin 3 → ℕ ↦ R) ![4, 0, 3]) (by simp)

theorem MvPolyHIT.prod_base_one {n : ℕ} {R : Type u} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Fin n → ℕ) :
    (∏ j ∈ s, (OplusHIT.base (f j) 1 : MvPolyHIT n R)) = OplusHIT.base (∑ j ∈ s, f j) 1 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [OplusHIT.one_def]
  · intro a t hat ih
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, OplusHIT.base_mul_base]
    exact congrArg (OplusHIT.base (G := fun _ : Fin n → ℕ ↦ R) (f a + ∑ j ∈ t, f j))
      (mul_one (1 : R))

theorem MvPolyHIT.smul_prod_X_pow {n : ℕ} {R : Type u} [CommRing R] (e : Fin n → ℕ) (c : R) :
    c • (∏ i : Fin n, (MvPolyHIT.X i : MvPolyHIT n R) ^ e i) = OplusHIT.base e c := by
  simp only [MvPolyHIT.X_pow]
  rw [MvPolyHIT.prod_base_one, OplusHIT.smul_base]
  have hsum : (∑ i : Fin n, Pi.single i (e i)) = e := by
    funext j
    simp [Pi.single_apply]
  rw [hsum, smul_eq_mul, mul_one]

theorem mvPolynomial_prod_monomial_one {n : ℕ} {R : Type u} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → Fin n →₀ ℕ) :
    (∏ j ∈ s, MvPolynomial.monomial (f j) (1 : R)) = MvPolynomial.monomial (∑ j ∈ s, f j) 1 := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rfl
  · intro a t hat ih
    rw [Finset.prod_insert hat, Finset.sum_insert hat, ih, MvPolynomial.monomial_mul_monomial,
      mul_one]

theorem mvPolynomial_smul_prod_X_pow {n : ℕ} {R : Type u} [CommRing R] (e : Fin n → ℕ) (c : R) :
    c • (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ e i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c := by
  simp only [MvPolynomial.X_pow_eq_monomial]
  rw [mvPolynomial_prod_monomial_one, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine congrArg (fun d ↦ MvPolynomial.monomial d c) ?_
  ext j
  simp [Finsupp.single_apply]

/-- Forward `R`-algebra homomorphism `MvPolyHIT n R →ₐ[R] MvPolynomial (Fin n) R` sending
`base e c` to `monomial (equivFunOnFinite.symm e) c`. -/
noncomputable def mvPolyHITToMvPolynomial (n : ℕ) (R : Type u) [CommRing R] :
    MvPolyHIT n R →ₐ[R] MvPolynomial (Fin n) R :=
  OplusHIT.liftAlgHom
    (fun e : Fin n → ℕ ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e))
    (by
      have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext i; simp
      rw [h0]
      rfl)
    (fun {e₁ e₂} a b ↦ by
      have hadd : Finsupp.equivFunOnFinite.symm (e₁ + e₂) =
          Finsupp.equivFunOnFinite.symm e₁ + Finsupp.equivFunOnFinite.symm e₂ := by
        ext i; simp
      rw [hadd]
      exact MvPolynomial.monomial_mul_monomial.symm)

@[simp]
theorem mvPolyHITToMvPolynomial_base {n : ℕ} {R : Type u} [CommRing R]
    (e : Fin n → ℕ) (c : R) :
    mvPolyHITToMvPolynomial n R (OplusHIT.base e c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c := by
  rw [mvPolyHITToMvPolynomial, OplusHIT.liftAlgHom_base (G := fun _ : Fin n → ℕ ↦ R)]

/-- Canonical `R`-algebra isomorphism `MvPolyHIT n R ≃ₐ[R] MvPolynomial (Fin n) R` without any
`[DecidableEq R]` assumption. -/
noncomputable def mvPolyHITAlgEquivMvPolynomial (n : ℕ) (R : Type u) [CommRing R] :
    MvPolyHIT n R ≃ₐ[R] MvPolynomial (Fin n) R :=
  let φ := mvPolyHITToMvPolynomial n R
  let ψ : MvPolynomial (Fin n) R →ₐ[R] MvPolyHIT n R :=
    MvPolynomial.aeval (MvPolyHIT.X (n := n) (R := R))
  AlgEquiv.ofAlgHom φ ψ
    (MvPolynomial.algHom_ext fun i ↦ by
      dsimp [φ, ψ]
      rw [MvPolynomial.aeval_X, MvPolyHIT.X, mvPolyHITToMvPolynomial_base,
        Finsupp.equivFunOnFinite_symm_single]
      rfl)
    (AlgHom.toRingHom_injective (OplusHIT.ringHom_ext fun e c ↦ by
      dsimp [φ, ψ]
      rw [mvPolyHITToMvPolynomial_base, ← mvPolynomial_smul_prod_X_pow e c, map_smul, map_prod]
      simp only [map_pow, MvPolynomial.aeval_X]
      exact MvPolyHIT.smul_prod_X_pow e c))

@[simp]
theorem mvPolyHITAlgEquivMvPolynomial_base {n : ℕ} {R : Type u} [CommRing R]
    (e : Fin n → ℕ) (c : R) :
    mvPolyHITAlgEquivMvPolynomial n R (OplusHIT.base e c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c :=
  mvPolyHITToMvPolynomial_base e c

@[simp]
theorem mvPolyHITAlgEquivMvPolynomial_X {n : ℕ} {R : Type u} [CommRing R] (i : Fin n) :
    mvPolyHITAlgEquivMvPolynomial n R (MvPolyHIT.X i) = MvPolynomial.X i := by
  rw [MvPolyHIT.X, mvPolyHITAlgEquivMvPolynomial_base, Finsupp.equivFunOnFinite_symm_single]
  rfl

@[simp]
theorem mvPolyHITAlgEquivMvPolynomial_symm_X {n : ℕ} {R : Type u} [CommRing R] (i : Fin n) :
    (mvPolyHITAlgEquivMvPolynomial n R).symm (MvPolynomial.X i) = MvPolyHIT.X i := by
  apply (mvPolyHITAlgEquivMvPolynomial n R).injective
  rw [AlgEquiv.apply_symm_apply, mvPolyHITAlgEquivMvPolynomial_X]

/-! #### Augmentation quotient `R[X₁, …, Xₙ] / (X₁, …, Xₙ) ≃+* R` (`paper.tex:1265–1271`) -/

/-- Structural constant-term homomorphism `MvPolyHIT n R →+* R` sending `base 0 c ↦ c` and every
nonconstant monomial `base e c` (`e ≠ 0`) to `0`. -/
def MvPolyHIT.constantCoeff (n : ℕ) (R : Type u) [CommRing R] : MvPolyHIT n R →+* R :=
  OplusHIT.liftRingHom
    (fun e : Fin n → ℕ ↦ if e = 0 then AddMonoidHom.id R else 0)
    (by simp)
    (fun {e₁ e₂} a b ↦ by
      by_cases h1 : e₁ = 0
      · subst h1
        by_cases h2 : e₂ = 0
        · subst h2; simp
        · simp [h2]
      · have hsum : e₁ + e₂ ≠ 0 := fun h0 ↦ h1 (funext fun i ↦ by
          have hi : e₁ i + e₂ i = 0 := by
            have h := congrFun h0 i
            simp only [Pi.add_apply, Pi.zero_apply] at h
            exact h
          exact Nat.eq_zero_of_add_eq_zero_right hi)
        simp [h1, hsum])

@[simp]
theorem MvPolyHIT.constantCoeff_base {n : ℕ} {R : Type u} [CommRing R]
    (e : Fin n → ℕ) (c : R) :
    MvPolyHIT.constantCoeff n R (OplusHIT.base e c) = if e = 0 then c else 0 := by
  rw [MvPolyHIT.constantCoeff, OplusHIT.liftRingHom_base (G := fun _ : Fin n → ℕ ↦ R)]
  split <;> rfl

@[simp]
theorem MvPolyHIT.constantCoeff_X {n : ℕ} {R : Type u} [CommRing R] (i : Fin n) :
    MvPolyHIT.constantCoeff n R (MvPolyHIT.X i) = 0 := by
  have hne : (Pi.single i (1 : ℕ) : Fin n → ℕ) ≠ 0 := fun h0 ↦ by
    have hi : (Pi.single i (1 : ℕ) : Fin n → ℕ) i = 0 := congrFun h0 i
    simp at hi
  rw [MvPolyHIT.X, MvPolyHIT.constantCoeff_base]
  simp [hne]

/-- Augmentation ideal `(X₁, …, Xₙ)` in `MvPolyHIT n R`. -/
def MvPolyHIT.augmentationIdeal (n : ℕ) (R : Type u) [CommRing R] : Ideal (MvPolyHIT n R) :=
  Ideal.span (Set.range (MvPolyHIT.X (n := n) (R := R)))

theorem MvPolyHIT.base_mem_augmentationIdeal_of_ne_zero {n : ℕ} {R : Type u} [CommRing R]
    {e : Fin n → ℕ} (he : e ≠ 0) (c : R) :
    OplusHIT.base e c ∈ MvPolyHIT.augmentationIdeal n R := by
  have hex : ∃ i : Fin n, e i ≠ 0 := by
    by_contra hnot
    exact he (funext fun i ↦ Classical.not_not.mp fun hi ↦ hnot ⟨i, hi⟩)
  rcases hex with ⟨i, hi⟩
  let e' : Fin n → ℕ := e - Pi.single i 1
  have hsplit : Pi.single i 1 + e' = e := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [e', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [e', hj]
  have hfac : (OplusHIT.base e c : MvPolyHIT n R) = MvPolyHIT.X i * OplusHIT.base e' c := by
    rw [MvPolyHIT.X, OplusHIT.base_mul_base, hsplit]
    exact congrArg (OplusHIT.base (G := fun _ : Fin n → ℕ ↦ R) e) (one_mul c).symm
  rw [hfac]
  exact (MvPolyHIT.augmentationIdeal n R).mul_mem_right _
    (Ideal.subset_span ⟨i, rfl⟩)

/-- Direct proof via `OplusHIT.indProp` structural induction that every `u : MvPolyHIT n R` agrees
modulo `(X₁, …, Xₙ)` with its constant term `base 0 (constantCoeff u)` (`paper.tex:1265–1271`). -/
theorem MvPolyHIT.mk_augmentationIdeal_eq_constantCoeff {n : ℕ} {R : Type u} [CommRing R]
    (u : MvPolyHIT n R) :
    Ideal.Quotient.mk (MvPolyHIT.augmentationIdeal n R)
        (OplusHIT.base 0 (MvPolyHIT.constantCoeff n R u)) =
      Ideal.Quotient.mk (MvPolyHIT.augmentationIdeal n R) u := by
  induction u using OplusHIT.indProp with
  | h0 => simp
  | hbase e c =>
      rw [MvPolyHIT.constantCoeff_base]
      by_cases he : e = 0
      · subst he; simp
      · simp only [he, ↓reduceIte, OplusHIT.base_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr
          (MvPolyHIT.base_mem_augmentationIdeal_of_ne_zero he c)).symm
  | hadd x y ihx ihy =>
      have hbase_add :
          (OplusHIT.base 0 (MvPolyHIT.constantCoeff n R x + MvPolyHIT.constantCoeff n R y) :
            MvPolyHIT n R) =
          OplusHIT.base 0 (MvPolyHIT.constantCoeff n R x) +
            OplusHIT.base 0 (MvPolyHIT.constantCoeff n R y) :=
        (OplusHIT.base_add (I := Fin n → ℕ) (G := fun _ ↦ R) 0 _ _).symm
      rw [map_add, hbase_add, map_add, map_add, ihx, ihy]

/-- Augmentation quotient ring isomorphism `MvPolyHIT n R ⧸ (X₁, …, Xₙ) ≃+* R` proved directly by
`OplusHIT.indProp` structural induction without iterating univariate polynomials or assuming
`[DecidableEq R]` (`paper.tex:1265–1271`). -/
def mvPolyHITAugmentationQuotientRingEquiv (n : ℕ) (R : Type u) [CommRing R] :
    (MvPolyHIT n R ⧸ Ideal.span (Set.range (MvPolyHIT.X (n := n) (R := R)))) ≃+* R :=
  let I := Ideal.span (Set.range (MvPolyHIT.X (n := n) (R := R)))
  let hker : ∀ u ∈ I, MvPolyHIT.constantCoeff n R u = 0 := fun u hu ↦ by
    refine Submodule.span_induction (p := fun x _ ↦ MvPolyHIT.constantCoeff n R x = 0) ?_ ?_ ?_
      ?_ hu
    · rintro _ ⟨i, rfl⟩
      exact MvPolyHIT.constantCoeff_X i
    · exact map_zero _
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift I (MvPolyHIT.constantCoeff n R) hker)
    ((Ideal.Quotient.mk I).comp MvPolyHIT.C)
    (RingHom.ext fun r ↦ (MvPolyHIT.constantCoeff_base 0 r).trans (by simp))
    (RingHom.ext fun q ↦
      Quotient.inductionOn q fun u ↦ MvPolyHIT.mk_augmentationIdeal_eq_constantCoeff u)

@[simp]
theorem mvPolyHITAugmentationQuotientRingEquiv_mk {n : ℕ} {R : Type u} [CommRing R]
    (u : MvPolyHIT n R) :
    mvPolyHITAugmentationQuotientRingEquiv n R
        (Ideal.Quotient.mk (Ideal.span (Set.range (MvPolyHIT.X (n := n) (R := R)))) u) =
      MvPolyHIT.constantCoeff n R u := by
  rfl

/-- Canonical ring isomorphism between the augmentation quotients of `MvPolyHIT n R` and
`MvPolynomial (Fin n) R`. -/
noncomputable def mvPolyHITAugmentationQuotientEquivMvPolynomial (n : ℕ) (R : Type u)
    [CommRing R] :
    (MvPolyHIT n R ⧸ Ideal.span (Set.range (MvPolyHIT.X (n := n) (R := R)))) ≃+*
      (MvPolynomial (Fin n) R ⧸
        Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin n)))) :=
  let e := mvPolyHITAlgEquivMvPolynomial n R
  let I₁ := Ideal.span (Set.range (MvPolyHIT.X (n := n) (R := R)))
  let I₂ := Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin n)))
  let h₁ : ∀ u ∈ I₁, ((Ideal.Quotient.mk I₂).comp e.toRingHom) u = 0 := fun u hu ↦ by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    refine Submodule.span_induction (p := fun x _ ↦ e x ∈ I₂) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      rw [mvPolyHITAlgEquivMvPolynomial_X]
      exact Ideal.subset_span ⟨i, rfl⟩
    · rw [map_zero]; exact I₂.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact I₂.add_mem hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact I₂.mul_mem_left (e a) hx
  let h₂ : ∀ p ∈ I₂, ((Ideal.Quotient.mk I₁).comp e.symm.toRingHom) p = 0 := fun p hp ↦ by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    refine Submodule.span_induction (p := fun x _ ↦ e.symm x ∈ I₁) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩
      rw [mvPolyHITAlgEquivMvPolynomial_symm_X]
      exact Ideal.subset_span ⟨i, rfl⟩
    · rw [map_zero]; exact I₁.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact I₁.add_mem hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact I₁.mul_mem_left (e.symm a) hx
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp e.toRingHom) h₁)
    (Ideal.Quotient.lift I₂ ((Ideal.Quotient.mk I₁).comp e.symm.toRingHom) h₂)
    (RingHom.ext fun q ↦ Quotient.inductionOn q fun p ↦
      congrArg (Ideal.Quotient.mk I₂) (e.apply_symm_apply p))
    (RingHom.ext fun q ↦ Quotient.inductionOn q fun u ↦
      congrArg (Ideal.Quotient.mk I₁) (e.symm_apply_apply u))

/-- Augmentation quotient ring isomorphism `MvPolynomial (Fin n) R ⧸ (X₁, …, Xₙ) ≃+* R`
(`paper.tex:1265–1271`). -/
noncomputable def mvPolynomialAugmentationQuotientRingEquiv (n : ℕ) (R : Type u) [CommRing R] :
    (MvPolynomial (Fin n) R ⧸
      Ideal.span (Set.range (MvPolynomial.X (R := R) (σ := Fin n)))) ≃+* R :=
  (mvPolyHITAugmentationQuotientEquivMvPolynomial n R).symm.trans
    (mvPolyHITAugmentationQuotientRingEquiv n R)

end MultivariatePolynomials

end Papers.arxiv_2212_04182
