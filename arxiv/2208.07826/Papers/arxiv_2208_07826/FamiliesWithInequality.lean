module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "Sets completely separated
   by functions in Bishop Set Theory", arXiv:2208.07826, https://arxiv.org/abs/2208.07826.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07826.SetsWithInequality

/-!
# Families of Sets with an Inequality, Sigma-Sets, and Pi-Sets

This module formalizes dependent operations and set-indexed families of sets with an inequality
from Section 2 of Iosif Petrakis, *Sets completely separated by functions
in Bishop Set Theory* (`arXiv:2208.07826`): `\mathcal{D}\mathcal{O}(I, \lambda_0)`, families of
sets with an inequality `\Lambda = (\lambda_0, \lambda_1)`, their Sigma-set `\sum_I \Lambda`,
Pi-set `\prod_I \Lambda`,
coproduct, and projections, and the conditions making `\sum_I \Lambda`
an apartness, discrete, or tight set with inequality, together with the
sharpness witness for discreteness of the index set in `README.md#formalization-notes`.

## Main declarations

- `DepOp`, `depOpIneqSet`: dependent assignment routines `\mathcal{D}\mathcal{O}(I, \lambda_0)`,
  reusing `Topology.BishopSet.depOpSet`.
- `diagSet`, `IneqFamily`, `IneqFamily.const`, `IneqFamily.two`: families of sets with an
  inequality over `I`, reusing `Topology.BishopSet.diagonal`.
- `IneqFamily.sigma`, `IneqFamily.coprod`, `IneqFamily.pr₁`, `IneqFamily.pr₂`, `IneqFamily.pi`,
  `IneqSet.pow`: Sigma-set, coproduct, projections, and Pi-set.
- `IneqFamily.sigma_isApartness`, `IneqFamily.sigma_isDiscrete`, `IneqFamily.sigma_isTight`:
  properties of `\sum_I \Lambda`.
- `IneqFamily.not_isDiscrete_sigma_of_nonDiscrete_index`,
  `IneqFamily.exists_not_isDiscrete_sigma_of_fiber_isDiscrete`: counterexamples showing
  `I.IsDiscrete` is necessary in the second claim of .

## Source correspondence

-  (`main.tex:1262-1274`): `DepOp`, `depOpIneqSet`.
-  (`main.tex:1295-1351`): `diagSet`, `IneqFamily`,
  `IneqFamily.const`, `IneqFamily.two`, `IneqFamily.fiber_univEq_of_rel`.
-  (`main.tex:1357-1427`): `IneqFamily.sigma`, `IneqFamily.coprod`,
  `IneqFamily.pr₁`, `IneqFamily.pr₂`, `IneqFamily.pi`, `IneqSet.pow`,
  `IneqFamily.sigma_mk_rel_of_mem_pi`.
-  (`main.tex:1448-1522`): `IneqFamily.sigma_isApartness`,
  `IneqFamily.sigma_isDiscrete`, `IneqFamily.sigma_isTight`.

## Formalization Notes

- Proposition 2.7 (, `main.tex:1459-1461`): the second claim states that
  `\sum_I \Lambda` is discrete whenever every fiber `\overline{\lambda}_0(i)` is discrete,
  omitting the hypothesis that `\mathbf{I}` is discrete (which is invoked at `main.tex:1497`).
  Refuted by `IneqFamily.not_isDiscrete_sigma_of_nonDiscrete_index` (and existentially by
  `IneqFamily.exists_not_isDiscrete_sigma_of_fiber_isDiscrete`) and repaired in
  `IneqFamily.sigma_isDiscrete` by requiring `hI : I.IsDiscrete`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07826

open PaperLib.Topology

universe u v w

/-! ### 1. Dependent assignment routines -/

/-- Dependent assignment routines `\mathcal{D}\mathcal{O}(I, \lambda_0)` over `I` and `F`,
reusing `Topology.BishopSet.depOpSet`. -/
abbrev DepOp (I : BishopSet.{u}) (F : I → BishopSet.{v}) : Type (max u v) :=
  BishopSet.depOpSet F

/-- The set with an inequality `\mathcal{D}\mathcal{O}(I, \lambda_0)`. -/
abbrev depOpIneqSet (I : BishopSet.{u}) (F : I → IneqSet.{v}) : IneqSet.{max u v} where
  toBishopSet := BishopSet.depOpSet (fun i ↦ (F i).toBishopSet)
  neRel := {p | ∃ i : I, (F i).ne (p.1 i) (p.2 i)}
  irrefl' _ _ heq hne := by
    rcases hne with ⟨i, hi⟩
    exact (F i).irrefl (heq i) hi

@[simp]
lemma depOpIneqSet_ne (I : BishopSet.{u}) (F : I → IneqSet.{v})
    (Θ Θ' : DepOp I (fun i ↦ (F i).toBishopSet)) :
    (depOpIneqSet I F).ne Θ Θ' ↔ ∃ i : I, (F i).ne (Θ i) (Θ' i) := Iff.rfl

/-! ### 2. Families of sets with an inequality -/

/-- The diagonal Bishop set `D(I) = {(i, j) ∈ I × I | i =_I j}` of `I`,
reusing `Topology.BishopSet.diagonal`. -/
abbrev diagSet (I : BishopSet.{u}) : BishopSet.{u} := BishopSet.diagonal I

lemma diagSet_mem_iff (I : BishopSet.{u}) (p : I × I) :
    (p.1 ≈ p.2) ↔ ∃ d : diagSet I, d.1 = p :=
  ⟨fun h ↦ ⟨⟨p, h⟩, rfl⟩, fun ⟨d, hd⟩ ↦ hd ▸ d.2⟩

/-- A family of sets with an inequality `\Lambda = (\lambda_0, \lambda_1)` indexed by
`\mathbf{I}`. -/
@[ext]
structure IneqFamily (I : IneqSet.{u}) : Type (max u (v + 1)) where
  /-- Fiber assignment `\lambda_0 : I \rightsquigarrow \mathbb{V}_0^{\neq}`. -/
  fiber : I → IneqSet.{v}
  /-- Transport maps `\lambda_{ij} ∈ \mathbb{F}^{\neq}(\lambda_0(i), \lambda_0(j))` for `i ≈ j`. -/
  map : ∀ ⦃i j : I⦄, i ≈ j → StrongExtFun (fiber i) (fiber j)
  /-- Condition `(a)`: `\lambda_{ii} = \mathrm{id}_{\lambda_0(i)}`. -/
  map_refl' : ∀ (i : I) (h : i ≈ i) (x : fiber i), map h x ≈ x
  /-- Condition `(b)`: `\lambda_{jk} ∘ \lambda_{ij} = \lambda_{ik}` for `i ≈ j ≈ k`. -/
  map_trans' : ∀ ⦃i j k : I⦄ (hij : i ≈ j) (hjk : j ≈ k) (hik : i ≈ k) (x : fiber i),
    map hjk (map hij x) ≈ map hik x

namespace IneqFamily

section Basic

variable {I : IneqSet.{u}} (Λ : IneqFamily.{u, v} I)

lemma map_refl (i : I) (h : i ≈ i) (x : Λ.fiber i) : Λ.map h x ≈ x :=
  Λ.map_refl' i h x

lemma map_trans {i j k : I} (hij : i ≈ j) (hjk : j ≈ k) (hik : i ≈ k) (x : Λ.fiber i) :
    Λ.map hjk (Λ.map hij x) ≈ Λ.map hik x :=
  Λ.map_trans' hij hjk hik x

lemma map_symm_cancel {i j : I} (h : i ≈ j) (x : Λ.fiber i) :
    Λ.map (Setoid.symm h) (Λ.map h x) ≈ x :=
  Setoid.trans (Λ.map_trans h (Setoid.symm h) (Setoid.refl i) x) (Λ.map_refl i _ x)

lemma map_proof_irrel {i j : I} (h₁ h₂ : i ≈ j) (x : Λ.fiber i) :
    Λ.map h₁ x ≈ Λ.map h₂ x :=
  Setoid.refl (Λ.map h₁ x)

/-- When `i =_I j`, `(\lambda_{ij}, \lambda_{ji})` witnesses
`\lambda_0(i) =_{\mathbb{V}_0^{\neq}} \lambda_0(j)` (`main.tex:1351`). -/
lemma fiber_univEq_of_rel {i j : I} (h : i ≈ j) :
    (Λ.fiber i).UnivEq (Λ.fiber j) :=
  ⟨Λ.map h, Λ.map (Setoid.symm h),
    fun x ↦ Λ.map_symm_cancel h x,
    fun y ↦ Λ.map_symm_cancel (Setoid.symm h) y⟩

end Basic

/-- The constant `\mathbf{I}`-family `\mathbf{C}^X`. -/
def const (I : IneqSet.{u}) (X : IneqSet.{v}) : IneqFamily.{u, v} I where
  fiber _ := X
  map _ _ _ := StrongExtFun.id X
  map_refl' _ _ x := Setoid.refl x
  map_trans' _ _ _ _ _ _ x := Setoid.refl x

@[simp]
lemma const_fiber (I : IneqSet.{u}) (X : IneqSet.{v}) (i : I) :
    (const I X).fiber i = X := rfl

lemma const_map (I : IneqSet.{u}) (X : IneqSet.{v}) {i j : I} (h : i ≈ j) (x : X) :
    (const I X).map h x = x := rfl

/-- The `\mathbf{2}`-family `\Lambda^{\mathbb{2}}(\mathbf{X}, \mathbf{Y})`. -/
def two (X Y : IneqSet.{u}) : IneqFamily.{0, u} IneqSet.bool2 where
  fiber b := if b.1 = 0 then X else Y
  map {_i _j} h :=
    { toBishopFun :=
        { toFun := fun x ↦ cast (by have h1 : _i.1 = _j.1 := h; simp [h1]) x
          map_rel' := fun a b hab ↦ by
            have h1 : _i.1 = _j.1 := h
            cases Subtype.ext h1
            exact hab }
      strongExt' := fun a b hab ↦ by
        have h1 : _i.1 = _j.1 := h
        cases Subtype.ext h1
        exact hab }
  map_refl' _ _ x := Setoid.refl x
  map_trans' _ _ _ hij hjk _ x := by
    have h1 : _ = _ := hij
    have h2 : _ = _ := hjk
    cases Subtype.ext h1
    cases Subtype.ext h2
    exact Setoid.refl x

@[simp]
lemma two_fiber_zero (X Y : IneqSet.{u}) :
    (two X Y).fiber ⟨0, Or.inl rfl⟩ = X := rfl

@[simp]
lemma two_fiber_one (X Y : IneqSet.{u}) :
    (two X Y).fiber ⟨1, Or.inr rfl⟩ = Y := rfl

/-! ### 3. Sigma-set and Pi-set -/

section SigmaAndPi

variable {I : IneqSet.{u}} (Λ : IneqFamily.{u, v} I)

/-- Canonical equality on `\sum_{i \in I} \lambda_0(i)`:
`(i, x) =_\Sigma (j, y) ↔ i =_I j ∧ \lambda_{ij}(x) =_{\lambda_0(j)} y`. -/
def sigmaSetoid : Setoid ((i : I) × Λ.fiber i) where
  r p q := ∃ h : p.1 ≈ q.1, Λ.map h p.2 ≈ q.2
  iseqv :=
    ⟨fun p ↦ ⟨Setoid.refl p.1, Λ.map_refl p.1 _ p.2⟩,
     fun {p _q} ⟨h, hxy⟩ ↦ ⟨Setoid.symm h,
       Setoid.trans ((Λ.map (Setoid.symm h)).map_rel (Setoid.symm hxy)) (Λ.map_symm_cancel h p.2)⟩,
     fun {p _q _r} ⟨hpq, hxy⟩ ⟨hqr, hyz⟩ ↦ ⟨Setoid.trans hpq hqr,
       Setoid.trans (Setoid.symm (Λ.map_trans hpq hqr (Setoid.trans hpq hqr) p.2))
         (Setoid.trans ((Λ.map hqr).map_rel hxy) hyz)⟩⟩

/-- The Sigma-set `\sum_I \Lambda`. -/
abbrev sigma : IneqSet.{max u v} where
  toBishopSet := ⟨(i : I) × Λ.fiber i, sigmaSetoid Λ⟩
  neRel := {pq | I.ne pq.1.1 pq.2.1 ∨
    ∃ h : pq.1.1 ≈ pq.2.1, (Λ.fiber pq.2.1).ne (Λ.map h pq.1.2) pq.2.2}
  irrefl' p q hpq hne := by
    rcases hpq with ⟨h1, h2⟩
    rcases hne with hi | ⟨_, h2'⟩
    · exact I.irrefl h1 hi
    · exact (Λ.fiber q.1).irrefl h2 h2'

@[simp]
lemma sigma_rel (p q : (i : I) × Λ.fiber i) :
    (Λ.sigma.toBishopSet.setoid.r p q) ↔ ∃ h : p.1 ≈ q.1, Λ.map h p.2 ≈ q.2 := Iff.rfl

@[simp]
lemma sigma_ne (p q : (i : I) × Λ.fiber i) :
    Λ.sigma.ne p q ↔ I.ne p.1 q.1 ∨ ∃ h : p.1 ≈ q.1, (Λ.fiber q.1).ne (Λ.map h p.2) q.2 :=
  Iff.rfl

/-- Coproduct `X + Y := \sum_{i \in \mathbf{2}} \Lambda^{\mathbb{2}}(\mathbf{X}, \mathbf{Y})`. -/
abbrev coprod (X Y : IneqSet.{u}) : IneqSet.{u} := (two X Y).sigma

/-- The first projection `\mathrm{pr}_1^\Lambda : \sum_I \Lambda → I` is strongly
extensional (`main.tex:1380-1381, 1427`). -/
def pr₁ : StrongExtFun Λ.sigma I where
  toBishopFun :=
    { toFun := fun p ↦ p.1
      map_rel' := fun _ _ h ↦ h.1 }
  strongExt' _ _ h := Or.inl h

@[simp]
lemma pr₁_apply (p : (i : I) × Λ.fiber i) : Λ.pr₁ p = p.1 := rfl

/-- The second projection `\mathrm{pr}_2^\Lambda` on `\sum_I \Lambda` (`main.tex:1387-1388`). -/
def pr₂ (p : (i : I) × Λ.fiber i) : Λ.fiber p.1 := p.2

@[simp]
lemma pr₂_apply (p : (i : I) × Λ.fiber i) : Λ.pr₂ p = p.2 := rfl

/-- The Pi-set `\prod_I \Lambda`. -/
abbrev pi : IneqSet.{max u v} :=
  IneqSet.sub (depOpIneqSet I.toBishopSet Λ.fiber)
    (Subtype.val :
      {Θ : DepOp I.toBishopSet (fun i ↦ (Λ.fiber i).toBishopSet) //
        ∀ ⦃i j : I⦄ (h : i ≈ j), Θ j ≈ Λ.map h (Θ i)} →
      DepOp I.toBishopSet (fun i ↦ (Λ.fiber i).toBishopSet))

lemma pi_rel (Θ Θ' : Λ.pi) :
    Λ.pi.toBishopSet.setoid.r Θ Θ' ↔ ∀ i : I, Θ.1 i ≈ Θ'.1 i := Iff.rfl

lemma pi_ne (Θ Θ' : Λ.pi) :
    Λ.pi.ne Θ Θ' ↔ ∃ i : I, (Λ.fiber i).ne (Θ.1 i) (Θ'.1 i) := Iff.rfl

/-- If `\Theta ∈ \prod_I \Lambda` and `i =_I j`, then `(i, \Theta_i) =_\Sigma (j, \Theta_j)`
(`main.tex:1423-1424`). -/
lemma sigma_mk_rel_of_mem_pi (Θ : Λ.pi) {i j : I} (h : i ≈ j) :
    Λ.sigma.toBishopSet.setoid.r ⟨i, Θ.1 i⟩ ⟨j, Θ.1 j⟩ :=
  ⟨h, Setoid.symm (Θ.2 h)⟩

end SigmaAndPi

/-! ### 4. Proposition  and discreteness sharpness witness -/

section PropSigmaset1

variable {I : IneqSet.{u}} (Λ : IneqFamily.{u, v} I)

private lemma sigma_isSymmetric (hI : I.IsDiscrete) (hf : ∀ i : I, (Λ.fiber i).IsApartness) :
    Λ.sigma.IsSymmetric := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hne
  rcases hne with hij | ⟨hij, hxy⟩
  · exact Or.inl (hI.isSymmetric hij)
  · refine Or.inr ⟨Setoid.symm hij, ?_⟩
    have hext := (hf j).isExtensional
    have hyx' : (Λ.fiber j).ne (Λ.map hij x) (Λ.map hij (Λ.map (Setoid.symm hij) y)) :=
      hext (Setoid.refl _) (Setoid.symm (Λ.map_symm_cancel (Setoid.symm hij) y)) hxy
    exact (hf i).1 ((Λ.map hij).strongExt hyx')

/-- Proposition  (part 1): if `\mathbf{I}` is discrete and each
`\neq_{\lambda_0(i)}` is an apartness relation, then `\neq_{\sum_I \Lambda}` is an apartness
relation. -/
theorem sigma_isApartness (hI : I.IsDiscrete) (hf : ∀ i : I, (Λ.fiber i).IsApartness) :
    Λ.sigma.IsApartness := by
  have hsym := sigma_isSymmetric Λ hI hf
  refine ⟨hsym, ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ hne ⟨k, z⟩
  rcases hne with hij | ⟨hij, hxy⟩
  · rcases hI.isCotransitive hij k with hki | hkj
    · exact Or.inl (Or.inl hki)
    · exact Or.inr (Or.inl hkj)
  · rcases hI k i with hki | hki
    · have hkj : k ≈ j := Setoid.trans hki hij
      have hik : i ≈ k := Setoid.symm hki
      have hjk : j ≈ k := Setoid.symm hkj
      have h1 : Λ.map hkj (Λ.map hik x) ≈ Λ.map hij x := Λ.map_trans hik hkj hij x
      have h2 : Λ.map hkj (Λ.map hjk y) ≈ y := Λ.map_symm_cancel hjk y
      have hxy' : (Λ.fiber j).ne (Λ.map hkj (Λ.map hik x)) (Λ.map hkj (Λ.map hjk y)) :=
        (hf j).isExtensional (Setoid.symm h1) (Setoid.symm h2) hxy
      have hk : (Λ.fiber k).ne (Λ.map hik x) (Λ.map hjk y) :=
        (Λ.map hkj).strongExt hxy'
      rcases (hf k).2 hk z with hzx | hzy
      · exact Or.inl (hsym (Or.inr ⟨hik, (hf k).1 hzx⟩))
      · exact Or.inr (hsym (Or.inr ⟨hjk, (hf k).1 hzy⟩))
    · exact Or.inl (Or.inl hki)

/-- Proposition  (part 2, repaired): if `\mathbf{I}` is discrete and
every fiber `\overline{\lambda}_0(i)` is discrete, then `\sum_I \Lambda` is discrete. -/
theorem sigma_isDiscrete (hI : I.IsDiscrete) (hf : ∀ i : I, (Λ.fiber i).IsDiscrete) :
    Λ.sigma.IsDiscrete := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  rcases hI i j with hij | hij
  · rcases hf j (Λ.map hij x) y with hxy | hxy
    · exact Or.inl ⟨hij, hxy⟩
    · exact Or.inr (Or.inr ⟨hij, hxy⟩)
  · exact Or.inr (Or.inl hij)

/-- Proposition  (part 3): if `\neq_I` is tight and `\neq_{\lambda_0(i)}`
is tight for every `i ∈ I`, then `\neq_{\sum_I \Lambda}` is tight. -/
theorem sigma_isTight (hI : I.IsTight) (hf : ∀ i : I, (Λ.fiber i).IsTight) :
    Λ.sigma.IsTight := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hne
  rw [sigma_ne, not_or] at hne
  have hij : i ≈ j := hI hne.1
  have hxy : Λ.map hij x ≈ y := hf j fun hne2 ↦ hne.2 ⟨hij, hne2⟩
  exact ⟨hij, hxy⟩

end PropSigmaset1

/-- Errata counterexample for  (part 2): over the non-discrete index set
`boolEmptyIneqSet` (whose inequality is empty), the constant family with discrete fiber
`IneqSet.bool2` has every fiber discrete, yet `\sum_I \Lambda` fails to be discrete. -/
theorem not_isDiscrete_sigma_of_nonDiscrete_index :
    ¬ (IneqFamily.const boolEmptyIneqSet IneqSet.bool2).sigma.IsDiscrete := by
  intro h
  let x₀ : IneqSet.bool2 := ⟨0, Or.inl rfl⟩
  rcases h ⟨true, x₀⟩ ⟨false, x₀⟩ with heq | hne
  · exact Bool.noConfusion heq.1
  · rcases hne with hne | ⟨hfalse, _⟩
    · exact hne
    · exact Bool.noConfusion hfalse

/-- Explicit existential counterexample to the unqualified second claim of Proposition
: there exist an `IneqSet` `I` and an `IneqFamily` `Λ` over `I` such that
every fiber `Λ.fiber i` is discrete, yet `Λ.sigma` is not discrete. -/
theorem exists_not_isDiscrete_sigma_of_fiber_isDiscrete :
    ∃ (I : IneqSet.{0}) (Λ : IneqFamily.{0, 0} I),
      (∀ i : I, (Λ.fiber i).IsDiscrete) ∧ ¬ Λ.sigma.IsDiscrete :=
  ⟨boolEmptyIneqSet, IneqFamily.const boolEmptyIneqSet IneqSet.bool2,
    fun _ ↦ IneqSet.isDiscrete_bool2, not_isDiscrete_sigma_of_nonDiscrete_index⟩

/-! ### 5. Non-constant intended-domain family witness -/

/-- A non-constant `IneqFamily` indexed by `IneqSet.nat` with fibers `Fin (n + 1) ⊆ ℕ`. -/
def natFinIneqFamily : IneqFamily.{0, 0} IneqSet.nat where
  fiber (n : ℕ) := IneqSet.sub IneqSet.nat (Fin.val : Fin (n + 1) → ℕ)
  map {_i _j} h :=
    { toBishopFun :=
        { toFun := fun x ↦ cast (by rw [show _i = _j from h]) x
          map_rel' := fun a b hab ↦ by
            cases show _i = _j from h
            exact hab }
      strongExt' := fun a b hab ↦ by
        cases show _i = _j from h
        exact hab }
  map_refl' _ _ _ := rfl
  map_trans' _ _ _ hij hjk _ _ := by
    cases show _ = _ from hij
    cases show _ = _ from hjk
    rfl

/-- Concrete witness of  (part 2, repaired): the Sigma-set of
`natFinIneqFamily` over `ℕ` is discrete. -/
theorem natFinIneqFamily_sigma_isDiscrete : natFinIneqFamily.sigma.IsDiscrete := by
  refine natFinIneqFamily.sigma_isDiscrete IneqSet.isDiscrete_nat fun (n : ℕ) (a b : Fin (n +
    1)) ↦ ?_
  change a.1 = b.1 ∨ a.1 ≠ b.1
  exact eq_or_ne a.1 b.1

/-- Concrete witness of  (part 1): the Sigma-set of `natFinIneqFamily`
carries an apartness relation. -/
theorem natFinIneqFamily_sigma_isApartness : natFinIneqFamily.sigma.IsApartness :=
  natFinIneqFamily_sigma_isDiscrete.isApartness

/-- Concrete witness of  (part 3): the Sigma-set of `natFinIneqFamily`
is tight. -/
theorem natFinIneqFamily_sigma_isTight : natFinIneqFamily.sigma.IsTight :=
  natFinIneqFamily_sigma_isDiscrete.isTight

end IneqFamily

/-- The exponential `\mathbf{X}^{\mathbf{I}}`. -/
abbrev IneqSet.pow (X : IneqSet.{u}) (I : IneqSet.{v}) : IneqSet.{max u v} :=
  (IneqFamily.const I X).pi

end Papers.arxiv_2208_07826
