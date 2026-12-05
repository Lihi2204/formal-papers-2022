module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.ExelPardoAlgebra
import all Papers.arxiv_2202_06906.ExelPardoAlgebra
public import Mathlib.Data.Finsupp.Basic

/-!
# Section 2.3: Infinite-Path Representation and the Unital Case

This module formalizes the infinite-path representation and Subsection 2.3 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v1`):

* Infinite-path representation of $\mathrm{EP}_R(G, \Lambda)$ on $\Lambda^\infty \to_0 R$ via
  adjointable endomorphisms (`AdjointableEnd`, `ExelPardoAlgebra.infinitePathRep`), establishing
  non-degeneracy of the generators $r s_\mu \neq 0$ and $r u_{v, g} \neq 0$ for $r \neq 0$.
* Subsection 2.3 (`main.tex:232-257`):
  - Lemma 2.8 (`ExelPardoAlgebra.isUnital_iff_finite_vertices`, `main.tex:236-242`):
    $\mathrm{EP}_R(G, \Lambda)$ is a unital algebra if and only if $\Lambda^0$ is finite.
  - Proposition 2.9 (`IsUnitalExelPardoFamily`, `ExelPardoAlgebra.unitalU`,
    `ExelPardoAlgebra.isUnitalExelPardoFamily`, `ExelPardoAlgebra.liftUnital`,
    `main.tex:246-257`, ): Unital presentation of $\mathrm{EP}_R(G, \Lambda)$
    when $\Lambda^0$ is finite.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Infinite-path helpers and adjointable endomorphisms on $X \to_0 R$ -/

namespace KGraph.InfinitePath

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ] {Γ : KGraph k Λ}

/-- Prepending a vertex $v \in \Lambda^0$ with $v = r(x)$ to $x \in \Lambda^\infty$ yields $x$. -/
theorem prepend_vertex {v : Λ} (hv : Γ.d v = 0) (x : Γ.InfinitePath) (h : Γ.s v = x.r) :
    x.prepend v h = x := by
  ext n
  have h1 := x.prepend_seg_zero_add v h n
  rw [hv, zero_add] at h1
  rw [h1]
  have hr : v = Γ.r (x.seg 0 n) := by
    rw [x.r_seg_zero, ← h, Γ.s_of_d_eq_zero hv]
  rw [hr, Γ.r_comp_self]

/-- Associativity of prepending finite paths to an infinite path:
$\mu(\nu x) = (\mu\nu)x$ when $s(\mu) = r(\nu)$ and $s(\nu) = r(x)$. -/
theorem prepend_prepend (μ ν : Λ) (x : Γ.InfinitePath)
    (hμν : Γ.s μ = Γ.r ν) (hνx : Γ.s ν = x.r) :
    (x.prepend ν hνx).prepend μ (by rw [x.r_prepend ν hνx, hμν]) =
      x.prepend (Γ.comp μ ν) (by rw [Γ.s_comp hμν, hνx]) := by
  ext n
  have hle : n ≤ Γ.d μ + (Γ.d ν + n) := by
    intro i
    change n i ≤ Γ.d μ i + (Γ.d ν i + n i)
    omega
  have hbig : ((x.prepend ν hνx).prepend μ (by rw [x.r_prepend ν hνx, hμν])).seg 0
      (Γ.d μ + (Γ.d ν + n)) =
      (x.prepend (Γ.comp μ ν) (by rw [Γ.s_comp hμν, hνx])).seg 0
        (Γ.d μ + (Γ.d ν + n)) := by
    rw [prepend_seg_zero_add, prepend_seg_zero_add]
    have hd : Γ.d μ + (Γ.d ν + n) = Γ.d (Γ.comp μ ν) + n := by
      rw [Γ.d_comp hμν, add_assoc]
    rw [hd, prepend_seg_zero_add, Γ.comp_assoc hμν (by rw [hνx, x.r_seg_zero])]
  have h1 := ((x.prepend ν hνx).prepend μ
    (by rw [x.r_prepend ν hνx, hμν])).prefixOf_seg_zero hle
  have h2 := (x.prepend (Γ.comp μ ν)
    (by rw [Γ.s_comp hμν, hνx])).prefixOf_seg_zero hle
  rw [← h1, ← h2, hbig]

end KGraph.InfinitePath

/-- The $*$-algebra of adjointable $R$-linear endomorphisms of the free $R$-module $X \to_0 R$
with respect to the canonical sesquilinear form $\langle e_x, e_y \rangle = \delta_{x, y}$. -/
structure AdjointableEnd (R : Type w) [CommRing R] [StarRing R] (X : Type u) where
  /-- Forward linear operator on $X \to_0 R$. -/
  toLin : (X →₀ R) →ₗ[R] (X →₀ R)
  /-- Adjoint linear operator on $X \to_0 R$. -/
  adjLin : (X →₀ R) →ₗ[R] (X →₀ R)
  /-- Matrix-entry adjointness $\langle e_x, T e_y \rangle = \langle T^* e_x, e_y \rangle^*$. -/
  adj_eq : ∀ x y : X,
    (toLin (Finsupp.single y 1)) x = star ((adjLin (Finsupp.single x 1)) y)

namespace AdjointableEnd

variable {R : Type w} [CommRing R] [StarRing R] {X : Type u}

@[ext]
theorem ext {A B : AdjointableEnd R X} (h : A.toLin = B.toLin) : A = B := by
  have hadj : A.adjLin = B.adjLin := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    ext y
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [← star_star ((A.adjLin (Finsupp.single x 1)) y), ← A.adj_eq x y, h, B.adj_eq x y,
      star_star]
  cases A
  cases B
  congr

theorem ext_basis {A B : AdjointableEnd R X}
    (h : ∀ x : X, A.toLin (Finsupp.single x 1) = B.toLin (Finsupp.single x 1)) :
    A = B :=
  ext (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (h x))

omit [StarRing R] in
/-- Construct an $R$-linear endomorphism of $X \to_0 R$ from its action on basis vectors. -/
noncomputable def linOfBasis (f : X → (X →₀ R)) : (X →₀ R) →ₗ[R] (X →₀ R) where
  toFun v := v.sum fun x r ↦ r • f x
  map_add' v₁ v₂ :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) (fun _ _ _ ↦ add_smul _ _ _)
  map_smul' c v := by
    dsimp
    rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp
      rw [mul_smul]
    · intro x
      exact zero_smul R (f x)

omit [StarRing R] in
@[simp]
theorem linOfBasis_single (f : X → (X →₀ R)) (x : X) (r : R) :
    linOfBasis f (Finsupp.single x r) = r • f x := by
  change (Finsupp.single x r).sum (fun y s ↦ s • f y) = r • f x
  exact Finsupp.sum_single_index (zero_smul R (f x))

/-- Construct an `AdjointableEnd` from basis actions `f, g : X → (X →₀ R)`. -/
noncomputable def ofBasis (f g : X → (X →₀ R))
    (hadj : ∀ x y : X, (f y) x = star ((g x) y)) :
    AdjointableEnd R X where
  toLin := linOfBasis f
  adjLin := linOfBasis g
  adj_eq x y := by
    simp [hadj x y]

@[simp]
theorem ofBasis_toLin_single (f g : X → (X →₀ R))
    (hadj : ∀ x y : X, (f y) x = star ((g x) y)) (x : X) (r : R) :
    (ofBasis f g hadj).toLin (Finsupp.single x r) = r • f x :=
  linOfBasis_single f x r

@[simp]
theorem ofBasis_adjLin_single (f g : X → (X →₀ R))
    (hadj : ∀ x y : X, (f y) x = star ((g x) y)) (x : X) (r : R) :
    (ofBasis f g hadj).adjLin (Finsupp.single x r) = r • g x :=
  linOfBasis_single g x r

omit [StarRing R] in
private theorem finsupp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → (X →₀ R)) (x : X) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

omit [StarRing R] in
private theorem linearMap_apply_eq_sum_of_support_subset
    (L : (X →₀ R) →ₗ[R] (X →₀ R)) (v : X →₀ R) (s : Finset X) (hs : v.support ⊆ s) (x : X) :
    (L v) x = ∑ y ∈ s, v y * (L (Finsupp.single y 1)) x := by
  have hv : ∑ y ∈ s, v y • Finsupp.single y (1 : R) = v := by
    have h1 : (∑ y ∈ s, v y • Finsupp.single y (1 : R)) =
        ∑ y ∈ s, Finsupp.single y (v y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : (∑ y ∈ s, Finsupp.single y (v y)) =
        ∑ y ∈ v.support, Finsupp.single y (v y) :=
      (Finset.sum_subset hs fun y _ hy ↦ by
        rw [Finsupp.notMem_support_iff.mp hy, Finsupp.single_zero]).symm
    exact h1.trans (h2.trans (Finsupp.sum_single v))
  conv_lhs => rw [← hv]
  rw [map_sum, finsupp_sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

noncomputable instance : Zero (AdjointableEnd R X) where
  zero := ⟨0, 0, fun _ _ ↦ by simp⟩

noncomputable instance : Add (AdjointableEnd R X) where
  add A B := ⟨A.toLin + B.toLin, A.adjLin + B.adjLin, fun x y ↦ by
    simp [A.adj_eq x y, B.adj_eq x y]⟩

noncomputable instance : Neg (AdjointableEnd R X) where
  neg A := ⟨-A.toLin, -A.adjLin, fun x y ↦ by
    simp [A.adj_eq x y]⟩

noncomputable instance : Sub (AdjointableEnd R X) where
  sub A B := ⟨A.toLin - B.toLin, A.adjLin - B.adjLin, fun x y ↦ by
    simp [A.adj_eq x y, B.adj_eq x y]⟩

noncomputable instance : SMul ℕ (AdjointableEnd R X) where
  smul n A := ⟨n • A.toLin, n • A.adjLin, fun x y ↦ by
    simp [A.adj_eq x y]⟩

noncomputable instance : SMul ℤ (AdjointableEnd R X) where
  smul n A := ⟨n • A.toLin, n • A.adjLin, fun x y ↦ by
    simp [A.adj_eq x y]⟩

noncomputable instance : SMul R (AdjointableEnd R X) where
  smul r A := ⟨r • A.toLin, star r • A.adjLin, fun x y ↦ by
    simp [A.adj_eq x y, smul_eq_mul]⟩

noncomputable instance : Star (AdjointableEnd R X) where
  star A := ⟨A.adjLin, A.toLin, fun x y ↦ by
    rw [A.adj_eq y x, star_star]⟩

noncomputable instance : Mul (AdjointableEnd R X) where
  mul A B := ⟨A.toLin ∘ₗ B.toLin, B.adjLin ∘ₗ A.adjLin, fun x z ↦ by
    classical
    let s := (B.toLin (Finsupp.single z 1)).support ∪ (A.adjLin (Finsupp.single x 1)).support
    simp only [LinearMap.comp_apply]
    rw [linearMap_apply_eq_sum_of_support_subset A.toLin (B.toLin (Finsupp.single z 1)) s
      Finset.subset_union_left x]
    rw [linearMap_apply_eq_sum_of_support_subset B.adjLin (A.adjLin (Finsupp.single x 1)) s
      Finset.subset_union_right z]
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [A.adj_eq x y, B.adj_eq y z, star_mul, mul_comm]⟩

@[simp]
theorem zero_toLin : (0 : AdjointableEnd R X).toLin = 0 := by rfl

@[simp]
theorem add_toLin (A B : AdjointableEnd R X) : (A + B).toLin = A.toLin + B.toLin := by rfl

@[simp]
theorem neg_toLin (A : AdjointableEnd R X) : (-A).toLin = -A.toLin := by rfl

@[simp]
theorem sub_toLin (A B : AdjointableEnd R X) : (A - B).toLin = A.toLin - B.toLin := by rfl

@[simp]
theorem smul_toLin (r : R) (A : AdjointableEnd R X) : (r • A).toLin = r • A.toLin := by rfl

@[simp]
theorem star_toLin (A : AdjointableEnd R X) : (star A).toLin = A.adjLin := by rfl

@[simp]
theorem mul_toLin (A B : AdjointableEnd R X) : (A * B).toLin = A.toLin ∘ₗ B.toLin := by rfl

noncomputable instance : NonUnitalRing (AdjointableEnd R X) where
  add_assoc A B C := ext (add_assoc A.toLin B.toLin C.toLin)
  zero_add A := ext (zero_add A.toLin)
  add_zero A := ext (add_zero A.toLin)
  nsmul n A := n • A
  nsmul_zero A := ext (zero_smul ℕ A.toLin)
  nsmul_succ n A := ext (succ_nsmul A.toLin n)
  zsmul z A := z • A
  zsmul_zero' A := ext (zero_smul ℤ A.toLin)
  zsmul_succ' n A := ext (SubNegMonoid.zsmul_succ' n A.toLin)
  zsmul_neg' n A := ext (SubNegMonoid.zsmul_neg' n A.toLin)
  neg_add_cancel A := ext (neg_add_cancel A.toLin)
  add_comm A B := ext (add_comm A.toLin B.toLin)
  sub_eq_add_neg A B := ext (sub_eq_add_neg A.toLin B.toLin)
  zero_mul A := ext (LinearMap.zero_comp A.toLin)
  mul_zero A := ext (LinearMap.comp_zero A.toLin)
  left_distrib A B C := ext (LinearMap.comp_add B.toLin C.toLin A.toLin)
  right_distrib A B C := ext (LinearMap.add_comp C.toLin B.toLin A.toLin)
  mul_assoc A B C := ext (LinearMap.comp_assoc C.toLin B.toLin A.toLin).symm

noncomputable instance : StarRing (AdjointableEnd R X) where
  star_involutive _ := ext rfl
  star_mul _ _ := ext rfl
  star_add _ _ := ext rfl

noncomputable instance : Module R (AdjointableEnd R X) where
  one_smul A := ext (one_smul R A.toLin)
  mul_smul r s A := ext (mul_smul r s A.toLin)
  smul_zero r := ext (smul_zero r)
  smul_add r A B := ext (smul_add r A.toLin B.toLin)
  add_smul r s A := ext (add_smul r s A.toLin)
  zero_smul A := ext (zero_smul R A.toLin)

noncomputable instance : IsScalarTower R (AdjointableEnd R X) (AdjointableEnd R X) where
  smul_assoc r A B := ext (LinearMap.smul_comp r A.toLin B.toLin)

noncomputable instance : SMulCommClass R (AdjointableEnd R X) (AdjointableEnd R X) where
  smul_comm r A B := ext (LinearMap.comp_smul A.toLin r B.toLin).symm

noncomputable instance : StarModule R (AdjointableEnd R X) where
  star_smul _ _ := ext rfl

@[simp]
theorem sum_toLin {ι : Type*} (s : Finset ι) (f : ι → AdjointableEnd R X) :
    (∑ i ∈ s, f i).toLin = ∑ i ∈ s, (f i).toLin := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_toLin, ih, Finset.sum_insert ha]

theorem sum_toLin_apply {ι : Type*} (s : Finset ι) (f : ι → AdjointableEnd R X) (v : X →₀ R) :
    (∑ i ∈ s, f i).toLin v = ∑ i ∈ s, (f i).toLin v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_toLin, LinearMap.add_apply, ih, Finset.sum_insert ha]

end AdjointableEnd

/-! ## Infinite-path representation of $\mathrm{EP}_R(G, \Lambda)$ and generator non-degeneracy -/

namespace KGraph.InfinitePath

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ] {Γ : KGraph k Λ}

@[simp]
theorem seg_zero_zero (x : Γ.InfinitePath) : x.seg 0 0 = x.r :=
  (Γ.r_of_d_eq_zero (x.d_seg_self 0)).symm.trans (x.r_seg_zero 0)

theorem prepend_congr {μ₁ μ₂ : Λ} {x₁ x₂ : Γ.InfinitePath}
    (hμ : μ₁ = μ₂) (hx : x₁ = x₂) (h₁ : Γ.s μ₁ = x₁.r) (h₂ : Γ.s μ₂ = x₂.r) :
    x₁.prepend μ₁ h₁ = x₂.prepend μ₂ h₂ := by
  subst hμ
  subst hx
  rfl

end KGraph.InfinitePath

namespace ExelPardoAlgebra

variable (R : Type w) [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)

/-- Action of $s_\mu$ on $\Lambda^\infty \to_0 R$:
$S_\mu(e_y) = e_{\mu y}$ if $s(\mu) = r(y)$ and $0$ otherwise, with adjoint
$S_\mu^*(e_x) = e_{x(d(\mu), \infty)}$ if $x(0, d(\mu)) = \mu$ and $0$ otherwise. -/
noncomputable def pathS (Γ : KGraph k Λ) (μ : Λ) : AdjointableEnd R Γ.InfinitePath :=
  AdjointableEnd.ofBasis
    (fun y ↦ if h : Γ.s μ = y.r then Finsupp.single (y.prepend μ h) 1 else 0)
    (fun x ↦ if x.seg 0 (Γ.d μ) = μ then Finsupp.single (x.shift (Γ.d μ)) 1 else 0)
    (fun x y ↦ by
      classical
      by_cases h1 : Γ.s μ = y.r
      · simp only [h1, ↓reduceDIte, Finsupp.single_apply]
        by_cases h2 : y.prepend μ h1 = x
        · subst h2
          have hseg : (y.prepend μ h1).seg 0 (Γ.d μ) = μ :=
            y.prepend_seg_zero_d μ h1
          have hshift : (y.prepend μ h1).shift (Γ.d μ) = y :=
            y.shift_prepend_d μ h1
          simp [hseg, hshift]
        · simp only [h2, ↓reduceIte]
          by_cases hseg : x.seg 0 (Γ.d μ) = μ
          · have hshift : x.shift (Γ.d μ) ≠ y := by
              intro hsh
              apply h2
              exact (KGraph.InfinitePath.prepend_congr hseg.symm hsh.symm h1
                (x.r_shift (Γ.d μ)).symm).trans (x.prepend_seg_zero_shift (Γ.d μ))
            simp [hseg, hshift]
          · simp [hseg]
      · simp only [h1, ↓reduceDIte, Finsupp.zero_apply]
        by_cases hseg : x.seg 0 (Γ.d μ) = μ
        · have hshift : x.shift (Γ.d μ) ≠ y := by
            rintro rfl
            apply h1
            rw [x.r_shift (Γ.d μ), hseg]
          simp [hseg, hshift]
        · simp [hseg])

@[simp]
theorem pathS_toLin_single (Γ : KGraph k Λ) (μ : Λ) (y : Γ.InfinitePath) :
    (pathS R Γ μ).toLin (Finsupp.single y 1) =
      if h : Γ.s μ = y.r then Finsupp.single (y.prepend μ h) 1 else 0 := by
  simp [pathS]

@[simp]
theorem pathS_adjLin_single (Γ : KGraph k Λ) (μ : Λ) (x : Γ.InfinitePath) :
    (pathS R Γ μ).adjLin (Finsupp.single x 1) =
      if x.seg 0 (Γ.d μ) = μ then Finsupp.single (x.shift (Γ.d μ)) 1 else 0 := by
  simp [pathS]

theorem pathS_vertex_toLin_single {v : Λ} (hv : Γ.d v = 0) (y : Γ.InfinitePath) :
    (pathS R Γ v).toLin (Finsupp.single y 1) =
      if v = y.r then Finsupp.single y 1 else 0 := by
  rw [pathS_toLin_single]
  have hs : Γ.s v = v := Γ.s_of_d_eq_zero hv
  by_cases h : v = y.r
  · have h' : Γ.s v = y.r := hs.trans h
    simp only [h', ↓reduceDIte, y.prepend_vertex hv h']
    simp only [h, ↓reduceIte]
  · have h' : Γ.s v ≠ y.r := fun hc ↦ h (hs.symm.trans hc)
    simp only [h', ↓reduceDIte]
    simp only [h, ↓reduceIte]

theorem pathS_vertex_adjLin_single {v : Λ} (hv : Γ.d v = 0) (x : Γ.InfinitePath) :
    (pathS R Γ v).adjLin (Finsupp.single x 1) =
      if v = x.r then Finsupp.single x 1 else 0 := by
  rw [pathS_adjLin_single, hv, x.shift_zero, x.seg_zero_zero]
  by_cases h : v = x.r
  · simp [h]
  · have h' : x.r ≠ v := Ne.symm h
    simp [h, h']

/-- Action of $u_{v, g}$ on $\Lambda^\infty \to_0 R$:
$U_{v, g}(e_y) = e_{g \cdot y}$ if $v \in \Lambda^0$ and $v = g \cdot r(y)$, and $0$ otherwise. -/
noncomputable def pathU (v : Λ) (g : G) : AdjointableEnd R Γ.InfinitePath :=
  AdjointableEnd.ofBasis
    (fun y ↦ if Γ.d v = 0 ∧ v = S.act g y.r then
      Finsupp.single (S.actInfinitePath g y) 1 else 0)
    (fun x ↦ if Γ.d v = 0 ∧ v = x.r then
      Finsupp.single (S.actInfinitePath g⁻¹ x) 1 else 0)
    (fun x y ↦ by
      classical
      by_cases hv : Γ.d v = 0
      · simp only [hv, true_and]
        by_cases h1 : v = S.act g y.r
        · simp only [h1, ↓reduceIte, Finsupp.single_apply]
          by_cases h2 : S.actInfinitePath g y = x
          · subst h2
            simp [S.r_actInfinitePath, S.actInfinitePath_inv_actInfinitePath]
          · have h2' : S.actInfinitePath g⁻¹ x ≠ y := by
              intro hinv
              apply h2
              rw [← hinv, S.actInfinitePath_actInfinitePath_inv]
            by_cases hxr : S.act g y.r = x.r
            · simp [h2, hxr, h2']
            · simp [h2, hxr]
        · simp only [h1, ↓reduceIte, Finsupp.zero_apply]
          by_cases hxr : v = x.r
          · have h2' : S.actInfinitePath g⁻¹ x ≠ y := by
              rintro rfl
              apply h1
              rw [hxr, S.r_actInfinitePath, S.act_act_inv]
            simp [hxr, h2']
          · simp [hxr]
      · simp [hv])

@[simp]
theorem pathU_toLin_single (v : Λ) (g : G) (y : Γ.InfinitePath) :
    (pathU R S v g).toLin (Finsupp.single y 1) =
      if Γ.d v = 0 ∧ v = S.act g y.r then
        Finsupp.single (S.actInfinitePath g y) 1 else 0 := by
  simp [pathU]

@[simp]
theorem pathU_adjLin_single (v : Λ) (g : G) (x : Γ.InfinitePath) :
    (pathU R S v g).adjLin (Finsupp.single x 1) =
      if Γ.d v = 0 ∧ v = x.r then
        Finsupp.single (S.actInfinitePath g⁻¹ x) 1 else 0 := by
  simp [pathU]

theorem pathU_toLin_single_of_d_eq_zero {v : Λ} (hv : Γ.d v = 0) (g : G) (y : Γ.InfinitePath) :
    (pathU R S v g).toLin (Finsupp.single y 1) =
      if v = S.act g y.r then Finsupp.single (S.actInfinitePath g y) 1 else 0 := by
  simp [pathU_toLin_single, hv]

/-- The operators `{pathS R Γ μ, pathU R S v g}` on $\Lambda^\infty \to_0 R$ form an
Exel-Pardo $(G, \Lambda)$-family. -/
theorem isExelPardoFamily_path :
    IsExelPardoFamily S (pathS R Γ) (pathU R S) := by
  have hck2 : ∀ {μ ν : Λ}, Γ.s μ = Γ.r ν →
      pathS R Γ (Γ.comp μ ν) = pathS R Γ μ * pathS R Γ ν := by
    intro μ ν hcomp
    apply AdjointableEnd.ext_basis
    intro x
    simp only [AdjointableEnd.mul_toLin, LinearMap.comp_apply, pathS_toLin_single,
      Γ.s_comp hcomp]
    split_ifs with h
    · have hμ : Γ.s μ = (x.prepend ν h).r := by rw [x.r_prepend ν h, hcomp]
      simp only [pathS_toLin_single, hμ, ↓reduceDIte]
      rw [KGraph.InfinitePath.prepend_prepend μ ν x hcomp h]
    · simp
  have hck3 : ∀ μ : Λ, star (pathS R Γ μ) * pathS R Γ μ = pathS R Γ (Γ.s μ) := by
    intro μ
    apply AdjointableEnd.ext_basis
    intro x
    simp only [AdjointableEnd.mul_toLin, AdjointableEnd.star_toLin, LinearMap.comp_apply,
      pathS_toLin_single, pathS_vertex_toLin_single R (Γ.d_s μ)]
    split_ifs with h
    · simp [pathS_adjLin_single, x.prepend_seg_zero_d μ h, x.shift_prepend_d μ h]
    · simp
  refine {
    kp := {
      partial_isometry := IsKumjianPaskFamily.partial_isometry_of_ck2_ck3 hck2 hck3
      ck1_idem := fun {v} hv ↦ by
        apply AdjointableEnd.ext_basis
        intro x
        rw [AdjointableEnd.mul_toLin, LinearMap.comp_apply, pathS_vertex_toLin_single R hv]
        by_cases h : v = x.r
        · simp only [h, ↓reduceIte]
          rw [← h, pathS_vertex_toLin_single R hv]
          simp only [h, ↓reduceIte]
        · simp [h]
      ck1_star := fun {v} hv ↦ by
        apply AdjointableEnd.ext_basis
        intro x
        simp [pathS_vertex_toLin_single R hv, pathS_vertex_adjLin_single R hv]
      ck1_orth := fun {v w} hv hw hne ↦ by
        apply AdjointableEnd.ext_basis
        intro x
        simp only [AdjointableEnd.mul_toLin, LinearMap.comp_apply,
          pathS_vertex_toLin_single R hw, AdjointableEnd.zero_toLin, LinearMap.zero_apply]
        by_cases h : w = x.r
        · simp only [h, ↓reduceIte]
          rw [pathS_vertex_toLin_single R hv, ← h]
          simp [hne]
        · simp [h]
      ck2 := hck2
      ck3 := hck3
      ck3_orth := fun {μ ν} hd hne ↦ by
        apply AdjointableEnd.ext_basis
        intro x
        simp only [AdjointableEnd.mul_toLin, AdjointableEnd.star_toLin, LinearMap.comp_apply,
          pathS_toLin_single, AdjointableEnd.zero_toLin, LinearMap.zero_apply]
        split_ifs with h
        · simp [pathS_adjLin_single, hd, x.prepend_seg_zero_d ν h, hne.symm]
        · simp
      ck4 := fun {v} hv n ↦ by
        apply AdjointableEnd.ext_basis
        intro x
        rw [AdjointableEnd.sum_toLin_apply, pathS_vertex_toLin_single R hv]
        have hterm : ∀ μ ∈ Γ.rowSlice v n,
            (pathS R Γ μ * star (pathS R Γ μ)).toLin (Finsupp.single x 1) =
              if x.seg 0 n = μ then Finsupp.single x 1 else 0 := by
          intro μ hμ
          rw [Γ.mem_rowSlice] at hμ
          simp only [AdjointableEnd.mul_toLin, AdjointableEnd.star_toLin, LinearMap.comp_apply,
            pathS_adjLin_single, hμ.2.2]
          split_ifs with hseg
          · have hs : Γ.s μ = (x.shift n).r := by
              rw [x.r_shift n, hseg]
            rw [pathS_toLin_single, ← hμ.2.2]
            have hs' : Γ.s μ = (x.shift (Γ.d μ)).r := by
              rw [hμ.2.2]; exact hs
            simp only [hs', ↓reduceDIte]
            have heq : (x.shift (Γ.d μ)).prepend μ hs' = x := by
              exact (KGraph.InfinitePath.prepend_congr (hμ.2.2 ▸ hseg).symm rfl hs'
                (x.r_shift (Γ.d μ)).symm).trans (x.prepend_seg_zero_shift (Γ.d μ))
            rw [heq]
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
        by_cases h : v = x.r
        · simp [Γ.mem_rowSlice, x.r_seg_zero, h]
        · have h' : x.r ≠ v := Ne.symm h
          simp [Γ.mem_rowSlice, x.r_seg_zero, hv, h, h']
    }
    u_of_d_ne_zero := fun {v} g hv ↦ by
      apply AdjointableEnd.ext_basis
      intro x
      simp [hv]
    u_one := fun {v} hv ↦ by
      apply AdjointableEnd.ext_basis
      intro x
      simp [pathU_toLin_single_of_d_eq_zero R S hv, pathS_vertex_toLin_single R hv, S.one_act,
        S.one_actInfinitePath]
    star_u := fun {v} hv g ↦ by
      apply AdjointableEnd.ext_basis
      intro x
      simp only [AdjointableEnd.star_toLin, pathU_adjLin_single, pathU_toLin_single, S.d_act, hv,
        true_and, S.act_eq_iff]
    u_mul_s := fun {v} hv g μ ↦ by
      apply AdjointableEnd.ext_basis
      intro x
      have hds : Γ.d (S.act g (Γ.s μ)) = 0 := by rw [S.d_act]; exact Γ.d_s μ
      have hdx : Γ.d (S.act g x.r) = 0 := by rw [S.d_act]; exact x.d_r
      rw [AdjointableEnd.mul_toLin, LinearMap.comp_apply, pathS_toLin_single]
      by_cases h : Γ.s μ = x.r
      · simp only [h, ↓reduceDIte, pathU_toLin_single_of_d_eq_zero R S hv, x.r_prepend μ h]
        by_cases hv_eq : v = S.act g (Γ.r μ)
        · simp only [hv_eq, ↓reduceIte, AdjointableEnd.mul_toLin, LinearMap.comp_apply,
            pathU_toLin_single_of_d_eq_zero R S hdx]
          have hcond2 : S.act g x.r = S.act (S.phi g μ) x.r := by
            rw [← h, S.phi_act_s]
          simp only [hcond2, ↓reduceIte, pathS_toLin_single]
          have hs_act : Γ.s (S.act g μ) = (S.actInfinitePath (S.phi g μ) x).r := by
            rw [S.s_act, S.r_actInfinitePath, ← h, S.phi_act_s]
          simp only [hs_act, ↓reduceDIte, S.actInfinitePath_prepend g μ x h]
        · simp [hv_eq]
      · simp only [h, ↓reduceDIte, map_zero]
        by_cases hv_eq : v = S.act g (Γ.r μ)
        · simp only [hv_eq, ↓reduceIte, AdjointableEnd.mul_toLin, LinearMap.comp_apply]
          rw [pathU_toLin_single_of_d_eq_zero R S hds]
          have hcond2 : ¬ S.act g (Γ.s μ) = S.act (S.phi g μ) x.r := by
            rw [← S.phi_act_s, S.act_eq_iff]
            exact h
          simp [hcond2]
        · simp [hv_eq]
    u_mul_u := fun {v w} hv hw g h ↦ by
      apply AdjointableEnd.ext_basis
      intro x
      rw [AdjointableEnd.mul_toLin, LinearMap.comp_apply,
        pathU_toLin_single_of_d_eq_zero R S hw]
      by_cases hwx : w = S.act h x.r
      · simp only [hwx, ↓reduceIte, pathU_toLin_single_of_d_eq_zero R S hv, S.r_actInfinitePath,
          ← S.mul_act, ← S.mul_actInfinitePath]
        by_cases hvw : v = S.act (g * h) x.r
        · simp only [hvw, ↓reduceIte]
          rw [← hvw, pathU_toLin_single_of_d_eq_zero R S hv]
          simp only [hvw, ↓reduceIte]
        · simp [hvw]
      · simp only [hwx, ↓reduceIte, map_zero]
        by_cases hvw : v = S.act g w
        · simp only [hvw, ↓reduceIte]
          rw [← hvw, pathU_toLin_single_of_d_eq_zero R S hv, hvw]
          have hne : S.act g w ≠ S.act (g * h) x.r := by
            rw [S.mul_act, ne_eq, S.act_eq_iff]
            exact hwx
          simp [hne]
        · simp [hvw]
  }

/-- Canonical $*$-algebra representation of $\mathrm{EP}_R(G, \Lambda)$ on $\Lambda^\infty \to_0 R$.
-/
noncomputable def infinitePathRep :
    ExelPardoAlgebra R S →⋆ₙₐ[R] AdjointableEnd R Γ.InfinitePath :=
  lift (pathS R Γ) (pathU R S) (isExelPardoFamily_path R S)

@[simp]
theorem infinitePathRep_s (μ : Λ) :
    infinitePathRep R S (s R S μ) = pathS R Γ μ :=
  lift_s (pathS R Γ) (pathU R S) (isExelPardoFamily_path R S) μ

@[simp]
theorem infinitePathRep_u (v : Λ) (g : G) :
    infinitePathRep R S (u R S v g) = pathU R S v g :=
  lift_u (pathS R Γ) (pathU R S) (isExelPardoFamily_path R S) v g

variable {R S}

/-- For every nonzero scalar $r \in R$ and path $\mu \in \Lambda$, $r \cdot s_\mu \neq 0$ in
$\mathrm{EP}_R(G, \Lambda)$. -/
theorem smul_s_ne_zero {r : R} (hr : r ≠ 0) (μ : Λ) :
    r • s R S μ ≠ 0 := by
  obtain ⟨x, hx⟩ := Γ.exists_infinitePath_of_vertex (Γ.d_s μ)
  intro h
  have h1 := congrArg (fun a ↦
    ((infinitePathRep R S a).toLin (Finsupp.single x 1)) (x.prepend μ hx.symm)) h
  simp only [map_smul, infinitePathRep_s, AdjointableEnd.smul_toLin, LinearMap.smul_apply,
    pathS_toLin_single, hx.symm, ↓reduceDIte, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, map_zero, AdjointableEnd.zero_toLin, LinearMap.zero_apply,
    Finsupp.zero_apply] at h1
  exact hr h1

/-- For every nonzero scalar $r \in R$, vertex $v \in \Lambda^0$, and $g \in G$,
$r \cdot u_{v, g} \neq 0$ in $\mathrm{EP}_R(G, \Lambda)$. -/
theorem smul_u_ne_zero {r : R} (hr : r ≠ 0) {v : Λ} (hv : Γ.d v = 0) (g : G) :
    r • u R S v g ≠ 0 := by
  have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act]; exact hv
  obtain ⟨x, hx⟩ := Γ.exists_infinitePath_of_vertex hgv
  intro h
  have h1 := congrArg (fun a ↦
    ((infinitePathRep R S a).toLin (Finsupp.single x 1)) (S.actInfinitePath g x)) h
  have hact : v = S.act g x.r := by rw [hx, S.act_act_inv]
  rw [map_smul, infinitePathRep_u, AdjointableEnd.smul_toLin, LinearMap.smul_apply,
    pathU_toLin_single_of_d_eq_zero R S hv] at h1
  simp only [hact, ↓reduceIte, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_eq_same, map_zero, AdjointableEnd.zero_toLin, LinearMap.zero_apply,
    Finsupp.zero_apply] at h1
  exact hr h1

/-- In a nontrivial ring $R$, every generator $s_\mu \in \mathrm{EP}_R(G, \Lambda)$ is nonzero. -/
theorem s_ne_zero [Nontrivial R] (μ : Λ) :
    s R S μ ≠ 0 := by
  have h := smul_s_ne_zero (S := S) (one_ne_zero : (1 : R) ≠ 0) μ
  rwa [one_smul] at h

/-- In a nontrivial ring $R$, every generator $u_{v, g} \in \mathrm{EP}_R(G, \Lambda)$
($v \in \Lambda^0$) is nonzero. -/
theorem u_ne_zero [Nontrivial R] {v : Λ} (hv : Γ.d v = 0) (g : G) :
    u R S v g ≠ 0 := by
  have h := smul_u_ne_zero (S := S) (one_ne_zero : (1 : R) ≠ 0) hv g
  rwa [one_smul] at h

/-! ## Section 2.3: The unital case (Lemma 2.8 and Proposition 2.9) -/

@[elab_as_elim]
private theorem spanMonomials_induction {motive : ExelPardoAlgebra R S → Prop}
    (a : ExelPardoAlgebra R S)
    (mem : ∀ (μ : Λ) (g : G) (ν : Λ), Γ.s μ = S.act g (Γ.s ν) → motive (monomial R S μ g ν))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x)) : motive a := by
  have ha : a ∈ spanMonomials R S := by
    rw [span_monomials_eq_top]
    exact Submodule.mem_top
  change a ∈ Submodule.span R (spanningMonomialSet R S) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, hs, rfl⟩
    exact mem μ g ν hs
  | zero => exact zero
  | add x y _ _ ihx ihy => exact add x y ihx ihy
  | smul r x _ ih => exact smul r x ih

theorem s_vertex_mul_monomial {v : Λ} (hv : Γ.d v = 0) (μ : Λ) (g : G) (ν : Λ) :
    s R S v * monomial R S μ g ν =
      if v = Γ.r μ then monomial R S μ g ν else 0 := by
  have hEP := isExelPardoFamily R S
  rw [monomial_def]
  have h1 : s R S v * (s R S μ * u R S (Γ.s μ) g * star (s R S ν)) =
      (s R S v * s R S (Γ.r μ)) * s R S μ * u R S (Γ.s μ) g * star (s R S ν) := by
    calc
      s R S v * (s R S μ * u R S (Γ.s μ) g * star (s R S ν))
          = s R S v * ((s R S (Γ.r μ) * s R S μ) * u R S (Γ.s μ) g * star (s R S ν)) := by
            rw [hEP.kp.s_range_mul_s]
      _ = (s R S v * s R S (Γ.r μ)) * s R S μ * u R S (Γ.s μ) g * star (s R S ν) := by
            noncomm_ring
  rw [h1]
  by_cases h : v = Γ.r μ
  · subst h
    simp only [↓reduceIte, hEP.kp.ck1_idem hv, hEP.kp.s_range_mul_s]
  · simp only [h, ↓reduceIte, hEP.kp.ck1_orth hv (Γ.d_r μ) h, zero_mul]

theorem monomial_mul_s_vertex (μ : Λ) (g : G) (ν : Λ) {v : Λ} (hv : Γ.d v = 0) :
    monomial R S μ g ν * s R S v =
      if Γ.r ν = v then monomial R S μ g ν else 0 := by
  have hEP := isExelPardoFamily R S
  rw [monomial_def]
  have h1 : (s R S μ * u R S (Γ.s μ) g * star (s R S ν)) * s R S v =
      s R S μ * u R S (Γ.s μ) g * (star (s R S ν) * (s R S (Γ.r ν) * s R S v)) := by
    calc
      (s R S μ * u R S (Γ.s μ) g * star (s R S ν)) * s R S v
          = (s R S μ * u R S (Γ.s μ) g * (star (s R S ν) * s R S (Γ.r ν))) * s R S v := by
            rw [hEP.kp.star_s_mul_s_range]
      _ = s R S μ * u R S (Γ.s μ) g * (star (s R S ν) * (s R S (Γ.r ν) * s R S v)) := by
            noncomm_ring
  rw [h1]
  by_cases h : Γ.r ν = v
  · subst h
    simp only [↓reduceIte, hEP.kp.ck1_idem (Γ.d_r ν), hEP.kp.star_s_mul_s_range]
  · simp only [h, ↓reduceIte, hEP.kp.ck1_orth (Γ.d_r ν) hv h, mul_zero]

variable (R S) in
/-- When $\Lambda^0$ is finite, $P = \sum_{v \in \Lambda^0} s_v$ is the multiplicative identity
of $\mathrm{EP}_R(G, \Lambda)$ (`main.tex:241`). -/
noncomputable def unitElem (hfin : Γ.vertices.Finite) : ExelPardoAlgebra R S :=
  ∑ v ∈ hfin.toFinset, s R S v

theorem unitElem_mul (hfin : Γ.vertices.Finite) (a : ExelPardoAlgebra R S) :
    unitElem R S hfin * a = a := by
  induction a using spanMonomials_induction with
  | mem μ g ν _ =>
    rw [unitElem, Finset.sum_mul]
    have hterm : ∀ v ∈ hfin.toFinset,
        s R S v * monomial R S μ g ν = if v = Γ.r μ then monomial R S μ g ν else 0 := by
      intro v hv
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
      exact s_vertex_mul_monomial hv μ g ν
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : Γ.r μ ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (Γ.r_mem_vertices μ)
    simp [hmem]
  | zero => rw [mul_zero]
  | add x y ihx ihy => rw [mul_add, ihx, ihy]
  | smul r x ih => rw [mul_smul_comm, ih]

theorem mul_unitElem (hfin : Γ.vertices.Finite) (a : ExelPardoAlgebra R S) :
    a * unitElem R S hfin = a := by
  induction a using spanMonomials_induction with
  | mem μ g ν _ =>
    rw [unitElem, Finset.mul_sum]
    have hterm : ∀ v ∈ hfin.toFinset,
        monomial R S μ g ν * s R S v = if Γ.r ν = v then monomial R S μ g ν else 0 := by
      intro v hv
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
      exact monomial_mul_s_vertex μ g ν hv
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    have hmem : Γ.r ν ∈ hfin.toFinset :=
      hfin.mem_toFinset.mpr (Γ.r_mem_vertices ν)
    simp [hmem]
  | zero => rw [zero_mul]
  | add x y ihx ihy => rw [add_mul, ihx, ihy]
  | smul r x ih => rw [smul_mul_assoc, ih]

/-- Every element $a \in \mathrm{EP}_R(G, \Lambda)$ annihilates $s_v$ on the right for all but
finitely many vertices $v \in \Lambda^0$ (`main.tex:241-242`). -/
theorem exists_finset_mul_s_vertex_eq_zero (a : ExelPardoAlgebra R S) :
    ∃ F : Finset Λ, ∀ {v : Λ}, Γ.d v = 0 → v ∉ F → a * s R S v = 0 := by
  induction a using spanMonomials_induction with
  | mem μ g ν _ =>
    refine ⟨{Γ.r ν}, fun {v} hv hnotMem ↦ ?_⟩
    rw [Finset.mem_singleton] at hnotMem
    rw [monomial_mul_s_vertex μ g ν hv]
    have hne : Γ.r ν ≠ v := Ne.symm hnotMem
    simp [hne]
  | zero =>
    exact ⟨∅, fun {v} _ _ ↦ zero_mul _⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨Fx, hFx⟩
    rcases ihy with ⟨Fy, hFy⟩
    refine ⟨Fx ∪ Fy, fun {v} hv hnotMem ↦ ?_⟩
    rw [Finset.mem_union, not_or] at hnotMem
    rw [add_mul, hFx hv hnotMem.1, hFy hv hnotMem.2, add_zero]
  | smul r x ih =>
    rcases ih with ⟨Fx, hFx⟩
    refine ⟨Fx, fun {v} hv hnotMem ↦ ?_⟩
    rw [smul_mul_assoc, hFx hv hnotMem, smul_zero]

/-- Lemma 2.8 (`main.tex:236-242`):
Let $(G, \Lambda)$ be a self-similar $k$-graph and $R$ a nontrivial commutative $*$-ring. Then
$\mathrm{EP}_R(G, \Lambda)$ is a unital algebra if and only if the vertex set $\Lambda^0$ is
finite. -/
theorem isUnital_iff_finite_vertices [Nontrivial R] :
    (∃ e : ExelPardoAlgebra R S, ∀ a : ExelPardoAlgebra R S, e * a = a ∧ a * e = a) ↔
      Γ.vertices.Finite := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨F, hF⟩ := exists_finset_mul_s_vertex_eq_zero (R := R) (S := S) e
    refine F.finite_toSet.subset fun v hv ↦ ?_
    rw [KGraph.mem_vertices] at hv
    by_contra hnotMem
    have hzero : e * s R S v = 0 := hF hv hnotMem
    rw [(he (s R S v)).1] at hzero
    exact s_ne_zero (R := R) (S := S) v hzero
  · intro hfin
    exact ⟨unitElem R S hfin, fun a ↦ ⟨unitElem_mul hfin a, mul_unitElem hfin a⟩⟩

end ExelPardoAlgebra

/-- Proposition 2.9 (`main.tex:246-257`, ):
When $\Lambda^0$ is finite, a *unital Exel-Pardo $(G, \Lambda)$-family* in a $*$-algebra $A$
consists of a Kumjian-Pask $\Lambda$-family $\{s_\mu : \mu \in \Lambda\}$ and a unitary
$*$-representation $\{u_g : g \in G\}$ of $G$ (with identity $u_{e_G} = \sum_{v \in \Lambda^0} s_v$)
satisfying $u_g s_\mu = s_{g \cdot \mu} u_{\varphi(g, \mu)}$. -/
structure IsUnitalExelPardoFamily {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ]
    [DecidableEq Λ] {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)
    (hfin : Γ.vertices.Finite) {A : Type*} [NonUnitalRing A] [StarRing A]
    (s : Λ → A) (u : G → A) : Prop where
  /-- (1) $\{s_\mu : \mu \in \Lambda\}$ is a Kumjian-Pask $\Lambda$-family. -/
  kp : IsKumjianPaskFamily Γ s
  /-- Identity of the unitary representation: $u_{e_G} = \sum_{v \in \Lambda^0} s_v$. -/
  u_one : u 1 = ∑ v ∈ hfin.toFinset, s v
  /-- (2a) $u_g u_h = u_{gh}$ for all $g, h \in G$. -/
  u_mul : ∀ g h : G, u g * u h = u (g * h)
  /-- (2b) $u_g^* = u_{g^{-1}}$ for all $g \in G$. -/
  star_u : ∀ g : G, star (u g) = u g⁻¹
  /-- (3) $u_g s_\mu = s_{g \cdot \mu} u_{\varphi(g, \mu)}$ for all $g \in G$ and $\mu \in \Lambda$.
  -/
  u_mul_s : ∀ (g : G) (μ : Λ), u g * s μ = s (S.act g μ) * u (S.phi g μ)

namespace IsUnitalExelPardoFamily

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {hfin : Γ.vertices.Finite}
variable {A : Type*} [NonUnitalRing A] [StarRing A] {s : Λ → A} {u : G → A}
variable (hU : IsUnitalExelPardoFamily S hfin s u)
include hU

theorem s_mul_u_one (μ : Λ) : s μ * u 1 = s μ := by
  rw [hU.u_one, ← hU.kp.s_mul_s_source μ, mul_assoc, Finset.mul_sum]
  have hterm : ∀ w ∈ hfin.toFinset,
      s (Γ.s μ) * s w = if Γ.s μ = w then s (Γ.s μ) else 0 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hw
    by_cases h : Γ.s μ = w
    · subst h; simp [hU.kp.ck1_idem (Γ.d_s μ)]
    · simp [h, hU.kp.ck1_orth (Γ.d_s μ) hw h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hmem : Γ.s μ ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Γ.s_mem_vertices μ)
  simp only [hmem, ↓reduceIte, hU.kp.s_mul_s_source]

theorem u_one_mul_s (μ : Λ) : u 1 * s μ = s μ := by
  rw [hU.u_mul_s 1 μ, S.one_act, S.phi_one, hU.s_mul_u_one]

/-- Every unital $(G, \Lambda)$-family `(s, u)` determines an Exel-Pardo $(G, \Lambda)$-family
via $u_{v, g} := s_v u_g$ for $v \in \Lambda^0$ (`main.tex:244`). -/
theorem toIsExelPardoFamily :
    IsExelPardoFamily S s (fun v g ↦ if Γ.d v = 0 then s v * u g else 0) where
  kp := hU.kp
  u_of_d_ne_zero {v} g hv := by simp [hv]
  u_one {v} hv := by
    simp only [hv, ↓reduceIte]
    exact hU.s_mul_u_one v
  star_u {v} hv g := by
    have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act]; exact hv
    simp only [hv, hgv, ↓reduceIte]
    rw [star_mul, hU.star_u, hU.kp.ck1_star hv, hU.u_mul_s g⁻¹ v, S.phi_vertex g⁻¹ hv]
  u_mul_s {v} hv g μ := by
    have hds : Γ.d (S.act g (Γ.s μ)) = 0 := by rw [S.d_act]; exact Γ.d_s μ
    simp only [hv, hds, ↓reduceIte]
    rw [mul_assoc, hU.u_mul_s g μ, ← hU.kp.s_range_mul_s (S.act g μ), S.r_act]
    have hassoc : s v * (s (S.act g (Γ.r μ)) * s (S.act g μ) * u (S.phi g μ)) =
        (s v * s (S.act g (Γ.r μ))) * s (S.act g μ) * u (S.phi g μ) := by noncomm_ring
    rw [hassoc]
    have hdr : Γ.d (S.act g (Γ.r μ)) = 0 := by rw [S.d_act]; exact Γ.d_r μ
    by_cases h : v = S.act g (Γ.r μ)
    · subst h
      rw [hU.kp.ck1_idem hdr, ← S.r_act, hU.kp.s_range_mul_s]
      simp only [↓reduceIte]
      rw [← mul_assoc, ← S.s_act, hU.kp.s_mul_s_source]
    · simp only [h, ↓reduceIte, hU.kp.ck1_orth hv hdr h, zero_mul]
  u_mul_u {v w} hv hw g h := by
    simp only [hv, hw, ↓reduceIte]
    have hgw : Γ.d (S.act g w) = 0 := by rw [S.d_act]; exact hw
    have hassoc : (s v * u g) * (s w * u h) = s v * (u g * s w) * u h := by noncomm_ring
    rw [hassoc, hU.u_mul_s g w, S.phi_vertex g hw]
    have hassoc2 : s v * (s (S.act g w) * u g) * u h =
        (s v * s (S.act g w)) * (u g * u h) := by noncomm_ring
    rw [hassoc2, hU.u_mul g h]
    by_cases hvw : v = S.act g w
    · subst hvw
      simp [hU.kp.ck1_idem hv]
    · simp [hvw, hU.kp.ck1_orth hv hgw hvw]

theorem sum_vertex_mul_u (g : G) :
    (∑ v ∈ hfin.toFinset, if Γ.d v = 0 then s v * u g else 0) = u g := by
  have hterm : ∀ v ∈ hfin.toFinset,
      (if Γ.d v = 0 then s v * u g else 0) = s v * u g := by
    intro v hv
    rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
    simp [hv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← hU.u_one, hU.u_mul 1 g, one_mul]

end IsUnitalExelPardoFamily

namespace ExelPardoAlgebra

variable (R : Type w) [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)

/-- For finite $\Lambda^0$, the unitary generator $u_g := \sum_{v \in \Lambda^0} u_{v, g}$ in
$\mathrm{EP}_R(G, \Lambda)$ (`main.tex:244`). -/
noncomputable def unitalU (hfin : Γ.vertices.Finite) (g : G) : ExelPardoAlgebra R S :=
  ∑ v ∈ hfin.toFinset, u R S v g

theorem s_vertex_mul_unitalU (hfin : Γ.vertices.Finite) {v : Λ} (hv : Γ.d v = 0) (g : G) :
    s R S v * unitalU R S hfin g = u R S v g := by
  have hEP := isExelPardoFamily R S
  rw [unitalU, Finset.mul_sum]
  have hterm : ∀ w ∈ hfin.toFinset,
      s R S v * u R S w g = if v = w then u R S v g else 0 := by
    intro w hw
    rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hw
    exact hEP.s_mul_u hv hw g
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  have hmem : v ∈ hfin.toFinset := hfin.mem_toFinset.mpr (Γ.mem_vertices.mpr hv)
  simp [hmem]

/-- When $\Lambda^0$ is finite, `{s R S μ, unitalU R S hfin g}` is a unital Exel-Pardo
$(G, \Lambda)$-family in $\mathrm{EP}_R(G, \Lambda)$ (Proposition 2.9, `main.tex:246-257`). -/
theorem isUnitalExelPardoFamily (hfin : Γ.vertices.Finite) :
    IsUnitalExelPardoFamily S hfin (s R S) (unitalU R S hfin) where
  kp := (isExelPardoFamily R S).kp
  u_one := by
    rw [unitalU]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
    exact (isExelPardoFamily R S).u_one hv
  u_mul g h := by
    have hEP := isExelPardoFamily R S
    rw [unitalU, unitalU, unitalU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
    rw [Finset.mul_sum]
    have hterm : ∀ w ∈ hfin.toFinset,
        u R S v g * u R S w h = if S.act g⁻¹ v = w then u R S v (g * h) else 0 := by
      intro w hw
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hw
      rw [hEP.u_mul_u hv hw g h]
      have hiff : v = S.act g w ↔ S.act g⁻¹ v = w :=
        ⟨fun hvw ↦ by rw [hvw, S.act_inv_act], fun hvw ↦ by rw [← hvw, S.act_act_inv]⟩
      by_cases h1 : S.act g⁻¹ v = w
      · have h2 : v = S.act g w := hiff.mpr h1
        simp [h2]
      · have h2 : v ≠ S.act g w := fun hc ↦ h1 (hiff.mp hc)
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    have hmem : S.act g⁻¹ v ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices, S.d_act]
      exact hv
    simp [hmem]
  star_u g := by
    have hEP := isExelPardoFamily R S
    rw [unitalU, unitalU, star_sum]
    have hterm : ∀ v ∈ hfin.toFinset,
        star (u R S v g) = u R S (S.act g⁻¹ v) g⁻¹ := by
      intro v hv
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
      exact hEP.star_u hv g
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun v _ ↦ S.act g⁻¹ v) ?_ ?_ ?_ ?_
    · intro v hv
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv ⊢
      rw [S.d_act]
      exact hv
    · intro v₁ _ v₂ _ h
      exact S.act_injective g⁻¹ h
    · intro w hw
      refine ⟨S.act g w, ?_, S.act_inv_act g w⟩
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hw ⊢
      rw [S.d_act]
      exact hw
    · intro _ _
      rfl
  u_mul_s g μ := by
    have hEP := isExelPardoFamily R S
    rw [unitalU, Finset.sum_mul]
    have hterm : ∀ v ∈ hfin.toFinset,
        u R S v g * s R S μ =
          if v = S.act g (Γ.r μ) then
            s R S (S.act g μ) * u R S (S.act g (Γ.s μ)) (S.phi g μ)
          else 0 := by
      intro v hv
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices] at hv
      exact hEP.u_mul_s hv g μ
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hmem : S.act g (Γ.r μ) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset, KGraph.mem_vertices, S.d_act]
      exact Γ.d_r μ
    simp only [hmem, ↓reduceIte]
    have hds : Γ.d (S.act g (Γ.s μ)) = 0 := by rw [S.d_act]; exact Γ.d_s μ
    rw [← s_vertex_mul_unitalU R S hfin hds (S.phi g μ), ← mul_assoc, ← S.s_act,
      hEP.kp.s_mul_s_source]

variable {R S}

/-- Universal property of $\mathrm{EP}_R(G, \Lambda)$ in the unital case
(Proposition 2.9, `main.tex:246-257`, ): any unital Exel-Pardo
$(G, \Lambda)$-family `(sA, uA)` in a $*$-algebra $A$ induces a unique $*$-algebra homomorphism
$\mathrm{EP}_R(G, \Lambda) \to⋆ₙₐ[R] A$ mapping $s_\mu \mapsto sA(\mu)$ and
$u_g \mapsto uA(g)$. -/
noncomputable def liftUnital {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (hfin : Γ.vertices.Finite) (sA : Λ → A) (uA : G → A)
    (hU : IsUnitalExelPardoFamily S hfin sA uA) :
    ExelPardoAlgebra R S →⋆ₙₐ[R] A :=
  lift sA (fun v g ↦ if Γ.d v = 0 then sA v * uA g else 0) hU.toIsExelPardoFamily

@[simp]
theorem liftUnital_s {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (hfin : Γ.vertices.Finite) (sA : Λ → A) (uA : G → A)
    (hU : IsUnitalExelPardoFamily S hfin sA uA) (μ : Λ) :
    liftUnital hfin sA uA hU (s R S μ) = sA μ :=
  lift_s sA _ hU.toIsExelPardoFamily μ

@[simp]
theorem liftUnital_unitalU {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (hfin : Γ.vertices.Finite) (sA : Λ → A) (uA : G → A)
    (hU : IsUnitalExelPardoFamily S hfin sA uA) (g : G) :
    liftUnital hfin sA uA hU (unitalU R S hfin g) = uA g := by
  rw [unitalU, map_sum]
  have h1 : (∑ v ∈ hfin.toFinset, liftUnital hfin sA uA hU (u R S v g)) =
      ∑ v ∈ hfin.toFinset, if Γ.d v = 0 then sA v * uA g else 0 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact lift_u sA _ hU.toIsExelPardoFamily v g
  rw [h1, hU.sum_vertex_mul_u]

theorem liftUnital_unique {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (hfin : Γ.vertices.Finite) (sA : Λ → A) (uA : G → A)
    (hU : IsUnitalExelPardoFamily S hfin sA uA)
    (f : ExelPardoAlgebra R S →⋆ₙₐ[R] A)
    (hs : ∀ μ : Λ, f (s R S μ) = sA μ)
    (hu : ∀ g : G, f (unitalU R S hfin g) = uA g) :
    f = liftUnital hfin sA uA hU := by
  refine lift_unique sA (fun v g ↦ if Γ.d v = 0 then sA v * uA g else 0)
    hU.toIsExelPardoFamily f hs fun {v} hv g ↦ ?_
  simp only [hv, ↓reduceIte]
  rw [← s_vertex_mul_unitalU R S hfin hv g, map_mul, hs v, hu g]

end ExelPardoAlgebra

end

end Papers.arxiv_2202_06906
