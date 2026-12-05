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

public import Papers.arxiv_2202_06906.GradedUniqueness
import all Papers.arxiv_2202_06906.ExelPardoAlgebra
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

/-!
# Kumjian-Pask Embedding (Corollary 5.7) and Enveloping $C^*$-Algebra $\mathcal{O}_{G, \Lambda}$

This module formalizes two results from Section 5 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v1`, `main.tex:511-527`):

* **Part A (Kumjian-Pask algebra $\mathrm{KP}_R(\Lambda)$ and Corollary 5.7,
  `main.tex:517-527`)**:
  - `trivialSelfSimilarKGraph`: the trivial self-similar $k$-graph $(\{1\}, \Lambda)$.
  - `KumjianPaskAlgebra`: the Kumjian-Pask algebra $\mathrm{KP}_R(\Lambda)$ (`[pin13]`), equipped
    with its generating Kumjian-Pask $\Lambda$-family `KumjianPaskAlgebra.t`, universal property
    (`KumjianPaskAlgebra.lift`, `KumjianPaskAlgebra.hom_ext`, `KumjianPaskAlgebra.lift_unique`),
    spanning set (`KumjianPaskAlgebra.span_t_mul_star_t`), $\mathbb{Z}^k$-grading
    (`KumjianPaskAlgebra.homogeneousSubmodule`, `KumjianPaskAlgebra.directSumDecomposition`), and
    Graded Uniqueness Theorem (`KumjianPaskAlgebra.graded_uniqueness`, `[pin13, Theorem 4.1]`).
  - Corollary 5.7 (`kpEmbed`, `kpEmbed_injective`, `kpSubalgebra`, `kpEmbedEquivRange`): the
    graded $*$-algebra homomorphism $t_\mu \mapsto s_\mu$ embeds $\mathrm{KP}_R(\Lambda)$ into
    $\mathrm{EP}_R(G, \Lambda)$ as a $*$-subalgebra.
* **Part B (Universal $C^*$-algebra $\mathcal{O}_{G, \Lambda}$, `[li19, Definition 3.9]`)**:
  - `ExelPardoAlgebra.instIsCStarBounded`: every $C^*$-seminorm on
    $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ is uniformly bounded by $1$ on generators and spanning
    monomials, so $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ is $C^*$-bounded
    (`StarAlgebra.IsCStarBounded`).
  - `ExelPardoCStarAlgebra` and `toExelPardoCStarAlgebra`: the universal enveloping $C^*$-algebra
    $\mathcal{O}_{G, \Lambda}$ of $\mathrm{EP}_\mathbb{C}(G, \Lambda)$, its dense canonical image
    (`denseRange_toExelPardoCStarAlgebra`), universal property for $(G, \Lambda)$-families in
    $C^*$-algebras (`ExelPardoCStarAlgebra.lift`, `ExelPardoCStarAlgebra.hom_ext`), and the
    faithfulness criterion (`toExelPardoCStarAlgebra_injective_of_exists_faithful_cstar_rep`).
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Part A: Kumjian-Pask Algebra $\mathrm{KP}_R(\Lambda)$ and Corollary 5.7 -/

section KumjianPask

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]

/-- The trivial self-similar $k$-graph $(\{1\}, \Lambda)$ with trivial action and cocycle
on a row-finite $k$-graph $\Lambda$ without sources. -/
def trivialSelfSimilarKGraph (Γ : KGraph k Λ) : SelfSimilarKGraph PUnit.{1} Γ where
  act _ μ := μ
  phi _ _ := PUnit.unit
  one_act _ := rfl
  mul_act _ _ _ := rfl
  d_act _ _ := rfl
  r_act _ _ := rfl
  s_act _ _ := rfl
  phi_mul _ _ _ := rfl
  act_comp _ {_ _} _ := rfl
  phi_act_s _ _ := rfl
  phi_comp _ {_ _} _ := rfl
  phi_vertex g {_} _ := Subsingleton.elim PUnit.unit g

@[simp]
theorem trivialSelfSimilarKGraph_act (Γ : KGraph k Λ) (g : PUnit.{1}) (μ : Λ) :
    (trivialSelfSimilarKGraph Γ).act g μ = μ := by rfl

@[simp]
theorem trivialSelfSimilarKGraph_phi (Γ : KGraph k Λ) (g : PUnit.{1}) (μ : Λ) :
    (trivialSelfSimilarKGraph Γ).phi g μ = PUnit.unit := by rfl

/-- Any Kumjian-Pask $\Lambda$-family $\{s_\mu : \mu \in \Lambda\}$ in a $*$-algebra $A$
extends canonically to an Exel-Pardo $(\{1\}, \Lambda)$-family by setting
$u_{v, 1} = s_v$ for $v \in \Lambda^0$ and $u_{v, 1} = 0$ otherwise. -/
theorem IsKumjianPaskFamily.toTrivialExelPardoFamily {Γ : KGraph k Λ}
    {A : Type*} [NonUnitalRing A] [StarRing A] {sA : Λ → A}
    (hKP : IsKumjianPaskFamily Γ sA) :
    IsExelPardoFamily (trivialSelfSimilarKGraph Γ) sA
      (fun v _ ↦ if Γ.d v = 0 then sA v else 0) where
  kp := hKP
  u_of_d_ne_zero {v} _ hv := by simp [hv]
  u_one {v} hv := by simp [hv]
  star_u {v} hv _ := by simp [hv, hKP.ck1_star hv]
  u_mul_s {v} hv _ μ := by
    simp only [hv, ↓reduceIte, trivialSelfSimilarKGraph_act, Γ.d_s μ]
    calc
      sA v * sA μ = sA v * (sA (Γ.r μ) * sA μ) := by rw [hKP.s_range_mul_s]
      _ = (sA v * sA (Γ.r μ)) * sA μ := by rw [mul_assoc]
      _ = if v = Γ.r μ then sA μ * sA (Γ.s μ) else 0 := by
        by_cases h : v = Γ.r μ
        · subst h
          simp only [↓reduceIte, hKP.ck1_idem hv, hKP.s_range_mul_s, hKP.s_mul_s_source]
        · simp only [h, ↓reduceIte, hKP.ck1_orth hv (Γ.d_r μ) h, zero_mul]
  u_mul_u {v w} hv hw _ _ := by
    simp only [hv, hw, ↓reduceIte, trivialSelfSimilarKGraph_act]
    by_cases h : v = w
    · subst h
      simp only [↓reduceIte, hKP.ck1_idem hv]
    · simp only [h, ↓reduceIte, hKP.ck1_orth hv hw h]

/-- The Kumjian-Pask algebra $\mathrm{KP}_R(\Lambda)$ of a row-finite $k$-graph $\Lambda$ without
sources over a unital commutative $*$-ring $R$ (`[pin13]`, `main.tex:517-527`), realized as the
Exel-Pardo algebra of the trivial self-similar $k$-graph $(\{1\}, \Lambda)$. -/
abbrev KumjianPaskAlgebra (R : Type w) [CommRing R] [StarRing R] (Γ : KGraph k Λ) :
    Type (max u w) :=
  ExelPardoAlgebra R (trivialSelfSimilarKGraph Γ)

namespace KumjianPaskAlgebra

variable (R : Type w) [CommRing R] [StarRing R] (Γ : KGraph k Λ)

/-- Canonical generator $t_\mu \in \mathrm{KP}_R(\Lambda)$ for $\mu \in \Lambda$
(`main.tex:520`). -/
noncomputable def t (μ : Λ) : KumjianPaskAlgebra R Γ :=
  ExelPardoAlgebra.s R (trivialSelfSimilarKGraph Γ) μ

/-- The generating family $\{t_\mu : \mu \in \Lambda\}$ in $\mathrm{KP}_R(\Lambda)$ is a
Kumjian-Pask $\Lambda$-family (`main.tex:520`). -/
theorem isKumjianPaskFamily : IsKumjianPaskFamily Γ (t R Γ) :=
  (ExelPardoAlgebra.isExelPardoFamily R (trivialSelfSimilarKGraph Γ)).kp

variable {R Γ}

/-- Universal property of $\mathrm{KP}_R(\Lambda)$ (`[pin13, Theorem 3.4]`, cited in
`main.tex:526`): any Kumjian-Pask $\Lambda$-family `sA` in a $*$-algebra $A$ over $R$ induces a
non-unital $*$-algebra homomorphism $\mathrm{KP}_R(\Lambda) \to⋆ₙₐ[R] A$. -/
noncomputable def lift {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (hKP : IsKumjianPaskFamily Γ sA) :
    KumjianPaskAlgebra R Γ →⋆ₙₐ[R] A :=
  ExelPardoAlgebra.lift sA (fun v _ ↦ if Γ.d v = 0 then sA v else 0)
    hKP.toTrivialExelPardoFamily

@[simp]
theorem lift_t {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (hKP : IsKumjianPaskFamily Γ sA) (μ : Λ) :
    lift sA hKP (t R Γ μ) = sA μ :=
  ExelPardoAlgebra.lift_s sA _ hKP.toTrivialExelPardoFamily μ

@[simp]
theorem lift_star_t {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (hKP : IsKumjianPaskFamily Γ sA) (μ : Λ) :
    lift sA hKP (star (t R Γ μ)) = star (sA μ) := by
  rw [map_star, lift_t]

/-- Two $*$-algebra homomorphisms out of $\mathrm{KP}_R(\Lambda)$ are equal if and only if they
agree on the generators $t_\mu$ ($\mu \in \Lambda$). -/
theorem hom_ext {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    {f g : KumjianPaskAlgebra R Γ →⋆ₙₐ[R] A}
    (ht : ∀ μ : Λ, f (t R Γ μ) = g (t R Γ μ)) :
    f = g := by
  refine ExelPardoAlgebra.hom_ext ht fun {v} hv h ↦ ?_
  have h1 : h = (1 : PUnit.{1}) := Subsingleton.elim h 1
  rw [h1, (ExelPardoAlgebra.isExelPardoFamily R (trivialSelfSimilarKGraph Γ)).u_one hv]
  exact ht v

/-- Uniqueness of the universal homomorphism `KumjianPaskAlgebra.lift`. -/
theorem lift_unique {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (hKP : IsKumjianPaskFamily Γ sA)
    (f : KumjianPaskAlgebra R Γ →⋆ₙₐ[R] A)
    (ht : ∀ μ : Λ, f (t R Γ μ) = sA μ) :
    f = lift sA hKP :=
  hom_ext fun μ ↦ (ht μ).trans (lift_t sA hKP μ).symm

/-- For paths $\mu, \nu \in \Lambda$ with $s(\mu) \neq s(\nu)$, $t_\mu t_\nu^* = 0$. -/
theorem t_mul_star_t_eq_zero_of_s_ne {μ ν : Λ} (hne : Γ.s μ ≠ Γ.s ν) :
    t R Γ μ * star (t R Γ ν) = 0 := by
  have hKP := isKumjianPaskFamily R Γ
  calc
    t R Γ μ * star (t R Γ ν)
        = (t R Γ μ * t R Γ (Γ.s μ)) * (t R Γ (Γ.s ν) * star (t R Γ ν)) := by
          rw [hKP.s_mul_s_source, hKP.s_source_mul_star_s]
    _ = t R Γ μ * (t R Γ (Γ.s μ) * t R Γ (Γ.s ν)) * star (t R Γ ν) := by noncomm_ring
    _ = 0 := by rw [hKP.ck1_orth (Γ.d_s μ) (Γ.d_s ν) hne, mul_zero, zero_mul]

/-- Every Kumjian-Pask monomial $t_\mu t_\nu^*$ equals the corresponding trivial Exel-Pardo
spanning monomial $s_\mu u_{s(\mu), 1} s_\nu^*$. -/
theorem t_mul_star_t_eq_monomial (μ ν : Λ) (g : PUnit.{1}) :
    t R Γ μ * star (t R Γ ν) =
      ExelPardoAlgebra.monomial R (trivialSelfSimilarKGraph Γ) μ g ν := by
  have hEP := ExelPardoAlgebra.isExelPardoFamily R (trivialSelfSimilarKGraph Γ)
  have hg : g = (1 : PUnit.{1}) := Subsingleton.elim g 1
  rw [ExelPardoAlgebra.monomial_def, hg, hEP.u_one (Γ.d_s μ), hEP.kp.s_mul_s_source]
  rfl

variable (R Γ)

/-- Spanning set of $\mathrm{KP}_R(\Lambda)$ (`[pin13, Lemma 3.3]`, `main.tex:525`):
$$\mathrm{KP}_R(\Lambda) =
  \mathrm{span}_R \{t_\mu t_\nu^* : \mu, \nu \in \Lambda,\, s(\mu) = s(\nu)\}.$$ -/
theorem span_t_mul_star_t :
    Submodule.span R
      { a : KumjianPaskAlgebra R Γ |
        ∃ (μ ν : Λ), Γ.s μ = Γ.s ν ∧ a = t R Γ μ * star (t R Γ ν) } = ⊤ := by
  have hset :
      { a : KumjianPaskAlgebra R Γ |
        ∃ (μ ν : Λ), Γ.s μ = Γ.s ν ∧ a = t R Γ μ * star (t R Γ ν) } =
      ExelPardoAlgebra.spanningMonomialSet R (trivialSelfSimilarKGraph Γ) := by
    ext a
    constructor
    · rintro ⟨μ, ν, hs, rfl⟩
      exact ⟨μ, PUnit.unit, ν, hs, t_mul_star_t_eq_monomial μ ν PUnit.unit⟩
    · rintro ⟨μ, g, ν, hs, rfl⟩
      exact ⟨μ, ν, hs, (t_mul_star_t_eq_monomial μ ν g).symm⟩
  rw [hset]
  exact ExelPardoAlgebra.span_monomials_eq_top

/-- The $n$-th homogeneous component of $\mathrm{KP}_R(\Lambda)$ (`main.tex:525`):
$$\mathrm{KP}_R(\Lambda)_n := \mathrm{span}_R \{t_\mu t_\nu^* : \mu, \nu \in \Lambda,\,
  d(\mu) - d(\nu) = n\}.$$ -/
noncomputable def homogeneousSubmodule (n : Fin k → ℤ) :
    Submodule R (KumjianPaskAlgebra R Γ) :=
  Submodule.span R
    { a | ∃ (μ ν : Λ),
        degToInt (Γ.d μ) - degToInt (Γ.d ν) = n ∧
          a = t R Γ μ * star (t R Γ ν) }

/-- `homogeneousSubmodule R Γ n` coincides with the degree-$n$ Exel-Pardo homogeneous component
for the trivial self-similar $k$-graph $(\{1\}, \Lambda)$. -/
theorem homogeneousSubmodule_eq_exelPardo (n : Fin k → ℤ) :
    homogeneousSubmodule R Γ n =
      ExelPardoAlgebra.homogeneousSubmodule R (trivialSelfSimilarKGraph Γ) n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨μ, ν, hd, rfl⟩
    by_cases hs : Γ.s μ = Γ.s ν
    · rw [t_mul_star_t_eq_monomial μ ν PUnit.unit]
      exact ExelPardoAlgebra.monomial_mem_homogeneousSubmodule hs hd
    · rw [t_mul_star_t_eq_zero_of_s_ne hs]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨μ, g, ν, _, hd, rfl⟩
    rw [← t_mul_star_t_eq_monomial μ ν g]
    exact Submodule.subset_span ⟨μ, ν, hd, rfl⟩

/-- Equivalent description of `homogeneousSubmodule R Γ n` restricting to source-matching pairs
$s(\mu) = s(\nu)$. -/
theorem homogeneousSubmodule_eq_span_source_eq (n : Fin k → ℤ) :
    homogeneousSubmodule R Γ n =
      Submodule.span R
        { a | ∃ (μ ν : Λ), Γ.s μ = Γ.s ν ∧
            degToInt (Γ.d μ) - degToInt (Γ.d ν) = n ∧
            a = t R Γ μ * star (t R Γ ν) } := by
  rw [homogeneousSubmodule_eq_exelPardo]
  refine congrArg (Submodule.span R) ?_
  ext a
  constructor
  · rintro ⟨μ, g, ν, hs, hd, rfl⟩
    exact ⟨μ, ν, hs, hd, (t_mul_star_t_eq_monomial μ ν g).symm⟩
  · rintro ⟨μ, ν, hs, hd, rfl⟩
    exact ⟨μ, PUnit.unit, ν, hs, hd, t_mul_star_t_eq_monomial μ ν PUnit.unit⟩

/-- The submodules `homogeneousSubmodule R Γ` form a $\mathbb{Z}^k$-grading
(`DirectSum.Decomposition`) of $\mathrm{KP}_R(\Lambda)$ (`main.tex:524-526`). -/
noncomputable instance directSumDecomposition :
    DirectSum.Decomposition (homogeneousSubmodule R Γ) := by
  have hfun : homogeneousSubmodule R Γ =
      ExelPardoAlgebra.homogeneousSubmodule R (trivialSelfSimilarKGraph Γ) :=
    funext (homogeneousSubmodule_eq_exelPardo R Γ)
  rw [hfun]
  exact ExelPardoAlgebra.directSumDecomposition R (trivialSelfSimilarKGraph Γ)

variable {R Γ}

/-- Graded Uniqueness Theorem for Kumjian-Pask algebras (`[pin13, Theorem 4.1]`, cited in
`main.tex:526`): a $\mathbb{Z}^k$-graded $*$-algebra homomorphism
$\varphi : \mathrm{KP}_R(\Lambda) \to⋆ₙₐ[R] B$ into a $\mathbb{Z}^k$-graded $*$-algebra $B$
such that $\varphi(r \cdot t_v) \neq 0$ for all $v \in \Lambda^0$ and nonzero $r \in R$ is
injective. -/
theorem graded_uniqueness {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (Bgrad : (Fin k → ℤ) → Submodule R B) [DirectSum.Decomposition Bgrad]
    (φ : KumjianPaskAlgebra R Γ →⋆ₙₐ[R] B)
    (hmap : ∀ (n : Fin k → ℤ) (a : KumjianPaskAlgebra R Γ),
      a ∈ homogeneousSubmodule R Γ n → φ a ∈ Bgrad n)
    (hfaithful : ∀ {v : Λ}, Γ.d v = 0 → ∀ {r : R}, r ≠ 0 →
      φ (r • t R Γ v) ≠ 0) :
    Function.Injective φ := by
  refine ExelPardoAlgebra.graded_uniqueness_of_decomposition Bgrad φ
    (fun n a ha ↦ hmap n a ((homogeneousSubmodule_eq_exelPardo R Γ n).symm ▸ ha))
    (fun {v w} hv F r _ hne ↦ ?_)
  have hsum :
      (∑ g ∈ F, r g • ExelPardoAlgebra.u R (trivialSelfSimilarKGraph Γ) v g) =
        (∑ g ∈ F, r g) • t R Γ v := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hg : g = (1 : PUnit.{1}) := Subsingleton.elim g 1
    rw [hg, (ExelPardoAlgebra.isExelPardoFamily R (trivialSelfSimilarKGraph Γ)).u_one hv]
    rfl
  rw [hsum] at hne ⊢
  have hc : (∑ g ∈ F, r g) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hne
    exact hne rfl
  exact hfaithful hv hc

end KumjianPaskAlgebra

/-! ### Corollary 5.7: Embedding $\mathrm{KP}_R(\Lambda)$ into $\mathrm{EP}_R(G, \Lambda)$ -/

section Corollary57

variable (R : Type w) [CommRing R] [StarRing R]
variable {G : Type v} [Group G] {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)

/-- Corollary 5.7 (`main.tex:519-527`): the canonical $*$-algebra homomorphism
$\mathrm{KP}_R(\Lambda) \to⋆ₙₐ[R] \mathrm{EP}_R(G, \Lambda)$ induced by the Kumjian-Pask
$\Lambda$-family $\{s_\mu : \mu \in \Lambda\} \subseteq \mathrm{EP}_R(G, \Lambda)$. -/
noncomputable def kpEmbed : KumjianPaskAlgebra R Γ →⋆ₙₐ[R] ExelPardoAlgebra R S :=
  KumjianPaskAlgebra.lift (ExelPardoAlgebra.s R S) (ExelPardoAlgebra.isExelPardoFamily R S).kp

@[simp]
theorem kpEmbed_t (μ : Λ) :
    kpEmbed R S (KumjianPaskAlgebra.t R Γ μ) = ExelPardoAlgebra.s R S μ :=
  KumjianPaskAlgebra.lift_t (ExelPardoAlgebra.s R S)
    (ExelPardoAlgebra.isExelPardoFamily R S).kp μ

@[simp]
theorem kpEmbed_star_t (μ : Λ) :
    kpEmbed R S (star (KumjianPaskAlgebra.t R Γ μ)) = star (ExelPardoAlgebra.s R S μ) :=
  KumjianPaskAlgebra.lift_star_t (ExelPardoAlgebra.s R S)
    (ExelPardoAlgebra.isExelPardoFamily R S).kp μ

variable {R S}

/-- `kpEmbed R S` preserves the $\mathbb{Z}^k$-grading (`main.tex:526`). -/
theorem kpEmbed_maps_homogeneous (n : Fin k → ℤ) (a : KumjianPaskAlgebra R Γ)
    (ha : a ∈ KumjianPaskAlgebra.homogeneousSubmodule R Γ n) :
    kpEmbed R S a ∈ ExelPardoAlgebra.homogeneousSubmodule R S n := by
  change a ∈ Submodule.span R
    { x | ∃ (μ ν : Λ),
        degToInt (Γ.d μ) - degToInt (Γ.d ν) = n ∧
          x = KumjianPaskAlgebra.t R Γ μ * star (KumjianPaskAlgebra.t R Γ ν) } at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, ν, hd, rfl⟩
    by_cases hs : Γ.s μ = Γ.s ν
    · rw [map_mul, kpEmbed_t, kpEmbed_star_t]
      have hEP := ExelPardoAlgebra.isExelPardoFamily R S
      have hmon : ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S ν) =
          ExelPardoAlgebra.monomial R S μ 1 ν := by
        rw [ExelPardoAlgebra.monomial_def, hEP.u_one (Γ.d_s μ), hEP.kp.s_mul_s_source]
      rw [hmon]
      exact ExelPardoAlgebra.monomial_mem_homogeneousSubmodule
        (by rw [S.one_act, hs]) hd
    · rw [KumjianPaskAlgebra.t_mul_star_t_eq_zero_of_s_ne hs, map_zero]
      exact Submodule.zero_mem _
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ih

/-- Corollary 5.7 (`main.tex:519-527`): the map $t_\mu \mapsto s_\mu$ is an injective graded
$*$-algebra homomorphism $\mathrm{KP}_R(\Lambda) \hookrightarrow \mathrm{EP}_R(G, \Lambda)$.
(In fact, non-vanishing of $r s_v$ holds for every self-similar $k$-graph via
`ExelPardoAlgebra.smul_s_ne_zero`, without requiring pseudo-freeness.) -/
theorem kpEmbed_injective : Function.Injective (kpEmbed R S) := by
  refine KumjianPaskAlgebra.graded_uniqueness
    (ExelPardoAlgebra.homogeneousSubmodule R S) (kpEmbed R S)
    kpEmbed_maps_homogeneous fun {v} _ {r} hr ↦ ?_
  rw [map_smul, kpEmbed_t]
  exact ExelPardoAlgebra.smul_s_ne_zero hr v

variable (R S)

/-- The image of $\mathrm{KP}_R(\Lambda)$ inside $\mathrm{EP}_R(G, \Lambda)$ as a non-unital
$*$-subalgebra (`main.tex:520`). -/
noncomputable def kpSubalgebra : NonUnitalStarSubalgebra R (ExelPardoAlgebra R S) :=
  (kpEmbed R S).range

/-- Corollary 5.7 (`main.tex:520`): $*$-algebra isomorphism between $\mathrm{KP}_R(\Lambda)$ and
the $*$-subalgebra `kpSubalgebra R S` of $\mathrm{EP}_R(G, \Lambda)$. -/
noncomputable def kpEmbedEquivRange :
    KumjianPaskAlgebra R Γ ≃⋆ₐ[R] kpSubalgebra R S :=
  StarAlgEquiv.ofInjective' (kpEmbed R S) (kpEmbed_injective (R := R) (S := S))

@[simp]
theorem kpEmbedEquivRange_apply (a : KumjianPaskAlgebra R Γ) :
    (kpEmbedEquivRange R S a : ExelPardoAlgebra R S) = kpEmbed R S a :=
  StarAlgEquiv.ofInjective'_apply (kpEmbed R S) (kpEmbed_injective (R := R) (S := S)) a

end Corollary57

end KumjianPask

/-! ## Part B: Universal $C^*$-Algebra $\mathcal{O}_{G, \Lambda}$ (`[li19, Definition 3.9]`) -/

section EnvelopingCStarAlgebra

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}

namespace ExelPardoAlgebra

variable {S : SelfSimilarKGraph G Γ}

private theorem cstarSeminorm_le_one_of_proj {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module ℂ A] (p : CStarSeminorm A) {a : A} (hstar : star a = a) (hidem : a * a = a) :
    p a ≤ 1 := by
  have hsq : p a * p a = p a := by
    rw [← p.map_star_mul_self, hstar, hidem]
  have hfac : p a * (p a - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1 <;> linarith

private theorem cstarSeminorm_le_one_of_star_mul_le_one {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module ℂ A] (p : CStarSeminorm A) {a : A} (h : p (star a * a) ≤ 1) :
    p a ≤ 1 := by
  rw [p.map_star_mul_self] at h
  nlinarith [p.apply_nonneg a]

/-- Every $C^*$-seminorm on $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ satisfies $p(s_v) \le 1$ for
every vertex $v \in \Lambda^0$. -/
theorem cstarSeminorm_s_vertex_le_one {v : Λ} (hv : Γ.d v = 0)
    (p : CStarSeminorm (ExelPardoAlgebra ℂ S)) :
    p (s ℂ S v) ≤ 1 :=
  cstarSeminorm_le_one_of_proj p
    ((isExelPardoFamily ℂ S).kp.ck1_star hv)
    ((isExelPardoFamily ℂ S).kp.ck1_idem hv)

/-- Every $C^*$-seminorm on $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ satisfies $p(s_\mu) \le 1$ for
every path $\mu \in \Lambda$. -/
theorem cstarSeminorm_s_le_one (μ : Λ) (p : CStarSeminorm (ExelPardoAlgebra ℂ S)) :
    p (s ℂ S μ) ≤ 1 := by
  refine cstarSeminorm_le_one_of_star_mul_le_one p ?_
  rw [(isExelPardoFamily ℂ S).kp.ck3 μ]
  exact cstarSeminorm_s_vertex_le_one (Γ.d_s μ) p

/-- Every $C^*$-seminorm on $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ satisfies $p(u_{v, g}) \le 1$
for every $v \in \Lambda$ and $g \in G$. -/
theorem cstarSeminorm_u_le_one (v : Λ) (g : G) (p : CStarSeminorm (ExelPardoAlgebra ℂ S)) :
    p (u ℂ S v g) ≤ 1 := by
  have hEP := isExelPardoFamily ℂ S
  by_cases hv : Γ.d v = 0
  · refine cstarSeminorm_le_one_of_star_mul_le_one p ?_
    have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act]; exact hv
    rw [hEP.star_u hv g, hEP.u_mul_u hgv hv g⁻¹ g]
    simp only [↓reduceIte, inv_mul_cancel, hEP.u_one hgv]
    exact cstarSeminorm_s_vertex_le_one hgv p
  · rw [hEP.u_of_d_ne_zero g hv, p.map_zero]
    exact zero_le_one

/-- Every $C^*$-seminorm on $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ satisfies
$p(s_\mu u_{s(\mu), g} s_\nu^*) \le 1$ on every spanning monomial. -/
theorem cstarSeminorm_monomial_le_one (μ : Λ) (g : G) (ν : Λ)
    (p : CStarSeminorm (ExelPardoAlgebra ℂ S)) :
    p (monomial ℂ S μ g ν) ≤ 1 := by
  rw [monomial_def]
  have hsμ : p (s ℂ S μ) ≤ 1 := cstarSeminorm_s_le_one μ p
  have hug : p (u ℂ S (Γ.s μ) g) ≤ 1 := cstarSeminorm_u_le_one (Γ.s μ) g p
  have hsν : p (star (s ℂ S ν)) ≤ 1 := by
    rw [p.map_star]
    exact cstarSeminorm_s_le_one ν p
  have h1 : p (s ℂ S μ * u ℂ S (Γ.s μ) g) ≤ 1 := by
    calc
      p (s ℂ S μ * u ℂ S (Γ.s μ) g)
          ≤ p (s ℂ S μ) * p (u ℂ S (Γ.s μ) g) := p.map_mul_le_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hsμ hug (p.apply_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    p (s ℂ S μ * u ℂ S (Γ.s μ) g * star (s ℂ S ν))
        ≤ p (s ℂ S μ * u ℂ S (Γ.s μ) g) * p (star (s ℂ S ν)) := p.map_mul_le_mul _ _
    _ ≤ 1 * 1 := mul_le_mul h1 hsν (p.apply_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every element $a \in \mathrm{EP}_\mathbb{C}(G, \Lambda)$ admits a uniform $C^*$-seminorm
upper bound $C \in \mathbb{R}$ independent of $p$. -/
theorem exists_cstarSeminorm_bound (a : ExelPardoAlgebra ℂ S) :
    ∃ C : ℝ, ∀ p : CStarSeminorm (ExelPardoAlgebra ℂ S), p a ≤ C := by
  have ha : a ∈ spanMonomials ℂ S := by
    rw [span_monomials_eq_top]
    exact Submodule.mem_top
  change a ∈ Submodule.span ℂ (spanningMonomialSet ℂ S) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, _, rfl⟩
    exact ⟨1, cstarSeminorm_monomial_le_one μ g ν⟩
  | zero =>
    exact ⟨0, fun p ↦ by rw [p.map_zero]⟩
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨Cx, hCx⟩
    rcases ihy with ⟨Cy, hCy⟩
    exact ⟨Cx + Cy, fun p ↦ (p.map_add_le_add x y).trans (add_le_add (hCx p) (hCy p))⟩
  | smul c x _ ihx =>
    rcases ihx with ⟨Cx, hCx⟩
    exact ⟨‖c‖ * Cx, fun p ↦ by
      rw [p.map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hCx p) (norm_nonneg c)⟩

/-- $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ is $C^*$-bounded (`StarAlgebra.IsCStarBounded`), so it
admits a universal enveloping $C^*$-algebra $\mathcal{O}_{G, \Lambda}$. -/
instance instIsCStarBounded (S : SelfSimilarKGraph G Γ) :
    StarAlgebra.IsCStarBounded (ExelPardoAlgebra ℂ S) where
  bddAbove_range a := by
    rcases exists_cstarSeminorm_bound a with ⟨C, hC⟩
    exact ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p⟩

end ExelPardoAlgebra

/-- The universal $C^*$-algebra $\mathcal{O}_{G, \Lambda}$ of a self-similar $k$-graph
$(G, \Lambda)$ (`[li19, Definition 3.9]`, cited in `main.tex:514`), constructed as the universal
enveloping $C^*$-algebra of $\mathrm{EP}_\mathbb{C}(G, \Lambda)$. -/
abbrev ExelPardoCStarAlgebra (S : SelfSimilarKGraph G Γ) : Type (max u v) :=
  StarAlgebra.EnvelopingCStarAlgebra (ExelPardoAlgebra ℂ S)

/-- Canonical non-unital $*$-algebra homomorphism
$\mathrm{EP}_\mathbb{C}(G, \Lambda) \to⋆ₙₐ[\mathbb{C}] \mathcal{O}_{G, \Lambda}$. -/
noncomputable def toExelPardoCStarAlgebra (S : SelfSimilarKGraph G Γ) :
    ExelPardoAlgebra ℂ S →⋆ₙₐ[ℂ] ExelPardoCStarAlgebra S :=
  StarAlgebra.toEnvelopingNonUnital (ExelPardoAlgebra ℂ S)

/-- The image of $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ is dense in $\mathcal{O}_{G, \Lambda}$
(`main.tex:514`). -/
theorem denseRange_toExelPardoCStarAlgebra (S : SelfSimilarKGraph G Γ) :
    DenseRange (toExelPardoCStarAlgebra S) :=
  StarAlgebra.denseRange_toEnvelopingNonUnital

namespace ExelPardoCStarAlgebra

variable (S : SelfSimilarKGraph G Γ)

/-- Canonical partial isometry generator $s_\mu \in \mathcal{O}_{G, \Lambda}$ for
$\mu \in \Lambda$. -/
noncomputable def s (μ : Λ) : ExelPardoCStarAlgebra S :=
  toExelPardoCStarAlgebra S (ExelPardoAlgebra.s ℂ S μ)

/-- Canonical partial unitary generator $u_{v, g} \in \mathcal{O}_{G, \Lambda}$ for
$v \in \Lambda^0$ and $g \in G$. -/
noncomputable def u (v : Λ) (g : G) : ExelPardoCStarAlgebra S :=
  toExelPardoCStarAlgebra S (ExelPardoAlgebra.u ℂ S v g)

/-- The canonical generators `{s S μ, u S v g}` in $\mathcal{O}_{G, \Lambda}$ form an
Exel-Pardo $(G, \Lambda)$-family. -/
theorem isExelPardoFamily : IsExelPardoFamily S (s S) (u S) := by
  have hEP := ExelPardoAlgebra.isExelPardoFamily ℂ S
  let ι := toExelPardoCStarAlgebra S
  refine {
    kp := {
      partial_isometry := fun μ ↦ by
        change ι (ExelPardoAlgebra.s ℂ S μ) * star (ι (ExelPardoAlgebra.s ℂ S μ)) *
            ι (ExelPardoAlgebra.s ℂ S μ) = ι (ExelPardoAlgebra.s ℂ S μ)
        rw [← map_star, ← map_mul, ← map_mul, hEP.kp.partial_isometry]
      ck1_idem := fun hv ↦ by
        change ι (ExelPardoAlgebra.s ℂ S _) * ι (ExelPardoAlgebra.s ℂ S _) =
            ι (ExelPardoAlgebra.s ℂ S _)
        rw [← map_mul, hEP.kp.ck1_idem hv]
      ck1_star := fun hv ↦ by
        change star (ι (ExelPardoAlgebra.s ℂ S _)) = ι (ExelPardoAlgebra.s ℂ S _)
        rw [← map_star, hEP.kp.ck1_star hv]
      ck1_orth := fun hv hw hne ↦ by
        change ι (ExelPardoAlgebra.s ℂ S _) * ι (ExelPardoAlgebra.s ℂ S _) = 0
        rw [← map_mul, hEP.kp.ck1_orth hv hw hne, map_zero]
      ck2 := fun hcomp ↦ by
        change ι (ExelPardoAlgebra.s ℂ S _) =
            ι (ExelPardoAlgebra.s ℂ S _) * ι (ExelPardoAlgebra.s ℂ S _)
        rw [← map_mul, hEP.kp.ck2 hcomp]
      ck3 := fun μ ↦ by
        change star (ι (ExelPardoAlgebra.s ℂ S μ)) * ι (ExelPardoAlgebra.s ℂ S μ) =
            ι (ExelPardoAlgebra.s ℂ S (Γ.s μ))
        rw [← map_star, ← map_mul, hEP.kp.ck3]
      ck3_orth := fun hd hne ↦ by
        change star (ι (ExelPardoAlgebra.s ℂ S _)) * ι (ExelPardoAlgebra.s ℂ S _) = 0
        rw [← map_star, ← map_mul, hEP.kp.ck3_orth hd hne, map_zero]
      ck4 := fun hv n ↦ by
        change ι (ExelPardoAlgebra.s ℂ S _) =
            ∑ μ ∈ Γ.rowSlice _ n,
              ι (ExelPardoAlgebra.s ℂ S μ) * star (ι (ExelPardoAlgebra.s ℂ S μ))
        rw [hEP.kp.ck4 hv n, map_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by rw [map_mul, map_star]
    }
    u_of_d_ne_zero := fun g hv ↦ by
      change ι (ExelPardoAlgebra.u ℂ S _ g) = 0
      rw [hEP.u_of_d_ne_zero g hv, map_zero]
    u_one := fun hv ↦ by
      change ι (ExelPardoAlgebra.u ℂ S _ 1) = ι (ExelPardoAlgebra.s ℂ S _)
      rw [hEP.u_one hv]
    star_u := fun hv g ↦ by
      change star (ι (ExelPardoAlgebra.u ℂ S _ g)) = ι (ExelPardoAlgebra.u ℂ S _ g⁻¹)
      rw [← map_star, hEP.star_u hv g]
    u_mul_s := fun hv g μ ↦ by
      change ι (ExelPardoAlgebra.u ℂ S _ g) * ι (ExelPardoAlgebra.s ℂ S μ) =
          if _ = S.act g (Γ.r μ) then
            ι (ExelPardoAlgebra.s ℂ S (S.act g μ)) *
              ι (ExelPardoAlgebra.u ℂ S (S.act g (Γ.s μ)) (S.phi g μ))
          else 0
      rw [← map_mul, hEP.u_mul_s hv g μ]
      split_ifs <;> simp
    u_mul_u := fun hv hw g h ↦ by
      change ι (ExelPardoAlgebra.u ℂ S _ g) * ι (ExelPardoAlgebra.u ℂ S _ h) =
          if _ = S.act g _ then ι (ExelPardoAlgebra.u ℂ S _ (g * h)) else 0
      rw [← map_mul, hEP.u_mul_u hv hw g h]
      split_ifs <;> simp
  }

variable {S}

/-- Universal property of $\mathcal{O}_{G, \Lambda}$ (`[li19, Definition 3.9]`): any Exel-Pardo
$(G, \Lambda)$-family `(sB, uB)` in a non-unital $C^*$-algebra `B` induces a non-unital
$*$-algebra homomorphism $\mathcal{O}_{G, \Lambda} \to⋆ₙₐ[\mathbb{C}] B$. -/
noncomputable def lift {B : Type*} [NonUnitalCStarAlgebra B]
    (sB : Λ → B) (uB : Λ → G → B) (hEP : IsExelPardoFamily S sB uB) :
    ExelPardoCStarAlgebra S →⋆ₙₐ[ℂ] B :=
  StarAlgebra.envelopingNonUnitalLiftEquiv.symm (ExelPardoAlgebra.lift sB uB hEP)

@[simp]
theorem lift_toExelPardoCStarAlgebra {B : Type*} [NonUnitalCStarAlgebra B]
    (sB : Λ → B) (uB : Λ → G → B) (hEP : IsExelPardoFamily S sB uB)
    (a : ExelPardoAlgebra ℂ S) :
    lift sB uB hEP (toExelPardoCStarAlgebra S a) = ExelPardoAlgebra.lift sB uB hEP a :=
  StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply (ExelPardoAlgebra.lift sB uB hEP) a

@[simp]
theorem lift_comp_toExelPardoCStarAlgebra {B : Type*} [NonUnitalCStarAlgebra B]
    (sB : Λ → B) (uB : Λ → G → B) (hEP : IsExelPardoFamily S sB uB) :
    (lift sB uB hEP).comp (toExelPardoCStarAlgebra S) = ExelPardoAlgebra.lift sB uB hEP :=
  StarAlgebra.envelopingNonUnitalLiftEquiv_symm_comp (ExelPardoAlgebra.lift sB uB hEP)

@[simp]
theorem lift_s {B : Type*} [NonUnitalCStarAlgebra B]
    (sB : Λ → B) (uB : Λ → G → B) (hEP : IsExelPardoFamily S sB uB) (μ : Λ) :
    lift sB uB hEP (s S μ) = sB μ := by
  rw [s, lift_toExelPardoCStarAlgebra, ExelPardoAlgebra.lift_s]

@[simp]
theorem lift_u {B : Type*} [NonUnitalCStarAlgebra B]
    (sB : Λ → B) (uB : Λ → G → B) (hEP : IsExelPardoFamily S sB uB) (v : Λ) (g : G) :
    lift sB uB hEP (u S v g) = uB v g := by
  rw [u, lift_toExelPardoCStarAlgebra, ExelPardoAlgebra.lift_u]

/-- Two $*$-homomorphisms out of $\mathcal{O}_{G, \Lambda}$ into a non-unital $C^*$-algebra `B`
are equal if they agree on the generators $s_\mu$ ($\mu \in \Lambda$) and $u_{v, g}$
($v \in \Lambda^0$, $g \in G$). -/
theorem hom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : ExelPardoCStarAlgebra S →⋆ₙₐ[ℂ] B}
    (hs : ∀ μ : Λ, φ (s S μ) = ψ (s S μ))
    (hu : ∀ {v : Λ}, Γ.d v = 0 → ∀ g : G, φ (u S v g) = ψ (u S v g)) :
    φ = ψ :=
  StarAlgebra.envelopingNonUnital_hom_ext
    (ExelPardoAlgebra.hom_ext hs fun hv g ↦ hu hv g)

/-- Uniqueness of the universal $C^*$-homomorphism `ExelPardoCStarAlgebra.lift`. -/
theorem lift_unique {B : Type*} [NonUnitalCStarAlgebra B]
    (sB : Λ → B) (uB : Λ → G → B) (hEP : IsExelPardoFamily S sB uB)
    (φ : ExelPardoCStarAlgebra S →⋆ₙₐ[ℂ] B)
    (hs : ∀ μ : Λ, φ (s S μ) = sB μ)
    (hu : ∀ {v : Λ}, Γ.d v = 0 → ∀ g : G, φ (u S v g) = uB v g) :
    φ = lift sB uB hEP :=
  hom_ext (fun μ ↦ (hs μ).trans (lift_s sB uB hEP μ).symm)
    (fun hv g ↦ (hu hv g).trans (lift_u sB uB hEP _ g).symm)

end ExelPardoCStarAlgebra

/-- Faithfulness criterion for $\mathrm{EP}_\mathbb{C}(G, \Lambda) \to \mathcal{O}_{G, \Lambda}$:
if $\mathrm{EP}_\mathbb{C}(G, \Lambda)$ admits an injective $*$-homomorphism into some non-unital
$C^*$-algebra $B$, then `toExelPardoCStarAlgebra S` is injective. -/
theorem toExelPardoCStarAlgebra_injective_of_exists_faithful_cstar_rep
    (S : SelfSimilarKGraph G Γ) {B : Type*} [NonUnitalCStarAlgebra B]
    (π : ExelPardoAlgebra ℂ S →⋆ₙₐ[ℂ] B) (hπ : Function.Injective π) :
    Function.Injective (toExelPardoCStarAlgebra S) := by
  intro a b hab
  apply hπ
  rw [← StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply π a,
    ← StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply π b]
  exact congrArg (StarAlgebra.envelopingNonUnitalLiftEquiv.symm π) hab

end EnvelopingCStarAlgebra

end

end Papers.arxiv_2202_06906
