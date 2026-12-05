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

public import Papers.arxiv_2202_06906.SteinbergTopology
public import Papers.arxiv_2202_06906.GradedUniqueness
import all Papers.arxiv_2202_06906.ExelPardoAlgebra
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Section 5 (Part 2) & Section 6: Steinberg $*$-Algebra, Theorem 5.5, and Conditional Expectation

This module formalizes Definition 5.3, Theorem 5.5, and the Section 6
conditional expectation $\mathcal{E}$ from Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v1`, `main.tex:475-509,
560-564`):

* Definition 5.3 (`steinbergSubmodule`, `SteinbergAlgebra`, `main.tex:475-479`):
  The Steinberg $*$-algebra $A_R(\mathcal{G}_{G, \Lambda})$ spanned by indicator functions $1_B$ of
  compact open bisections $B \subseteq \mathcal{G}_{G, \Lambda}$, equipped with pointwise
  $R$-module operations, convolution multiplication $(fg)(\gamma) = \sum_{\alpha\beta = \gamma}
  f(\alpha)g(\beta)$, and involution $f^*(\gamma) = f(\gamma^{-1})^*$.
* The $\mathbb{Z}^k$-grading on $A_R(\mathcal{G}_{G, \Lambda})$ (`SteinbergAlgebra.homogProj`,
  `SteinbergAlgebra.homogSubmodule`, `SteinbergAlgebra.directSumDecomposition`, `main.tex:506`).
* Theorem 5.5 (`epToSteinberg`, `exelPardoStarAlgEquivSteinberg`, `smul_s_ne_zero_of_pseudoFree`,
  `smul_u_ne_zero_of_pseudoFree`, `main.tex:491-509`, ):
  For pseudo-free $(G, \Lambda)$, $\mathrm{EP}_R(G, \Lambda) \cong A_R(\mathcal{G}_{G, \Lambda})$
  as $*$-algebras over $R$ via $s_\mu \mapsto 1_{Z(\mu, e_G, s(\mu))}$ and
  $u_{v, g} \mapsto 1_{Z(v, g, g^{-1} \cdot v)}$.
* Section 6 conditional expectation (`SteinbergAlgebra.restrictUnitSpace`,
  `ExelPardoAlgebra.diagonalSubmodule`, `ExelPardoAlgebra.condExp`, `main.tex:562-564`):
  Restriction to $\mathcal{G}_{G, \Lambda}^{(0)}$ induces the $*$-preserving idempotent $R$-linear
  projection $\mathcal{E} : \mathrm{EP}_R(G, \Lambda) \to D$ satisfying
  $\mathcal{E}(s_\mu u_{s(\mu), g} s_\nu^*) = \delta_{\mu, \nu}\delta_{g, e_G} s_\mu s_\mu^*$.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Helper lemmas on compact open bisections in the unit space -/

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- On subsets of the unit space $\mathcal{G}_{G, \Lambda}^{(0)}$, setwise bisection
multiplication reduces to set intersection. -/
theorem bisectionMul_eq_inter_of_subset_unitSpace {B C : Set (EPGroupoid S)}
    (hB : B ⊆ EPGroupoid.unitSpace S) (hC : C ⊆ EPGroupoid.unitSpace S) :
    S.bisectionMul B C = B ∩ C := by
  ext γ
  constructor
  · intro hγ
    rcases S.mem_bisectionMul_iff.mp hγ with ⟨α, hα, β, hβ, h, rfl⟩
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hB hα) with ⟨x, rfl⟩
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hC hβ) with ⟨y, rfl⟩
    have hxy : x = y := by simpa using h
    subst hxy
    have hcomp : EPGroupoid.comp (EPGroupoid.unit S x) (EPGroupoid.unit S x) h =
        EPGroupoid.unit S x := EPGroupoid.ext_components (by simp) (by simp) (by simp)
    rw [hcomp]; exact ⟨hα, hβ⟩
  · rintro ⟨hγB, hγC⟩
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hB hγB) with ⟨x, rfl⟩
    exact S.mem_bisectionMul_iff.mpr
      ⟨EPGroupoid.unit S x, hγB, EPGroupoid.unit S x, hγC, by simp,
        EPGroupoid.ext_components (by simp) (by simp) (by simp)⟩

end SelfSimilarKGraph

namespace IsCompactOpenBisection

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- Every compact open subset of the unit space $\mathcal{G}_{G, \Lambda}^{(0)}$ is a compact
open bisection. -/
theorem of_subset_unitSpace {K : Set (EPGroupoid S)} (hK : K ⊆ EPGroupoid.unitSpace S)
    (hKc : IsCompact K) (hKo : IsOpen K) : IsCompactOpenBisection S K where
  isCompact := hKc
  isOpen := hKo
  injOn_r α hα β hβ hr := by
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hK hα) with ⟨x, rfl⟩
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hK hβ) with ⟨y, rfl⟩
    have hxy : x = y := by simpa using hr
    rw [hxy]
  injOn_s α hα β hβ hs := by
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hK hα) with ⟨x, rfl⟩
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp (hK hβ) with ⟨y, rfl⟩
    have hxy : x = y := by simpa using hs
    rw [hxy]

end IsCompactOpenBisection

/-! ## Definition 5.3: The Steinberg $*$-algebra $A_R(\mathcal{G}_{G, \Lambda})$ -/

/-- The $R$-submodule of $\mathcal{G}_{G, \Lambda} \to R$ spanned by indicator functions $1_B$ of
compact open bisections $B \subseteq \mathcal{G}_{G, \Lambda}$
(Definition 5.3, `main.tex:475-479`). -/
noncomputable def steinbergSubmodule (R : Type w) [CommRing R]
    {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ) :
    Submodule R (EPGroupoid S → R) :=
  Submodule.span R
    { f : EPGroupoid S → R |
      ∃ B : Set (EPGroupoid S), IsCompactOpenBisection S B ∧
        f = Set.indicator B (fun _ ↦ (1 : R)) }

section SteinbergFunHelpers

variable {R : Type w} [CommRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

private theorem finite_r_fiber_support {f : EPGroupoid S → R} (hf : f ∈ steinbergSubmodule R S)
    (γ : EPGroupoid S) :
    Set.Finite { α : { α : EPGroupoid S // α.r = γ.r } | f α.1 ≠ 0 } := by
  induction hf using Submodule.span_induction with
  | mem h hh =>
    rcases hh with ⟨B, hB, rfl⟩
    refine Set.Subsingleton.finite fun α₁ hα₁ α₂ hα₂ ↦ Subtype.ext ?_
    have h1 : α₁.1 ∈ B := by by_contra hnot; exact hα₁ (Set.indicator_of_notMem hnot _)
    have h2 : α₂.1 ∈ B := by by_contra hnot; exact hα₂ (Set.indicator_of_notMem hnot _)
    exact hB.injOn_r h1 h2 (α₁.2.trans α₂.2.symm)
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    refine (ih₁.union ih₂).subset fun α hα ↦ ?_
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    exact hα (by change f₁ α.1 + f₂ α.1 = 0; rw [hnot.1, hnot.2, add_zero])
  | smul r f₁ _ ih =>
    refine ih.subset fun α hα hzero ↦ hα (by change r * f₁ α.1 = 0; rw [hzero, mul_zero])

private theorem finite_conv_support {f : EPGroupoid S → R} (hf : f ∈ steinbergSubmodule R S)
    (g : EPGroupoid S → R) (γ : EPGroupoid S) :
    (Function.support fun α : { α : EPGroupoid S // α.r = γ.r } ↦
      f α.1 * g (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2))).Finite :=
  (finite_r_fiber_support hf γ).subset fun _ hα hzero ↦ hα (by dsimp; rw [hzero, zero_mul])

private noncomputable def convFun (f g : EPGroupoid S → R) (γ : EPGroupoid S) : R :=
  ∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
    f α.1 * g (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2))

private theorem convFun_add_left {f₁ f₂ : EPGroupoid S → R}
    (hf₁ : f₁ ∈ steinbergSubmodule R S) (hf₂ : f₂ ∈ steinbergSubmodule R S)
    (g : EPGroupoid S → R) :
    convFun (f₁ + f₂) g = convFun f₁ g + convFun f₂ g := by
  ext γ
  change (∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
      (f₁ α.1 + f₂ α.1) *
        g (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2))) = _
  simp_rw [add_mul]
  exact finsum_add_distrib (finite_conv_support hf₁ g γ) (finite_conv_support hf₂ g γ)

private theorem convFun_add_right {f : EPGroupoid S → R} (hf : f ∈ steinbergSubmodule R S)
    (g₁ g₂ : EPGroupoid S → R) :
    convFun f (g₁ + g₂) = convFun f g₁ + convFun f g₂ := by
  ext γ
  change (∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
      f α.1 * (g₁ (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) +
        g₂ (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)))) = _
  simp_rw [mul_add]
  exact finsum_add_distrib (finite_conv_support hf g₁ γ) (finite_conv_support hf g₂ γ)

private theorem convFun_smul_left (r : R) {f : EPGroupoid S → R}
    (hf : f ∈ steinbergSubmodule R S) (g : EPGroupoid S → R) :
    convFun (r • f) g = r • convFun f g := by
  ext γ
  change (∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
      (r * f α.1) * g (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2))) =
    r * convFun f g γ
  simp_rw [mul_assoc]
  exact (mul_finsum' _ r (finite_conv_support hf g γ)).symm

private theorem convFun_smul_right (r : R) {f : EPGroupoid S → R}
    (hf : f ∈ steinbergSubmodule R S) (g : EPGroupoid S → R) :
    convFun f (r • g) = r • convFun f g := by
  ext γ
  change (∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
      f α.1 * (r * g (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)))) =
    r * convFun f g γ
  simp_rw [mul_left_comm _ r]
  exact (mul_finsum' _ r (finite_conv_support hf g γ)).symm

private theorem convFun_indicator_bisection {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) :
    convFun (Set.indicator B (fun _ ↦ (1 : R))) (Set.indicator C (fun _ ↦ (1 : R))) =
      Set.indicator (S.bisectionMul B C) (fun _ ↦ (1 : R)) := by
  ext γ
  by_cases hγ : γ ∈ S.bisectionMul B C
  · rw [Set.indicator_of_mem hγ]
    rcases S.mem_bisectionMul_iff.mp hγ with ⟨α, hα, β, hβ, hab, rfl⟩
    let α₀ : { a : EPGroupoid S // a.r = (EPGroupoid.comp α β hab).r } :=
      ⟨α, (EPGroupoid.r_comp α β hab).symm⟩
    rw [convFun, finsum_eq_single _ α₀]
    · have hcomp : EPGroupoid.comp α.inv (EPGroupoid.comp α β hab)
          (by rw [EPGroupoid.s_inv]; exact α₀.2) = β := by
        rw [← EPGroupoid.comp_assoc α.inv α β (by simp) hab]
        exact EPGroupoid.ext_components (by simp [hab]) (by simp) (by simp)
      rw [hcomp, Set.indicator_of_mem hα, Set.indicator_of_mem hβ, mul_one]
    · intro a ha
      have haB : a.1 ∉ B := fun hmem ↦
        ha (Subtype.ext (hB.injOn_r hmem hα (a.2.trans (EPGroupoid.r_comp α β hab))))
      rw [Set.indicator_of_notMem haB, zero_mul]
  · rw [Set.indicator_of_notMem hγ, convFun]
    apply finsum_eq_zero_of_forall_eq_zero
    intro α
    by_cases hαB : α.1 ∈ B
    · have hβC : EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2) ∉ C := by
        intro hmem; apply hγ
        refine S.mem_bisectionMul_iff.mpr
          ⟨α.1, hαB, EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2),
            hmem, by simp, ?_⟩
        rw [← EPGroupoid.comp_assoc α.1 α.1.inv γ (by simp) (by rw [EPGroupoid.s_inv]; exact α.2)]
        exact EPGroupoid.ext_components (by simp [α.2]) (by simp) (by simp)
      rw [Set.indicator_of_notMem hβC, mul_zero]
    · rw [Set.indicator_of_notMem hαB, zero_mul]

private theorem convFun_mem_steinbergSubmodule (hpf : S.IsPseudoFree)
    {f g : EPGroupoid S → R}
    (hf : f ∈ steinbergSubmodule R S) (hg : g ∈ steinbergSubmodule R S) :
    convFun f g ∈ steinbergSubmodule R S := by
  induction hf using Submodule.span_induction with
  | mem f₀ hf₀ =>
    rcases hf₀ with ⟨B, hB, rfl⟩
    induction hg using Submodule.span_induction with
    | mem g₀ hg₀ =>
      rcases hg₀ with ⟨C, hC, rfl⟩
      rw [convFun_indicator_bisection hB]
      exact Submodule.subset_span ⟨S.bisectionMul B C, hB.mul hpf hC, rfl⟩
    | zero =>
      have : convFun (Set.indicator B (fun _ ↦ (1 : R))) 0 = 0 := by ext γ; simp [convFun]
      rw [this]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      rw [convFun_add_right (Submodule.subset_span ⟨B, hB, rfl⟩)]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul r g₁ _ ih =>
      rw [convFun_smul_right r (Submodule.subset_span ⟨B, hB, rfl⟩)]
      exact Submodule.smul_mem _ r ih
  | zero =>
    have : convFun (0 : EPGroupoid S → R) g = 0 := by ext γ; simp [convFun]
    rw [this]; exact Submodule.zero_mem _
  | add f₁ f₂ hf₁ hf₂ ih₁ ih₂ => rw [convFun_add_left hf₁ hf₂]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r f₁ hf₁ ih => rw [convFun_smul_left r hf₁]; exact Submodule.smul_mem _ r ih

private theorem star_indicator_bisection_fun [StarRing R] (B : Set (EPGroupoid S)) :
    (fun γ : EPGroupoid S ↦ star (Set.indicator B (fun _ ↦ (1 : R)) γ.inv)) =
      Set.indicator (EPGroupoid.inv '' B) (fun _ ↦ (1 : R)) := by
  ext γ
  have hmem : γ.inv ∈ B ↔ γ ∈ EPGroupoid.inv '' B :=
    ⟨fun h ↦ ⟨γ.inv, h, EPGroupoid.inv_inv γ⟩,
      fun ⟨α, hα, hαγ⟩ ↦ by rw [← hαγ, EPGroupoid.inv_inv]; exact hα⟩
  by_cases hγ : γ ∈ EPGroupoid.inv '' B
  · rw [Set.indicator_of_mem hγ, Set.indicator_of_mem (hmem.mpr hγ), star_one]
  · rw [Set.indicator_of_notMem hγ, Set.indicator_of_notMem (fun h ↦ hγ (hmem.mp h)), star_zero]

private theorem star_mem_steinbergSubmodule [StarRing R] {f : EPGroupoid S → R}
    (hf : f ∈ steinbergSubmodule R S) :
    (fun γ : EPGroupoid S ↦ star (f γ.inv)) ∈ steinbergSubmodule R S := by
  induction hf using Submodule.span_induction with
  | mem f₀ hf₀ =>
    rcases hf₀ with ⟨B, hB, rfl⟩
    rw [star_indicator_bisection_fun]
    exact Submodule.subset_span ⟨EPGroupoid.inv '' B, hB.inv, rfl⟩
  | zero =>
    have : (fun γ : EPGroupoid S ↦ star ((0 : EPGroupoid S → R) γ.inv)) = 0 := by ext γ; simp
    rw [this]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    have : (fun γ : EPGroupoid S ↦ star ((f₁ + f₂) γ.inv)) =
        (fun γ ↦ star (f₁ γ.inv)) + (fun γ ↦ star (f₂ γ.inv)) := by ext γ; simp
    rw [this]; exact Submodule.add_mem _ ih₁ ih₂
  | smul r f₁ _ ih =>
    have : (fun γ : EPGroupoid S ↦ star ((r • f₁) γ.inv)) =
        star r • (fun γ ↦ star (f₁ γ.inv)) := by
      ext γ; change star (r * f₁ γ.inv) = star r * star (f₁ γ.inv); rw [star_mul, mul_comm]
    rw [this]; exact Submodule.smul_mem _ (star r) ih

end SteinbergFunHelpers

/-- Definition 5.3 (`main.tex:475-479`): the Steinberg $*$-algebra $A_R(\mathcal{G}_{G, \Lambda})$
of a pseudo-free self-similar $k$-graph $(G, \Lambda)$ over a unital commutative $*$-ring $R$. -/
structure SteinbergAlgebra (R : Type w) [CommRing R] [StarRing R]
    {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ) (hpf : S.IsPseudoFree) :
    Type (max u v w) where
  /-- The underlying function $\mathcal{G}_{G, \Lambda} \to R$. -/
  val : EPGroupoid S → R
  /-- Membership in the $R$-span of indicator functions of compact open bisections. -/
  mem : val ∈ steinbergSubmodule R S

namespace SteinbergAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {hpf : S.IsPseudoFree}

@[ext]
theorem ext {f g : SteinbergAlgebra R S hpf} (h : ∀ γ, f.val γ = g.val γ) : f = g := by
  cases f; cases g; congr; exact funext h

noncomputable instance : Zero (SteinbergAlgebra R S hpf) where
  zero := ⟨0, Submodule.zero_mem _⟩

noncomputable instance : Add (SteinbergAlgebra R S hpf) where
  add f g := ⟨f.val + g.val, Submodule.add_mem _ f.mem g.mem⟩

noncomputable instance : Neg (SteinbergAlgebra R S hpf) where
  neg f := ⟨-f.val, Submodule.neg_mem _ f.mem⟩

noncomputable instance : Sub (SteinbergAlgebra R S hpf) where
  sub f g := ⟨f.val - g.val, Submodule.sub_mem _ f.mem g.mem⟩

noncomputable instance : SMul R (SteinbergAlgebra R S hpf) where
  smul r f := ⟨r • f.val, Submodule.smul_mem _ r f.mem⟩

noncomputable instance : Mul (SteinbergAlgebra R S hpf) where
  mul f g :=
    ⟨fun γ ↦ ∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
        f.val α.1 * g.val (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)),
      by exact convFun_mem_steinbergSubmodule hpf f.mem g.mem⟩

noncomputable instance : Star (SteinbergAlgebra R S hpf) where
  star f := ⟨fun γ ↦ star (f.val γ.inv), by exact star_mem_steinbergSubmodule f.mem⟩

@[simp] theorem zero_val (γ : EPGroupoid S) : (0 : SteinbergAlgebra R S hpf).val γ = 0 := by rfl
@[simp] theorem add_val (f g : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (f + g).val γ = f.val γ + g.val γ := by rfl
@[simp] theorem neg_val (f : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (-f).val γ = -f.val γ := by rfl
@[simp] theorem sub_val (f g : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (f - g).val γ = f.val γ - g.val γ := by rfl
@[simp] theorem smul_val (r : R) (f : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (r • f).val γ = r * f.val γ := by rfl
@[simp] theorem star_val (f : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (star f).val γ = star (f.val γ.inv) := by rfl

/-- Convolution formula for multiplication in $A_R(\mathcal{G}_{G, \Lambda})$ (`main.tex:478`):
$(fg)(\gamma) = \sum_{r(\alpha) = r(\gamma)} f(\alpha) g(\alpha^{-1}\gamma)$. -/
theorem mul_val (f g : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (f * g).val γ =
      ∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
        f.val α.1 * g.val (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) := by
  rfl

/-- Equivalent pair-indexed convolution formula (`main.tex:478`):
$(fg)(\gamma) = \sum_{\alpha\beta = \gamma} f(\alpha) g(\beta)$. -/
theorem mul_val_eq_finsum_pairs (f g : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (f * g).val γ =
      ∑ᶠ p : { p : EPGroupoid S × EPGroupoid S //
          ∃ h : p.1.s = p.2.r, EPGroupoid.comp p.1 p.2 h = γ },
        f.val p.1.1 * g.val p.1.2 := by
  let e : { α : EPGroupoid S // α.r = γ.r } ≃
      { p : EPGroupoid S × EPGroupoid S //
        ∃ h : p.1.s = p.2.r, EPGroupoid.comp p.1 p.2 h = γ } :=
    { toFun := fun α ↦
        ⟨(α.1, EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)),
          by simp,
          by
            rw [← EPGroupoid.comp_assoc α.1 α.1.inv γ (by simp)
              (by rw [EPGroupoid.s_inv]; exact α.2)]
            exact EPGroupoid.ext_components (by simp [α.2]) (by simp) (by simp)⟩
      invFun := fun p ↦
        ⟨p.1.1, by
          rcases p.2 with ⟨h, hcomp⟩
          exact (EPGroupoid.r_comp p.1.1 p.1.2 h).symm.trans (congrArg EPGroupoid.r hcomp)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨α, β⟩, h, hcomp⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp
          have hg : α.gammaCocycle * β.gammaCocycle = γ.gammaCocycle := by
            simpa using congrArg EPGroupoid.gammaCocycle hcomp
          have hs : β.s = γ.s := by simpa using congrArg EPGroupoid.s hcomp
          exact EPGroupoid.ext_components (by simp [h]) (by simp [← hg]) (by simp [hs]) }
  rw [mul_val]
  exact finsum_comp_equiv e (f := fun p ↦ f.val p.1.1 * g.val p.1.2)

noncomputable instance : AddCommGroup (SteinbergAlgebra R S hpf) where
  add_assoc a b c := ext fun γ ↦ add_assoc (a.val γ) (b.val γ) (c.val γ)
  zero_add a := ext fun γ ↦ zero_add (a.val γ)
  add_zero a := ext fun γ ↦ add_zero (a.val γ)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun γ ↦ neg_add_cancel (a.val γ)
  add_comm a b := ext fun γ ↦ add_comm (a.val γ) (b.val γ)
  sub_eq_add_neg a b := ext fun γ ↦ sub_eq_add_neg (a.val γ) (b.val γ)

noncomputable instance : Module R (SteinbergAlgebra R S hpf) where
  one_smul a := ext fun γ ↦ one_mul (a.val γ)
  mul_smul r s a := ext fun γ ↦ mul_assoc r s (a.val γ)
  smul_zero r := ext fun _ ↦ mul_zero r
  smul_add r a b := ext fun γ ↦ mul_add r (a.val γ) (b.val γ)
  add_smul r s a := ext fun γ ↦ add_mul r s (a.val γ)
  zero_smul a := ext fun γ ↦ zero_mul (a.val γ)

noncomputable instance :
    IsScalarTower R (SteinbergAlgebra R S hpf) (SteinbergAlgebra R S hpf) where
  smul_assoc r a b := by ext γ; exact congrFun (convFun_smul_left r a.mem b.val) γ

noncomputable instance :
    SMulCommClass R (SteinbergAlgebra R S hpf) (SteinbergAlgebra R S hpf) where
  smul_comm r a b := by ext γ; exact (congrFun (convFun_smul_right r a.mem b.val) γ).symm

noncomputable instance : StarModule R (SteinbergAlgebra R S hpf) where
  star_smul r a := ext fun γ ↦ by rw [star_val, smul_val, smul_val, star_val, star_mul, mul_comm]

@[simp]
theorem finset_sum_val {ι : Type*} (I : Finset ι) (f : ι → SteinbergAlgebra R S hpf)
    (γ : EPGroupoid S) :
    (∑ i ∈ I, f i).val γ = ∑ i ∈ I, (f i).val γ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [Finset.sum_insert ha, add_val, ih, Finset.sum_insert ha]

/-! ### Indicator elements of compact open bisections and basic sets -/

variable (R S hpf)

/-- Indicator element $1_B \in A_R(\mathcal{G}_{G, \Lambda})$ of a compact open bisection $B$. -/
noncomputable def indicatorBisection (B : Set (EPGroupoid S)) (hB : IsCompactOpenBisection S B) :
    SteinbergAlgebra R S hpf :=
  ⟨Set.indicator B (fun _ ↦ (1 : R)), Submodule.subset_span ⟨B, hB, rfl⟩⟩

/-- Indicator element $1_{Z(\mu, g, \nu)} \in A_R(\mathcal{G}_{G, \Lambda})$ of a basic set
$Z(\mu, g, \nu)$. When $s(\mu) \neq g \cdot s(\nu)$, $Z(\mu, g, \nu) = \emptyset$ and this
element equals $0$. -/
noncomputable def indicatorBasic (μ : Λ) (g : G) (ν : Λ) : SteinbergAlgebra R S hpf :=
  indicatorBisection R S hpf (S.basicSet μ g ν) (IsCompactOpenBisection.basicSet hpf μ g ν)

variable {R S hpf}

@[simp]
theorem indicatorBisection_val (B : Set (EPGroupoid S)) (hB : IsCompactOpenBisection S B) :
    (indicatorBisection R S hpf B hB).val = Set.indicator B (fun _ ↦ (1 : R)) := by rfl

@[simp]
theorem indicatorBasic_val (μ : Λ) (g : G) (ν : Λ) :
    (indicatorBasic R S hpf μ g ν).val = Set.indicator (S.basicSet μ g ν) (fun _ ↦ (1 : R)) := by
  rfl

theorem indicatorBisection_congr {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C) (h : B = C) :
    indicatorBisection R S hpf B hB = indicatorBisection R S hpf C hC := by
  subst h; rfl

@[simp]
theorem indicatorBisection_empty :
    indicatorBisection R S hpf ∅ IsCompactOpenBisection.empty = 0 := by
  ext γ; simp

theorem indicatorBasic_eq_zero_of_ne {μ ν : Λ} {g : G} (hne : Γ.s μ ≠ S.act g (Γ.s ν)) :
    indicatorBasic R S hpf μ g ν = 0 := by
  ext γ; simp [S.basicSet_eq_empty_of_ne hne]

theorem indicatorBisection_mul_indicatorBisection {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C) :
    indicatorBisection R S hpf B hB * indicatorBisection R S hpf C hC =
      indicatorBisection R S hpf (S.bisectionMul B C) (hB.mul hpf hC) := by
  ext γ; exact congrFun (convFun_indicator_bisection hB) γ

theorem indicatorBisection_mul_indicatorBisection_of_subset_unitSpace {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C)
    (hBu : B ⊆ EPGroupoid.unitSpace S) (hCu : C ⊆ EPGroupoid.unitSpace S) :
    indicatorBisection R S hpf B hB * indicatorBisection R S hpf C hC =
      indicatorBisection R S hpf (B ∩ C) (hB.inter hpf hC) := by
  rw [indicatorBisection_mul_indicatorBisection]
  exact indicatorBisection_congr _ _ (S.bisectionMul_eq_inter_of_subset_unitSpace hBu hCu)

theorem star_indicatorBisection {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B) :
    star (indicatorBisection R S hpf B hB) =
      indicatorBisection R S hpf (EPGroupoid.inv '' B) hB.inv := by
  ext γ; exact congrFun (star_indicator_bisection_fun B) γ

theorem star_indicatorBasic (μ : Λ) (g : G) (ν : Λ) :
    star (indicatorBasic R S hpf μ g ν) = indicatorBasic R S hpf ν g⁻¹ μ := by
  rw [indicatorBasic, star_indicatorBisection]
  exact indicatorBisection_congr _ _ (S.inv_image_basicSet μ g ν)

/-- Induction principle on $A_R(\mathcal{G}_{G, \Lambda})$ using compact open bisection
indicators. -/
@[elab_as_elim]
theorem induction {motive : SteinbergAlgebra R S hpf → Prop} (f : SteinbergAlgebra R S hpf)
    (bisection : ∀ (B : Set (EPGroupoid S)) (hB : IsCompactOpenBisection S B),
      motive (indicatorBisection R S hpf B hB))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x)) : motive f := by
  rcases f with ⟨val, mem⟩
  induction mem using Submodule.span_induction with
  | mem g hg => rcases hg with ⟨B, hB, rfl⟩; exact bisection B hB
  | zero => exact zero
  | add g₁ g₂ h₁ h₂ ih₁ ih₂ => exact add ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ ih₁ ih₂
  | smul r g hg ih => exact smul r ⟨g, hg⟩ ih

noncomputable instance : NonUnitalRing (SteinbergAlgebra R S hpf) where
  zero_mul a := by ext γ; simp [mul_val]
  mul_zero a := by ext γ; simp [mul_val]
  left_distrib a b c := by ext γ; exact congrFun (convFun_add_right a.mem b.val c.val) γ
  right_distrib a b c := by ext γ; exact congrFun (convFun_add_left a.mem b.mem c.val) γ
  mul_assoc a b c := by
    have hzm : ∀ x : SteinbergAlgebra R S hpf, 0 * x = 0 := fun x ↦ by ext γ; simp [mul_val]
    have hmz : ∀ x : SteinbergAlgebra R S hpf, x * 0 = 0 := fun x ↦ by ext γ; simp [mul_val]
    have hld : ∀ x y z : SteinbergAlgebra R S hpf, x * (y + z) = x * y + x * z := fun x y z ↦ by
      ext γ; exact congrFun (convFun_add_right x.mem y.val z.val) γ
    have hrd : ∀ x y z : SteinbergAlgebra R S hpf, (x + y) * z = x * z + y * z := fun x y z ↦ by
      ext γ; exact congrFun (convFun_add_left x.mem y.mem z.val) γ
    have hsl : ∀ (r : R) (x y : SteinbergAlgebra R S hpf), (r • x) * y = r • (x * y) :=
      fun r x y ↦ by ext γ; exact congrFun (convFun_smul_left r x.mem y.val) γ
    have hsr : ∀ (r : R) (x y : SteinbergAlgebra R S hpf), x * (r • y) = r • (x * y) :=
      fun r x y ↦ by ext γ; exact congrFun (convFun_smul_right r x.mem y.val) γ
    induction a using SteinbergAlgebra.induction with
    | bisection A hA =>
      induction b using SteinbergAlgebra.induction with
      | bisection B hB =>
        induction c using SteinbergAlgebra.induction with
        | bisection C hC =>
          rw [indicatorBisection_mul_indicatorBisection, indicatorBisection_mul_indicatorBisection,
            indicatorBisection_mul_indicatorBisection, indicatorBisection_mul_indicatorBisection]
          exact indicatorBisection_congr _ _ (S.bisectionMul_assoc A B C)
        | zero => simp only [hmz]
        | add c₁ c₂ ih₁ ih₂ => simp only [hld, ih₁, ih₂]
        | smul r c₁ ih => simp only [hsr, ih]
      | zero => simp only [hmz, hzm]
      | add b₁ b₂ ih₁ ih₂ => simp only [hld, hrd, ih₁, ih₂]
      | smul r b₁ ih => simp only [hsr, hsl, ih]
    | zero => simp only [hzm]
    | add a₁ a₂ ih₁ ih₂ => simp only [hrd, ih₁, ih₂]
    | smul r a₁ ih => simp only [hsl, ih]

noncomputable instance : StarRing (SteinbergAlgebra R S hpf) where
  star_involutive a := ext fun γ ↦ by simp
  star_add a b := ext fun γ ↦ by simp
  star_mul a b := by
    have hzero : star (0 : SteinbergAlgebra R S hpf) = 0 := by ext γ; simp
    have hadd : ∀ x y : SteinbergAlgebra R S hpf, star (x + y) = star x + star y :=
      fun _ _ ↦ ext fun _ ↦ by simp
    induction a using SteinbergAlgebra.induction with
    | bisection B hB =>
      induction b using SteinbergAlgebra.induction with
      | bisection C hC =>
        rw [indicatorBisection_mul_indicatorBisection, star_indicatorBisection,
          star_indicatorBisection, star_indicatorBisection,
          indicatorBisection_mul_indicatorBisection]
        exact indicatorBisection_congr _ _ (S.inv_image_bisectionMul B C)
      | zero => simp only [mul_zero, zero_mul, hzero]
      | add b₁ b₂ ih₁ ih₂ => simp only [mul_add, add_mul, hadd, ih₁, ih₂]
      | smul r b₁ ih => simp only [mul_smul_comm, star_smul, smul_mul_assoc, ih]
    | zero => simp only [zero_mul, mul_zero, hzero]
    | add a₁ a₂ ih₁ ih₂ => simp only [add_mul, mul_add, hadd, ih₁, ih₂]
    | smul r a₁ ih => simp only [smul_mul_assoc, star_smul, mul_smul_comm, ih]

/-- Pointwise evaluation of $1_B \cdot f$ at $\gamma$ when $\alpha \in B$ satisfies
$r(\alpha) = r(\gamma)$. -/
theorem eval_indicatorBisection_mul_left_of_mem {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (f : SteinbergAlgebra R S hpf) {α γ : EPGroupoid S}
    (hα : α ∈ B) (hr : α.r = γ.r) :
    (indicatorBisection R S hpf B hB * f).val γ =
      f.val (EPGroupoid.comp α.inv γ (by rw [EPGroupoid.s_inv]; exact hr)) := by
  rw [mul_val, finsum_eq_single _ (⟨α, hr⟩ : { a : EPGroupoid S // a.r = γ.r })]
  · rw [indicatorBisection_val, Set.indicator_of_mem hα, one_mul]
  · intro a ha
    have hnot : a.1 ∉ B := fun hmem ↦ ha (Subtype.ext (hB.injOn_r hmem hα (a.2.trans hr.symm)))
    rw [indicatorBisection_val, Set.indicator_of_notMem hnot, zero_mul]

/-- Pointwise evaluation of $1_B \cdot f$ at $\gamma$ when no element of $B$ has range
$r(\gamma)$. -/
theorem eval_indicatorBisection_mul_left_of_not_exists {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (f : SteinbergAlgebra R S hpf) {γ : EPGroupoid S}
    (hnone : ∀ α ∈ B, α.r ≠ γ.r) :
    (indicatorBisection R S hpf B hB * f).val γ = 0 := by
  rw [mul_val]
  apply finsum_eq_zero_of_forall_eq_zero
  intro α
  rw [indicatorBisection_val, Set.indicator_of_notMem (fun hmem ↦ hnone α.1 hmem α.2), zero_mul]

/-- Pointwise evaluation of $f \cdot 1_B$ at $\gamma$ when $\beta \in B$ satisfies
$s(\beta) = s(\gamma)$. -/
theorem eval_mul_indicatorBisection_right_of_mem (f : SteinbergAlgebra R S hpf)
    {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B) {β γ : EPGroupoid S}
    (hβ : β ∈ B) (hs : β.s = γ.s) :
    (f * indicatorBisection R S hpf B hB).val γ =
      f.val (EPGroupoid.comp γ β.inv (by rw [EPGroupoid.r_inv]; exact hs.symm)) := by
  rw [mul_val]
  let α₀ : { α : EPGroupoid S // α.r = γ.r } :=
    ⟨EPGroupoid.comp γ β.inv (by rw [EPGroupoid.r_inv]; exact hs.symm), EPGroupoid.r_comp _ _ _⟩
  rw [finsum_eq_single _ α₀]
  · have hcomp : EPGroupoid.comp α₀.1.inv γ (by rw [EPGroupoid.s_inv]; exact α₀.2) = β :=
      EPGroupoid.ext_components (by simp [α₀]) (by simp [α₀]) (by simp [hs])
    rw [hcomp, indicatorBisection_val, Set.indicator_of_mem hβ, mul_one]
  · intro α hα
    have hnot : EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2) ∉ B := by
      intro hmem
      have heqβ : EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2) = β :=
        hB.injOn_s hmem hβ (by simp [hs])
      apply hα; apply Subtype.ext; dsimp [α₀]
      have hg : α.1.gammaCocycle⁻¹ * γ.gammaCocycle = β.gammaCocycle := by
        simpa using congrArg EPGroupoid.gammaCocycle heqβ
      have hr : α.1.s = β.r := by simpa using congrArg EPGroupoid.r heqβ
      exact EPGroupoid.ext_components (by simp [α.2])
        (by simp [← hg, mul_inv_rev]) (by simp [hr])
    rw [indicatorBisection_val, Set.indicator_of_notMem hnot, mul_zero]

/-- Pointwise evaluation of $f \cdot 1_B$ at $\gamma$ when no element of $B$ has source
$s(\gamma)$. -/
theorem eval_mul_indicatorBisection_right_of_not_exists (f : SteinbergAlgebra R S hpf)
    {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B) {γ : EPGroupoid S}
    (hnone : ∀ β ∈ B, β.s ≠ γ.s) :
    (f * indicatorBisection R S hpf B hB).val γ = 0 := by
  rw [mul_val]
  apply finsum_eq_zero_of_forall_eq_zero
  intro α
  have hnot : EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2) ∉ B := fun hmem ↦
    hnone _ hmem (EPGroupoid.s_comp _ _ _)
  rw [indicatorBisection_val, Set.indicator_of_notMem hnot, mul_zero]

/-- Indicator of a finite pairwise-disjoint union of compact open bisections equals the sum of
their indicators. -/
theorem indicatorBisection_eq_sum_of_biUnion {ι : Type*} (I : Finset ι)
    (F : ι → Set (EPGroupoid S)) (hF : ∀ i ∈ I, IsCompactOpenBisection S (F i))
    (hdisj : (I : Set ι).PairwiseDisjoint F)
    {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B)
    (hBeq : B = ⋃ i ∈ I, F i) :
    indicatorBisection R S hpf B hB =
      ∑ i ∈ I.attach, indicatorBisection R S hpf (F i.1) (hF i.1 i.2) := by
  ext γ
  rw [indicatorBisection_val, finset_sum_val]
  by_cases hγ : γ ∈ B
  · rw [Set.indicator_of_mem hγ]
    rw [hBeq] at hγ
    rcases Set.mem_iUnion₂.mp hγ with ⟨i, hi, hγi⟩
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · rw [indicatorBisection_val, Set.indicator_of_mem hγi]
    · intro j _ hji
      have hne : j.1 ≠ i := fun h ↦ hji (Subtype.ext h)
      have hnot : γ ∉ F j.1 :=
        Set.disjoint_right.mp (hdisj (Finset.mem_coe.mpr j.2) (Finset.mem_coe.mpr hi) hne) hγi
      rw [indicatorBisection_val, Set.indicator_of_notMem hnot]
    · intro hnot; exact absurd (Finset.mem_attach I ⟨i, hi⟩) hnot
  · rw [Set.indicator_of_notMem hγ]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnot : γ ∉ F j.1 := fun hmem ↦
      hγ (by rw [hBeq]; exact Set.mem_iUnion₂.mpr ⟨j.1, j.2, hmem⟩)
    rw [indicatorBisection_val, Set.indicator_of_notMem hnot]

/-- Every compact open bisection indicator decomposes as a finite sum of valid basic-set
indicators. -/
theorem indicatorBisection_eq_sum_basicSet {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) :
    ∃ I : Finset (Λ × G × Λ),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      (I : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
      indicatorBisection R S hpf B hB =
        ∑ t ∈ I, indicatorBasic R S hpf t.1 t.2.1 t.2.2 := by
  obtain ⟨I, hI_valid, hI_disj, hI_eq⟩ := hB.exists_finset_disjoint_basicSet hpf
  refine ⟨I, hI_valid, hI_disj, ?_⟩
  rw [indicatorBisection_eq_sum_of_biUnion I (fun t ↦ S.basicSet t.1 t.2.1 t.2.2)
    (fun t _ ↦ IsCompactOpenBisection.basicSet hpf t.1 t.2.1 t.2.2) hI_disj hB hI_eq]
  exact Finset.sum_attach I (fun t ↦ indicatorBasic R S hpf t.1 t.2.1 t.2.2)

/-- Induction principle on $A_R(\mathcal{G}_{G, \Lambda})$ using valid basic-set indicators
$1_{Z(\mu, g, \nu)}$ ($s(\mu) = g \cdot s(\nu)$). -/
@[elab_as_elim]
theorem induction_basic {motive : SteinbergAlgebra R S hpf → Prop} (f : SteinbergAlgebra R S hpf)
    (basic : ∀ (μ : Λ) (g : G) (ν : Λ), Γ.s μ = S.act g (Γ.s ν) →
      motive (indicatorBasic R S hpf μ g ν))
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (r : R) x, motive x → motive (r • x)) : motive f := by
  have hsum : ∀ (I : Finset (Λ × G × Λ)),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) →
      motive (∑ t ∈ I, indicatorBasic R S hpf t.1 t.2.1 t.2.2) := by
    classical
    intro I
    induction I using Finset.induction_on with
    | empty => intro _; simpa using zero
    | insert t I ht ih =>
      intro hvalid
      rw [Finset.sum_insert ht]
      exact add _ _ (basic t.1 t.2.1 t.2.2 (hvalid t (Finset.mem_insert_self t I)))
        (ih fun u hu ↦ hvalid u (Finset.mem_insert_of_mem hu))
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    obtain ⟨I, hI_valid, _, hI_eq⟩ := indicatorBisection_eq_sum_basicSet (R := R) (hpf := hpf) hB
    rw [hI_eq]; exact hsum I hI_valid
  | zero => exact zero
  | add x y ihx ihy => exact add x y ihx ihy
  | smul r x ih => exact smul r x ih

/-- Every element of $A_R(\mathcal{G}_{G, \Lambda})$ is a finite $R$-linear combination of
valid basic-set indicators $1_{Z(\mu, g, \nu)}$. -/
theorem exists_finset_sum_basicSet (f : SteinbergAlgebra R S hpf) :
    ∃ (I : Finset (Λ × G × Λ)) (c : Λ × G × Λ → R),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      f = ∑ t ∈ I, c t • indicatorBasic R S hpf t.1 t.2.1 t.2.2 := by
  classical
  induction f using SteinbergAlgebra.induction_basic with
  | basic μ g ν hμν =>
    exact ⟨{(μ, g, ν)}, fun _ ↦ 1, fun t ht ↦ Finset.mem_singleton.mp ht ▸ hμν, by simp⟩
  | zero => exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨I₁, c₁, h₁, hx⟩
    rcases ihy with ⟨I₂, c₂, h₂, hy⟩
    refine ⟨I₁ ∪ I₂, fun t ↦ (if t ∈ I₁ then c₁ t else 0) + (if t ∈ I₂ then c₂ t else 0),
      fun t ht ↦ (Finset.mem_union.mp ht).elim (h₁ t) (h₂ t), ?_⟩
    simp_rw [add_smul, Finset.sum_add_distrib]
    have hs1 : x = ∑ t ∈ I₁ ∪ I₂, (if t ∈ I₁ then c₁ t else 0) •
        indicatorBasic R S hpf t.1 t.2.1 t.2.2 := by
      rw [hx]
      trans ∑ t ∈ I₁, (if t ∈ I₁ then c₁ t else 0) • indicatorBasic R S hpf t.1 t.2.1 t.2.2
      · exact Finset.sum_congr rfl fun t ht ↦ by simp [ht]
      · exact Finset.sum_subset Finset.subset_union_left fun t _ ht ↦ by simp [ht]
    have hs2 : y = ∑ t ∈ I₁ ∪ I₂, (if t ∈ I₂ then c₂ t else 0) •
        indicatorBasic R S hpf t.1 t.2.1 t.2.2 := by
      rw [hy]
      trans ∑ t ∈ I₂, (if t ∈ I₂ then c₂ t else 0) • indicatorBasic R S hpf t.1 t.2.1 t.2.2
      · exact Finset.sum_congr rfl fun t ht ↦ by simp [ht]
      · exact Finset.sum_subset Finset.subset_union_right fun t _ ht ↦ by simp [ht]
    rw [← hs1, ← hs2]
  | smul r x ih =>
    rcases ih with ⟨I, c, hI, hx⟩
    exact ⟨I, fun t ↦ r * c t, hI, by
      rw [hx, Finset.smul_sum]; exact Finset.sum_congr rfl fun t _ ↦ (mul_smul r (c t) _).symm⟩

private theorem indicator_subset_mem_steinbergSubmodule (U : Set (EPGroupoid S))
    (hU : ∀ (μ : Λ) (g : G) (ν : Λ), S.basicSet μ g ν ⊆ U ∨ Disjoint (S.basicSet μ g ν) U)
    (f : SteinbergAlgebra R S hpf) :
    Set.indicator U f.val ∈ steinbergSubmodule R S := by
  induction f using SteinbergAlgebra.induction_basic with
  | basic μ g ν _ =>
    rw [indicatorBasic_val, Set.indicator_indicator]
    rcases hU μ g ν with hsub | hdisj
    · rw [Set.inter_eq_right.mpr hsub]; exact (indicatorBasic R S hpf μ g ν).mem
    · rw [hdisj.symm.inter_eq, Set.indicator_empty]; exact Submodule.zero_mem _
  | zero =>
    have : Set.indicator U (0 : SteinbergAlgebra R S hpf).val = 0 := by ext γ; simp
    rw [this]; exact Submodule.zero_mem _
  | add x y ihx ihy =>
    have : Set.indicator U (x + y).val = Set.indicator U x.val + Set.indicator U y.val := by
      ext γ; by_cases hu : γ ∈ U <;> simp [hu]
    rw [this]; exact Submodule.add_mem _ ihx ihy
  | smul r x ih =>
    have : Set.indicator U (r • x).val = r • Set.indicator U x.val := by
      ext γ; by_cases hu : γ ∈ U <;> simp [hu]
    rw [this]; exact Submodule.smul_mem _ r ih

/-! ## $\mathbb{Z}^k$-grading on $A_R(\mathcal{G}_{G, \Lambda})$ (`main.tex:506`) -/

private theorem homogFilter_mem_steinbergSubmodule (n : Fin k → ℤ)
    (f : SteinbergAlgebra R S hpf) :
    (fun γ : EPGroupoid S ↦ if γ.degCocycle = n then f.val γ else 0) ∈ steinbergSubmodule R S := by
  have heq : (fun γ : EPGroupoid S ↦ if γ.degCocycle = n then f.val γ else 0) =
      Set.indicator { γ : EPGroupoid S | γ.degCocycle = n } f.val := by
    funext γ; by_cases h : γ.degCocycle = n <;> simp [h]
  rw [heq]
  refine indicator_subset_mem_steinbergSubmodule _ (fun μ g ν ↦ ?_) f
  by_cases hdeg : degToInt (Γ.d μ) - degToInt (Γ.d ν) = n
  · exact Or.inl fun γ hγ ↦ (S.degCocycle_of_mem_basicSet hγ).trans hdeg
  · exact Or.inr (Set.disjoint_left.mpr fun γ hγ hc ↦
      hdeg ((S.degCocycle_of_mem_basicSet hγ).symm.trans hc))

variable (R S hpf)

/-- Homogeneous degree-$n$ projection on $A_R(\mathcal{G}_{G, \Lambda})$ induced by the
$\mathbb{Z}^k$-degree cocycle $c : \mathcal{G}_{G, \Lambda} \to \mathbb{Z}^k$
(`main.tex:506`). -/
noncomputable def homogProj (n : Fin k → ℤ) :
    SteinbergAlgebra R S hpf →ₗ[R] SteinbergAlgebra R S hpf where
  toFun f := ⟨fun γ ↦ if γ.degCocycle = n then f.val γ else 0,
    by exact homogFilter_mem_steinbergSubmodule n f⟩
  map_add' x y := ext fun γ ↦ by
    change (if γ.degCocycle = n then x.val γ + y.val γ else 0) =
      (if γ.degCocycle = n then x.val γ else 0) + (if γ.degCocycle = n then y.val γ else 0)
    split_ifs <;> simp
  map_smul' r x := ext fun γ ↦ by
    change (if γ.degCocycle = n then r * x.val γ else 0) =
      r * (if γ.degCocycle = n then x.val γ else 0)
    split_ifs <;> simp

/-- The degree-$n$ homogeneous submodule of $A_R(\mathcal{G}_{G, \Lambda})$: functions supported
on $c^{-1}(n)$ (`main.tex:506`). -/
def homogSubmodule (n : Fin k → ℤ) : Submodule R (SteinbergAlgebra R S hpf) where
  carrier := { f | ∀ γ : EPGroupoid S, f.val γ ≠ 0 → γ.degCocycle = n }
  zero_mem' γ h := absurd rfl h
  add_mem' := fun {x y} hx hy γ h ↦ by
    by_cases h1 : x.val γ = 0
    · exact hy γ (fun h2 ↦ h (by simp [h1, h2]))
    · exact hx γ h1
  smul_mem' r x hx γ h := hx γ (fun h0 ↦ h (by simp [h0]))

variable {R S hpf}

@[simp]
theorem homogProj_val (n : Fin k → ℤ) (f : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (homogProj R S hpf n f).val γ = if γ.degCocycle = n then f.val γ else 0 := by rfl

theorem mem_homogSubmodule_iff {n : Fin k → ℤ} {f : SteinbergAlgebra R S hpf} :
    f ∈ homogSubmodule R S hpf n ↔ ∀ γ : EPGroupoid S, f.val γ ≠ 0 → γ.degCocycle = n := Iff.rfl

theorem homogProj_mem (n : Fin k → ℤ) (f : SteinbergAlgebra R S hpf) :
    homogProj R S hpf n f ∈ homogSubmodule R S hpf n := by
  intro γ hγ; rw [homogProj_val] at hγ; by_contra hne; exact hγ (by simp [hne])

theorem homogProj_indicatorBasic (n : Fin k → ℤ) (μ : Λ) (g : G) (ν : Λ) :
    homogProj R S hpf n (indicatorBasic R S hpf μ g ν) =
      if degToInt (Γ.d μ) - degToInt (Γ.d ν) = n then indicatorBasic R S hpf μ g ν else 0 := by
  ext γ; rw [homogProj_val]
  by_cases hγ : γ ∈ S.basicSet μ g ν
  · rw [S.degCocycle_of_mem_basicSet hγ]; split_ifs <;> simp
  · split_ifs <;> simp [Set.indicator_of_notMem hγ]

theorem homogProj_of_mem {m : Fin k → ℤ} {f : SteinbergAlgebra R S hpf}
    (hf : f ∈ homogSubmodule R S hpf m) (n : Fin k → ℤ) :
    homogProj R S hpf n f = if m = n then f else 0 := by
  ext γ; rw [homogProj_val]
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    by_cases h0 : f.val γ = 0 <;> simp [h0, hf γ]
  · simp only [hmn, ↓reduceIte, zero_val]
    by_cases h0 : f.val γ = 0
    · simp [h0]
    · simp [hf γ h0, hmn]

theorem homogProj_finite_support (f : SteinbergAlgebra R S hpf) :
    ∃ F : Finset (Fin k → ℤ),
      (∀ n : Fin k → ℤ, n ∉ F → homogProj R S hpf n f = 0) ∧
        f = ∑ n ∈ F, homogProj R S hpf n f := by
  classical
  induction f using SteinbergAlgebra.induction_basic with
  | basic μ g ν _ =>
    refine ⟨{degToInt (Γ.d μ) - degToInt (Γ.d ν)}, ?_, ?_⟩
    · intro n hn; rw [Finset.mem_singleton] at hn; rw [homogProj_indicatorBasic]; simp [Ne.symm hn]
    · rw [Finset.sum_singleton, homogProj_indicatorBasic]; simp
  | zero => exact ⟨∅, fun _ _ ↦ by simp, by simp⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨Fx, hFx_out, hx⟩
    rcases ihy with ⟨Fy, hFy_out, hy⟩
    refine ⟨Fx ∪ Fy, fun n hn ↦ ?_, ?_⟩
    · rw [Finset.mem_union, not_or] at hn
      rw [map_add, hFx_out n hn.1, hFy_out n hn.2, add_zero]
    · simp_rw [map_add, Finset.sum_add_distrib]
      have hsx : x = ∑ n ∈ Fx ∪ Fy, homogProj R S hpf n x :=
        hx.trans (Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ hFx_out n hn)
      have hsy : y = ∑ n ∈ Fx ∪ Fy, homogProj R S hpf n y :=
        hy.trans (Finset.sum_subset Finset.subset_union_right fun n _ hn ↦ hFy_out n hn)
      rw [← hsx, ← hsy]
  | smul r x ih =>
    rcases ih with ⟨Fx, hFx_out, hx⟩
    exact ⟨Fx, fun n hn ↦ by rw [map_smul, hFx_out n hn, smul_zero],
      by simp_rw [map_smul, ← Finset.smul_sum, ← hx]⟩

variable (R S hpf)

/-- Homogeneous decomposition map $A_R(\mathcal{G}_{G, \Lambda}) \to \bigoplus_{n \in \mathbb{Z}^k}
A_R(\mathcal{G}_{G, \Lambda})_n$ (`main.tex:506`). -/
noncomputable def decomposeHomog (f : SteinbergAlgebra R S hpf) :
    DirectSum (Fin k → ℤ) (fun n ↦ homogSubmodule R S hpf n) :=
  DFinsupp.mk (homogProj_finite_support f).choose
    (fun n ↦ ⟨homogProj R S hpf n.1 f, homogProj_mem n.1 f⟩)

@[simp]
theorem decomposeHomog_apply (f : SteinbergAlgebra R S hpf) (n : Fin k → ℤ) :
    (decomposeHomog R S hpf f n : SteinbergAlgebra R S hpf) = homogProj R S hpf n f := by
  classical
  dsimp [decomposeHomog]
  split_ifs with h
  · rfl
  · exact ((homogProj_finite_support f).choose_spec.1 n h).symm

/-- The $\mathbb{Z}^k$-degree cocycle induces a `DirectSum.Decomposition` on
$A_R(\mathcal{G}_{G, \Lambda})$ (`main.tex:506`). -/
noncomputable instance directSumDecomposition :
    DirectSum.Decomposition (homogSubmodule R S hpf) where
  decompose' := decomposeHomog R S hpf
  left_inv f := by
    classical
    have hspec := (homogProj_finite_support f).choose_spec
    let F := (homogProj_finite_support f).choose
    change DirectSum.coeAddMonoidHom (homogSubmodule R S hpf) (decomposeHomog R S hpf f) = f
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]; dsimp [DFinsupp.sum]
    have hsupp : (decomposeHomog R S hpf f).support ⊆ F := fun n hn ↦ by
      rw [DFinsupp.mem_support_toFun] at hn; by_contra hnot
      exact hn (Subtype.ext (by rw [decomposeHomog_apply]; exact hspec.1 n hnot))
    rw [Finset.sum_subset hsupp fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn]; rfl,
      Finset.sum_congr rfl fun n _ ↦ decomposeHomog_apply R S hpf f n]
    exact hspec.2.symm
  right_inv d := by
    classical
    ext n γ
    change ((decomposeHomog R S hpf
      (DirectSum.coeAddMonoidHom (homogSubmodule R S hpf) d) n : SteinbergAlgebra R S hpf)).val γ =
      ((d n : SteinbergAlgebra R S hpf)).val γ
    rw [decomposeHomog_apply, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]; dsimp [DFinsupp.sum]
    rw [map_sum, Finset.sum_congr rfl fun m _ ↦ homogProj_of_mem (d m).2 n, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [DFinsupp.notMem_support_iff.mp h]; rfl

end SteinbergAlgebra

/-! ## Theorem 5.5:
$\mathrm{EP}_R(G, \Lambda) \cong A_R(\mathcal{G}_{G, \Lambda})$ -/

section SteinbergTheorem

variable (R : Type w) [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ) (hpf : S.IsPseudoFree)

/-- Generator $S_\mu := 1_{Z(\mu, e_G, s(\mu))} \in A_R(\mathcal{G}_{G, \Lambda})$
(`main.tex:493, 499`). -/
noncomputable def steinbergS (μ : Λ) : SteinbergAlgebra R S hpf :=
  SteinbergAlgebra.indicatorBasic R S hpf μ 1 (Γ.s μ)

/-- Generator $U_{v, g} := 1_{Z(v, g, g^{-1} \cdot v)} \in A_R(\mathcal{G}_{G, \Lambda})$ for
$v \in \Lambda^0$ and $0$ otherwise (`main.tex:493, 499`). -/
noncomputable def steinbergU (v : Λ) (g : G) : SteinbergAlgebra R S hpf :=
  if Γ.d v = 0 then SteinbergAlgebra.indicatorBasic R S hpf v g (S.act g⁻¹ v) else 0

private theorem indicatorBasic_mul_eq_indicatorBasic {μ₁ ν₁ μ₂ ν₂ μ₃ ν₃ : Λ} {g₁ g₂ g₃ : G}
    (h : S.bisectionMul (S.basicSet μ₁ g₁ ν₁) (S.basicSet μ₂ g₂ ν₂) = S.basicSet μ₃ g₃ ν₃) :
    SteinbergAlgebra.indicatorBasic R S hpf μ₁ g₁ ν₁ *
        SteinbergAlgebra.indicatorBasic R S hpf μ₂ g₂ ν₂ =
      SteinbergAlgebra.indicatorBasic R S hpf μ₃ g₃ ν₃ := by
  rw [SteinbergAlgebra.indicatorBasic, SteinbergAlgebra.indicatorBasic,
    SteinbergAlgebra.indicatorBasic, SteinbergAlgebra.indicatorBisection_mul_indicatorBisection]
  exact SteinbergAlgebra.indicatorBisection_congr _ _ h

private theorem indicatorBasic_mul_eq_zero {μ₁ ν₁ μ₂ ν₂ : Λ} {g₁ g₂ : G}
    (h : S.bisectionMul (S.basicSet μ₁ g₁ ν₁) (S.basicSet μ₂ g₂ ν₂) = ∅) :
    SteinbergAlgebra.indicatorBasic R S hpf μ₁ g₁ ν₁ *
        SteinbergAlgebra.indicatorBasic R S hpf μ₂ g₂ ν₂ = 0 := by
  rw [SteinbergAlgebra.indicatorBasic, SteinbergAlgebra.indicatorBasic,
    SteinbergAlgebra.indicatorBisection_mul_indicatorBisection,
    SteinbergAlgebra.indicatorBisection_congr _ IsCompactOpenBisection.empty h,
    SteinbergAlgebra.indicatorBisection_empty]

/-- The generators $\{S_\mu, U_{v, g}\}$ form an Exel-Pardo $(G, \Lambda)$-family in
$A_R(\mathcal{G}_{G, \Lambda})$ (`main.tex:498-501`). -/
theorem isExelPardoFamily_steinberg :
    IsExelPardoFamily S (steinbergS R S hpf) (steinbergU R S hpf) := by
  have hck2 : ∀ {μ ν : Λ}, Γ.s μ = Γ.r ν →
      steinbergS R S hpf (Γ.comp μ ν) = steinbergS R S hpf μ * steinbergS R S hpf ν := fun h ↦
    (indicatorBasic_mul_eq_indicatorBasic R S hpf
      (by rw [S.basicSet_path_mul_path, Γ.s_comp h]; simp [h])).symm
  have hck3 : ∀ μ : Λ,
      star (steinbergS R S hpf μ) * steinbergS R S hpf μ = steinbergS R S hpf (Γ.s μ) := fun μ ↦ by
    rw [steinbergS, steinbergS, SteinbergAlgebra.star_indicatorBasic, inv_one]
    exact indicatorBasic_mul_eq_indicatorBasic R S hpf
      (by rw [S.basicSet_star_path_mul_path_self μ, Γ.s_s])
  refine
    { kp :=
        { partial_isometry := IsKumjianPaskFamily.partial_isometry_of_ck2_ck3 hck2 hck3
          ck1_idem := fun {v} hv ↦ by
            rw [steinbergS, Γ.s_of_d_eq_zero hv]
            exact indicatorBasic_mul_eq_indicatorBasic R S hpf
              (by rw [S.basicSet_vertex_mul_vertex hv hv]; simp)
          ck1_star := fun {v} hv ↦ by
            rw [steinbergS, Γ.s_of_d_eq_zero hv, SteinbergAlgebra.star_indicatorBasic, inv_one]
          ck1_orth := fun {v w} hv hw hne ↦ by
            rw [steinbergS, steinbergS, Γ.s_of_d_eq_zero hv, Γ.s_of_d_eq_zero hw]
            exact indicatorBasic_mul_eq_zero R S hpf
              (by rw [S.basicSet_vertex_mul_vertex hv hw]; simp [hne])
          ck2 := hck2
          ck3 := hck3
          ck3_orth := fun {μ ν} hd hne ↦ by
            rw [steinbergS, steinbergS, SteinbergAlgebra.star_indicatorBasic, inv_one]
            exact indicatorBasic_mul_eq_zero R S hpf
              (S.basicSet_star_path_mul_path_of_d_eq_of_ne hd hne)
          ck4 := fun {v} hv n ↦ by
            rw [steinbergS, Γ.s_of_d_eq_zero hv, SteinbergAlgebra.indicatorBasic,
              SteinbergAlgebra.indicatorBisection_eq_sum_of_biUnion (Γ.rowSlice v n)
                (fun μ ↦ S.basicSet μ 1 μ)
                (fun μ _ ↦ IsCompactOpenBisection.basicSet hpf μ 1 μ)
                (S.pairwiseDisjoint_basicSet_vertex_rowSlice hv n) _
                (S.basicSet_vertex_eq_biUnion_rowSlice hv n),
              Finset.sum_attach (Γ.rowSlice v n)
                (fun μ ↦ SteinbergAlgebra.indicatorBisection R S hpf (S.basicSet μ 1 μ)
                  (IsCompactOpenBisection.basicSet hpf μ 1 μ))]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [steinbergS, SteinbergAlgebra.star_indicatorBasic, inv_one]
            exact (indicatorBasic_mul_eq_indicatorBasic R S hpf
              (S.basicSet_path_mul_star_path μ)).symm }
      u_of_d_ne_zero := fun g hv ↦ by simp [steinbergU, hv]
      u_one := fun {v} hv ↦ by
        simp [steinbergU, hv, S.one_act, steinbergS, Γ.s_of_d_eq_zero hv]
      star_u := fun {v} hv g ↦ by
        have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act, hv]
        simp [steinbergU, hv, hgv, SteinbergAlgebra.star_indicatorBasic]
      u_mul_s := fun {v} hv g μ ↦ by
        rw [steinbergU, steinbergS]; simp only [hv, ↓reduceIte]
        split_ifs with hvr
        · have hgs : Γ.d (S.act g (Γ.s μ)) = 0 := by rw [S.d_act]; exact Γ.d_s μ
          rw [steinbergS, steinbergU]; simp only [hgs, ↓reduceIte,
            SteinbergAlgebra.indicatorBasic,
            SteinbergAlgebra.indicatorBisection_mul_indicatorBisection]
          exact SteinbergAlgebra.indicatorBisection_congr _ _
            (by rw [S.basicSet_u_mul_path hv g μ]; simp [hvr])
        · exact indicatorBasic_mul_eq_zero R S hpf
            (by rw [S.basicSet_u_mul_path hv g μ]; simp [hvr])
      u_mul_u := fun {v w} hv hw g h ↦ by
        rw [steinbergU, steinbergU]; simp only [hv, hw, ↓reduceIte]
        split_ifs with hvw
        · rw [steinbergU]; simp only [hv, ↓reduceIte]
          exact indicatorBasic_mul_eq_indicatorBasic R S hpf
            (by rw [S.basicSet_u_mul_u hv hw g h]; simp [hvw])
        · exact indicatorBasic_mul_eq_zero R S hpf
            (by rw [S.basicSet_u_mul_u hv hw g h]; simp [hvw]) }

/-- Canonical non-unital $*$-algebra homomorphism
$\phi : \mathrm{EP}_R(G, \Lambda) \to⋆ₙₐ[R] A_R(\mathcal{G}_{G, \Lambda})$
(Theorem 5.5, `main.tex:491-501`). -/
noncomputable def epToSteinberg :
    ExelPardoAlgebra R S →⋆ₙₐ[R] SteinbergAlgebra R S hpf :=
  ExelPardoAlgebra.lift (steinbergS R S hpf) (steinbergU R S hpf)
    (isExelPardoFamily_steinberg R S hpf)

@[simp]
theorem epToSteinberg_s (μ : Λ) :
    epToSteinberg R S hpf (ExelPardoAlgebra.s R S μ) =
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 (Γ.s μ) :=
  ExelPardoAlgebra.lift_s _ _ _ μ

@[simp]
theorem epToSteinberg_u {v : Λ} (hv : Γ.d v = 0) (g : G) :
    epToSteinberg R S hpf (ExelPardoAlgebra.u R S v g) =
      SteinbergAlgebra.indicatorBasic R S hpf v g (S.act g⁻¹ v) := by
  simp [epToSteinberg, steinbergU, hv]

/-- Image of a spanning monomial under $\phi$ (`main.tex:503`):
$\phi(s_\mu u_{s(\mu), g} s_\nu^*) = 1_{Z(\mu, g, \nu)}$ for all $\mu, \nu \in \Lambda$ and
$g \in G$. -/
@[simp]
theorem epToSteinberg_monomial (μ : Λ) (g : G) (ν : Λ) :
    epToSteinberg R S hpf (ExelPardoAlgebra.monomial R S μ g ν) =
      SteinbergAlgebra.indicatorBasic R S hpf μ g ν := by
  by_cases hμν : Γ.s μ = S.act g (Γ.s ν)
  · rw [ExelPardoAlgebra.monomial_def, map_mul, map_mul, map_star,
      epToSteinberg_s, epToSteinberg_u R S hpf (Γ.d_s μ), epToSteinberg_s]
    have hgν : S.act g⁻¹ (Γ.s μ) = Γ.s ν := by rw [hμν, S.act_inv_act]
    rw [hgν, SteinbergAlgebra.indicatorBasic, SteinbergAlgebra.indicatorBasic,
      SteinbergAlgebra.indicatorBasic, SteinbergAlgebra.star_indicatorBisection,
      SteinbergAlgebra.indicatorBisection_mul_indicatorBisection,
      SteinbergAlgebra.indicatorBisection_mul_indicatorBisection]
    exact SteinbergAlgebra.indicatorBisection_congr _ _ (S.basicSet_mul_basicSet_factor hμν).symm
  · have hzero : ExelPardoAlgebra.monomial R S μ g ν = 0 := by
      by_contra hne
      rw [ExelPardoAlgebra.monomial_def] at hne
      exact hμν ((ExelPardoAlgebra.isExelPardoFamily R S).source_eq_of_s_mul_u_mul_star_s_ne_zero
        (Γ.d_s μ) hne).2
    rw [hzero, map_zero, SteinbergAlgebra.indicatorBasic_eq_zero_of_ne hμν]

/-- Uniqueness of the $*$-homomorphism $\phi$ on generators (Theorem 5.5, `main.tex:492-494`). -/
theorem epToSteinberg_unique
    (φ : ExelPardoAlgebra R S →⋆ₙₐ[R] SteinbergAlgebra R S hpf)
    (hs : ∀ μ : Λ, φ (ExelPardoAlgebra.s R S μ) =
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 (Γ.s μ))
    (hu : ∀ {v : Λ}, Γ.d v = 0 → ∀ g : G, φ (ExelPardoAlgebra.u R S v g) =
      SteinbergAlgebra.indicatorBasic R S hpf v g (S.act g⁻¹ v)) :
    φ = epToSteinberg R S hpf :=
  ExelPardoAlgebra.lift_unique _ _ _ φ hs fun {v} hv g ↦ by simp [hu hv g, steinbergU, hv]

/-- Surjectivity of $\phi : \mathrm{EP}_R(G, \Lambda) \to A_R(\mathcal{G}_{G, \Lambda})$
(Theorem 5.5, `main.tex:502-504`). -/
theorem epToSteinberg_surjective : Function.Surjective (epToSteinberg R S hpf) := by
  intro f
  induction f using SteinbergAlgebra.induction_basic with
  | basic μ g ν _ =>
    exact ⟨ExelPardoAlgebra.monomial R S μ g ν, epToSteinberg_monomial R S hpf μ g ν⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨a, rfl⟩; rcases ihy with ⟨b, rfl⟩; exact ⟨a + b, map_add _ a b⟩
  | smul r x ih =>
    rcases ih with ⟨a, rfl⟩; exact ⟨r • a, map_smul _ r a⟩

/-- Injectivity of $\phi : \mathrm{EP}_R(G, \Lambda) \to A_R(\mathcal{G}_{G, \Lambda})$
via Theorem 4.2 and Lemma 5.4 (Theorem 5.5, `main.tex:506-508`). -/
theorem epToSteinberg_injective : Function.Injective (epToSteinberg R S hpf) := by
  classical
  refine ExelPardoAlgebra.graded_uniqueness_of_decomposition
    (SteinbergAlgebra.homogSubmodule R S hpf) (epToSteinberg R S hpf) ?_ ?_
  · intro n a ha
    change a ∈ Submodule.span R
      { x | ∃ (μ : Λ) (g : G) (ν : Λ),
        Γ.s μ = S.act g (Γ.s ν) ∧ degToInt (Γ.d μ) - degToInt (Γ.d ν) = n ∧
        x = ExelPardoAlgebra.monomial R S μ g ν } at ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨μ, g, ν, _, hd, rfl⟩
      rw [epToSteinberg_monomial]
      intro γ hγ
      rw [SteinbergAlgebra.indicatorBasic_val] at hγ
      have hmem : γ ∈ S.basicSet μ g ν := by
        by_contra hnot; exact hγ (Set.indicator_of_notMem hnot _)
      exact (S.degCocycle_of_mem_basicSet hmem).trans hd
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
    | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih
  · intro v w hv F r hact hne hzero
    apply hne
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hw_eq : S.act g⁻¹ v = w := hact g hg
    have hw : Γ.d w = 0 := by rw [← hw_eq, S.d_act, hv]
    have hvw : Γ.s v = S.act g (Γ.s w) := by
      rw [Γ.s_of_d_eq_zero hv, Γ.s_of_d_eq_zero hw, ← hw_eq, S.act_act_inv]
    obtain ⟨α, hα⟩ := S.basicSet_nonempty hvw
    have heval : (epToSteinberg R S hpf (∑ h ∈ F, r h • ExelPardoAlgebra.u R S v h)).val α = 0 :=
      by rw [hzero]; rfl
    rw [map_sum, SteinbergAlgebra.finset_sum_val] at heval
    have hterm : ∀ h ∈ F,
        (epToSteinberg R S hpf (r h • ExelPardoAlgebra.u R S v h)).val α =
          if h = g then r g else 0 := by
      intro h hh
      rw [map_smul, SteinbergAlgebra.smul_val, epToSteinberg_u R S hpf hv h, hact h hh,
        SteinbergAlgebra.indicatorBasic_val]
      by_cases hhg : h = g
      · subst hhg; simp [Set.indicator_of_mem hα]
      · simp only [hhg, ↓reduceIte]
        have hdisj : Disjoint (S.basicSet v h w) (S.basicSet v g w) :=
          hpf.basicSet_disjoint_of_ne v w hhg
        rw [Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hα), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' F g] at heval
    simp only [hg, ↓reduceIte] at heval
    rw [heval, zero_smul]

/-- Theorem 5.5 (, `main.tex:491-509`):
When $(G, \Lambda)$ is a pseudo-free self-similar $k$-graph, there is a unique $*$-algebra
isomorphism $\phi : \mathrm{EP}_R(G, \Lambda) \simeq⋆ₐ[R] A_R(\mathcal{G}_{G, \Lambda})$
sending $s_\mu \mapsto 1_{Z(\mu, e_G, s(\mu))}$ and $u_{v, g} \mapsto 1_{Z(v, g, g^{-1} \cdot v)}$.
-/
noncomputable def exelPardoStarAlgEquivSteinberg :
    ExelPardoAlgebra R S ≃⋆ₐ[R] SteinbergAlgebra R S hpf :=
  { Equiv.ofBijective (epToSteinberg R S hpf)
      ⟨epToSteinberg_injective R S hpf, epToSteinberg_surjective R S hpf⟩ with
    map_mul' := map_mul (epToSteinberg R S hpf)
    map_add' := map_add (epToSteinberg R S hpf)
    map_star' := map_star (epToSteinberg R S hpf)
    map_smul' := map_smul (epToSteinberg R S hpf) }

@[simp]
theorem exelPardoStarAlgEquivSteinberg_apply (a : ExelPardoAlgebra R S) :
    exelPardoStarAlgEquivSteinberg R S hpf a = epToSteinberg R S hpf a := by rfl

theorem exelPardoStarAlgEquivSteinberg_s (μ : Λ) :
    exelPardoStarAlgEquivSteinberg R S hpf (ExelPardoAlgebra.s R S μ) =
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 (Γ.s μ) :=
  epToSteinberg_s R S hpf μ

theorem exelPardoStarAlgEquivSteinberg_u {v : Λ} (hv : Γ.d v = 0) (g : G) :
    exelPardoStarAlgEquivSteinberg R S hpf (ExelPardoAlgebra.u R S v g) =
      SteinbergAlgebra.indicatorBasic R S hpf v g (S.act g⁻¹ v) :=
  epToSteinberg_u R S hpf hv g

theorem exelPardoStarAlgEquivSteinberg_monomial (μ : Λ) (g : G) (ν : Λ) :
    exelPardoStarAlgEquivSteinberg R S hpf (ExelPardoAlgebra.monomial R S μ g ν) =
      SteinbergAlgebra.indicatorBasic R S hpf μ g ν :=
  epToSteinberg_monomial R S hpf μ g ν

theorem exelPardoStarAlgEquivSteinberg_unique
    (e : ExelPardoAlgebra R S ≃⋆ₐ[R] SteinbergAlgebra R S hpf)
    (hs : ∀ μ : Λ, e (ExelPardoAlgebra.s R S μ) =
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 (Γ.s μ))
    (hu : ∀ {v : Λ}, Γ.d v = 0 → ∀ g : G, e (ExelPardoAlgebra.u R S v g) =
      SteinbergAlgebra.indicatorBasic R S hpf v g (S.act g⁻¹ v)) :
    e = exelPardoStarAlgEquivSteinberg R S hpf :=
  StarAlgEquiv.ext fun a ↦
    DFunLike.congr_fun (epToSteinberg_unique R S hpf e.toNonUnitalStarAlgHom hs hu) a

/-- Corollary of Theorem 5.5 (`main.tex:494`): when $(G, \Lambda)$ is pseudo-free,
$r s_\mu \neq 0$ in $\mathrm{EP}_R(G, \Lambda)$ for all $r \in R \setminus \{0\}$ and
$\mu \in \Lambda$. -/
theorem smul_s_ne_zero_of_pseudoFree (hpf : S.IsPseudoFree) {r : R} (hr : r ≠ 0) (μ : Λ) :
    r • ExelPardoAlgebra.s R S μ ≠ 0 := by
  intro hzero
  obtain ⟨α, hα⟩ := S.basicSet_nonempty (μ := μ) (g := 1) (ν := Γ.s μ) (by rw [Γ.s_s, S.one_act])
  have heval : (epToSteinberg R S hpf (r • ExelPardoAlgebra.s R S μ)).val α = 0 := by
    rw [hzero, map_zero, SteinbergAlgebra.zero_val]
  rw [map_smul, SteinbergAlgebra.smul_val, epToSteinberg_s,
    SteinbergAlgebra.indicatorBasic_val, Set.indicator_of_mem hα, mul_one] at heval
  exact hr heval

/-- Corollary of Theorem 5.5 (`main.tex:494`): when $(G, \Lambda)$ is pseudo-free,
$r u_{v, g} \neq 0$ in $\mathrm{EP}_R(G, \Lambda)$ for all $r \in R \setminus \{0\}$,
$v \in \Lambda^0$, and $g \in G$. -/
theorem smul_u_ne_zero_of_pseudoFree (hpf : S.IsPseudoFree) {r : R} (hr : r ≠ 0)
    {v : Λ} (hv : Γ.d v = 0) (g : G) :
    r • ExelPardoAlgebra.u R S v g ≠ 0 := by
  intro hzero
  have hvs : Γ.s v = S.act g (Γ.s (S.act g⁻¹ v)) := by
    rw [Γ.s_of_d_eq_zero hv, Γ.s_of_d_eq_zero (by rw [S.d_act, hv]), S.act_act_inv]
  obtain ⟨α, hα⟩ := S.basicSet_nonempty hvs
  have heval : (epToSteinberg R S hpf (r • ExelPardoAlgebra.u R S v g)).val α = 0 := by
    rw [hzero, map_zero, SteinbergAlgebra.zero_val]
  rw [map_smul, SteinbergAlgebra.smul_val, epToSteinberg_u R S hpf hv g,
    SteinbergAlgebra.indicatorBasic_val, Set.indicator_of_mem hα, mul_one] at heval
  exact hr heval

end SteinbergTheorem

/-! ## Section 6: Conditional expectation $\mathcal{E}$ (`main.tex:562-564`) -/

namespace SteinbergAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {hpf : S.IsPseudoFree}

private theorem restrictUnitSpace_mem_steinbergSubmodule (f : SteinbergAlgebra R S hpf) :
    Set.indicator (EPGroupoid.unitSpace S) f.val ∈ steinbergSubmodule R S := by
  refine indicator_subset_mem_steinbergSubmodule _ (fun μ g ν ↦ ?_) f
  by_cases hcond : μ = ν ∧ g = 1
  · rcases hcond with ⟨rfl, rfl⟩; exact Or.inl (S.basicSet_self_subset_unitSpace μ)
  · exact Or.inr (hpf.basicSet_disjoint_unitSpace_of_ne hcond)

variable (R S hpf)

/-- Conditional expectation $\mathcal{E}(f) = f|_{\mathcal{G}_{G, \Lambda}^{(0)}}$ on
$A_R(\mathcal{G}_{G, \Lambda})$ (`main.tex:562`). -/
noncomputable def restrictUnitSpace :
    SteinbergAlgebra R S hpf →ₗ[R] SteinbergAlgebra R S hpf where
  toFun f := ⟨Set.indicator (EPGroupoid.unitSpace S) f.val,
    by exact restrictUnitSpace_mem_steinbergSubmodule f⟩
  map_add' x y := ext fun γ ↦ by by_cases hu : γ ∈ EPGroupoid.unitSpace S <;> simp [hu]
  map_smul' r x := ext fun γ ↦ by by_cases hu : γ ∈ EPGroupoid.unitSpace S <;> simp [hu]

variable {R S hpf}

@[simp]
theorem restrictUnitSpace_val (f : SteinbergAlgebra R S hpf) (γ : EPGroupoid S) :
    (restrictUnitSpace R S hpf f).val γ = Set.indicator (EPGroupoid.unitSpace S) f.val γ := by rfl

theorem restrictUnitSpace_indicatorBasic [DecidableEq G] (μ : Λ) (g : G) (ν : Λ) :
    restrictUnitSpace R S hpf (indicatorBasic R S hpf μ g ν) =
      if μ = ν ∧ g = 1 then indicatorBasic R S hpf μ 1 μ else 0 := by
  ext γ
  rw [restrictUnitSpace_val, indicatorBasic_val, Set.indicator_indicator, Set.inter_comm,
    hpf.basicSet_inter_unitSpace μ g ν]
  split_ifs <;> simp

theorem restrictUnitSpace_idempotent (f : SteinbergAlgebra R S hpf) :
    restrictUnitSpace R S hpf (restrictUnitSpace R S hpf f) =
      restrictUnitSpace R S hpf f := by
  ext γ; rw [restrictUnitSpace_val, restrictUnitSpace_val]
  by_cases hu : γ ∈ EPGroupoid.unitSpace S <;> simp [hu]

theorem restrictUnitSpace_star (f : SteinbergAlgebra R S hpf) :
    restrictUnitSpace R S hpf (star f) = star (restrictUnitSpace R S hpf f) := by
  ext γ; rw [restrictUnitSpace_val, star_val, restrictUnitSpace_val]
  have hinv : γ.inv ∈ EPGroupoid.unitSpace S ↔ γ ∈ EPGroupoid.unitSpace S := by
    simp [EPGroupoid.mem_unitSpace_iff, eq_comm]
  by_cases hγ : γ ∈ EPGroupoid.unitSpace S
  · simp [hγ, hinv.mpr hγ]
  · simp [hγ, mt hinv.mp hγ]

end SteinbergAlgebra

namespace ExelPardoAlgebra

variable (R : Type w) [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)

/-- The diagonal $R$-submodule $D := \mathrm{span}_R \{s_\mu s_\mu^* : \mu \in \Lambda\}$
of $\mathrm{EP}_R(G, \Lambda)$ (`main.tex:562`). -/
noncomputable def diagonalSubmodule : Submodule R (ExelPardoAlgebra R S) :=
  Submodule.span R { x | ∃ μ : Λ, x = s R S μ * star (s R S μ) }

/-- The conditional expectation $\mathcal{E} : \mathrm{EP}_R(G, \Lambda) \toₗ[R]
\mathrm{EP}_R(G, \Lambda)$ induced by restriction to $\mathcal{G}_{G, \Lambda}^{(0)}$ under
Theorem 5.5 (`main.tex:562-564`). -/
noncomputable def condExp (hpf : S.IsPseudoFree) :
    ExelPardoAlgebra R S →ₗ[R] ExelPardoAlgebra R S where
  toFun a :=
    (exelPardoStarAlgEquivSteinberg R S hpf).symm
      (SteinbergAlgebra.restrictUnitSpace R S hpf
        (exelPardoStarAlgEquivSteinberg R S hpf a))
  map_add' a b := by simp
  map_smul' r a := by simp

theorem condExp_apply (hpf : S.IsPseudoFree) (a : ExelPardoAlgebra R S) :
    condExp R S hpf a =
      (exelPardoStarAlgEquivSteinberg R S hpf).symm
        (SteinbergAlgebra.restrictUnitSpace R S hpf
          (exelPardoStarAlgEquivSteinberg R S hpf a)) := by rfl

/-- Evaluation of $\mathcal{E}$ on spanning monomials (`main.tex:563`):
$\mathcal{E}(s_\mu u_{s(\mu), g} s_\nu^*) = \delta_{\mu, \nu}\delta_{g, e_G} s_\mu s_\mu^*$. -/
theorem condExp_monomial [DecidableEq G] (hpf : S.IsPseudoFree) (μ : Λ) (g : G) (ν : Λ) :
    condExp R S hpf (monomial R S μ g ν) =
      if μ = ν ∧ g = 1 then s R S μ * star (s R S μ) else 0 := by
  apply (exelPardoStarAlgEquivSteinberg R S hpf).injective
  change exelPardoStarAlgEquivSteinberg R S hpf (condExp R S hpf (monomial R S μ g ν)) =
    exelPardoStarAlgEquivSteinberg R S hpf
      (if μ = ν ∧ g = 1 then s R S μ * star (s R S μ) else 0)
  rw [condExp_apply, StarAlgEquiv.apply_symm_apply, exelPardoStarAlgEquivSteinberg_monomial,
    SteinbergAlgebra.restrictUnitSpace_indicatorBasic]
  split_ifs with hcond
  · rw [map_mul, map_star, exelPardoStarAlgEquivSteinberg_s,
      SteinbergAlgebra.star_indicatorBasic, inv_one]
    exact (indicatorBasic_mul_eq_indicatorBasic R S hpf (S.basicSet_path_mul_star_path μ)).symm
  · rw [map_zero]

/-- Evaluation of $\mathcal{E}$ on vertex-group generators $u_{v, g}$ ($v \in \Lambda^0$):
$\mathcal{E}(u_{v, g}) = \delta_{g, e_G} s_v$. -/
theorem condExp_u [DecidableEq G] (hpf : S.IsPseudoFree) {v : Λ} (hv : Γ.d v = 0) (g : G) :
    condExp R S hpf (u R S v g) = if g = 1 then s R S v else 0 := by
  have heq : u R S v g = monomial R S v g (S.act g⁻¹ v) := by
    rw [monomial_def, Γ.s_of_d_eq_zero hv, ← (isExelPardoFamily R S).u_eq_monomial hv g]
  rw [heq, condExp_monomial]
  by_cases hg : g = 1
  · subst hg
    simp only [inv_one, S.one_act, and_self, ↓reduceIte,
      (isExelPardoFamily R S).kp.ck1_star hv, (isExelPardoFamily R S).kp.ck1_idem hv]
  · simp [hg]

/-- The image of $\mathcal{E}$ lies in the diagonal submodule $D = \mathrm{span}_R
\{s_\mu s_\mu^* : \mu \in \Lambda\}$ (`main.tex:562-563`). -/
theorem condExp_mem_diagonal (hpf : S.IsPseudoFree) (a : ExelPardoAlgebra R S) :
    condExp R S hpf a ∈ diagonalSubmodule R S := by
  classical
  have ha : a ∈ spanMonomials R S := by rw [span_monomials_eq_top]; trivial
  change a ∈ Submodule.span R (spanningMonomialSet R S) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, _, rfl⟩
    rw [condExp_monomial]
    split_ifs
    · exact Submodule.subset_span ⟨μ, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

/-- $\mathcal{E}$ fixes every element of the diagonal submodule $D$. -/
theorem condExp_of_mem_diagonal (hpf : S.IsPseudoFree) {d : ExelPardoAlgebra R S}
    (hd : d ∈ diagonalSubmodule R S) :
    condExp R S hpf d = d := by
  classical
  induction hd using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, rfl⟩
    have hmon : s R S μ * star (s R S μ) = monomial R S μ 1 μ := by
      rw [monomial_def, (isExelPardoFamily R S).u_one (Γ.d_s μ),
        (isExelPardoFamily R S).kp.s_mul_s_source]
    conv_lhs => rw [hmon]
    rw [condExp_monomial]; simp
  | zero => rw [map_zero]
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy]
  | smul r x _ ih => rw [map_smul, ih]

/-- $\mathcal{E}$ is idempotent: $\mathcal{E}(\mathcal{E}(a)) = \mathcal{E}(a)$. -/
theorem condExp_idempotent (hpf : S.IsPseudoFree) (a : ExelPardoAlgebra R S) :
    condExp R S hpf (condExp R S hpf a) = condExp R S hpf a := by
  rw [condExp_apply, condExp_apply, StarAlgEquiv.apply_symm_apply,
    SteinbergAlgebra.restrictUnitSpace_idempotent]

/-- $\mathcal{E}$ commutes with the involution: $\mathcal{E}(a^*) = \mathcal{E}(a)^*$. -/
theorem condExp_star (hpf : S.IsPseudoFree) (a : ExelPardoAlgebra R S) :
    condExp R S hpf (star a) = star (condExp R S hpf a) := by
  rw [condExp_apply, condExp_apply, map_star, SteinbergAlgebra.restrictUnitSpace_star, map_star]

end ExelPardoAlgebra

end

end Papers.arxiv_2202_06906
