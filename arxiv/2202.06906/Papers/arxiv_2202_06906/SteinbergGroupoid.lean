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

public import Papers.arxiv_2202_06906.Families
import all Papers.arxiv_2202_06906.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# Section 5 (Part 1a): The Groupoid $\mathcal{G}_{G, \Lambda}$ of a Self-Similar $k$-Graph

This module formalizes the algebraic groupoid structure in Section 5 (`main.tex:433-489`) of
Hossein Larki, *Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v1`):

* The tail group $Q(\mathbb{N}^k, G) = C(\mathbb{N}^k, G)/\!\sim$, shift automorphisms
  $\mathcal{T}_z \in \mathrm{Aut}(Q(\mathbb{N}^k, G))$ ($z \in \mathbb{Z}^k$), and the semidirect
  product $\Gamma = Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$ (`main.tex:435-443`).
* The infinite-path $1$-cocycle $\varphi(g, x) \in C(\mathbb{N}^k, G)$ and its tail-group class
  $[\varphi(g, x)] \in Q(\mathbb{N}^k, G)$ (`main.tex:445-453`), together with its shift and
  concatenation identities (`[li18, Lemma 5.1]`).
* Definition 5.1 (, `main.tex:455-460`): pseudo-freeness of $(G, \Lambda)$ and
  the cancellation properties `[li18, Lemma 5.6, Corollary 5.6]`.
* Definition 5.2 (`main.tex:462-473`): the subgroupoid
  $\mathcal{G}_{G, \Lambda} \subseteq \Lambda^\infty \times
  (Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k) \times \Lambda^\infty$, its basic sets
  $Z(\mu, g, \nu)$, Lemma 5.4 (, `main.tex:483-489`), refinement at degree $m$,
  and finite disjoint union decompositions of intersections and differences of basic sets.
-/

namespace Papers.arxiv_2202_06906

universe u v w

public section

private theorem degToInt_apply {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    degToInt n i = (n i : ℤ) := rfl

/-! ## Tail group $Q(\mathbb{N}^k, G)$ and semidirect product $\Gamma$ (`main.tex:435-443`) -/

/-- The group $C(\mathbb{N}^k, G)$ of all maps $\mathbb{N}^k \to G$ under pointwise
multiplication (`main.tex:435`). -/
abbrev TailMap (G : Type v) (k : ℕ) : Type v :=
  (Fin k → ℕ) → G

/-- Tail equivalence $f \sim g$ on $C(\mathbb{N}^k, G)$: there exists $n_0 \in \mathbb{N}^k$ such
that $f(n) = g(n)$ for all $n \ge n_0$ (`main.tex:435`). -/
def TailEquiv {G : Type v} {k : ℕ} (f g : TailMap G k) : Prop :=
  ∃ n₀ : Fin k → ℕ, ∀ n : Fin k → ℕ, n₀ ≤ n → f n = g n

theorem tailEquiv_refl {G : Type v} {k : ℕ} (f : TailMap G k) : TailEquiv f f :=
  ⟨0, fun _ _ ↦ rfl⟩

theorem tailEquiv_symm {G : Type v} {k : ℕ} {f g : TailMap G k} (h : TailEquiv f g) :
    TailEquiv g f := by
  rcases h with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).symm⟩

theorem tailEquiv_trans {G : Type v} {k : ℕ} {f g h : TailMap G k}
    (hfg : TailEquiv f g) (hgh : TailEquiv g h) : TailEquiv f h := by
  rcases hfg with ⟨n₁, hn₁⟩
  rcases hgh with ⟨n₂, hn₂⟩
  exact ⟨n₁ ⊔ n₂, fun n hn ↦
    (hn₁ n (le_trans le_sup_left hn)).trans (hn₂ n (le_trans le_sup_right hn))⟩

/-- Setoid on $C(\mathbb{N}^k, G)$ defined by tail equivalence `TailEquiv`. -/
def tailSetoid (G : Type v) (k : ℕ) : Setoid (TailMap G k) where
  r := TailEquiv
  iseqv := ⟨tailEquiv_refl, tailEquiv_symm, tailEquiv_trans⟩

/-- The tail group $Q(\mathbb{N}^k, G) := C(\mathbb{N}^k, G) / \!\sim$ (`main.tex:435`). -/
def TailGroup (G : Type v) (k : ℕ) : Type v :=
  Quotient (tailSetoid G k)

namespace TailGroup

variable {G : Type v} {k : ℕ}

/-- Canonical quotient projection $C(\mathbb{N}^k, G) \to Q(\mathbb{N}^k, G)$, $f \mapsto [f]$. -/
def mk (f : TailMap G k) : TailGroup G k :=
  Quotient.mk (tailSetoid G k) f

/-- Lift a function respecting `TailEquiv` to `TailGroup G k`. -/
def lift {α : Sort*} (f : TailMap G k → α)
    (h : ∀ a b, TailEquiv a b → f a = f b) : TailGroup G k → α :=
  Quotient.lift f h

/-- Lift a binary function respecting `TailEquiv` to `TailGroup G k`. -/
def lift₂ {α : Sort*} (f : TailMap G k → TailMap G k → α)
    (h : ∀ a₁ b₁ a₂ b₂, TailEquiv a₁ a₂ → TailEquiv b₁ b₂ → f a₁ b₁ = f a₂ b₂) :
    TailGroup G k → TailGroup G k → α :=
  Quotient.lift₂ f h

@[simp]
theorem lift_mk {α : Sort*} (f : TailMap G k → α)
    (h : ∀ a b, TailEquiv a b → f a = f b) (x : TailMap G k) :
    lift f h (mk x) = f x := by
  rfl

@[simp]
theorem lift₂_mk {α : Sort*} (f : TailMap G k → TailMap G k → α)
    (h : ∀ a₁ b₁ a₂ b₂, TailEquiv a₁ a₂ → TailEquiv b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (x y : TailMap G k) :
    lift₂ f h (mk x) (mk y) = f x y := by
  rfl

@[simp]
theorem mk_eq_mk_iff {f g : TailMap G k} :
    mk f = mk g ↔ TailEquiv f g := by
  exact Quotient.eq (r := tailSetoid G k)

@[elab_as_elim]
theorem ind {p : TailGroup G k → Prop} (h : ∀ f : TailMap G k, p (mk f))
    (q : TailGroup G k) : p q :=
  Quotient.ind h q

end TailGroup

/-- Group structure on $Q(\mathbb{N}^k, G)$ induced by pointwise multiplication on
$C(\mathbb{N}^k, G)$ (`main.tex:435`). -/
instance instGroupTailGroup (G : Type v) [Group G] (k : ℕ) : Group (TailGroup G k) where
  one := TailGroup.mk 1
  mul := TailGroup.lift₂ (fun f g ↦ TailGroup.mk (f * g)) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    apply TailGroup.mk_eq_mk_iff.mpr
    rcases hf with ⟨n₁, hn₁⟩
    rcases hg with ⟨n₂, hn₂⟩
    refine ⟨n₁ ⊔ n₂, fun n hn ↦ ?_⟩
    change f₁ n * g₁ n = f₂ n * g₂ n
    rw [hn₁ n (le_trans le_sup_left hn), hn₂ n (le_trans le_sup_right hn)]
  inv := TailGroup.lift (fun f ↦ TailGroup.mk f⁻¹) fun f₁ f₂ hf ↦ by
    apply TailGroup.mk_eq_mk_iff.mpr
    rcases hf with ⟨n₀, hn₀⟩
    refine ⟨n₀, fun n hn ↦ ?_⟩
    change (f₁ n)⁻¹ = (f₂ n)⁻¹
    rw [hn₀ n hn]
  mul_assoc a b c := by
    refine TailGroup.ind (fun f ↦ TailGroup.ind (fun g ↦ TailGroup.ind (fun h ↦ ?_) c) b) a
    exact congrArg TailGroup.mk (mul_assoc f g h)
  one_mul a := by
    refine TailGroup.ind (fun f ↦ ?_) a
    exact congrArg TailGroup.mk (one_mul f)
  mul_one a := by
    refine TailGroup.ind (fun f ↦ ?_) a
    exact congrArg TailGroup.mk (mul_one f)
  inv_mul_cancel a := by
    refine TailGroup.ind (fun f ↦ ?_) a
    exact congrArg TailGroup.mk (inv_mul_cancel f)

namespace TailGroup

variable {G : Type v} [Group G] {k : ℕ}

@[simp] theorem mk_one : mk (1 : TailMap G k) = 1 := by rfl
@[simp] theorem mk_mul (f g : TailMap G k) : mk (f * g) = mk f * mk g := by rfl
@[simp] theorem mk_inv (f : TailMap G k) : mk f⁻¹ = (mk f)⁻¹ := by rfl

end TailGroup

/-- The shift map $\mathcal{T}_z : C(\mathbb{N}^k, G) \to C(\mathbb{N}^k, G)$ for
$z \in \mathbb{Z}^k$ (`main.tex:436-442`):
$\mathcal{T}_z(f)(n) = f(n - z)$ if $n - z \ge 0$, and $e_G$ otherwise. -/
def shiftMap {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) (f : TailMap G k)
    (n : Fin k → ℕ) : G :=
  if ∀ i : Fin k, z i ≤ (n i : ℤ) then
    f (fun i ↦ ((n i : ℤ) - z i).toNat)
  else
    1

@[simp]
theorem shiftMap_one {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) :
    shiftMap z (1 : TailMap G k) = 1 := by
  ext n; simp [shiftMap]

theorem shiftMap_mul {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) (f g : TailMap G k) :
    shiftMap z (f * g) = shiftMap z f * shiftMap z g := by
  ext n
  change shiftMap z (f * g) n = shiftMap z f n * shiftMap z g n
  by_cases h : ∀ i : Fin k, z i ≤ (n i : ℤ) <;> simp [shiftMap, h]

theorem shiftMap_zero {G : Type v} [Group G] {k : ℕ} (f : TailMap G k) :
    shiftMap (0 : Fin k → ℤ) f = f := by
  ext n
  have h : ∀ i : Fin k, (0 : ℤ) ≤ (n i : ℤ) := fun i ↦ Int.natCast_nonneg (n i)
  simp [shiftMap, h]

private theorem int_le_toNat_cast (a : ℤ) : a ≤ (a.toNat : ℤ) := by
  by_cases h : 0 ≤ a
  · rw [Int.toNat_of_nonneg h]
  · rw [Int.toNat_of_nonpos (le_of_not_ge h)]; omega

theorem tailEquiv_shiftMap {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ)
    {f g : TailMap G k} (h : TailEquiv f g) :
    TailEquiv (shiftMap z f) (shiftMap z g) := by
  rcases h with ⟨n₀, hn₀⟩
  refine ⟨fun i ↦ n₀ i + (z i).toNat, fun n hn ↦ ?_⟩
  have hle : ∀ i : Fin k, z i ≤ (n i : ℤ) := fun i ↦ by
    have hni : n₀ i + (z i).toNat ≤ n i := hn i
    have hz := int_le_toNat_cast (z i)
    omega
  have hsub : n₀ ≤ fun i ↦ ((n i : ℤ) - z i).toNat := fun i ↦ by
    have hni : n₀ i + (z i).toNat ≤ n i := hn i
    have hz := int_le_toNat_cast (z i)
    have hcast : (((n i : ℤ) - z i).toNat : ℤ) = (n i : ℤ) - z i :=
      Int.toNat_of_nonneg (by omega)
    change n₀ i ≤ ((n i : ℤ) - z i).toNat
    omega
  simp only [shiftMap]
  split_ifs
  exact hn₀ _ hsub

theorem tailEquiv_shiftMap_add {G : Type v} [Group G] {k : ℕ}
    (z w : Fin k → ℤ) (f : TailMap G k) :
    TailEquiv (shiftMap (z + w) f) (shiftMap z (shiftMap w f)) := by
  refine ⟨fun i ↦ (z i).toNat + (w i).toNat, fun n hn ↦ ?_⟩
  have hzw : ∀ i : Fin k, (z + w) i ≤ (n i : ℤ) := fun i ↦ by
    have hni : (z i).toNat + (w i).toNat ≤ n i := hn i
    have hz := int_le_toNat_cast (z i)
    have hw := int_le_toNat_cast (w i)
    change z i + w i ≤ (n i : ℤ); omega
  have hz : ∀ i : Fin k, z i ≤ (n i : ℤ) := fun i ↦ by
    have hni : (z i).toNat + (w i).toNat ≤ n i := hn i
    have hz' := int_le_toNat_cast (z i); omega
  have hw : ∀ i : Fin k, w i ≤ (((n i : ℤ) - z i).toNat : ℤ) := fun i ↦ by
    have hni : (z i).toNat + (w i).toNat ≤ n i := hn i
    have hz' := int_le_toNat_cast (z i)
    have hw' := int_le_toNat_cast (w i)
    have hcast : (((n i : ℤ) - z i).toNat : ℤ) = (n i : ℤ) - z i :=
      Int.toNat_of_nonneg (by omega)
    omega
  simp only [shiftMap]
  split_ifs
  congr 1; funext i
  have hni : (z i).toNat + (w i).toNat ≤ n i := hn i
  have hz' := int_le_toNat_cast (z i)
  have hw' := int_le_toNat_cast (w i)
  have hcast : (((n i : ℤ) - z i).toNat : ℤ) = (n i : ℤ) - z i :=
    Int.toNat_of_nonneg (by omega)
  change ((n i : ℤ) - (z i + w i)).toNat = ((((n i : ℤ) - z i).toNat : ℤ) - w i).toNat
  rw [hcast]; congr 1; omega

private def shiftEnd {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) :
    TailGroup G k → TailGroup G k :=
  TailGroup.lift (fun f ↦ TailGroup.mk (shiftMap z f))
    (fun _ _ h ↦ TailGroup.mk_eq_mk_iff.mpr (tailEquiv_shiftMap z h))

private theorem shiftEnd_zero {G : Type v} [Group G] {k : ℕ} (q : TailGroup G k) :
    shiftEnd (0 : Fin k → ℤ) q = q := by
  refine TailGroup.ind (fun f ↦ ?_) q
  exact congrArg TailGroup.mk (shiftMap_zero f)

private theorem shiftEnd_add {G : Type v} [Group G] {k : ℕ}
    (z w : Fin k → ℤ) (q : TailGroup G k) :
    shiftEnd (z + w) q = shiftEnd z (shiftEnd w q) := by
  refine TailGroup.ind (fun f ↦ ?_) q
  exact TailGroup.mk_eq_mk_iff.mpr (tailEquiv_shiftMap_add z w f)

/-- The induced shift automorphism $\mathcal{T}_z \in \mathrm{Aut}(Q(\mathbb{N}^k, G))$ for
$z \in \mathbb{Z}^k$ (`main.tex:443`). -/
def shiftAut {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) : MulAut (TailGroup G k) where
  toFun := shiftEnd z
  invFun := shiftEnd (-z)
  left_inv q := by rw [← shiftEnd_add, neg_add_cancel, shiftEnd_zero]
  right_inv q := by rw [← shiftEnd_add, add_neg_cancel, shiftEnd_zero]
  map_mul' a b := by
    refine TailGroup.ind (fun f ↦ TailGroup.ind (fun g ↦ ?_) b) a
    rw [← TailGroup.mk_mul]
    exact congrArg TailGroup.mk (shiftMap_mul z f g)

@[simp]
theorem shiftAut_mk {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) (f : TailMap G k) :
    shiftAut z (TailGroup.mk f) = TailGroup.mk (shiftMap z f) := by
  rfl

@[simp]
theorem shiftAut_zero {G : Type v} [Group G] {k : ℕ} :
    shiftAut (G := G) (k := k) 0 = 1 := by
  ext q; exact shiftEnd_zero q

theorem shiftAut_add {G : Type v} [Group G] {k : ℕ} (z w : Fin k → ℤ) (q : TailGroup G k) :
    shiftAut (z + w) q = shiftAut z (shiftAut w q) :=
  shiftEnd_add z w q

theorem shiftAut_add_eq_trans {G : Type v} [Group G] {k : ℕ} (z w : Fin k → ℤ) :
    shiftAut (G := G) (k := k) (z + w) = (shiftAut w).trans (shiftAut z) := by
  ext q; exact shiftAut_add z w q

@[simp]
theorem shiftAut_neg {G : Type v} [Group G] {k : ℕ} (z : Fin k → ℤ) :
    shiftAut (G := G) (k := k) (-z) = (shiftAut z).symm := by
  ext q; rfl

theorem shiftAut_neg_shiftAut {G : Type v} [Group G] {k : ℕ}
    (z : Fin k → ℤ) (q : TailGroup G k) :
    shiftAut (-z) (shiftAut z q) = q := by
  rw [← shiftAut_add, neg_add_cancel, shiftAut_zero]; rfl

theorem shiftAut_shiftAut_neg {G : Type v} [Group G] {k : ℕ}
    (z : Fin k → ℤ) (q : TailGroup G k) :
    shiftAut z (shiftAut (-z) q) = q := by
  rw [← shiftAut_add, add_neg_cancel, shiftAut_zero]; rfl

/-- The semidirect product group $\Gamma := Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$
(`main.tex:443`). -/
@[ext]
structure TailSemidirect (G : Type v) [Group G] (k : ℕ) : Type v where
  /-- The tail-group coordinate $[f] \in Q(\mathbb{N}^k, G)$. -/
  tail : TailGroup G k
  /-- The degree coordinate $z \in \mathbb{Z}^k$. -/
  deg : Fin k → ℤ

/-- Group structure on $\Gamma = Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$:
$(a, z)(b, w) = (a \cdot \mathcal{T}_z(b), z + w)$ and
$(a, z)^{-1} = (\mathcal{T}_{-z}(a^{-1}), -z)$. -/
instance instGroupTailSemidirect (G : Type v) [Group G] (k : ℕ) :
    Group (TailSemidirect G k) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.tail * shiftAut a.deg b.tail, a.deg + b.deg⟩
  inv a := ⟨shiftAut (-a.deg) a.tail⁻¹, -a.deg⟩
  mul_assoc a b c := by
    apply TailSemidirect.ext
    · change (a.tail * shiftAut a.deg b.tail) * shiftAut (a.deg + b.deg) c.tail =
        a.tail * shiftAut a.deg (b.tail * shiftAut b.deg c.tail)
      rw [shiftAut_add, map_mul, mul_assoc]
    · exact add_assoc a.deg b.deg c.deg
  one_mul a := by
    apply TailSemidirect.ext
    · change 1 * shiftAut 0 a.tail = a.tail
      rw [one_mul, shiftAut_zero]; rfl
    · exact zero_add a.deg
  mul_one a := by
    apply TailSemidirect.ext
    · change a.tail * shiftAut a.deg 1 = a.tail
      rw [map_one, mul_one]
    · exact add_zero a.deg
  inv_mul_cancel a := by
    apply TailSemidirect.ext
    · change shiftAut (-a.deg) a.tail⁻¹ * shiftAut (-a.deg) a.tail = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    · exact neg_add_cancel a.deg

namespace TailSemidirect

variable {G : Type v} [Group G] {k : ℕ}

@[simp] theorem one_tail : (1 : TailSemidirect G k).tail = 1 := by rfl
@[simp] theorem one_deg : (1 : TailSemidirect G k).deg = 0 := by rfl
@[simp] theorem mul_tail (a b : TailSemidirect G k) :
    (a * b).tail = a.tail * shiftAut a.deg b.tail := by rfl
@[simp] theorem mul_deg (a b : TailSemidirect G k) : (a * b).deg = a.deg + b.deg := by rfl
@[simp] theorem inv_tail (a : TailSemidirect G k) :
    a⁻¹.tail = shiftAut (-a.deg) a.tail⁻¹ := by rfl
@[simp] theorem inv_deg (a : TailSemidirect G k) : a⁻¹.deg = -a.deg := by rfl

end TailSemidirect

/-! ## Infinite-path helpers -/

namespace KGraph.InfinitePath

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ] {Γ : KGraph k Λ}

private theorem prepend_congr {μ : Λ} {x y : Γ.InfinitePath} (hxy : x = y)
    (hx : Γ.s μ = x.r) (hy : Γ.s μ = y.r) :
    x.prepend μ hx = y.prepend μ hy := by
  subst hxy; rfl

theorem prepend_congr_path {μ₁ μ₂ : Λ} {x : Γ.InfinitePath} (hμ : μ₁ = μ₂)
    (h₁ : Γ.s μ₁ = x.r) (h₂ : Γ.s μ₂ = x.r) :
    x.prepend μ₁ h₁ = x.prepend μ₂ h₂ := by
  subst hμ; rfl

private theorem prepend_vertex {v : Λ} (hv : Γ.d v = 0) (x : Γ.InfinitePath) (h : Γ.s v = x.r) :
    x.prepend v h = x := by
  ext n
  have h1 := x.prepend_seg_zero_add v h n
  rw [hv, zero_add] at h1
  rw [h1]
  have hr : Γ.r (x.seg 0 n) = v := by rw [x.r_seg_zero, ← h, Γ.s_of_d_eq_zero hv]
  rw [← hr, Γ.r_comp_self]

/-- Associativity of prepending paths: $(\mu\nu) x = \mu (\nu x)$. -/
theorem prepend_comp (μ ν : Λ) (x : Γ.InfinitePath)
    (hμν : Γ.s μ = Γ.r ν) (hνx : Γ.s ν = x.r) :
    x.prepend (Γ.comp μ ν) (by rw [Γ.s_comp hμν, hνx]) =
      (x.prepend ν hνx).prepend μ (by rw [r_prepend, hμν]) := by
  ext n
  have hle : n ≤ Γ.d (Γ.comp μ ν) + n := fun i ↦ Nat.le_add_left (n i) _
  have hbig : (x.prepend (Γ.comp μ ν) (by rw [Γ.s_comp hμν, hνx])).seg 0
        (Γ.d (Γ.comp μ ν) + n) =
      ((x.prepend ν hνx).prepend μ (by rw [r_prepend, hμν])).seg 0
        (Γ.d (Γ.comp μ ν) + n) := by
    rw [prepend_seg_zero_add, Γ.d_comp hμν, add_assoc, prepend_seg_zero_add,
      prepend_seg_zero_add, Γ.comp_assoc hμν (by rw [hνx, x.r_seg_zero])]
  have h1 := (x.prepend (Γ.comp μ ν) (by rw [Γ.s_comp hμν, hνx])).prefixOf_seg_zero hle
  have h2 := ((x.prepend ν hνx).prepend μ (by rw [r_prepend, hμν])).prefixOf_seg_zero hle
  rw [← h1, ← h2, hbig]

end KGraph.InfinitePath

/-! ## Infinite-path cocycle $\varphi(g, x)$ and pseudo-freeness (`main.tex:445-460`) -/

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}
variable (S : SelfSimilarKGraph G Γ)

/-- The infinite-path cocycle map $\varphi(g, x) \in C(\mathbb{N}^k, G)$ defined by
$\varphi(g, x)(n) := \varphi(g, x(0, n))$ (`main.tex:445-446`). -/
def phiInf (g : G) (x : Γ.InfinitePath) : TailMap G k :=
  fun n ↦ S.phi g (x.seg 0 n)

@[simp]
theorem phiInf_apply (g : G) (x : Γ.InfinitePath) (n : Fin k → ℕ) :
    S.phiInf g x n = S.phi g (x.seg 0 n) := by rfl

/-- The tail-group class $[\varphi(g, x)] \in Q(\mathbb{N}^k, G)$ (`main.tex:452, 464`). -/
def phiInfClass (g : G) (x : Γ.InfinitePath) : TailGroup G k :=
  TailGroup.mk (S.phiInf g x)

theorem phiInfClass_def (g : G) (x : Γ.InfinitePath) :
    S.phiInfClass g x = TailGroup.mk (S.phiInf g x) := by rfl

@[simp]
theorem phiInfClass_one (x : Γ.InfinitePath) : S.phiInfClass 1 x = 1 := by
  rw [phiInfClass_def, ← TailGroup.mk_one]
  congr 1; ext n; exact S.phi_one (x.seg 0 n)

theorem phiInfClass_mul (g h : G) (x : Γ.InfinitePath) :
    S.phiInfClass (g * h) x =
      S.phiInfClass g (S.actInfinitePath h x) * S.phiInfClass h x := by
  rw [phiInfClass_def, phiInfClass_def, phiInfClass_def, ← TailGroup.mk_mul]
  congr 1; ext n
  change S.phi (g * h) (x.seg 0 n) =
    S.phi g ((S.actInfinitePath h x).seg 0 n) * S.phi h (x.seg 0 n)
  rw [S.actInfinitePath_seg_zero, S.phi_mul]

/-- Shift-concatenation identity for the infinite-path cocycle (`[li18, Lemma 5.1]`,
`main.tex:452`): $[\varphi(g, \mu x)] = \mathcal{T}_{d(\mu)}([\varphi(\varphi(g, \mu), x)])$. -/
theorem phiInfClass_prepend (g : G) (μ : Λ) (x : Γ.InfinitePath) (h : Γ.s μ = x.r) :
    S.phiInfClass g (x.prepend μ h) =
      shiftAut (degToInt (Γ.d μ)) (S.phiInfClass (S.phi g μ) x) := by
  rw [phiInfClass_def, phiInfClass_def, shiftAut_mk, TailGroup.mk_eq_mk_iff]
  refine ⟨Γ.d μ, fun n hn ↦ ?_⟩
  have hle : ∀ i : Fin k, degToInt (Γ.d μ) i ≤ (n i : ℤ) := fun i ↦ by
    have hni : Γ.d μ i ≤ n i := hn i
    rw [degToInt_apply]; omega
  simp only [phiInf_apply, shiftMap]
  split_ifs
  have hsub : (fun i ↦ ((n i : ℤ) - degToInt (Γ.d μ) i).toNat) = n - Γ.d μ := by
    ext i
    have hni : Γ.d μ i ≤ n i := hn i
    rw [degToInt_apply]
    change ((n i : ℤ) - (Γ.d μ i : ℤ)).toNat = n i - Γ.d μ i
    have hcast : (((n i : ℤ) - (Γ.d μ i : ℤ)).toNat : ℤ) = (n i : ℤ) - (Γ.d μ i : ℤ) :=
      Int.toNat_of_nonneg (by omega)
    omega
  rw [hsub]
  have hadd : Γ.d μ + (n - Γ.d μ) = n := by ext i; exact Nat.add_sub_of_le (hn i)
  conv_lhs => rw [← hadd]
  rw [x.prepend_seg_zero_add μ h (n - Γ.d μ), S.phi_comp g (by rw [h, x.r_seg_zero])]

/-- Shift identity for the infinite-path cocycle:
$[\varphi(\varphi(g, x(0, p)), x(p, \infty))] = \mathcal{T}_{-p}([\varphi(g, x)])$. -/
theorem phiInfClass_shift (g : G) (x : Γ.InfinitePath) (p : Fin k → ℕ) :
    S.phiInfClass (S.phi g (x.seg 0 p)) (x.shift p) =
      shiftAut (-degToInt p) (S.phiInfClass g x) := by
  have h := S.phiInfClass_prepend g (x.seg 0 p) (x.shift p) (x.r_shift p).symm
  rw [x.prepend_seg_zero_shift p, x.d_seg_zero p] at h
  rw [h, shiftAut_neg_shiftAut]

@[simp]
theorem phiInfClass_inv (g : G) (x : Γ.InfinitePath) :
    S.phiInfClass g⁻¹ (S.actInfinitePath g x) = (S.phiInfClass g x)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← S.phiInfClass_mul, inv_mul_cancel, S.phiInfClass_one]

/-- Definition 5.1 (, `main.tex:455-457`):
A self-similar $k$-graph $(G, \Lambda)$ is *pseudo-free* if for any $g \in G$ and
$\mu \in \Lambda$, $g \cdot \mu = \mu$ and $\varphi(g, \mu) = e_G$ imply $g = e_G$. -/
def IsPseudoFree : Prop :=
  ∀ (g : G) (μ : Λ), S.act g μ = μ → S.phi g μ = 1 → g = 1

namespace IsPseudoFree

variable {S}

/-- Cancellation for pseudo-free self-similar $k$-graphs (`[li18, Lemma 5.6]`, `main.tex:459-460`):
if $g \cdot \mu = h \cdot \mu$ and $\varphi(g, \mu) = \varphi(h, \mu)$, then $g = h$. -/
theorem eq_of_act_eq_of_phi_eq (hpf : S.IsPseudoFree) {g h : G} {μ : Λ}
    (hact : S.act g μ = S.act h μ) (hphi : S.phi g μ = S.phi h μ) : g = h := by
  have h1 : S.act (h⁻¹ * g) μ = μ := by rw [S.mul_act, hact, S.act_inv_act]
  have h2 : S.phi (h⁻¹ * g) μ = 1 := by
    rw [S.phi_mul, hact, S.phi_inv_act, hphi, inv_mul_cancel]
  exact (inv_mul_eq_one.mp (hpf (h⁻¹ * g) μ h1 h2)).symm

/-- Infinite-path cancellation for pseudo-free self-similar $k$-graphs (`[li18, Corollary 5.6]`,
`main.tex:488`): if $g \cdot x = h \cdot x$ and $[\varphi(g, x)] = [\varphi(h, x)]$, then
$g = h$. -/
theorem eq_of_actInfinitePath_eq_of_phiInfClass_eq (hpf : S.IsPseudoFree) {g h : G}
    {x : Γ.InfinitePath} (hact : S.actInfinitePath g x = S.actInfinitePath h x)
    (hphi : S.phiInfClass g x = S.phiInfClass h x) : g = h := by
  rw [phiInfClass_def, phiInfClass_def, TailGroup.mk_eq_mk_iff] at hphi
  rcases hphi with ⟨n₀, hn₀⟩
  have hact_n₀ : S.act g (x.seg 0 n₀) = S.act h (x.seg 0 n₀) := by
    have hseg := congrArg (fun y : Γ.InfinitePath ↦ y.seg 0 n₀) hact
    simpa [S.actInfinitePath_seg_zero] using hseg
  exact hpf.eq_of_act_eq_of_phi_eq hact_n₀ (hn₀ n₀ le_rfl)

end IsPseudoFree

/-! ## Definition 5.2: The groupoid $\mathcal{G}_{G, \Lambda}$ (`main.tex:462-473`) -/

/-- The ambient triple
$\big(\mu(g \cdot x);\; (\mathcal{T}_{d(\mu)}([\varphi(g, x)]), d(\mu) - d(\nu));\; \nu x\big)$
in $\Lambda^\infty \times (Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k) \times
\Lambda^\infty$ (`main.tex:464`). -/
noncomputable def epTriple (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    Γ.InfinitePath × TailSemidirect G k × Γ.InfinitePath :=
  ( (S.actInfinitePath g x).prepend μ (by rw [hμ, hx, S.r_actInfinitePath]),
    ⟨shiftAut (degToInt (Γ.d μ)) (S.phiInfClass g x),
      degToInt (Γ.d μ) - degToInt (Γ.d ν)⟩,
    x.prepend ν hx )

@[simp]
theorem epTriple_fst (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (S.epTriple μ ν g x hμ hx).1 =
      (S.actInfinitePath g x).prepend μ (by rw [hμ, hx, S.r_actInfinitePath]) := by rfl

@[simp]
theorem epTriple_snd_snd (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (S.epTriple μ ν g x hμ hx).2.2 = x.prepend ν hx := by rfl

/-- Refinement identity for `epTriple`: prepending $\alpha$ to $z$ shifts the basic
parameters $(\mu, g, \nu)$ to $(\mu(g \cdot \alpha), \varphi(g, \alpha), \nu\alpha)$. -/
theorem epTriple_prepend (μ ν α : Λ) (g : G) (z : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hνα : Γ.s ν = Γ.r α) (hαz : Γ.s α = z.r) :
    S.epTriple μ ν g (z.prepend α hαz) hμ (by rw [KGraph.InfinitePath.r_prepend, hνα]) =
      S.epTriple (Γ.comp μ (S.act g α)) (Γ.comp ν α) (S.phi g α) z
        (by
          have hs1 : Γ.s μ = Γ.r (S.act g α) := by rw [S.r_act, ← hνα, hμ]
          rw [Γ.s_comp hs1, Γ.s_comp hνα, S.s_act, S.phi_act_s])
        (by rw [Γ.s_comp hνα, hαz]) := by
  have hs1 : Γ.s μ = Γ.r (S.act g α) := by rw [S.r_act, ← hνα, hμ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [epTriple]
    refine (KGraph.InfinitePath.prepend_congr (S.actInfinitePath_prepend g α z hαz) _
      (by rw [KGraph.InfinitePath.r_prepend, hs1])).trans ?_
    exact (KGraph.InfinitePath.prepend_comp μ (S.act g α) _ hs1 _).symm
  · apply TailSemidirect.ext
    · dsimp [epTriple]
      rw [S.phiInfClass_prepend g α z hαz, Γ.d_comp hs1, S.d_act, degToInt_add, shiftAut_add]
    · dsimp [epTriple]
      rw [Γ.d_comp hs1, Γ.d_comp hνα, S.d_act, degToInt_add, degToInt_add]; abel
  · dsimp [epTriple]
    exact (KGraph.InfinitePath.prepend_comp ν α z hνα hαz).symm

/-- Matched-middle multiplication identity for `epTriple`. -/
theorem epTriple_mul_matched (μ₁ η σ₁ : Λ) (g₁ h₁ : G) (w : Γ.InfinitePath)
    (hμ₁ : Γ.s μ₁ = S.act g₁ (Γ.s η)) (hη : Γ.s η = S.act h₁ (Γ.s σ₁))
    (hw : Γ.s σ₁ = w.r) :
    let a := S.epTriple μ₁ η g₁ (S.actInfinitePath h₁ w) hμ₁
      (by rw [hη, hw, S.r_actInfinitePath])
    let b := S.epTriple η σ₁ h₁ w hη hw
    (a.1, a.2.1 * b.2.1, b.2.2) =
      S.epTriple μ₁ σ₁ (g₁ * h₁) w (by rw [hμ₁, hη, S.mul_act]) hw := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [epTriple]
    exact KGraph.InfinitePath.prepend_congr (S.mul_actInfinitePath g₁ h₁ w).symm _ _
  · apply TailSemidirect.ext
    · dsimp [epTriple]
      rw [TailSemidirect.mul_tail, ← shiftAut_add]
      have hdeg : (degToInt (Γ.d μ₁) - degToInt (Γ.d η)) + degToInt (Γ.d η) =
          degToInt (Γ.d μ₁) := by abel
      rw [hdeg, ← map_mul, S.phiInfClass_mul]
    · dsimp [epTriple]; rw [TailSemidirect.mul_deg, sub_add_sub_cancel]
  · rfl

/-- Membership predicate for the subgroupoid $\mathcal{G}_{G, \Lambda}$ (`main.tex:464`). -/
def IsEPGroupoidMem
    (t : Γ.InfinitePath × TailSemidirect G k × Γ.InfinitePath) : Prop :=
  ∃ (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r),
    t = S.epTriple μ ν g x hμ hx

end SelfSimilarKGraph

/-- Definition 5.2 (`main.tex:462-467`): the groupoid $\mathcal{G}_{G, \Lambda}$ associated to a
self-similar $k$-graph $(G, \Lambda)$, realized as a subgroupoid of
$\Lambda^\infty \times (Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k) \times
\Lambda^\infty$. -/
@[ext]
structure EPGroupoid {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ) : Type (max u v) where
  /-- Underlying triple in $\Lambda^\infty \times \Gamma \times \Lambda^\infty$. -/
  val : Γ.InfinitePath × TailSemidirect G k × Γ.InfinitePath
  /-- Membership witness in $\mathcal{G}_{G, \Lambda}$. -/
  mem : S.IsEPGroupoidMem val

namespace EPGroupoid

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- Range map $r : \mathcal{G}_{G, \Lambda} \to \Lambda^\infty$,
$r(x; [f], n - m; y) = x$ (`main.tex:466`). -/
def r (α : EPGroupoid S) : Γ.InfinitePath := α.val.1

/-- Source map $s : \mathcal{G}_{G, \Lambda} \to \Lambda^\infty$,
$s(x; [f], n - m; y) = y$ (`main.tex:466`). -/
def s (α : EPGroupoid S) : Γ.InfinitePath := α.val.2.2

/-- The $\Gamma = Q(\mathbb{N}^k, G) \rtimes_{\mathcal{T}} \mathbb{Z}^k$ cocycle coordinate
(`main.tex:672`). -/
def gammaCocycle (α : EPGroupoid S) : TailSemidirect G k := α.val.2.1

/-- The $\mathbb{Z}^k$-degree cocycle $c(x; [f], n - m; y) = n - m$ (`main.tex:506`). -/
def degCocycle (α : EPGroupoid S) : Fin k → ℤ := α.val.2.1.deg

@[simp] theorem r_mk (t) (ht : S.IsEPGroupoidMem t) : (EPGroupoid.mk t ht).r = t.1 := by rfl
@[simp] theorem s_mk (t) (ht : S.IsEPGroupoidMem t) : (EPGroupoid.mk t ht).s = t.2.2 := by rfl
@[simp] theorem gammaCocycle_mk (t) (ht : S.IsEPGroupoidMem t) :
    (EPGroupoid.mk t ht).gammaCocycle = t.2.1 := by rfl
@[simp] theorem degCocycle_mk (t) (ht : S.IsEPGroupoidMem t) :
    (EPGroupoid.mk t ht).degCocycle = t.2.1.deg := by rfl

theorem r_def (α : EPGroupoid S) : α.r = α.val.1 := by rfl
theorem s_def (α : EPGroupoid S) : α.s = α.val.2.2 := by rfl
theorem gammaCocycle_def (α : EPGroupoid S) : α.gammaCocycle = α.val.2.1 := by rfl

theorem degCocycle_eq_gammaCocycle_deg (α : EPGroupoid S) :
    α.degCocycle = α.gammaCocycle.deg := by rfl

theorem ext_components {α β : EPGroupoid S} (hr : α.r = β.r)
    (hγ : α.gammaCocycle = β.gammaCocycle) (hs : α.s = β.s) : α = β :=
  EPGroupoid.ext (Prod.ext hr (Prod.ext hγ hs))

/-- Constructor for an element of `EPGroupoid S` from parameters $(\mu, g, \nu, x)$. -/
noncomputable def ofParams (S : SelfSimilarKGraph G Γ) (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) : EPGroupoid S :=
  ⟨S.epTriple μ ν g x hμ hx, ⟨μ, ν, g, x, hμ, hx, rfl⟩⟩

@[simp] theorem val_ofParams (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (ofParams S μ ν g x hμ hx).val = S.epTriple μ ν g x hμ hx := by rfl

@[simp] theorem r_ofParams (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (ofParams S μ ν g x hμ hx).r =
      (S.actInfinitePath g x).prepend μ (by rw [hμ, hx, S.r_actInfinitePath]) := by rfl

@[simp] theorem s_ofParams (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (ofParams S μ ν g x hμ hx).s = x.prepend ν hx := by rfl

@[simp] theorem degCocycle_ofParams (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (ofParams S μ ν g x hμ hx).degCocycle = degToInt (Γ.d μ) - degToInt (Γ.d ν) := by rfl

@[simp] theorem gammaCocycle_ofParams (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (ofParams S μ ν g x hμ hx).gammaCocycle =
      ⟨shiftAut (degToInt (Γ.d μ)) (S.phiInfClass g x),
        degToInt (Γ.d μ) - degToInt (Γ.d ν)⟩ := by rfl

private theorem epTriple_unit (S : SelfSimilarKGraph G Γ) (x : Γ.InfinitePath) :
    S.epTriple x.r x.r 1 x (by rw [S.one_act]) (by rw [Γ.s_of_d_eq_zero x.d_r]) =
      (x, 1, x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [SelfSimilarKGraph.epTriple]
    refine (KGraph.InfinitePath.prepend_congr (S.one_actInfinitePath x) _
      (by rw [Γ.s_of_d_eq_zero x.d_r])).trans ?_
    exact KGraph.InfinitePath.prepend_vertex x.d_r x _
  · apply TailSemidirect.ext
    · dsimp [SelfSimilarKGraph.epTriple]
      rw [x.d_r, degToInt_zero, shiftAut_zero, S.phiInfClass_one]; rfl
    · dsimp [SelfSimilarKGraph.epTriple]
      rw [x.d_r, degToInt_zero, sub_self]; rfl
  · dsimp [SelfSimilarKGraph.epTriple]
    exact KGraph.InfinitePath.prepend_vertex x.d_r x _

/-- The unit element $(x; 1; x) \in \mathcal{G}_{G, \Lambda}$ associated to
$x \in \Lambda^\infty$. -/
def unit (S : SelfSimilarKGraph G Γ) (x : Γ.InfinitePath) : EPGroupoid S :=
  ⟨(x, 1, x), ⟨x.r, x.r, 1, x, by rw [S.one_act], by rw [Γ.s_of_d_eq_zero x.d_r],
    (epTriple_unit S x).symm⟩⟩

@[simp] theorem val_unit (x : Γ.InfinitePath) : (unit S x).val = (x, 1, x) := by rfl
@[simp] theorem r_unit (x : Γ.InfinitePath) : (unit S x).r = x := by rfl
@[simp] theorem s_unit (x : Γ.InfinitePath) : (unit S x).s = x := by rfl
@[simp] theorem gammaCocycle_unit (x : Γ.InfinitePath) : (unit S x).gammaCocycle = 1 := by rfl
@[simp] theorem degCocycle_unit (x : Γ.InfinitePath) : (unit S x).degCocycle = 0 := by rfl

theorem unit_injective (S : SelfSimilarKGraph G Γ) : Function.Injective (unit S) :=
  fun _ _ h ↦ congrArg r h

/-- The unit space $\mathcal{G}_{G, \Lambda}^{(0)} = \{(x; 1; x) : x \in \Lambda^\infty\}$
(`main.tex:433`). -/
def unitSpace (S : SelfSimilarKGraph G Γ) : Set (EPGroupoid S) :=
  Set.range (unit S)

theorem mem_unitSpace_iff_exists {α : EPGroupoid S} :
    α ∈ unitSpace S ↔ ∃ x : Γ.InfinitePath, unit S x = α := by rfl

theorem exists_params (α : EPGroupoid S) :
    ∃ (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
      (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r),
      α.val = S.epTriple μ ν g x hμ hx :=
  α.mem

theorem mem_unitSpace_iff {α : EPGroupoid S} :
    α ∈ unitSpace S ↔ α.gammaCocycle = 1 ∧ α.r = α.s := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨hγ, hrs⟩
    exact ⟨α.r, ext_components (by simp) (by simp [hγ]) (by simp [hrs])⟩

private theorem isEPGroupoidMem_inv {t : Γ.InfinitePath × TailSemidirect G k × Γ.InfinitePath}
    (ht : S.IsEPGroupoidMem t) : S.IsEPGroupoidMem (t.2.2, t.2.1⁻¹, t.1) := by
  rcases ht with ⟨μ, ν, g, x, hμ, hx, rfl⟩
  have hν : Γ.s ν = S.act g⁻¹ (Γ.s μ) := by rw [hμ, S.act_inv_act]
  have hy : Γ.s μ = (S.actInfinitePath g x).r := by rw [S.r_actInfinitePath, hμ, hx]
  refine ⟨ν, μ, g⁻¹, S.actInfinitePath g x, hν, hy, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [SelfSimilarKGraph.epTriple]
    exact (KGraph.InfinitePath.prepend_congr (S.actInfinitePath_inv_actInfinitePath g x) _ _).symm
  · apply TailSemidirect.ext
    · dsimp [SelfSimilarKGraph.epTriple]
      rw [TailSemidirect.inv_tail, map_inv, ← shiftAut_add, ← map_inv, S.phiInfClass_inv]
      have hdeg : -(degToInt (Γ.d μ) - degToInt (Γ.d ν)) + degToInt (Γ.d μ) =
          degToInt (Γ.d ν) := by abel
      rw [hdeg]
    · dsimp [SelfSimilarKGraph.epTriple]; rw [TailSemidirect.inv_deg, neg_sub]
  · rfl

/-- Groupoid inversion $(x; \gamma; y)^{-1} = (y; \gamma^{-1}; x)$ on $\mathcal{G}_{G, \Lambda}$. -/
def inv (α : EPGroupoid S) : EPGroupoid S :=
  ⟨(α.s, α.gammaCocycle⁻¹, α.r), isEPGroupoidMem_inv α.mem⟩

@[simp] theorem val_inv (α : EPGroupoid S) :
    (inv α).val = (α.s, α.gammaCocycle⁻¹, α.r) := by rfl
@[simp] theorem r_inv (α : EPGroupoid S) : (inv α).r = α.s := by rfl
@[simp] theorem s_inv (α : EPGroupoid S) : (inv α).s = α.r := by rfl
@[simp] theorem gammaCocycle_inv (α : EPGroupoid S) :
    (inv α).gammaCocycle = α.gammaCocycle⁻¹ := by rfl
@[simp] theorem degCocycle_inv (α : EPGroupoid S) : (inv α).degCocycle = -α.degCocycle := by rfl

@[simp]
theorem inv_inv (α : EPGroupoid S) : inv (inv α) = α :=
  ext_components (by simp) (by simp) (by simp)

@[simp]
theorem inv_unit (x : Γ.InfinitePath) : inv (unit S x) = unit S x :=
  ext_components (by simp) (by simp) (by simp)

theorem inv_injective : Function.Injective (inv (S := S)) := by
  intro α β h
  have := congrArg inv h
  simpa using this

private theorem isEPGroupoidMem_comp
    {a b : Γ.InfinitePath × TailSemidirect G k × Γ.InfinitePath}
    (ha : S.IsEPGroupoidMem a) (hb : S.IsEPGroupoidMem b) (hab : a.2.2 = b.1) :
    S.IsEPGroupoidMem (a.1, a.2.1 * b.2.1, b.2.2) := by
  rcases ha with ⟨μ, ν, g, x, hμ, hx, rfl⟩
  rcases hb with ⟨ρ, σ, h, y, hρ, hy, rfl⟩
  dsimp [SelfSimilarKGraph.epTriple] at hab
  let m : Fin k → ℕ := Γ.d ν ⊔ Γ.d ρ
  let m₁ : Fin k → ℕ := m - Γ.d ν
  let m₂ : Fin k → ℕ := m - Γ.d ρ
  have hm₁ : Γ.d ν + m₁ = m := by
    ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν) (b := Γ.d ρ) i)
  have hm₂ : Γ.d ρ + m₂ = m := by
    ext i; exact Nat.add_sub_of_le (le_sup_right (a := Γ.d ν) (b := Γ.d ρ) i)
  let p₁ : Λ := x.seg 0 m₁
  let q : Λ := y.seg 0 m₂
  let z : Γ.InfinitePath := x.shift m₁
  let w : Γ.InfinitePath := y.shift m₂
  have hνp₁ : Γ.s ν = Γ.r p₁ := by rw [hx, x.r_seg_zero]
  have hσq : Γ.s σ = Γ.r q := by rw [hy, y.r_seg_zero]
  have hρq : Γ.s ρ = Γ.r (S.act h q) := by rw [S.r_act, ← hσq, hρ]
  have hmid : Γ.comp ν p₁ = Γ.comp ρ (S.act h q) := by
    have hseg := congrArg (fun u : Γ.InfinitePath ↦ u.seg 0 m) hab
    have h1 : (x.prepend ν hx).seg 0 m = Γ.comp ν p₁ := by
      rw [← hm₁, x.prepend_seg_zero_add]
    have h2 : ((S.actInfinitePath h y).prepend ρ (by rw [hρ, hy, S.r_actInfinitePath])).seg 0 m =
        Γ.comp ρ (S.act h q) := by
      rw [← hm₂, KGraph.InfinitePath.prepend_seg_zero_add, S.actInfinitePath_seg_zero]
    rw [← h1, ← h2, hseg]
  have hz_eq : z = S.actInfinitePath (S.phi h q) w := by
    have hsh := congrArg (fun u : Γ.InfinitePath ↦ u.shift m) hab
    have h1 : (x.prepend ν hx).shift m = z := by
      rw [← hm₁, ← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d]
    have h2 : ((S.actInfinitePath h y).prepend ρ (by rw [hρ, hy, S.r_actInfinitePath])).shift m =
        S.actInfinitePath (S.phi h q) w := by
      rw [← hm₂, ← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d,
        S.shift_actInfinitePath]
    rw [← h1, ← h2, hsh]
  have hs₁ : Γ.s μ = Γ.r (S.act g p₁) := by rw [S.r_act, ← hνp₁, hμ]
  have hμ₁ : Γ.s (Γ.comp μ (S.act g p₁)) = S.act (S.phi g p₁) (Γ.s (Γ.comp ν p₁)) := by
    rw [Γ.s_comp hs₁, Γ.s_comp hνp₁, S.s_act, S.phi_act_s]
  have hη : Γ.s (Γ.comp ν p₁) = S.act (S.phi h q) (Γ.s (Γ.comp σ q)) := by
    rw [hmid, Γ.s_comp hρq, Γ.s_comp hσq, S.s_act, S.phi_act_s]
  have hw : Γ.s (Γ.comp σ q) = w.r := by rw [Γ.s_comp hσq, y.r_shift]
  have ha_eq : S.epTriple μ ν g x hμ hx =
      S.epTriple (Γ.comp μ (S.act g p₁)) (Γ.comp ν p₁) (S.phi g p₁)
        (S.actInfinitePath (S.phi h q) w) hμ₁ (by rw [hη, hw, S.r_actInfinitePath]) := by
    have htmp : S.epTriple μ ν g x hμ hx =
        S.epTriple μ ν g (z.prepend p₁ (x.r_shift m₁).symm) hμ
          (by rw [KGraph.InfinitePath.r_prepend, hνp₁]) := by
      congr 1; exact (x.prepend_seg_zero_shift m₁).symm
    rw [htmp, S.epTriple_prepend μ ν p₁ g z hμ hνp₁ (x.r_shift m₁).symm]
    congr 1
  have hb_eq : S.epTriple ρ σ h y hρ hy =
      S.epTriple (Γ.comp ν p₁) (Γ.comp σ q) (S.phi h q) w hη hw := by
    have htmp : S.epTriple ρ σ h y hρ hy =
        S.epTriple ρ σ h (w.prepend q (y.r_shift m₂).symm) hρ
          (by rw [KGraph.InfinitePath.r_prepend, hσq]) := by
      congr 1; exact (y.prepend_seg_zero_shift m₂).symm
    rw [htmp, S.epTriple_prepend ρ σ q h w hρ hσq (y.r_shift m₂).symm]
    congr 1; exact hmid.symm
  rw [ha_eq, hb_eq]
  exact ⟨Γ.comp μ (S.act g p₁), Γ.comp σ q, S.phi g p₁ * S.phi h q, w, _, _,
    S.epTriple_mul_matched (Γ.comp μ (S.act g p₁)) (Γ.comp ν p₁) (Γ.comp σ q)
      (S.phi g p₁) (S.phi h q) w hμ₁ hη hw⟩

/-- Groupoid composition $\alpha\beta$ on $\mathcal{G}_{G, \Lambda}$ when $s(\alpha) = r(\beta)$
(`main.tex:433, 464`). -/
def comp (α β : EPGroupoid S) (h : α.s = β.r) : EPGroupoid S :=
  ⟨(α.r, α.gammaCocycle * β.gammaCocycle, β.s), isEPGroupoidMem_comp α.mem β.mem h⟩

@[simp] theorem val_comp (α β : EPGroupoid S) (h : α.s = β.r) :
    (comp α β h).val = (α.r, α.gammaCocycle * β.gammaCocycle, β.s) := by rfl
@[simp] theorem r_comp (α β : EPGroupoid S) (h : α.s = β.r) : (comp α β h).r = α.r := by rfl
@[simp] theorem s_comp (α β : EPGroupoid S) (h : α.s = β.r) : (comp α β h).s = β.s := by rfl
@[simp] theorem gammaCocycle_comp (α β : EPGroupoid S) (h : α.s = β.r) :
    (comp α β h).gammaCocycle = α.gammaCocycle * β.gammaCocycle := by rfl
@[simp] theorem degCocycle_comp (α β : EPGroupoid S) (h : α.s = β.r) :
    (comp α β h).degCocycle = α.degCocycle + β.degCocycle := by rfl

theorem comp_assoc (α β γ : EPGroupoid S) (h₁ : α.s = β.r) (h₂ : β.s = γ.r) :
    comp (comp α β h₁) γ (by rw [s_comp]; exact h₂) =
      comp α (comp β γ h₂) (by rw [r_comp]; exact h₁) :=
  ext_components (by simp) (by simp [mul_assoc]) (by simp)

@[simp]
theorem comp_unit_right (α : EPGroupoid S) :
    comp α (unit S α.s) (by rw [r_unit]) = α :=
  ext_components (by simp) (by simp) (by simp)

@[simp]
theorem unit_comp_left (α : EPGroupoid S) :
    comp (unit S α.r) α (by rw [s_unit]) = α :=
  ext_components (by simp) (by simp) (by simp)

@[simp]
theorem comp_inv_right (α : EPGroupoid S) :
    comp α (inv α) (by rw [r_inv]) = unit S α.r :=
  ext_components (by simp) (by simp) (by simp)

@[simp]
theorem inv_comp_left (α : EPGroupoid S) :
    comp (inv α) α (by rw [s_inv]) = unit S α.s :=
  ext_components (by simp) (by simp) (by simp)

theorem inv_comp (α β : EPGroupoid S) (h : α.s = β.r) :
    inv (comp α β h) = comp (inv β) (inv α) (by rw [s_inv, r_inv]; exact h.symm) :=
  ext_components (by simp) (by simp [mul_inv_rev]) (by simp)

theorem comp_left_cancel {α β₁ β₂ : EPGroupoid S} (h₁ : α.s = β₁.r) (h₂ : α.s = β₂.r)
    (heq : comp α β₁ h₁ = comp α β₂ h₂) : β₁ = β₂ :=
  ext_components (h₁.symm.trans h₂)
    (by simpa using congrArg gammaCocycle heq)
    (by simpa using congrArg s heq)

theorem comp_right_cancel {α₁ α₂ β : EPGroupoid S} (h₁ : α₁.s = β.r) (h₂ : α₂.s = β.r)
    (heq : comp α₁ β h₁ = comp α₂ β h₂) : α₁ = α₂ :=
  ext_components (by simpa using congrArg r heq)
    (by simpa using congrArg gammaCocycle heq)
    (h₁.trans h₂.symm)

end EPGroupoid

/-! ## Basic sets $Z(\mu, g, \nu)$, Lemma 5.4, refinement, intersections, and differences -/

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}
variable (S : SelfSimilarKGraph G Γ)

/-- Basic set $Z(\mu, g, \nu) \subseteq \mathcal{G}_{G, \Lambda}$ (`main.tex:469-472`):
$$Z(\mu, g, \nu) = \left\{\big(\mu(g \cdot x);\; \mathcal{T}_{d(\mu)}([\varphi(g, x)]),
d(\mu) - d(\nu);\; \nu x\big) : x \in s(\nu)\Lambda^\infty\right\}$$
when $s(\mu) = g \cdot s(\nu)$, and empty otherwise. -/
def basicSet (μ : Λ) (g : G) (ν : Λ) : Set (EPGroupoid S) :=
  { α | ∃ (hμ : Γ.s μ = S.act g (Γ.s ν)) (x : Γ.InfinitePath) (hx : Γ.s ν = x.r),
    α.val = S.epTriple μ ν g x hμ hx }

theorem mem_basicSet_iff {μ ν : Λ} {g : G} {α : EPGroupoid S} :
    α ∈ S.basicSet μ g ν ↔
      ∃ (hμ : Γ.s μ = S.act g (Γ.s ν)) (x : Γ.InfinitePath) (hx : Γ.s ν = x.r),
        α.val = S.epTriple μ ν g x hμ hx := by rfl

theorem ofParams_mem_basicSet (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    EPGroupoid.ofParams S μ ν g x hμ hx ∈ S.basicSet μ g ν :=
  ⟨hμ, x, hx, rfl⟩

theorem basicSet_eq_empty_of_ne {μ ν : Λ} {g : G} (hne : Γ.s μ ≠ S.act g (Γ.s ν)) :
    S.basicSet μ g ν = ∅ := by
  ext α
  simp only [mem_basicSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hμ, _⟩
  exact hne hμ

/-- Whenever $s(\mu) = g \cdot s(\nu)$, $Z(\mu, g, \nu)$ is nonempty. -/
theorem basicSet_nonempty {μ ν : Λ} {g : G} (hμ : Γ.s μ = S.act g (Γ.s ν)) :
    (S.basicSet μ g ν).Nonempty := by
  obtain ⟨x, hx⟩ := Γ.exists_infinitePath_of_vertex (Γ.d_s ν)
  exact ⟨EPGroupoid.ofParams S μ ν g x hμ hx.symm, S.ofParams_mem_basicSet μ ν g x hμ hx.symm⟩

theorem degCocycle_of_mem_basicSet {μ ν : Λ} {g : G} {α : EPGroupoid S}
    (hα : α ∈ S.basicSet μ g ν) :
    α.degCocycle = degToInt (Γ.d μ) - degToInt (Γ.d ν) := by
  rcases hα with ⟨_, _, _, hval⟩
  rw [EPGroupoid.degCocycle, hval]; rfl

theorem r_seg_of_mem_basicSet {μ ν : Λ} {g : G} {α : EPGroupoid S}
    (hα : α ∈ S.basicSet μ g ν) :
    α.r.seg 0 (Γ.d μ) = μ := by
  rcases hα with ⟨_, _, _, hval⟩
  rw [EPGroupoid.r, hval]; dsimp [epTriple]
  exact KGraph.InfinitePath.prepend_seg_zero_d μ _ _

theorem s_seg_of_mem_basicSet {μ ν : Λ} {g : G} {α : EPGroupoid S}
    (hα : α ∈ S.basicSet μ g ν) :
    α.s.seg 0 (Γ.d ν) = ν := by
  rcases hα with ⟨_, _, _, hval⟩
  rw [EPGroupoid.s, hval]; dsimp [epTriple]
  exact KGraph.InfinitePath.prepend_seg_zero_d ν _ _

/-- The source map $s$ is injective on every basic set $Z(\mu, g, \nu)$. -/
theorem injOn_s_basicSet (μ : Λ) (g : G) (ν : Λ) :
    Set.InjOn (EPGroupoid.s (S := S)) (S.basicSet μ g ν) := by
  rintro α ⟨_, x, hx, hα⟩ β ⟨_, y, hy, hβ⟩ hs
  have hxy : x = y := by
    have hs' : x.prepend ν hx = y.prepend ν hy := by
      simpa [EPGroupoid.s, hα, hβ, epTriple] using hs
    have hsh := congrArg (fun z : Γ.InfinitePath ↦ z.shift (Γ.d ν)) hs'
    simpa using hsh
  subst hxy
  exact EPGroupoid.ext (hα.trans hβ.symm)

private theorem inv_epTriple (μ ν : Λ) (g : G) (x : Γ.InfinitePath)
    (hμ : Γ.s μ = S.act g (Γ.s ν)) (hx : Γ.s ν = x.r) :
    (EPGroupoid.ofParams S μ ν g x hμ hx).inv.val =
      S.epTriple ν μ g⁻¹ (S.actInfinitePath g x)
        (by rw [hμ, S.act_inv_act]) (by rw [S.r_actInfinitePath, hμ, hx]) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [EPGroupoid.inv, EPGroupoid.ofParams, EPGroupoid.s, epTriple]
    exact (KGraph.InfinitePath.prepend_congr (S.actInfinitePath_inv_actInfinitePath g x) _ _).symm
  · apply TailSemidirect.ext
    · dsimp [EPGroupoid.inv, EPGroupoid.ofParams, EPGroupoid.gammaCocycle, epTriple]
      rw [TailSemidirect.inv_tail, map_inv, ← shiftAut_add, ← map_inv, S.phiInfClass_inv]
      have hdeg : -(degToInt (Γ.d μ) - degToInt (Γ.d ν)) + degToInt (Γ.d μ) =
          degToInt (Γ.d ν) := by abel
      rw [hdeg]
    · dsimp [EPGroupoid.inv, EPGroupoid.ofParams, EPGroupoid.gammaCocycle, epTriple]
      rw [TailSemidirect.inv_deg, neg_sub]
  · rfl

/-- Pointwise inversion formula for basic sets:
$\alpha^{-1} \in Z(\mu, g, \nu) \iff \alpha \in Z(\nu, g^{-1}, \mu)$. -/
theorem inv_mem_basicSet_iff {μ ν : Λ} {g : G} {α : EPGroupoid S} :
    α.inv ∈ S.basicSet μ g ν ↔ α ∈ S.basicSet ν g⁻¹ μ := by
  constructor
  · rintro ⟨hμ, x, hx, hval⟩
    have hinv : α = (EPGroupoid.ofParams S μ ν g x hμ hx).inv := by
      rw [← EPGroupoid.inv_inv α]
      exact congrArg EPGroupoid.inv (EPGroupoid.ext hval)
    refine ⟨by rw [hμ, S.act_inv_act], S.actInfinitePath g x,
      by rw [S.r_actInfinitePath, hμ, hx], ?_⟩
    rw [hinv]; exact S.inv_epTriple μ ν g x hμ hx
  · rintro ⟨hν, y, hy, hval⟩
    have hα : α = EPGroupoid.ofParams S ν μ g⁻¹ y hν hy := EPGroupoid.ext hval
    have hinv := S.inv_epTriple ν μ g⁻¹ y hν hy
    rw [← hα] at hinv
    refine ⟨by rw [hν, S.act_act_inv], S.actInfinitePath g⁻¹ y,
      by rw [S.r_actInfinitePath, hν, hy], ?_⟩
    simpa only [inv_inv] using hinv

/-- Setwise inversion formula for basic sets (`main.tex:500`):
$Z(\mu, g, \nu)^{-1} = Z(\nu, g^{-1}, \mu)$. -/
theorem inv_image_basicSet (μ : Λ) (g : G) (ν : Λ) :
    EPGroupoid.inv '' S.basicSet μ g ν = S.basicSet ν g⁻¹ μ := by
  ext α
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact (S.inv_mem_basicSet_iff).mp (by simpa using hβ)
  · intro hα
    exact ⟨α.inv, (S.inv_mem_basicSet_iff).mpr (by simpa using hα), EPGroupoid.inv_inv α⟩

/-- The range map $r$ is injective on every basic set $Z(\mu, g, \nu)$. -/
theorem injOn_r_basicSet (μ : Λ) (g : G) (ν : Λ) :
    Set.InjOn (EPGroupoid.r (S := S)) (S.basicSet μ g ν) := by
  intro α hα β hβ hr
  have hα' : α.inv ∈ S.basicSet ν g⁻¹ μ := by
    rw [← S.inv_image_basicSet]; exact ⟨α, hα, rfl⟩
  have hβ' : β.inv ∈ S.basicSet ν g⁻¹ μ := by
    rw [← S.inv_image_basicSet]; exact ⟨β, hβ, rfl⟩
  exact EPGroupoid.inv_injective (S.injOn_s_basicSet ν g⁻¹ μ hα' hβ' hr)

/-- Refinement of $Z(\mu, g, \nu)$ at degree $m \in \mathbb{N}^k$:
$$Z(\mu, g, \nu) = \bigsqcup_{\eta \in s(\nu)\Lambda^m}
Z(\mu(g \cdot \eta), \varphi(g, \eta), \nu\eta).$$ -/
theorem basicSet_eq_biUnion_rowSlice {μ ν : Λ} {g : G} (hμ : Γ.s μ = S.act g (Γ.s ν))
    (m : Fin k → ℕ) :
    S.basicSet μ g ν =
      ⋃ η ∈ Γ.rowSlice (Γ.s ν) m,
        S.basicSet (Γ.comp μ (S.act g η)) (S.phi g η) (Γ.comp ν η) := by
  ext α
  constructor
  · rintro ⟨_, x, hx, hval⟩
    let lam : Λ := x.seg 0 m
    have hlam : lam ∈ Γ.rowSlice (Γ.s ν) m :=
      (Γ.mem_rowSlice).mpr ⟨Γ.d_s ν, by rw [x.r_seg_zero, hx], x.d_seg_zero m⟩
    refine Set.mem_iUnion₂.mpr ⟨lam, hlam, ?_⟩
    have hνl : Γ.s ν = Γ.r lam := by rw [hx, x.r_seg_zero]
    have hs1 : Γ.s μ = Γ.r (S.act g lam) := by rw [S.r_act, ← hνl, hμ]
    refine ⟨by rw [Γ.s_comp hs1, Γ.s_comp hνl, S.s_act, S.phi_act_s],
      x.shift m, by rw [Γ.s_comp hνl, x.r_shift], ?_⟩
    have href := S.epTriple_prepend μ ν lam g (x.shift m) hμ hνl (x.r_shift m).symm
    have hxeq : S.epTriple μ ν g x hμ hx =
        S.epTriple μ ν g ((x.shift m).prepend lam (x.r_shift m).symm) hμ
          (by rw [KGraph.InfinitePath.r_prepend, hνl]) := by
      congr 1; exact (x.prepend_seg_zero_shift m).symm
    exact hval.trans (hxeq.trans href)
  · intro hmem
    rcases Set.mem_iUnion₂.mp hmem with ⟨lam, hlam, _, z, hz, hval⟩
    rw [Γ.mem_rowSlice] at hlam
    have hνl : Γ.s ν = Γ.r lam := hlam.2.1.symm
    have hαz : Γ.s lam = z.r := by rw [← Γ.s_comp hνl, hz]
    refine ⟨hμ, z.prepend lam hαz, by rw [KGraph.InfinitePath.r_prepend, hνl], ?_⟩
    exact hval.trans (S.epTriple_prepend μ ν lam g z hμ hνl hαz).symm

/-- The refinement pieces $Z(\mu(g \cdot \eta), \varphi(g, \eta), \nu\eta)$ for
$\eta \in s(\nu)\Lambda^m$ are pairwise disjoint. -/
theorem pairwiseDisjoint_basicSet_rowSlice (μ ν : Λ) (g : G) (m : Fin k → ℕ) :
    (Γ.rowSlice (Γ.s ν) m : Set Λ).PairwiseDisjoint
      (fun lam ↦ S.basicSet (Γ.comp μ (S.act g lam)) (S.phi g lam) (Γ.comp ν lam)) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hne
  rw [Finset.mem_coe, Γ.mem_rowSlice] at hlam₁ hlam₂
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro α hα₁ hα₂
  have hs₁ := S.s_seg_of_mem_basicSet hα₁
  have hs₂ := S.s_seg_of_mem_basicSet hα₂
  have hd₁ : Γ.d (Γ.comp ν lam₁) = Γ.d ν + m := by rw [Γ.d_comp hlam₁.2.1.symm, hlam₁.2.2]
  have hd₂ : Γ.d (Γ.comp ν lam₂) = Γ.d ν + m := by rw [Γ.d_comp hlam₂.2.1.symm, hlam₂.2.2]
  rw [hd₁] at hs₁; rw [hd₂] at hs₂
  exact hne (Γ.comp_left_cancel hlam₁.2.1.symm hlam₂.2.1.symm (hs₁.symm.trans hs₂))

/-- Every diagonal basic set $Z(\mu, 1, \mu)$ is contained in the unit space. -/
theorem basicSet_self_subset_unitSpace (μ : Λ) :
    S.basicSet μ 1 μ ⊆ EPGroupoid.unitSpace S := by
  rintro α ⟨_, x, hx, hval⟩
  rw [EPGroupoid.mem_unitSpace_iff]
  refine ⟨?_, ?_⟩
  · apply TailSemidirect.ext
    · rw [EPGroupoid.gammaCocycle, hval]; dsimp [epTriple]
      rw [S.phiInfClass_one, map_one]; rfl
    · rw [EPGroupoid.gammaCocycle, hval]; dsimp [epTriple]; exact sub_self _
  · rw [EPGroupoid.r, EPGroupoid.s, hval]; dsimp [epTriple]
    exact KGraph.InfinitePath.prepend_congr (S.one_actInfinitePath x) _ _

/-- Every unit $(x; 1; x)$ lies in the vertex basic set $Z(r(x), 1, r(x))$. -/
theorem unit_mem_basicSet (x : Γ.InfinitePath) :
    EPGroupoid.unit S x ∈ S.basicSet x.r 1 x.r := by
  refine ⟨by rw [S.one_act], x, by rw [Γ.s_of_d_eq_zero x.d_r], ?_⟩
  rw [EPGroupoid.val_unit]
  exact (EPGroupoid.epTriple_unit S x).symm

namespace IsPseudoFree

variable {S}

/-- Equal-degree dichotomy for basic sets under pseudo-freeness: if $d(\mu_1) = d(\mu_2)$ and
$d(\nu_1) = d(\nu_2)$, then $Z(\mu_1, g_1, \nu_1)$ and $Z(\mu_2, g_2, \nu_2)$ intersect only
when $(\mu_1, g_1, \nu_1) = (\mu_2, g_2, \nu_2)$. -/
theorem eq_params_of_mem_basicSet_inter (hpf : S.IsPseudoFree)
    {μ₁ ν₁ μ₂ ν₂ : Λ} {g₁ g₂ : G} {α : EPGroupoid S}
    (hdμ : Γ.d μ₁ = Γ.d μ₂) (hdν : Γ.d ν₁ = Γ.d ν₂)
    (h₁ : α ∈ S.basicSet μ₁ g₁ ν₁) (h₂ : α ∈ S.basicSet μ₂ g₂ ν₂) :
    μ₁ = μ₂ ∧ g₁ = g₂ ∧ ν₁ = ν₂ := by
  have hμeq : μ₁ = μ₂ := by
    have hr₁ := S.r_seg_of_mem_basicSet h₁
    have hr₂ := S.r_seg_of_mem_basicSet h₂
    rw [hdμ] at hr₁; exact hr₁.symm.trans hr₂
  have hνeq : ν₁ = ν₂ := by
    have hs₁ := S.s_seg_of_mem_basicSet h₁
    have hs₂ := S.s_seg_of_mem_basicSet h₂
    rw [hdν] at hs₁; exact hs₁.symm.trans hs₂
  subst hμeq hνeq
  rcases h₁ with ⟨_, x, hx, hval₁⟩
  rcases h₂ with ⟨_, y, hy, hval₂⟩
  have hEq : S.epTriple μ₁ ν₁ g₁ x _ hx = S.epTriple μ₁ ν₁ g₂ y _ hy := hval₁.symm.trans hval₂
  have hxy : x = y := by
    have hs := congrArg (fun t ↦ t.2.2.shift (Γ.d ν₁)) hEq
    simpa [epTriple] using hs
  subst hxy
  have hact : S.actInfinitePath g₁ x = S.actInfinitePath g₂ x := by
    have hr := congrArg (fun t ↦ t.1.shift (Γ.d μ₁)) hEq
    simpa [epTriple] using hr
  have hphi : S.phiInfClass g₁ x = S.phiInfClass g₂ x := by
    have ht := congrArg (fun t ↦ shiftAut (-degToInt (Γ.d μ₁)) t.2.1.tail) hEq
    simpa [epTriple] using ht
  exact ⟨rfl, hpf.eq_of_actInfinitePath_eq_of_phiInfClass_eq hact hphi, rfl⟩

/-- Lemma 5.4 (, `main.tex:483-489`):
When $(G, \Lambda)$ is pseudo-free, $Z(\mu, g, \nu) \cap Z(\mu, h, \nu) = \emptyset$ for all
$\mu, \nu \in \Lambda$ and distinct $g \neq h$ in $G$ (in particular for vertices
$v, w \in \Lambda^0$). -/
theorem basicSet_disjoint_of_ne (hpf : S.IsPseudoFree) (μ ν : Λ) {g h : G} (hne : g ≠ h) :
    Disjoint (S.basicSet μ g ν) (S.basicSet μ h ν) := by
  rw [Set.disjoint_left]
  intro α h₁ h₂
  exact hne (hpf.eq_params_of_mem_basicSet_inter rfl rfl h₁ h₂).2.1

/-- Under pseudo-freeness, $Z(\mu, g, \nu)$ is disjoint from the unit space unless
$\mu = \nu$ and $g = 1$. -/
theorem basicSet_disjoint_unitSpace_of_ne (hpf : S.IsPseudoFree) {μ ν : Λ} {g : G}
    (hne : ¬ (μ = ν ∧ g = 1)) :
    Disjoint (S.basicSet μ g ν) (EPGroupoid.unitSpace S) := by
  rw [Set.disjoint_left]
  intro α hα hu
  rw [EPGroupoid.mem_unitSpace_iff] at hu
  have hdeg : degToInt (Γ.d μ) - degToInt (Γ.d ν) = 0 := by
    have := S.degCocycle_of_mem_basicSet hα
    rw [EPGroupoid.degCocycle_eq_gammaCocycle_deg, hu.1] at this
    exact this.symm
  have hd : Γ.d μ = Γ.d ν := degToInt_eq_iff.mp (sub_eq_zero.mp hdeg)
  have hα_self : α ∈ S.basicSet ν 1 ν := by
    rcases hα with ⟨hμ, x, hx, hval⟩
    refine ⟨by rw [S.one_act], x, hx, ?_⟩
    rw [hval]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · have hrs : (S.epTriple μ ν g x hμ hx).1 = (S.epTriple μ ν g x hμ hx).2.2 := by
        simpa [EPGroupoid.r, EPGroupoid.s, hval] using hu.2
      rw [hrs]; dsimp [epTriple]
      exact (KGraph.InfinitePath.prepend_congr (S.one_actInfinitePath x) _ _).symm
    · have hγ : (S.epTriple μ ν g x hμ hx).2.1 = 1 := by
        simpa [EPGroupoid.gammaCocycle, hval] using hu.1
      rw [hγ]; apply TailSemidirect.ext
      · dsimp [epTriple]; rw [S.phiInfClass_one, map_one]; rfl
      · dsimp [epTriple]; exact (sub_self _).symm
  have heq := hpf.eq_params_of_mem_basicSet_inter hd rfl hα hα_self
  exact hne ⟨heq.1, heq.2.1⟩

/-- Under pseudo-freeness, $Z(\mu, g, \nu) \cap \mathcal{G}^{(0)}$ equals $Z(\mu, 1, \mu)$ when
$\mu = \nu$ and $g = 1$, and $\emptyset$ otherwise. -/
theorem basicSet_inter_unitSpace [DecidableEq G] (hpf : S.IsPseudoFree)
    (μ : Λ) (g : G) (ν : Λ) :
    S.basicSet μ g ν ∩ EPGroupoid.unitSpace S =
      if μ = ν ∧ g = 1 then S.basicSet μ 1 μ else ∅ := by
  by_cases hcond : μ = ν ∧ g = 1
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Set.inter_eq_left]
    exact S.basicSet_self_subset_unitSpace μ
  · simp only [hcond, ↓reduceIte]
    exact (hpf.basicSet_disjoint_unitSpace_of_ne hcond).inter_eq

private theorem eq_params_of_refinement_inter (hpf : S.IsPseudoFree)
    {μ₁ ν₁ μ₂ ν₂ : Λ} {g₁ g₂ : G} {lam₁ lam₂ : Λ} {α : EPGroupoid S}
    (hμ₁ : Γ.s μ₁ = S.act g₁ (Γ.s ν₁)) (hμ₂ : Γ.s μ₂ = S.act g₂ (Γ.s ν₂))
    (hdeg : degToInt (Γ.d μ₁) - degToInt (Γ.d ν₁) = degToInt (Γ.d μ₂) - degToInt (Γ.d ν₂))
    (hrow₁ : lam₁ ∈ Γ.rowSlice (Γ.s ν₁) ((Γ.d ν₁ ⊔ Γ.d ν₂) - Γ.d ν₁))
    (hrow₂ : lam₂ ∈ Γ.rowSlice (Γ.s ν₂) ((Γ.d ν₁ ⊔ Γ.d ν₂) - Γ.d ν₂))
    (hmem₁ : α ∈ S.basicSet (Γ.comp μ₁ (S.act g₁ lam₁)) (S.phi g₁ lam₁) (Γ.comp ν₁ lam₁))
    (hmem₂ : α ∈ S.basicSet (Γ.comp μ₂ (S.act g₂ lam₂)) (S.phi g₂ lam₂) (Γ.comp ν₂ lam₂)) :
    Γ.comp μ₁ (S.act g₁ lam₁) = Γ.comp μ₂ (S.act g₂ lam₂) ∧
      S.phi g₁ lam₁ = S.phi g₂ lam₂ ∧ Γ.comp ν₁ lam₁ = Γ.comp ν₂ lam₂ := by
  have hr₁ := (Γ.mem_rowSlice).mp hrow₁
  have hr₂ := (Γ.mem_rowSlice).mp hrow₂
  let m : Fin k → ℕ := Γ.d ν₁ ⊔ Γ.d ν₂
  have hdν₁ : Γ.d (Γ.comp ν₁ lam₁) = m := by
    rw [Γ.d_comp hr₁.2.1.symm, hr₁.2.2]
    ext i; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d ν₁) (b := Γ.d ν₂) i)
  have hdν₂ : Γ.d (Γ.comp ν₂ lam₂) = m := by
    rw [Γ.d_comp hr₂.2.1.symm, hr₂.2.2]
    ext i; exact Nat.add_sub_of_le (le_sup_right (a := Γ.d ν₁) (b := Γ.d ν₂) i)
  have hs₁ : Γ.s μ₁ = Γ.r (S.act g₁ lam₁) := by rw [S.r_act, hr₁.2.1, hμ₁]
  have hs₂ : Γ.s μ₂ = Γ.r (S.act g₂ lam₂) := by rw [S.r_act, hr₂.2.1, hμ₂]
  have hdμ_eq : Γ.d (Γ.comp μ₁ (S.act g₁ lam₁)) = Γ.d (Γ.comp μ₂ (S.act g₂ lam₂)) := by
    apply degToInt_eq_iff.mp
    rw [Γ.d_comp hs₁, Γ.d_comp hs₂, S.d_act, S.d_act, hr₁.2.2, hr₂.2.2,
      degToInt_add, degToInt_add,
      degToInt_sub_of_le (le_sup_left (a := Γ.d ν₁) (b := Γ.d ν₂)),
      degToInt_sub_of_le (le_sup_right (a := Γ.d ν₁) (b := Γ.d ν₂))]
    calc
      degToInt (Γ.d μ₁) + (degToInt m - degToInt (Γ.d ν₁))
          = (degToInt (Γ.d μ₁) - degToInt (Γ.d ν₁)) + degToInt m := by abel
      _ = (degToInt (Γ.d μ₂) - degToInt (Γ.d ν₂)) + degToInt m := by rw [hdeg]
      _ = degToInt (Γ.d μ₂) + (degToInt m - degToInt (Γ.d ν₂)) := by abel
  exact hpf.eq_params_of_mem_basicSet_inter hdμ_eq (hdν₁.trans hdν₂.symm) hmem₁ hmem₂

/-- Under pseudo-freeness, the intersection of two basic sets $Z(\mu_1, g_1, \nu_1) \cap
Z(\mu_2, g_2, \nu_2)$ is a finite pairwise-disjoint union of basic sets. -/
theorem basicSet_inter_basicSet (hpf : S.IsPseudoFree)
    (μ₁ : Λ) (g₁ : G) (ν₁ : Λ) (μ₂ : Λ) (g₂ : G) (ν₂ : Λ) :
    ∃ I : Finset (Λ × G × Λ),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      (I : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
      S.basicSet μ₁ g₁ ν₁ ∩ S.basicSet μ₂ g₂ ν₂ =
        ⋃ t ∈ I, S.basicSet t.1 t.2.1 t.2.2 := by
  classical
  by_cases hvalid : Γ.s μ₁ = S.act g₁ (Γ.s ν₁) ∧ Γ.s μ₂ = S.act g₂ (Γ.s ν₂) ∧
      degToInt (Γ.d μ₁) - degToInt (Γ.d ν₁) = degToInt (Γ.d μ₂) - degToInt (Γ.d ν₂)
  · rcases hvalid with ⟨hμ₁, hμ₂, hdeg⟩
    let m₁ : Fin k → ℕ := (Γ.d ν₁ ⊔ Γ.d ν₂) - Γ.d ν₁
    let m₂ : Fin k → ℕ := (Γ.d ν₁ ⊔ Γ.d ν₂) - Γ.d ν₂
    let f₁ : Λ → Λ × G × Λ := fun lam₁ ↦
      (Γ.comp μ₁ (S.act g₁ lam₁), S.phi g₁ lam₁, Γ.comp ν₁ lam₁)
    let P : Λ → Prop := fun lam₁ ↦
      ∃ lam₂ ∈ Γ.rowSlice (Γ.s ν₂) m₂,
        Γ.comp μ₁ (S.act g₁ lam₁) = Γ.comp μ₂ (S.act g₂ lam₂) ∧
        S.phi g₁ lam₁ = S.phi g₂ lam₂ ∧
        Γ.comp ν₁ lam₁ = Γ.comp ν₂ lam₂
    let S₁ : Finset Λ := (Γ.rowSlice (Γ.s ν₁) m₁).filter P
    refine ⟨S₁.image f₁, ?_, ?_, ?_⟩
    · intro t ht
      rcases Finset.mem_image.mp ht with ⟨lam₁, hlam₁, rfl⟩
      have hrow := (Γ.mem_rowSlice).mp (Finset.mem_filter.mp hlam₁).1
      have hs1 : Γ.s μ₁ = Γ.r (S.act g₁ lam₁) := by rw [S.r_act, hrow.2.1, hμ₁]
      rw [Γ.s_comp hs1, Γ.s_comp hrow.2.1.symm, S.s_act, S.phi_act_s]
    · intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨lam₁, hlam₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨lam₂, hlam₂, rfl⟩
      have hlam_ne : lam₁ ≠ lam₂ := fun h ↦ hne (congrArg f₁ h)
      exact S.pairwiseDisjoint_basicSet_rowSlice μ₁ ν₁ g₁ m₁
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hlam₁).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp hlam₂).1) hlam_ne
    · have href₁ := S.basicSet_eq_biUnion_rowSlice hμ₁ m₁
      have href₂ := S.basicSet_eq_biUnion_rowSlice hμ₂ m₂
      ext α
      constructor
      · rintro ⟨hα₁, hα₂⟩
        rw [href₁] at hα₁; rw [href₂] at hα₂
        rcases Set.mem_iUnion₂.mp hα₁ with ⟨lam₁, hlam₁, hmem₁⟩
        rcases Set.mem_iUnion₂.mp hα₂ with ⟨lam₂, hlam₂, hmem₂⟩
        have heq := hpf.eq_params_of_refinement_inter hμ₁ hμ₂ hdeg hlam₁ hlam₂ hmem₁ hmem₂
        exact Set.mem_iUnion₂.mpr ⟨f₁ lam₁, Finset.mem_image.mpr
          ⟨lam₁, Finset.mem_filter.mpr ⟨hlam₁, ⟨lam₂, hlam₂, heq⟩⟩, rfl⟩, hmem₁⟩
      · intro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨t, ht, hα⟩
        rcases Finset.mem_image.mp ht with ⟨lam₁, hlam₁, rfl⟩
        rcases Finset.mem_filter.mp hlam₁ with ⟨hrow₁, lam₂, hrow₂, h1, h2, h3⟩
        dsimp only [f₁] at hα
        refine ⟨by rw [href₁]; exact Set.mem_iUnion₂.mpr ⟨lam₁, hrow₁, hα⟩, ?_⟩
        rw [href₂]
        refine Set.mem_iUnion₂.mpr ⟨lam₂, hrow₂, ?_⟩
        rwa [← h1, ← h2, ← h3]
  · refine ⟨∅, by simp, by simp, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
    ext α
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hα₁, hα₂⟩
    apply hvalid
    refine ⟨?_, ?_, ?_⟩
    · rcases hα₁ with ⟨hμ₁, _⟩; exact hμ₁
    · rcases hα₂ with ⟨hμ₂, _⟩; exact hμ₂
    · rw [← S.degCocycle_of_mem_basicSet hα₁, S.degCocycle_of_mem_basicSet hα₂]

/-- Under pseudo-freeness, the set difference $Z(\mu_1, g_1, \nu_1) \setminus Z(\mu_2, g_2, \nu_2)$
of two basic sets is a finite pairwise-disjoint union of basic sets. -/
theorem basicSet_sdiff_basicSet (hpf : S.IsPseudoFree)
    (μ₁ : Λ) (g₁ : G) (ν₁ : Λ) (μ₂ : Λ) (g₂ : G) (ν₂ : Λ) :
    ∃ I : Finset (Λ × G × Λ),
      (∀ t ∈ I, Γ.s t.1 = S.act t.2.1 (Γ.s t.2.2)) ∧
      (I : Set (Λ × G × Λ)).PairwiseDisjoint (fun t ↦ S.basicSet t.1 t.2.1 t.2.2) ∧
      S.basicSet μ₁ g₁ ν₁ \ S.basicSet μ₂ g₂ ν₂ =
        ⋃ t ∈ I, S.basicSet t.1 t.2.1 t.2.2 := by
  classical
  by_cases hμ₁ : Γ.s μ₁ = S.act g₁ (Γ.s ν₁)
  · by_cases hvalid : Γ.s μ₂ = S.act g₂ (Γ.s ν₂) ∧
        degToInt (Γ.d μ₁) - degToInt (Γ.d ν₁) = degToInt (Γ.d μ₂) - degToInt (Γ.d ν₂)
    · rcases hvalid with ⟨hμ₂, hdeg⟩
      let m₁ : Fin k → ℕ := (Γ.d ν₁ ⊔ Γ.d ν₂) - Γ.d ν₁
      let m₂ : Fin k → ℕ := (Γ.d ν₁ ⊔ Γ.d ν₂) - Γ.d ν₂
      let f₁ : Λ → Λ × G × Λ := fun lam₁ ↦
        (Γ.comp μ₁ (S.act g₁ lam₁), S.phi g₁ lam₁, Γ.comp ν₁ lam₁)
      let P : Λ → Prop := fun lam₁ ↦
        ∃ lam₂ ∈ Γ.rowSlice (Γ.s ν₂) m₂,
          Γ.comp μ₁ (S.act g₁ lam₁) = Γ.comp μ₂ (S.act g₂ lam₂) ∧
          S.phi g₁ lam₁ = S.phi g₂ lam₂ ∧
          Γ.comp ν₁ lam₁ = Γ.comp ν₂ lam₂
      let S₁ : Finset Λ := (Γ.rowSlice (Γ.s ν₁) m₁).filter (fun lam₁ ↦ ¬ P lam₁)
      refine ⟨S₁.image f₁, ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_image.mp ht with ⟨lam₁, hlam₁, rfl⟩
        have hrow := (Γ.mem_rowSlice).mp (Finset.mem_filter.mp hlam₁).1
        have hs1 : Γ.s μ₁ = Γ.r (S.act g₁ lam₁) := by rw [S.r_act, hrow.2.1, hμ₁]
        rw [Γ.s_comp hs1, Γ.s_comp hrow.2.1.symm, S.s_act, S.phi_act_s]
      · intro t₁ ht₁ t₂ ht₂ hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₁) with ⟨lam₁, hlam₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ht₂) with ⟨lam₂, hlam₂, rfl⟩
        have hlam_ne : lam₁ ≠ lam₂ := fun h ↦ hne (congrArg f₁ h)
        exact S.pairwiseDisjoint_basicSet_rowSlice μ₁ ν₁ g₁ m₁
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hlam₁).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hlam₂).1) hlam_ne
      · have href₁ := S.basicSet_eq_biUnion_rowSlice hμ₁ m₁
        have href₂ := S.basicSet_eq_biUnion_rowSlice hμ₂ m₂
        ext α
        constructor
        · rintro ⟨hα₁, hα₂⟩
          rw [href₁] at hα₁
          rcases Set.mem_iUnion₂.mp hα₁ with ⟨lam₁, hlam₁, hmem₁⟩
          refine Set.mem_iUnion₂.mpr ⟨f₁ lam₁, Finset.mem_image.mpr
            ⟨lam₁, Finset.mem_filter.mpr ⟨hlam₁, ?_⟩, rfl⟩, hmem₁⟩
          rintro ⟨lam₂, hlam₂, h1, h2, h3⟩
          apply hα₂; rw [href₂]
          refine Set.mem_iUnion₂.mpr ⟨lam₂, hlam₂, ?_⟩
          rwa [← h1, ← h2, ← h3]
        · intro hmem
          rcases Set.mem_iUnion₂.mp hmem with ⟨t, ht, hα⟩
          rcases Finset.mem_image.mp ht with ⟨lam₁, hlam₁, rfl⟩
          rcases Finset.mem_filter.mp hlam₁ with ⟨hrow₁, hnotP⟩
          dsimp only [f₁] at hα
          refine ⟨by rw [href₁]; exact Set.mem_iUnion₂.mpr ⟨lam₁, hrow₁, hα⟩, ?_⟩
          intro hα₂
          rw [href₂] at hα₂
          rcases Set.mem_iUnion₂.mp hα₂ with ⟨lam₂, hrow₂, hmem₂⟩
          exact hnotP ⟨lam₂, hrow₂,
            hpf.eq_params_of_refinement_inter hμ₁ hμ₂ hdeg hrow₁ hrow₂ hα hmem₂⟩
    · refine ⟨{(μ₁, g₁, ν₁)}, by simp [hμ₁], by simp, ?_⟩
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      ext α
      simp only [Set.mem_sdiff, and_iff_left_iff_imp]
      intro hα₁ hα₂
      apply hvalid
      refine ⟨?_, ?_⟩
      · rcases hα₂ with ⟨hμ₂, _⟩; exact hμ₂
      · rw [← S.degCocycle_of_mem_basicSet hα₁, S.degCocycle_of_mem_basicSet hα₂]
  · refine ⟨∅, by simp, by simp, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      S.basicSet_eq_empty_of_ne hμ₁, Set.empty_sdiff]

end IsPseudoFree

end SelfSimilarKGraph

end

end Papers.arxiv_2202_06906
