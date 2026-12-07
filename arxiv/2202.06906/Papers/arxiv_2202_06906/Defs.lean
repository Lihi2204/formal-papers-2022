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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Lattice

/-!
# Section 1.1: Higher-Rank Graphs ($k$-Graphs), $\Omega_k$, and Infinite Paths $\Lambda^\infty$

This module formalizes Section 1.1 (Notation and terminology) of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v2`):

* Degree monoid $\mathbb{N}^k$ (`Fin k → ℕ`) and degree group $\mathbb{Z}^k$ (`Fin k → ℤ`) with
  standard basis generators $e_1, \dots, e_k$ and coordinate-wise order, maximum ($\vee$), and
  minimum ($\wedge$).
* Higher-rank graphs ($k$-graphs) $\Lambda = (\Lambda^0, \Lambda, r, s, d)$ with the unique
  factorization property, row-finiteness, absence of sources, $\Lambda^n$, $v\Lambda^n$,
  path prefixes $\mu(0, m)$, suffixes $\mu(m, d(\mu))$, segments $\mu(m, n)$, and minimal common
  extensions $\Lambda^{\mathrm{min}}(\mu, \nu)$.
* The model $k$-graph $\Omega_k = \{(m, n) \in \mathbb{N}^k \times \mathbb{N}^k : m \le n\}$ and
  the space of infinite paths $\Lambda^\infty$ with range $r(x) = x(0, 0)$, shift $x(p, \infty)$,
  concatenation $\mu x$, and non-emptiness of $v\Lambda^\infty$ for every $v \in \Lambda^0$.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Degree monoid $\mathbb{N}^k$ and group $\mathbb{Z}^k$ -/

private theorem zero_le_deg {k : ℕ} (n : Fin k → ℕ) : (0 : Fin k → ℕ) ≤ n :=
  fun i ↦ Nat.zero_le (n i)

/-- The standard $i$-th basis generator $e_i \in \mathbb{N}^k$. -/
def stdBasis (k : ℕ) (i : Fin k) : Fin k → ℕ :=
  Pi.single i 1

@[simp]
theorem stdBasis_apply (k : ℕ) (i j : Fin k) :
    stdBasis k i j = if j = i then 1 else 0 := by
  simp [stdBasis, Pi.single_apply]

/-- Embedding of $\mathbb{N}^k$ into $\mathbb{Z}^k$. -/
def degToInt {k : ℕ} (n : Fin k → ℕ) : Fin k → ℤ :=
  fun i ↦ (n i : ℤ)

@[simp]
theorem degToInt_zero (k : ℕ) : degToInt (0 : Fin k → ℕ) = 0 := by
  ext i
  simp [degToInt]

@[simp]
theorem degToInt_add {k : ℕ} (m n : Fin k → ℕ) :
    degToInt (m + n) = degToInt m + degToInt n := by
  ext i
  simp [degToInt]

theorem degToInt_injective (k : ℕ) : Function.Injective (@degToInt k) := by
  intro m n h
  ext i
  exact Int.ofNat.inj (congrFun h i)

@[simp]
theorem degToInt_eq_iff {k : ℕ} {m n : Fin k → ℕ} :
    degToInt m = degToInt n ↔ m = n :=
  (degToInt_injective k).eq_iff

theorem degToInt_sub_of_le {k : ℕ} {m n : Fin k → ℕ} (h : m ≤ n) :
    degToInt (n - m) = degToInt n - degToInt m := by
  ext i
  simp [degToInt, Int.ofNat_sub (h i)]

/-! ## Section 1.1: Row-finite $k$-graphs without sources -/

/-- A row-finite $k$-graph without sources $\Lambda = (\Lambda^0, \Lambda, r, s, d)$
(`main.tex:107-111`). Vertices $\Lambda^0$ are identified with paths of degree $0$. -/
structure KGraph (k : ℕ) (Λ : Type u) [Countable Λ] [DecidableEq Λ] where
  /-- Range map $r : \Lambda \to \Lambda^0 \subseteq \Lambda$. -/
  r : Λ → Λ
  /-- Source map $s : \Lambda \to \Lambda^0 \subseteq \Lambda$. -/
  s : Λ → Λ
  /-- Degree functor $d : \Lambda \to \mathbb{N}^k$. -/
  d : Λ → (Fin k → ℕ)
  /-- Composition of paths $(\mu, \nu) \mapsto \mu\nu$, valid when $s(\mu) = r(\nu)$. -/
  comp : Λ → Λ → Λ
  /-- The range of any path has degree $0$. -/
  d_r : ∀ μ : Λ, d (r μ) = 0
  /-- The source of any path has degree $0$. -/
  d_s : ∀ μ : Λ, d (s μ) = 0
  /-- A path of degree $0$ is its own range. -/
  r_of_d_eq_zero : ∀ {v : Λ}, d v = 0 → r v = v
  /-- A path of degree $0$ is its own source. -/
  s_of_d_eq_zero : ∀ {v : Λ}, d v = 0 → s v = v
  /-- Range of a composite path: $r(\mu\nu) = r(\mu)$ when $s(\mu) = r(\nu)$. -/
  r_comp : ∀ {μ ν : Λ}, s μ = r ν → r (comp μ ν) = r μ
  /-- Source of a composite path: $s(\mu\nu) = s(\nu)$ when $s(\mu) = r(\nu)$. -/
  s_comp : ∀ {μ ν : Λ}, s μ = r ν → s (comp μ ν) = s ν
  /-- Degree functoriality: $d(\mu\nu) = d(\mu) + d(\nu)$ when $s(\mu) = r(\nu)$. -/
  d_comp : ∀ {μ ν : Λ}, s μ = r ν → d (comp μ ν) = d μ + d ν
  /-- Associativity of path composition. -/
  comp_assoc : ∀ {μ ν η : Λ}, s μ = r ν → s ν = r η →
    comp (comp μ ν) η = comp μ (comp ν η)
  /-- Left identity: $r(\mu)\mu = \mu$. -/
  r_comp_self : ∀ μ : Λ, comp (r μ) μ = μ
  /-- Right identity: $\mu s(\mu) = \mu$. -/
  comp_s_self : ∀ μ : Λ, comp μ (s μ) = μ
  /-- Unique factorization property (`main.tex:107`): for $\mu \in \Lambda$ and
  $m, n \in \mathbb{N}^k$ with $d(\mu) = m + n$, there exist unique $\alpha, \beta \in \Lambda$
  with $s(\alpha) = r(\beta)$, $d(\alpha) = m$, $d(\beta) = n$, and $\mu = \alpha\beta$. -/
  unique_factorization : ∀ (μ : Λ) (m n : Fin k → ℕ), d μ = m + n →
    ∃! p : Λ × Λ, s p.1 = r p.2 ∧ d p.1 = m ∧ d p.2 = n ∧ comp p.1 p.2 = μ
  /-- Row-finiteness (`main.tex:109`): for every $v \in \Lambda^0$ and $n \in \mathbb{N}^k$,
  the finite set $v\Lambda^n = \{\mu \in \Lambda : r(\mu) = v \wedge d(\mu) = n\}$. -/
  rowSlice : Λ → (Fin k → ℕ) → Finset Λ
  /-- Membership in $v\Lambda^n$. -/
  mem_rowSlice : ∀ {v : Λ} {n : Fin k → ℕ} {μ : Λ},
    μ ∈ rowSlice v n ↔ d v = 0 ∧ r μ = v ∧ d μ = n
  /-- Standing assumption: $\Lambda$ has no sources (`main.tex:109-111`), i.e.,
  $v\Lambda^n \neq \emptyset$ for all $v \in \Lambda^0$ and $n \in \mathbb{N}^k$. -/
  rowSlice_nonempty : ∀ {v : Λ}, d v = 0 → ∀ n : Fin k → ℕ, (rowSlice v n).Nonempty

namespace KGraph

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ)

/-- The vertex set $\Lambda^0 = \{\mu \in \Lambda : d(\mu) = 0\}$ (`main.tex:107`). -/
def vertices : Set Λ :=
  {v : Λ | Γ.d v = 0}

/-- The set of paths of degree $n$, $\Lambda^n = \{\mu \in \Lambda : d(\mu) = n\}$
(`main.tex:107`). -/
def degSet (n : Fin k → ℕ) : Set Λ :=
  {μ : Λ | Γ.d μ = n}

@[simp]
theorem mem_vertices {v : Λ} : v ∈ Γ.vertices ↔ Γ.d v = 0 :=
  Iff.rfl

@[simp]
theorem mem_degSet {n : Fin k → ℕ} {μ : Λ} : μ ∈ Γ.degSet n ↔ Γ.d μ = n :=
  Iff.rfl

@[simp]
theorem degSet_zero : Γ.degSet 0 = Γ.vertices := by
  ext μ
  rw [Γ.mem_degSet, Γ.mem_vertices]

theorem r_mem_vertices (μ : Λ) : Γ.r μ ∈ Γ.vertices :=
  (Γ.mem_vertices).mpr (Γ.d_r μ)

theorem s_mem_vertices (μ : Λ) : Γ.s μ ∈ Γ.vertices :=
  (Γ.mem_vertices).mpr (Γ.d_s μ)

@[simp]
theorem r_r (μ : Λ) : Γ.r (Γ.r μ) = Γ.r μ :=
  Γ.r_of_d_eq_zero (Γ.d_r μ)

@[simp]
theorem s_r (μ : Λ) : Γ.s (Γ.r μ) = Γ.r μ :=
  Γ.s_of_d_eq_zero (Γ.d_r μ)

@[simp]
theorem r_s (μ : Λ) : Γ.r (Γ.s μ) = Γ.s μ :=
  Γ.r_of_d_eq_zero (Γ.d_s μ)

@[simp]
theorem s_s (μ : Λ) : Γ.s (Γ.s μ) = Γ.s μ :=
  Γ.s_of_d_eq_zero (Γ.d_s μ)

/-- The type of vertices $\Lambda^0$ as a subtype of $\Lambda$. -/
abbrev Vertex : Type u :=
  {v : Λ // Γ.d v = 0}

/-- Morphisms from vertex $w$ to vertex $v$ in the small category $\Lambda$. -/
@[ext]
structure PathHom (w v : Γ.Vertex) : Type u where
  /-- The underlying path $\mu \in \Lambda$. -/
  path : Λ
  /-- Source condition $s(\mu) = w$. -/
  s_eq : Γ.s path = w.1
  /-- Range condition $r(\mu) = v$. -/
  r_eq : Γ.r path = v.1

/-- Canonical `CategoryTheory.SmallCategory` instance on $\Lambda^0$ (`main.tex:107`). -/
instance instSmallCategoryVertex : CategoryTheory.SmallCategory Γ.Vertex where
  Hom w v := Γ.PathHom w v
  id v := ⟨v.1, Γ.s_of_d_eq_zero v.2, Γ.r_of_d_eq_zero v.2⟩
  comp f g :=
    have hgf : Γ.s g.path = Γ.r f.path := by rw [g.s_eq, f.r_eq]
    ⟨Γ.comp g.path f.path, by rw [Γ.s_comp hgf, f.s_eq], by rw [Γ.r_comp hgf, g.r_eq]⟩
  id_comp f := by
    ext
    dsimp
    rw [← f.s_eq, Γ.comp_s_self]
  comp_id f := by
    ext
    dsimp
    rw [← f.r_eq, Γ.r_comp_self]
  assoc f g h := by
    ext
    dsimp
    have h1 : Γ.s h.path = Γ.r g.path := by rw [h.s_eq, g.r_eq]
    have h2 : Γ.s g.path = Γ.r f.path := by rw [g.s_eq, f.r_eq]
    exact (Γ.comp_assoc h1 h2).symm

/-- For $A, B \subseteq \Lambda$, $AB = \{\mu\nu : \mu \in A, \nu \in B, s(\mu) = r(\nu)\}$
(`main.tex:107`). -/
def mulSet (A B : Set Λ) : Set Λ :=
  {η : Λ | ∃ μ ∈ A, ∃ ν ∈ B, Γ.s μ = Γ.r ν ∧ Γ.comp μ ν = η}

/-- No vertex is a source in the sense of `main.tex:109`: for every $v \in \Lambda^0$ and every
$1 \le i \le k$, $v\Lambda^{e_i} \neq \emptyset$. -/
theorem rowSlice_stdBasis_nonempty {v : Λ} (hv : Γ.d v = 0) (i : Fin k) :
    (Γ.rowSlice v (stdBasis k i)).Nonempty :=
  Γ.rowSlice_nonempty hv (stdBasis k i)

/-! ### Prefix $\mu(0, m)$, suffix $\mu(m, d(\mu))$, and segment $\mu(m, n)$ -/

/-- The unique prefix $\mu(0, m)$ of $\mu \in \Lambda$ of degree $m \le d(\mu)$
(`main.tex:107`). If $m \not\le d(\mu)$, defaults to $r(\mu)$. -/
noncomputable def prefixOf (μ : Λ) (m : Fin k → ℕ) : Λ :=
  if h : m ≤ Γ.d μ then
    (Γ.unique_factorization μ m (Γ.d μ - m) (by
      ext i
      exact (Nat.add_sub_of_le (h i)).symm)).choose.1
  else
    Γ.r μ

/-- The unique suffix $\mu(m, d(\mu))$ of $\mu \in \Lambda$ of degree $d(\mu) - m$ for
$m \le d(\mu)$ (`main.tex:107`). If $m \not\le d(\mu)$, defaults to $\mu$. -/
noncomputable def suffixOf (μ : Λ) (m : Fin k → ℕ) : Λ :=
  if h : m ≤ Γ.d μ then
    (Γ.unique_factorization μ m (Γ.d μ - m) (by
      ext i
      exact (Nat.add_sub_of_le (h i)).symm)).choose.2
  else
    μ

theorem prefixOf_suffixOf_spec {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.s (Γ.prefixOf μ m) = Γ.r (Γ.suffixOf μ m) ∧
      Γ.d (Γ.prefixOf μ m) = m ∧
      Γ.d (Γ.suffixOf μ m) = Γ.d μ - m ∧
      Γ.comp (Γ.prefixOf μ m) (Γ.suffixOf μ m) = μ := by
  have hd : Γ.d μ = m + (Γ.d μ - m) := by
    ext i
    exact (Nat.add_sub_of_le (h i)).symm
  have hspec := (Γ.unique_factorization μ m (Γ.d μ - m) hd).choose_spec.1
  simp only [prefixOf, suffixOf, h, ↓reduceDIte]
  exact hspec

@[simp]
theorem s_prefixOf {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.s (Γ.prefixOf μ m) = Γ.r (Γ.suffixOf μ m) :=
  (Γ.prefixOf_suffixOf_spec h).1

@[simp]
theorem d_prefixOf {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.d (Γ.prefixOf μ m) = m :=
  (Γ.prefixOf_suffixOf_spec h).2.1

@[simp]
theorem d_suffixOf {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.d (Γ.suffixOf μ m) = Γ.d μ - m :=
  (Γ.prefixOf_suffixOf_spec h).2.2.1

@[simp]
theorem comp_prefixOf_suffixOf {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.comp (Γ.prefixOf μ m) (Γ.suffixOf μ m) = μ :=
  (Γ.prefixOf_suffixOf_spec h).2.2.2

theorem eq_prefixOf_and_eq_suffixOf {μ α β : Λ} {m : Fin k → ℕ}
    (hs : Γ.s α = Γ.r β) (hdα : Γ.d α = m) (hcomp : Γ.comp α β = μ) :
    α = Γ.prefixOf μ m ∧ β = Γ.suffixOf μ m := by
  have hμd : Γ.d μ = m + Γ.d β := by
    rw [← hcomp, Γ.d_comp hs, hdα]
  have hm : m ≤ Γ.d μ := by
    intro i
    rw [hμd]
    exact Nat.le_add_right (m i) (Γ.d β i)
  have hdβ : Γ.d β = Γ.d μ - m := by
    ext i
    have hi := congrFun hμd i
    change Γ.d μ i = m i + Γ.d β i at hi
    change Γ.d β i = Γ.d μ i - m i
    omega
  have hd : Γ.d μ = m + (Γ.d μ - m) := by
    ext i
    exact (Nat.add_sub_of_le (hm i)).symm
  have huniq := (Γ.unique_factorization μ m (Γ.d μ - m) hd).choose_spec.2 ⟨α, β⟩
    ⟨hs, hdα, hdβ, hcomp⟩
  have h1 : α = (Γ.unique_factorization μ m (Γ.d μ - m) hd).choose.1 :=
    congrArg Prod.fst huniq
  have h2 : β = (Γ.unique_factorization μ m (Γ.d μ - m) hd).choose.2 :=
    congrArg Prod.snd huniq
  simp only [prefixOf, suffixOf, hm, ↓reduceDIte]
  exact ⟨h1, h2⟩

@[simp]
theorem r_prefixOf {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.r (Γ.prefixOf μ m) = Γ.r μ := by
  have h1 := congrArg Γ.r (Γ.comp_prefixOf_suffixOf h)
  rw [Γ.r_comp (Γ.s_prefixOf h)] at h1
  exact h1

@[simp]
theorem s_suffixOf {μ : Λ} {m : Fin k → ℕ} (h : m ≤ Γ.d μ) :
    Γ.s (Γ.suffixOf μ m) = Γ.s μ := by
  have h1 := congrArg Γ.s (Γ.comp_prefixOf_suffixOf h)
  rw [Γ.s_comp (Γ.s_prefixOf h)] at h1
  exact h1

@[simp]
theorem prefixOf_zero (μ : Λ) : Γ.prefixOf μ 0 = Γ.r μ := by
  have h := Γ.eq_prefixOf_and_eq_suffixOf (μ := μ) (α := Γ.r μ) (β := μ) (m := 0)
    (Γ.s_r μ) (Γ.d_r μ) (Γ.r_comp_self μ)
  exact h.1.symm

@[simp]
theorem suffixOf_zero (μ : Λ) : Γ.suffixOf μ 0 = μ := by
  have h := Γ.eq_prefixOf_and_eq_suffixOf (μ := μ) (α := Γ.r μ) (β := μ) (m := 0)
    (Γ.s_r μ) (Γ.d_r μ) (Γ.r_comp_self μ)
  exact h.2.symm

@[simp]
theorem prefixOf_self (μ : Λ) : Γ.prefixOf μ (Γ.d μ) = μ := by
  have h := Γ.eq_prefixOf_and_eq_suffixOf (μ := μ) (α := μ) (β := Γ.s μ) (m := Γ.d μ)
    (Γ.r_s μ).symm rfl (Γ.comp_s_self μ)
  exact h.1.symm

@[simp]
theorem suffixOf_self (μ : Λ) : Γ.suffixOf μ (Γ.d μ) = Γ.s μ := by
  have h := Γ.eq_prefixOf_and_eq_suffixOf (μ := μ) (α := μ) (β := Γ.s μ) (m := Γ.d μ)
    (Γ.r_s μ).symm rfl (Γ.comp_s_self μ)
  exact h.2.symm

@[simp]
theorem prefixOf_comp_left {α β : Λ} (hs : Γ.s α = Γ.r β) :
    Γ.prefixOf (Γ.comp α β) (Γ.d α) = α :=
  (Γ.eq_prefixOf_and_eq_suffixOf hs rfl rfl).1.symm

@[simp]
theorem suffixOf_comp_left {α β : Λ} (hs : Γ.s α = Γ.r β) :
    Γ.suffixOf (Γ.comp α β) (Γ.d α) = β :=
  (Γ.eq_prefixOf_and_eq_suffixOf hs rfl rfl).2.symm

/-- Left cancellation in a $k$-graph: $\mu\alpha = \mu\beta \implies \alpha = \beta$ when
$s(\mu) = r(\alpha)$ and $s(\mu) = r(\beta)$. -/
theorem comp_left_cancel {μ α β : Λ} (hα : Γ.s μ = Γ.r α) (hβ : Γ.s μ = Γ.r β)
    (heq : Γ.comp μ α = Γ.comp μ β) : α = β := by
  have h1 := Γ.suffixOf_comp_left hα
  have h2 := Γ.suffixOf_comp_left hβ
  rw [heq] at h1
  exact h1.symm.trans h2

/-- Right cancellation in a $k$-graph: $\alpha\nu = \beta\nu \implies \alpha = \beta$ when
$s(\alpha) = r(\nu)$ and $s(\beta) = r(\nu)$. -/
theorem comp_right_cancel {α β ν : Λ} (hα : Γ.s α = Γ.r ν) (hβ : Γ.s β = Γ.r ν)
    (heq : Γ.comp α ν = Γ.comp β ν) : α = β := by
  have hd : Γ.d α = Γ.d β := by
    have h1 := congrArg Γ.d heq
    rw [Γ.d_comp hα, Γ.d_comp hβ] at h1
    ext i
    have hi := congrFun h1 i
    change Γ.d α i + Γ.d ν i = Γ.d β i + Γ.d ν i at hi
    omega
  have h1 := Γ.prefixOf_comp_left hα
  have h2 := Γ.prefixOf_comp_left hβ
  rw [heq, hd] at h1
  exact h1.symm.trans h2

/-- Prefix of a prefix: $(\mu(0, n))(0, m) = \mu(0, m)$ for $m \le n \le d(\mu)$. -/
theorem prefixOf_prefixOf {μ : Λ} {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.prefixOf (Γ.prefixOf μ n) m = Γ.prefixOf μ m := by
  have hmn' : m ≤ Γ.d (Γ.prefixOf μ n) := by rw [Γ.d_prefixOf hn]; exact hmn
  have h1 := Γ.comp_prefixOf_suffixOf hmn'
  have h2 := Γ.comp_prefixOf_suffixOf hn
  have hs1 := Γ.s_prefixOf hmn'
  have hs2 : Γ.s (Γ.suffixOf (Γ.prefixOf μ n) m) = Γ.r (Γ.suffixOf μ n) := by
    rw [Γ.s_suffixOf hmn', Γ.s_prefixOf hn]
  have h3 : Γ.comp (Γ.prefixOf (Γ.prefixOf μ n) m)
      (Γ.comp (Γ.suffixOf (Γ.prefixOf μ n) m) (Γ.suffixOf μ n)) = μ := by
    rw [← Γ.comp_assoc hs1 hs2, h1, h2]
  have hs3 : Γ.s (Γ.prefixOf (Γ.prefixOf μ n) m) =
      Γ.r (Γ.comp (Γ.suffixOf (Γ.prefixOf μ n) m) (Γ.suffixOf μ n)) := by
    rw [Γ.r_comp hs2, hs1]
  exact (Γ.eq_prefixOf_and_eq_suffixOf hs3 (Γ.d_prefixOf hmn') h3).1

/-- Suffix of a suffix: $(\mu(m, d(\mu)))(n - m, d(\mu) - m) = \mu(n, d(\mu))$ for
$m \le n \le d(\mu)$. -/
theorem suffixOf_suffixOf {μ : Λ} {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.suffixOf (Γ.suffixOf μ m) (n - m) = Γ.suffixOf μ n := by
  have hm : m ≤ Γ.d μ := le_trans hmn hn
  have hnm : n - m ≤ Γ.d (Γ.suffixOf μ m) := by
    rw [Γ.d_suffixOf hm]
    intro i
    exact Nat.sub_le_sub_right (hn i) (m i)
  have h1 := Γ.comp_prefixOf_suffixOf hnm
  have h2 := Γ.comp_prefixOf_suffixOf hm
  have hs1 : Γ.s (Γ.prefixOf μ m) = Γ.r (Γ.prefixOf (Γ.suffixOf μ m) (n - m)) := by
    rw [Γ.r_prefixOf hnm, Γ.s_prefixOf hm]
  have hs2 := Γ.s_prefixOf hnm
  have h3 : Γ.comp (Γ.comp (Γ.prefixOf μ m) (Γ.prefixOf (Γ.suffixOf μ m) (n - m)))
      (Γ.suffixOf (Γ.suffixOf μ m) (n - m)) = μ := by
    rw [Γ.comp_assoc hs1 hs2, h1, h2]
  have hs3 : Γ.s (Γ.comp (Γ.prefixOf μ m) (Γ.prefixOf (Γ.suffixOf μ m) (n - m))) =
      Γ.r (Γ.suffixOf (Γ.suffixOf μ m) (n - m)) := by
    rw [Γ.s_comp hs1, hs2]
  have hd3 : Γ.d (Γ.comp (Γ.prefixOf μ m) (Γ.prefixOf (Γ.suffixOf μ m) (n - m))) = n := by
    rw [Γ.d_comp hs1, Γ.d_prefixOf hm, Γ.d_prefixOf hnm]
    ext i
    exact Nat.add_sub_of_le (hmn i)
  exact (Γ.eq_prefixOf_and_eq_suffixOf hs3 hd3 h3).2

/-- The segment $\mu(m, n)$ of $\mu \in \Lambda$ for $m \le n \le d(\mu)$. -/
noncomputable def segmentOf (μ : Λ) (m n : Fin k → ℕ) : Λ :=
  Γ.suffixOf (Γ.prefixOf μ n) m

theorem segmentOf_def (μ : Λ) (m n : Fin k → ℕ) :
    Γ.segmentOf μ m n = Γ.suffixOf (Γ.prefixOf μ n) m := by
  rfl

theorem comp_prefixOf_segmentOf {μ : Λ} {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.comp (Γ.prefixOf μ m) (Γ.segmentOf μ m n) = Γ.prefixOf μ n := by
  have hmn' : m ≤ Γ.d (Γ.prefixOf μ n) := by rw [Γ.d_prefixOf hn]; exact hmn
  unfold segmentOf
  rw [← Γ.prefixOf_prefixOf hmn hn]
  exact Γ.comp_prefixOf_suffixOf hmn'

@[simp]
theorem d_segmentOf {μ : Λ} {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.d (Γ.segmentOf μ m n) = n - m := by
  have hmn' : m ≤ Γ.d (Γ.prefixOf μ n) := by rw [Γ.d_prefixOf hn]; exact hmn
  unfold segmentOf
  rw [Γ.d_suffixOf hmn', Γ.d_prefixOf hn]

@[simp]
theorem r_segmentOf {μ : Λ} {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.r (Γ.segmentOf μ m n) = Γ.s (Γ.prefixOf μ m) := by
  have hmn' : m ≤ Γ.d (Γ.prefixOf μ n) := by rw [Γ.d_prefixOf hn]; exact hmn
  unfold segmentOf
  rw [← Γ.s_prefixOf hmn', Γ.prefixOf_prefixOf hmn hn]

@[simp]
theorem s_segmentOf {μ : Λ} {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.s (Γ.segmentOf μ m n) = Γ.s (Γ.prefixOf μ n) := by
  have hmn' : m ≤ Γ.d (Γ.prefixOf μ n) := by rw [Γ.d_prefixOf hn]; exact hmn
  unfold segmentOf
  exact Γ.s_suffixOf hmn'

theorem comp_segmentOf {μ : Λ} {m n l : Fin k → ℕ}
    (hmn : m ≤ n) (hnl : n ≤ l) (hl : l ≤ Γ.d μ) :
    Γ.comp (Γ.segmentOf μ m n) (Γ.segmentOf μ n l) = Γ.segmentOf μ m l := by
  have hml : m ≤ l := le_trans hmn hnl
  have hnl_d : n ≤ Γ.d μ := le_trans hnl hl
  have hs1 : Γ.s (Γ.prefixOf μ m) = Γ.r (Γ.segmentOf μ m n) :=
    (Γ.r_segmentOf hmn hnl_d).symm
  have hs2 : Γ.s (Γ.segmentOf μ m n) = Γ.r (Γ.segmentOf μ n l) := by
    rw [Γ.s_segmentOf hmn hnl_d, Γ.r_segmentOf hnl hl]
  have hs3 : Γ.s (Γ.prefixOf μ m) =
      Γ.r (Γ.comp (Γ.segmentOf μ m n) (Γ.segmentOf μ n l)) := by
    rw [Γ.r_comp hs2, hs1]
  have hs4 : Γ.s (Γ.prefixOf μ m) = Γ.r (Γ.segmentOf μ m l) :=
    (Γ.r_segmentOf hml hl).symm
  apply Γ.comp_left_cancel hs3 hs4
  rw [← Γ.comp_assoc hs1 hs2, Γ.comp_prefixOf_segmentOf hmn hnl_d,
    Γ.comp_prefixOf_segmentOf hnl hl, Γ.comp_prefixOf_segmentOf hml hl]

/-! ### Minimal common extensions $\Lambda^{\mathrm{min}}(\mu, \nu)$ -/

/-- The set of minimal common extensions
$\Lambda^{\mathrm{min}}(\mu, \nu) = \{(\alpha, \beta) \in \Lambda \times \Lambda :
  \mu\alpha = \nu\beta, d(\mu\alpha) = d(\mu) \vee d(\nu)\}$ (`main.tex:107`). -/
def minExt (μ ν : Λ) : Set (Λ × Λ) :=
  {p : Λ × Λ |
    Γ.s μ = Γ.r p.1 ∧
    Γ.s ν = Γ.r p.2 ∧
    Γ.comp μ p.1 = Γ.comp ν p.2 ∧
    Γ.d (Γ.comp μ p.1) = Γ.d μ ⊔ Γ.d ν}

@[simp]
theorem mem_minExt {μ ν : Λ} {p : Λ × Λ} :
    p ∈ Γ.minExt μ ν ↔
      Γ.s μ = Γ.r p.1 ∧
      Γ.s ν = Γ.r p.2 ∧
      Γ.comp μ p.1 = Γ.comp ν p.2 ∧
      Γ.d (Γ.comp μ p.1) = Γ.d μ ⊔ Γ.d ν := by
  simp [minExt]

theorem d_fst_of_mem_minExt {μ ν : Λ} {p : Λ × Λ} (hp : p ∈ Γ.minExt μ ν) :
    Γ.d p.1 = (Γ.d μ ⊔ Γ.d ν) - Γ.d μ := by
  rw [Γ.mem_minExt] at hp
  have hd := hp.2.2.2
  rw [Γ.d_comp hp.1] at hd
  ext i
  have hi := congrFun hd i
  change Γ.d μ i + Γ.d p.1 i = (Γ.d μ ⊔ Γ.d ν) i at hi
  change Γ.d p.1 i = (Γ.d μ ⊔ Γ.d ν) i - Γ.d μ i
  omega

theorem d_snd_of_mem_minExt {μ ν : Λ} {p : Λ × Λ} (hp : p ∈ Γ.minExt μ ν) :
    Γ.d p.2 = (Γ.d μ ⊔ Γ.d ν) - Γ.d ν := by
  rw [Γ.mem_minExt] at hp
  have hd := hp.2.2.2
  rw [hp.2.2.1, Γ.d_comp hp.2.1] at hd
  ext i
  have hi := congrFun hd i
  change Γ.d ν i + Γ.d p.2 i = (Γ.d μ ⊔ Γ.d ν) i at hi
  change Γ.d p.2 i = (Γ.d μ ⊔ Γ.d ν) i - Γ.d ν i
  omega

/-- Because $\Lambda$ is row-finite, $\Lambda^{\mathrm{min}}(\mu, \nu)$ is a finite set. -/
def minExtFinset (μ ν : Λ) : Finset (Λ × Λ) :=
  ((Γ.rowSlice (Γ.s μ) ((Γ.d μ ⊔ Γ.d ν) - Γ.d μ)) ×ˢ
    (Γ.rowSlice (Γ.s ν) ((Γ.d μ ⊔ Γ.d ν) - Γ.d ν))).filter
    (fun p ↦ Γ.comp μ p.1 = Γ.comp ν p.2)

theorem minExtFinset_def (μ ν : Λ) :
    Γ.minExtFinset μ ν =
      ((Γ.rowSlice (Γ.s μ) ((Γ.d μ ⊔ Γ.d ν) - Γ.d μ)) ×ˢ
        (Γ.rowSlice (Γ.s ν) ((Γ.d μ ⊔ Γ.d ν) - Γ.d ν))).filter
        (fun p ↦ Γ.comp μ p.1 = Γ.comp ν p.2) := by
  rfl

@[simp]
theorem mem_minExtFinset {μ ν : Λ} {p : Λ × Λ} :
    p ∈ Γ.minExtFinset μ ν ↔ p ∈ Γ.minExt μ ν := by
  simp only [minExtFinset, Finset.mem_filter, Finset.mem_product, Γ.mem_rowSlice, mem_minExt]
  constructor
  · rintro ⟨⟨⟨_, hr1, hd1⟩, ⟨_, hr2, hd2⟩⟩, hcomp⟩
    refine ⟨hr1.symm, hr2.symm, hcomp, ?_⟩
    rw [Γ.d_comp hr1.symm, hd1]
    ext i
    exact Nat.add_sub_of_le (le_sup_left (a := Γ.d μ) (b := Γ.d ν) i)
  · rintro ⟨hr1, hr2, hcomp, hd⟩
    have hp : p ∈ Γ.minExt μ ν := (Γ.mem_minExt).mpr ⟨hr1, hr2, hcomp, hd⟩
    refine ⟨⟨⟨Γ.d_s μ, hr1.symm, Γ.d_fst_of_mem_minExt hp⟩,
      ⟨Γ.d_s ν, hr2.symm, Γ.d_snd_of_mem_minExt hp⟩⟩, hcomp⟩

/-! ### The model $k$-graph $\Omega_k$ and infinite paths $\Lambda^\infty$ -/

/-- The model $k$-graph $\Omega_k = \{(m, n) \in \mathbb{N}^k \times \mathbb{N}^k : m \le n\}$
(`main.tex:113`). -/
@[ext]
structure OmegaK (k : ℕ) where
  /-- Starting coordinate $m \in \mathbb{N}^k$. -/
  fst : Fin k → ℕ
  /-- Ending coordinate $n \in \mathbb{N}^k$. -/
  snd : Fin k → ℕ
  /-- Order condition $m \le n$. -/
  le : fst ≤ snd
  deriving DecidableEq

instance instCountableOmegaK (k : ℕ) : Countable (OmegaK k) :=
  Function.Injective.countable (f := fun x : OmegaK k ↦ (x.fst, x.snd))
    (fun x y h ↦ by
      cases x
      cases y
      cases h
      rfl)

/-- By defining $(m, n) \cdot (n, l) := (m, l)$, $r(m, n) := (m, m)$, $s(m, n) := (n, n)$,
$\Omega_k$ is a row-finite $k$-graph without sources (`main.tex:113`). -/
def omegaKGraph (k : ℕ) : KGraph k (OmegaK k) where
  r x := ⟨x.fst, x.fst, le_rfl⟩
  s x := ⟨x.snd, x.snd, le_rfl⟩
  d x := x.snd - x.fst
  comp x y :=
    if h : x.snd = y.fst then
      ⟨x.fst, y.snd, le_trans x.le (h ▸ y.le)⟩
    else
      x
  d_r x := by ext i; exact Nat.sub_self (x.fst i)
  d_s x := by ext i; exact Nat.sub_self (x.snd i)
  r_of_d_eq_zero {v} hv := by
    ext i
    · rfl
    · have hi : v.snd i - v.fst i = 0 := congrFun hv i
      have hlei : v.fst i ≤ v.snd i := v.le i
      change v.fst i = v.snd i
      omega
  s_of_d_eq_zero {v} hv := by
    ext i
    · have hi : v.snd i - v.fst i = 0 := congrFun hv i
      have hlei : v.fst i ≤ v.snd i := v.le i
      change v.snd i = v.fst i
      omega
    · rfl
  r_comp {x y} h := by
    have hxy : x.snd = y.fst := congrArg OmegaK.fst h
    simp [hxy]
  s_comp {x y} h := by
    have hxy : x.snd = y.fst := congrArg OmegaK.fst h
    simp [hxy]
  d_comp {x y} h := by
    have hxy : x.snd = y.fst := congrArg OmegaK.fst h
    simp only [hxy, ↓reduceDIte]
    ext i
    have h1 : x.fst i ≤ x.snd i := x.le i
    have h2 : y.fst i ≤ y.snd i := y.le i
    have h3 : x.snd i = y.fst i := congrFun hxy i
    change y.snd i - x.fst i = (y.fst i - x.fst i) + (y.snd i - y.fst i)
    omega
  comp_assoc {x y z} hxy hyz := by
    have h1 : x.snd = y.fst := congrArg OmegaK.fst hxy
    have h2 : y.snd = z.fst := congrArg OmegaK.fst hyz
    simp [h1, h2]
  r_comp_self x := by simp
  comp_s_self x := by simp
  unique_factorization x m n hd := by
    refine ⟨(⟨x.fst, x.fst + m, fun i ↦ Nat.le_add_right _ _⟩,
      ⟨x.fst + m, x.snd, fun i ↦ by
        have hi : x.snd i - x.fst i = m i + n i := congrFun hd i
        have hle : x.fst i ≤ x.snd i := x.le i
        change x.fst i + m i ≤ x.snd i
        omega⟩), ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_⟩
      · ext i
        change (x.fst i + m i) - x.fst i = m i
        omega
      · ext i
        have hi : x.snd i - x.fst i = m i + n i := congrFun hd i
        have hle : x.fst i ≤ x.snd i := x.le i
        change x.snd i - (x.fst i + m i) = n i
        omega
      · simp
    · rintro ⟨a, b⟩ ⟨hs, hda, _hdb, hcomp⟩
      have hab : a.snd = b.fst := congrArg OmegaK.fst hs
      simp only [hab, ↓reduceDIte] at hcomp
      have haf : a.fst = x.fst := by rw [← hcomp]
      have hbs : b.snd = x.snd := by rw [← hcomp]
      have has : a.snd = x.fst + m := by
        ext i
        have hi : a.snd i - a.fst i = m i := congrFun hda i
        have hlei : a.fst i ≤ a.snd i := a.le i
        have hafi : a.fst i = x.fst i := congrFun haf i
        change a.snd i = x.fst i + m i
        omega
      have hbf : b.fst = x.fst + m := hab.symm.trans has
      refine Prod.ext ?_ ?_
      · ext i
        · exact congrFun haf i
        · exact congrFun has i
      · ext i
        · exact congrFun hbf i
        · exact congrFun hbs i
  rowSlice v n :=
    if v.snd - v.fst = 0 then
      {⟨v.fst, v.fst + n, fun i ↦ Nat.le_add_right _ _⟩}
    else
      ∅
  mem_rowSlice {v n x} := by
    by_cases hv : v.snd - v.fst = 0
    · have hvf : v.fst = v.snd := by
        ext i
        have hi : v.snd i - v.fst i = 0 := congrFun hv i
        have hle : v.fst i ≤ v.snd i := v.le i
        omega
      simp only [hv, ↓reduceIte, Finset.mem_singleton, true_and]
      constructor
      · rintro rfl
        refine ⟨?_, ?_⟩
        · ext i
          · rfl
          · exact congrFun hvf i
        · ext i
          change (v.fst i + n i) - v.fst i = n i
          omega
      · rintro ⟨hr, hd⟩
        have hxf : x.fst = v.fst := by rw [← hr]
        have hxs : x.snd = v.fst + n := by
          ext i
          have hi : x.snd i - x.fst i = n i := congrFun hd i
          have hle : x.fst i ≤ x.snd i := x.le i
          have hxfi : x.fst i = v.fst i := congrFun hxf i
          change x.snd i = v.fst i + n i
          omega
        ext i
        · exact congrFun hxf i
        · exact congrFun hxs i
    · simp [hv]
  rowSlice_nonempty {v} hv n := by
    simp [hv]

/-- An infinite path of $\Lambda$ (`main.tex:113`): a $k$-graph homomorphism
$x : \Omega_k \to \Lambda$ sending $(m, n)$ (for $m \le n$) to $x(m, n) \in \Lambda^{n - m}$
with $x(m, n) x(n, l) = x(m, l)$. -/
structure InfinitePath : Type u where
  /-- Evaluation of the infinite path on a pair $(m, n)$ with $m \le n$. -/
  seg : (Fin k → ℕ) → (Fin k → ℕ) → Λ
  /-- Degree of $x(m, n)$ is $n - m$ whenever $m \le n$. -/
  d_seg : ∀ {m n : Fin k → ℕ}, m ≤ n → Γ.d (seg m n) = n - m
  /-- Compatibility $s(x(m, n)) = r(x(n, l))$ whenever $m \le n \le l$. -/
  s_seg_eq_r_seg : ∀ {m n l : Fin k → ℕ}, m ≤ n → n ≤ l →
    Γ.s (seg m n) = Γ.r (seg n l)
  /-- Functoriality $x(m, n) x(n, l) = x(m, l)$ whenever $m \le n \le l$. -/
  comp_seg : ∀ {m n l : Fin k → ℕ}, m ≤ n → n ≤ l →
    Γ.comp (seg m n) (seg n l) = seg m l
  /-- Outside $\Omega_k$ ($m \not\le n$), `seg m n` is canonically fixed to `seg 0 0`. -/
  seg_of_not_le : ∀ {m n : Fin k → ℕ}, ¬ m ≤ n → seg m n = seg 0 0

namespace InfinitePath

variable {Γ}

/-- The range of an infinite path $x \in \Lambda^\infty$ is $r(x) = x(0, 0)$
(`main.tex:113`). -/
def r (x : Γ.InfinitePath) : Λ :=
  x.seg 0 0

@[simp]
theorem d_seg_self (x : Γ.InfinitePath) (m : Fin k → ℕ) :
    Γ.d (x.seg m m) = 0 := by
  rw [x.d_seg (le_rfl : m ≤ m)]
  ext i
  exact Nat.sub_self (m i)

@[simp]
theorem d_r (x : Γ.InfinitePath) : Γ.d x.r = 0 :=
  x.d_seg_self 0

@[simp]
theorem d_seg_zero (x : Γ.InfinitePath) (n : Fin k → ℕ) :
    Γ.d (x.seg 0 n) = n := by
  rw [x.d_seg (zero_le_deg n)]
  ext i
  exact Nat.sub_zero (n i)

@[simp]
theorem r_seg (x : Γ.InfinitePath) {m n : Fin k → ℕ} (h : m ≤ n) :
    Γ.r (x.seg m n) = x.seg m m := by
  have hs := x.s_seg_eq_r_seg (le_rfl : m ≤ m) h
  rw [← hs]
  exact Γ.s_of_d_eq_zero (x.d_seg_self m)

@[simp]
theorem s_seg (x : Γ.InfinitePath) {m n : Fin k → ℕ} (h : m ≤ n) :
    Γ.s (x.seg m n) = x.seg n n := by
  have hs := x.s_seg_eq_r_seg h (le_rfl : n ≤ n)
  rw [hs]
  exact Γ.r_of_d_eq_zero (x.d_seg_self n)

theorem r_seg_zero (x : Γ.InfinitePath) (n : Fin k → ℕ) :
    Γ.r (x.seg 0 n) = x.r :=
  x.r_seg (zero_le_deg n)

/-- Every segment $x(m, n)$ is the segment $(x(0, n))(m, n)$ of the prefix $x(0, n)$. -/
theorem seg_eq_segmentOf_zero (x : Γ.InfinitePath) {m n : Fin k → ℕ} (h : m ≤ n) :
    x.seg m n = Γ.segmentOf (x.seg 0 n) m n := by
  have h0m : (0 : Fin k → ℕ) ≤ m := zero_le_deg m
  have hdm : Γ.d (x.seg 0 m) = m := x.d_seg_zero m
  have hcomp := x.comp_seg h0m h
  have hs := x.s_seg_eq_r_seg h0m h
  have h1 := Γ.eq_prefixOf_and_eq_suffixOf hs hdm hcomp
  unfold segmentOf
  have hpref : Γ.prefixOf (x.seg 0 n) n = x.seg 0 n := by
    have hself := Γ.prefixOf_self (x.seg 0 n)
    rw [x.d_seg_zero n] at hself
    exact hself
  rw [hpref]
  exact h1.2

theorem prefixOf_seg_zero (x : Γ.InfinitePath) {m n : Fin k → ℕ} (h : m ≤ n) :
    Γ.prefixOf (x.seg 0 n) m = x.seg 0 m := by
  have h0m : (0 : Fin k → ℕ) ≤ m := zero_le_deg m
  have hdm : Γ.d (x.seg 0 m) = m := x.d_seg_zero m
  have hcomp := x.comp_seg h0m h
  have hs := x.s_seg_eq_r_seg h0m h
  exact (Γ.eq_prefixOf_and_eq_suffixOf hs hdm hcomp).1.symm

/-- Two infinite paths are equal if and only if they have the same prefixes $x(0, n)$
for all $n \in \mathbb{N}^k$. -/
@[ext]
theorem ext {x y : Γ.InfinitePath} (h : ∀ n : Fin k → ℕ, x.seg 0 n = y.seg 0 n) :
    x = y := by
  have hseg : x.seg = y.seg := by
    ext m n
    by_cases hmn : m ≤ n
    · rw [x.seg_eq_segmentOf_zero hmn, y.seg_eq_segmentOf_zero hmn, h n]
    · rw [x.seg_of_not_le hmn, y.seg_of_not_le hmn, h 0]
  cases x
  cases y
  congr

/-- Shifted infinite path $x(p, \infty) \in \Lambda^\infty$ defined by
$(x(p, \infty))(m, n) = x(p + m, p + n)$ (`main.tex:538`). -/
def shift (x : Γ.InfinitePath) (p : Fin k → ℕ) : Γ.InfinitePath where
  seg m n :=
    if m ≤ n then x.seg (p + m) (p + n) else x.seg p p
  d_seg {m n} hmn := by
    simp only [hmn, ↓reduceIte]
    have hpmn : p + m ≤ p + n := fun i ↦ Nat.add_le_add_left (hmn i) (p i)
    rw [x.d_seg hpmn]
    ext i
    change (p i + n i) - (p i + m i) = n i - m i
    omega
  s_seg_eq_r_seg {m n l} hmn hnl := by
    simp only [hmn, hnl, ↓reduceIte]
    exact x.s_seg_eq_r_seg (fun i ↦ Nat.add_le_add_left (hmn i) (p i))
      (fun i ↦ Nat.add_le_add_left (hnl i) (p i))
  comp_seg {m n l} hmn hnl := by
    have hml : m ≤ l := le_trans hmn hnl
    simp only [hmn, hnl, hml, ↓reduceIte]
    exact x.comp_seg (fun i ↦ Nat.add_le_add_left (hmn i) (p i))
      (fun i ↦ Nat.add_le_add_left (hnl i) (p i))
  seg_of_not_le {m n} hmn := by
    simp [hmn]

@[simp]
theorem shift_seg (x : Γ.InfinitePath) (p : Fin k → ℕ) {m n : Fin k → ℕ} (h : m ≤ n) :
    (x.shift p).seg m n = x.seg (p + m) (p + n) := by
  simp [shift, h]

@[simp]
theorem r_shift (x : Γ.InfinitePath) (p : Fin k → ℕ) :
    (x.shift p).r = Γ.s (x.seg 0 p) := by
  rw [r, shift_seg x p le_rfl, add_zero, ← x.s_seg (zero_le_deg p)]

@[simp]
theorem shift_zero (x : Γ.InfinitePath) : x.shift 0 = x := by
  ext n
  rw [shift_seg x 0 (zero_le_deg n), zero_add, zero_add]

theorem shift_add (x : Γ.InfinitePath) (p q : Fin k → ℕ) :
    (x.shift p).shift q = x.shift (p + q) := by
  ext n
  have h0n : (0 : Fin k → ℕ) ≤ n := zero_le_deg n
  have hqn : q + 0 ≤ q + n := fun i ↦ Nat.add_le_add_left (Nat.zero_le (n i)) (q i)
  rw [shift_seg _ q h0n, shift_seg x p hqn, shift_seg x (p + q) h0n, add_assoc, add_assoc]

/-- Concatenation $\mu x \in \Lambda^\infty$ of a finite path $\mu \in \Lambda$ and an infinite
path $x \in \Lambda^\infty$ when $s(\mu) = r(x)$ (`main.tex:464`). -/
noncomputable def prepend (μ : Λ) (x : Γ.InfinitePath) (hs : Γ.s μ = x.r) :
    Γ.InfinitePath where
  seg m n :=
    if m ≤ n then
      Γ.segmentOf (Γ.comp μ (x.seg 0 n)) m n
    else
      Γ.r μ
  d_seg {m n} hmn := by
    simp only [hmn, ↓reduceIte]
    have hs' : Γ.s μ = Γ.r (x.seg 0 n) := by rw [hs, x.r_seg_zero]
    have hdn : n ≤ Γ.d (Γ.comp μ (x.seg 0 n)) := by
      rw [Γ.d_comp hs', x.d_seg_zero]
      intro i
      exact Nat.le_add_left (n i) (Γ.d μ i)
    exact Γ.d_segmentOf hmn hdn
  s_seg_eq_r_seg {m n l} hmn hnl := by
    simp only [hmn, hnl, ↓reduceIte]
    have hsn : Γ.s μ = Γ.r (x.seg 0 n) := by rw [hs, x.r_seg_zero]
    have hsl : Γ.s μ = Γ.r (x.seg 0 l) := by rw [hs, x.r_seg_zero]
    have hdn : n ≤ Γ.d (Γ.comp μ (x.seg 0 n)) := by
      rw [Γ.d_comp hsn, x.d_seg_zero]; intro i; exact Nat.le_add_left (n i) (Γ.d μ i)
    have hdl : l ≤ Γ.d (Γ.comp μ (x.seg 0 l)) := by
      rw [Γ.d_comp hsl, x.d_seg_zero]; intro i; exact Nat.le_add_left (l i) (Γ.d μ i)
    have hpref : Γ.prefixOf (Γ.comp μ (x.seg 0 l)) n =
        Γ.prefixOf (Γ.comp μ (x.seg 0 n)) n := by
      have hcomp : Γ.comp (Γ.comp μ (x.seg 0 n)) (x.seg n l) = Γ.comp μ (x.seg 0 l) := by
        rw [Γ.comp_assoc hsn (x.s_seg_eq_r_seg (zero_le_deg n) hnl),
          x.comp_seg (zero_le_deg n) hnl]
      have hsnl : Γ.s (Γ.comp μ (x.seg 0 n)) = Γ.r (x.seg n l) := by
        rw [Γ.s_comp hsn, x.s_seg_eq_r_seg (zero_le_deg n) hnl]
      have h1 := Γ.prefixOf_comp_left hsnl
      rw [hcomp] at h1
      have hle_comp : Γ.d (Γ.comp μ (x.seg 0 n)) ≤ Γ.d (Γ.comp μ (x.seg 0 l)) := by
        rw [Γ.d_comp hsn, Γ.d_comp hsl, x.d_seg_zero, x.d_seg_zero]
        intro i; exact Nat.add_le_add_left (hnl i) (Γ.d μ i)
      have h2 := Γ.prefixOf_prefixOf (μ := Γ.comp μ (x.seg 0 l)) hdn hle_comp
      rw [h1] at h2
      exact h2.symm
    rw [Γ.s_segmentOf hmn hdn, Γ.r_segmentOf hnl hdl, hpref]
  comp_seg {m n l} hmn hnl := by
    have hml : m ≤ l := le_trans hmn hnl
    simp only [hmn, hnl, hml, ↓reduceIte]
    have hsn : Γ.s μ = Γ.r (x.seg 0 n) := by rw [hs, x.r_seg_zero]
    have hsl : Γ.s μ = Γ.r (x.seg 0 l) := by rw [hs, x.r_seg_zero]
    have hdl : l ≤ Γ.d (Γ.comp μ (x.seg 0 l)) := by
      rw [Γ.d_comp hsl, x.d_seg_zero]; intro i; exact Nat.le_add_left (l i) (Γ.d μ i)
    have hcomp : Γ.comp (Γ.comp μ (x.seg 0 n)) (x.seg n l) = Γ.comp μ (x.seg 0 l) := by
      rw [Γ.comp_assoc hsn (x.s_seg_eq_r_seg (zero_le_deg n) hnl),
        x.comp_seg (zero_le_deg n) hnl]
    have hsnl : Γ.s (Γ.comp μ (x.seg 0 n)) = Γ.r (x.seg n l) := by
      rw [Γ.s_comp hsn, x.s_seg_eq_r_seg (zero_le_deg n) hnl]
    have hdn : n ≤ Γ.d (Γ.comp μ (x.seg 0 n)) := by
      rw [Γ.d_comp hsn, x.d_seg_zero]; intro i; exact Nat.le_add_left (n i) (Γ.d μ i)
    have hpref : Γ.prefixOf (Γ.comp μ (x.seg 0 l)) n =
        Γ.prefixOf (Γ.comp μ (x.seg 0 n)) n := by
      have h1 := Γ.prefixOf_comp_left hsnl
      rw [hcomp] at h1
      have hle_comp : Γ.d (Γ.comp μ (x.seg 0 n)) ≤ Γ.d (Γ.comp μ (x.seg 0 l)) := by
        rw [Γ.d_comp hsn, Γ.d_comp hsl, x.d_seg_zero, x.d_seg_zero]
        intro i; exact Nat.add_le_add_left (hnl i) (Γ.d μ i)
      have h2 := Γ.prefixOf_prefixOf (μ := Γ.comp μ (x.seg 0 l)) hdn hle_comp
      rw [h1] at h2
      exact h2.symm
    have hseg : Γ.segmentOf (Γ.comp μ (x.seg 0 n)) m n =
        Γ.segmentOf (Γ.comp μ (x.seg 0 l)) m n := by
      unfold segmentOf
      rw [hpref]
    rw [hseg]
    exact Γ.comp_segmentOf hmn hnl hdl
  seg_of_not_le {m n} hmn := by
    simp only [hmn, ↓reduceIte, le_rfl]
    have hs0 : Γ.s μ = Γ.r (x.seg 0 0) := by rw [hs, x.r_seg_zero]
    unfold segmentOf
    rw [Γ.suffixOf_zero, Γ.prefixOf_zero, Γ.r_comp hs0]

@[simp]
theorem prepend_seg_zero_add (μ : Λ) (x : Γ.InfinitePath) (hs : Γ.s μ = x.r) (n : Fin k → ℕ) :
    (prepend μ x hs).seg 0 (Γ.d μ + n) = Γ.comp μ (x.seg 0 n) := by
  have h0 : (0 : Fin k → ℕ) ≤ Γ.d μ + n := zero_le_deg _
  dsimp [prepend]
  simp only [h0, ↓reduceIte]
  have hcomp : Γ.comp (Γ.comp μ (x.seg 0 n)) (x.seg n (Γ.d μ + n)) =
      Γ.comp μ (x.seg 0 (Γ.d μ + n)) := by
    have hle : n ≤ Γ.d μ + n := fun i ↦ Nat.le_add_left (n i) (Γ.d μ i)
    rw [Γ.comp_assoc (by rw [hs, x.r_seg_zero]) (x.s_seg_eq_r_seg (zero_le_deg n) hle),
      x.comp_seg (zero_le_deg n) hle]
  have hsnl : Γ.s (Γ.comp μ (x.seg 0 n)) = Γ.r (x.seg n (Γ.d μ + n)) := by
    have hle : n ≤ Γ.d μ + n := fun i ↦ Nat.le_add_left (n i) (Γ.d μ i)
    rw [Γ.s_comp (by rw [hs, x.r_seg_zero]), x.s_seg_eq_r_seg (zero_le_deg n) hle]
  have hd : Γ.d (Γ.comp μ (x.seg 0 n)) = Γ.d μ + n := by
    rw [Γ.d_comp (by rw [hs, x.r_seg_zero]), x.d_seg_zero]
  have hpref : Γ.prefixOf (Γ.comp μ (x.seg 0 (Γ.d μ + n))) (Γ.d μ + n) =
      Γ.comp μ (x.seg 0 n) := by
    have h1 := Γ.prefixOf_comp_left hsnl
    rw [hcomp, hd] at h1
    exact h1
  unfold segmentOf
  rw [Γ.suffixOf_zero, hpref]

@[simp]
theorem prepend_seg_zero_d (μ : Λ) (x : Γ.InfinitePath) (hs : Γ.s μ = x.r) :
    (prepend μ x hs).seg 0 (Γ.d μ) = μ := by
  have h := prepend_seg_zero_add μ x hs 0
  rw [add_zero] at h
  rw [h]
  have h0 : x.seg 0 0 = Γ.s μ := hs.symm
  rw [h0, Γ.comp_s_self]

@[simp]
theorem r_prepend (μ : Λ) (x : Γ.InfinitePath) (hs : Γ.s μ = x.r) :
    (prepend μ x hs).r = Γ.r μ := by
  have h := congrArg Γ.r (prepend_seg_zero_d μ x hs)
  rw [r_seg_zero] at h
  exact h

@[simp]
theorem shift_prepend_d (μ : Λ) (x : Γ.InfinitePath) (hs : Γ.s μ = x.r) :
    (prepend μ x hs).shift (Γ.d μ) = x := by
  ext n
  rw [shift_seg _ _ (zero_le_deg n), add_zero]
  have hle : Γ.d μ ≤ Γ.d μ + n := fun i ↦ Nat.le_add_right (Γ.d μ i) (n i)
  rw [seg_eq_segmentOf_zero _ hle, prepend_seg_zero_add μ x hs n]
  have hsn : Γ.s μ = Γ.r (x.seg 0 n) := by rw [hs, x.r_seg_zero]
  have hd : Γ.d (Γ.comp μ (x.seg 0 n)) = Γ.d μ + n := by
    rw [Γ.d_comp hsn, x.d_seg_zero]
  have hpref : Γ.prefixOf (Γ.comp μ (x.seg 0 n)) (Γ.d μ + n) = Γ.comp μ (x.seg 0 n) := by
    have h1 := Γ.prefixOf_self (Γ.comp μ (x.seg 0 n))
    rw [hd] at h1
    exact h1
  unfold segmentOf
  rw [hpref, Γ.suffixOf_comp_left hsn]

@[simp]
theorem prepend_seg_zero_shift (x : Γ.InfinitePath) (p : Fin k → ℕ) :
    prepend (x.seg 0 p) (x.shift p) (x.r_shift p).symm = x := by
  ext n
  have h0p : (0 : Fin k → ℕ) ≤ p := zero_le_deg p
  have h0n : (0 : Fin k → ℕ) ≤ n := zero_le_deg n
  have hle : n ≤ p + n := fun i ↦ Nat.le_add_left (n i) (p i)
  have hple : p ≤ p + n := fun i ↦ Nat.le_add_right (p i) (n i)
  have hdp : Γ.d (x.seg 0 p) = p := x.d_seg_zero p
  have h1 := prepend_seg_zero_add (x.seg 0 p) (x.shift p) (x.r_shift p).symm n
  rw [hdp, shift_seg x p h0n, add_zero, x.comp_seg h0p hple] at h1
  have h2 := prefixOf_seg_zero (prepend (x.seg 0 p) (x.shift p) (x.r_shift p).symm) hle
  rw [← h2, h1, x.prefixOf_seg_zero hle]

end InfinitePath

/-- Because $\Lambda$ is row-finite and has no sources, for every vertex $v \in \Lambda^0$ there
exists at least one infinite path $x \in v\Lambda^\infty$. -/
theorem exists_infinitePath_of_vertex {v : Λ} (hv : Γ.d v = 0) :
    ∃ x : Γ.InfinitePath, x.r = v := by
  let ones : Fin k → ℕ := fun _ ↦ 1
  have hstep : ∀ (t : ℕ) (μ : Λ), Γ.d μ = (fun _ ↦ t) →
      ∃ ν : Λ, Γ.r ν = Γ.r μ ∧ Γ.d ν = (fun _ ↦ t + 1) ∧
        Γ.prefixOf ν (fun _ ↦ t) = μ := by
    intro t μ hμ
    obtain ⟨δ, hδ⟩ := Γ.rowSlice_nonempty (Γ.d_s μ) ones
    rw [Γ.mem_rowSlice] at hδ
    have hs : Γ.s μ = Γ.r δ := hδ.2.1.symm
    refine ⟨Γ.comp μ δ, Γ.r_comp hs, ?_, ?_⟩
    · rw [Γ.d_comp hs, hμ, hδ.2.2]
      rfl
    · rw [← hμ]
      exact Γ.prefixOf_comp_left hs
  let diagPath : ∀ t : ℕ, {μ : Λ // Γ.r μ = v ∧ Γ.d μ = (fun _ ↦ t)} :=
    Nat.rec ⟨v, Γ.r_of_d_eq_zero hv, hv⟩ (fun t prev ↦
      let h := hstep t prev.1 prev.2.2
      ⟨h.choose, h.choose_spec.1.trans prev.2.1, h.choose_spec.2.1⟩)
  have hdiag_step : ∀ t : ℕ, Γ.prefixOf (diagPath (t + 1)).1 (fun _ ↦ t) = (diagPath t).1 := by
    intro t
    exact (hstep t (diagPath t).1 (diagPath t).2.2).choose_spec.2.2
  have hdiag_le : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      Γ.prefixOf (diagPath t₂).1 (fun _ ↦ t₁) = (diagPath t₁).1 := by
    intro t₁ t₂ hle
    induction hle with
    | refl =>
      let μ := (diagPath t₁).1
      have hμ : Γ.d μ = (fun _ ↦ t₁) := (diagPath t₁).2.2
      change Γ.prefixOf μ (fun _ ↦ t₁) = μ
      rw [← hμ, Γ.prefixOf_self]
    | @step m hle ih =>
      have h1 : (fun _ : Fin k ↦ t₁) ≤ (fun _ : Fin k ↦ m) := fun _ ↦ hle
      have h2 : (fun _ : Fin k ↦ m) ≤ Γ.d (diagPath (m + 1)).1 := by
        rw [(diagPath (m + 1)).2.2]
        intro _
        exact Nat.le_succ m
      rw [← Γ.prefixOf_prefixOf h1 h2, hdiag_step m, ih]
  let bound (n : Fin k → ℕ) : ℕ := Finset.univ.sup n
  have hle_bound : ∀ (n : Fin k → ℕ), n ≤ (fun _ : Fin k ↦ bound n) := by
    intro n i
    exact Finset.le_sup (f := n) (Finset.mem_univ i)
  have hprefix_indep : ∀ (n : Fin k → ℕ) (t : ℕ), n ≤ (fun _ ↦ t) →
      Γ.prefixOf (diagPath t).1 n = Γ.prefixOf (diagPath (bound n)).1 n := by
    intro n t hnt
    have hmax : bound n ≤ max t (bound n) := le_max_right t (bound n)
    have htmax : t ≤ max t (bound n) := le_max_left t (bound n)
    have h1 : n ≤ (fun _ : Fin k ↦ t) := hnt
    have h2 : (fun _ : Fin k ↦ t) ≤ Γ.d (diagPath (max t (bound n))).1 := by
      rw [(diagPath (max t (bound n))).2.2]; intro _; exact htmax
    have h3 : n ≤ (fun _ : Fin k ↦ bound n) := hle_bound n
    have h4 : (fun _ : Fin k ↦ bound n) ≤ Γ.d (diagPath (max t (bound n))).1 := by
      rw [(diagPath (max t (bound n))).2.2]; intro _; exact hmax
    rw [← hdiag_le htmax, Γ.prefixOf_prefixOf h1 h2, ← hdiag_le hmax,
      Γ.prefixOf_prefixOf h3 h4]
  let pref (n : Fin k → ℕ) : Λ := Γ.prefixOf (diagPath (bound n)).1 n
  have hd_pref : ∀ n : Fin k → ℕ, Γ.d (pref n) = n := by
    intro n
    apply Γ.d_prefixOf
    rw [(diagPath (bound n)).2.2]
    exact hle_bound n
  have hpref_le : ∀ {m n : Fin k → ℕ}, m ≤ n → Γ.prefixOf (pref n) m = pref m := by
    intro m n hmn
    have hbn : n ≤ (fun _ : Fin k ↦ bound n) := hle_bound n
    have hbm : m ≤ (fun _ : Fin k ↦ bound n) := le_trans hmn hbn
    have hd_bn : (fun _ : Fin k ↦ bound n) = Γ.d (diagPath (bound n)).1 :=
      ((diagPath (bound n)).2.2).symm
    dsimp [pref]
    rw [Γ.prefixOf_prefixOf hmn (hd_bn ▸ hbn), hprefix_indep m (bound n) hbm]
  refine ⟨{
    seg := fun m n ↦ if m ≤ n then Γ.segmentOf (pref n) m n else v
    d_seg := fun {m n} hmn ↦ by
      simp only [hmn, ↓reduceIte]
      exact Γ.d_segmentOf hmn (by rw [hd_pref n])
    s_seg_eq_r_seg := fun {m n l} hmn hnl ↦ by
      simp only [hmn, hnl, ↓reduceIte]
      have hdn : n ≤ Γ.d (pref n) := by rw [hd_pref n]
      have hdl : l ≤ Γ.d (pref l) := by rw [hd_pref l]
      rw [Γ.s_segmentOf hmn hdn, Γ.r_segmentOf hnl hdl, hpref_le hnl, hpref_le le_rfl]
    comp_seg := fun {m n l} hmn hnl ↦ by
      have hml : m ≤ l := le_trans hmn hnl
      simp only [hmn, hnl, hml, ↓reduceIte]
      have hdl : l ≤ Γ.d (pref l) := by rw [hd_pref l]
      have hseg : Γ.segmentOf (pref n) m n = Γ.segmentOf (pref l) m n := by
        unfold segmentOf
        rw [hpref_le hnl, hpref_le le_rfl]
      rw [hseg]
      exact Γ.comp_segmentOf hmn hnl hdl
    seg_of_not_le := fun {m n} hmn ↦ by
      simp only [hmn, ↓reduceIte, le_rfl]
      unfold segmentOf
      rw [Γ.suffixOf_zero, Γ.prefixOf_zero]
      dsimp [pref]
      rw [Γ.prefixOf_zero, (diagPath (bound 0)).2.1, Γ.r_of_d_eq_zero hv]
  }, ?_⟩
  dsimp [InfinitePath.r]
  simp only [le_rfl, ↓reduceIte]
  unfold segmentOf
  rw [Γ.suffixOf_zero, Γ.prefixOf_zero]
  dsimp [pref]
  rw [Γ.prefixOf_zero, (diagPath (bound 0)).2.1, Γ.r_of_d_eq_zero hv]

end KGraph

end

end Papers.arxiv_2202_06906
