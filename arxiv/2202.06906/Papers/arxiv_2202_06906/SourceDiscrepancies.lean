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

public import Papers.arxiv_2202_06906.Remark69Counterexample
public import Mathlib.Algebra.Star.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# Source Discrepancies in `main.tex` (`arXiv:2202.06906v2`)

This module constructs explicit Case-1 counterexamples witnessing four literal discrepancies in
`main.tex` (`arXiv:2202.06906v1`) that are repaired in the
formalization:

1. **Definition 2.1 (`main.tex:123-131`)**: omitting `[pin13, Definition 3.1]` off-diagonal
   orthogonality `ck3_orth` ($s_\mu^* s_\nu = 0$ for $d(\mu) = d(\nu)$, $\mu \neq \nu$) allows a
   constant family $s_\mu = 1$ over $\mathbb{Z}/2\mathbb{Z}$ on the single-vertex $3$-loop graph
   (`def21_literal_not_implies_ck3_orth`), whereas $\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$
   always kills $t_{([0], 1)}^* t_{([1], 1)}$ (`def21_literal_boundaryQuotient_orth`).
2. **Proposition 2.9 (`main.tex:246-257`)**: omitting $u_{e_G} = \sum_{v \in \Lambda^0} s_v$
   allows $u_1 = (1, 1) \neq (0, 1) = \sum_v s_v$ in $\mathbb{Z} \times \mathbb{Z}$ on the
   single-vertex one-loop graph (`prop29_literal_not_implies_u_one`).
3. **Section 1.1 (`main.tex:109`)**: reading "source" as $v\Lambda^{e_i} = \emptyset$ for *all*
   $i$ collapses every Kumjian-Pask family to $0$ on the degenerate $2$-graph $\mathbb{N}$ with
   $d(m) = (m, 0)$ (`noSource_literal_collapses_kpFamily`).
4. **Remark 2.4 (`main.tex:156`)**: $\varphi(g, \mu) \cdot v = g \cdot v$ can fail for vertices
   $v \neq s(\mu)$ on disconnected self-similar $k$-graphs (`remark24_literal_false`).
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## 1. Definition 2.1 (`main.tex:123-131`): missing off-diagonal `ck3_orth` -/

/-- The finite set of all words over `Fin 3` of length `n`. -/
def threeLoopWords : ℕ → Finset (List (Fin 3))
  | 0 => {[]}
  | n + 1 =>
    (threeLoopWords n).image (fun w ↦ (0 : Fin 3) :: w) ∪
      (threeLoopWords n).image (fun w ↦ (1 : Fin 3) :: w) ∪
      (threeLoopWords n).image (fun w ↦ (2 : Fin 3) :: w)

theorem mem_threeLoopWords {n : ℕ} {w : List (Fin 3)} :
    w ∈ threeLoopWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [threeLoopWords]
  | succ n ih =>
    simp only [threeLoopWords, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) <;> simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons a u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        fin_cases a
        · exact Or.inl (Or.inl ⟨u, hw, rfl⟩)
        · exact Or.inl (Or.inr ⟨u, hw, rfl⟩)
        · exact Or.inr ⟨u, hw, rfl⟩

private theorem card_threeLoopWords (n : ℕ) : (threeLoopWords n).card = 3 ^ n := by
  induction n with
  | zero => simp [threeLoopWords]
  | succ n ih =>
    have hd01 : Disjoint ((threeLoopWords n).image (fun w ↦ (0 : Fin 3) :: w))
        ((threeLoopWords n).image (fun w ↦ (1 : Fin 3) :: w)) := by
      rw [Finset.disjoint_left]
      rintro _ h0 h1
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
      simp at h
    have hd02 : Disjoint ((threeLoopWords n).image (fun w ↦ (0 : Fin 3) :: w))
        ((threeLoopWords n).image (fun w ↦ (2 : Fin 3) :: w)) := by
      rw [Finset.disjoint_left]
      rintro _ h0 h2
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      simp at h
    have hd12 : Disjoint ((threeLoopWords n).image (fun w ↦ (1 : Fin 3) :: w))
        ((threeLoopWords n).image (fun w ↦ (2 : Fin 3) :: w)) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      simp at h
    have hc : ∀ a : Fin 3, ((threeLoopWords n).image (fun w ↦ a :: w)).card = 3 ^ n := fun a ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih]
    rw [threeLoopWords, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01, hc 0, hc 1, hc 2]
    ring

/-- The single-vertex three-loop $1$-graph $\Lambda = \{0, 1, 2\}^*$. -/
def threeLoopKGraph : KGraph 1 (List (Fin 3)) where
  r _ := []
  s _ := []
  d w _ := w.length
  comp u v := u ++ v
  d_r _ := by funext _; rfl
  d_s _ := by funext _; rfl
  r_of_d_eq_zero {v} hv := (List.eq_nil_of_length_eq_zero (congrFun hv 0)).symm
  s_of_d_eq_zero {v} hv := (List.eq_nil_of_length_eq_zero (congrFun hv 0)).symm
  r_comp _ := rfl
  s_comp _ := rfl
  d_comp _ := by funext _; exact List.length_append
  comp_assoc _ _ := List.append_assoc _ _ _
  r_comp_self _ := List.nil_append _
  comp_s_self _ := List.append_nil _
  unique_factorization w m n h := by
    have hlen : w.length = m 0 + n 0 := congrFun h 0
    refine ⟨(w.take (m 0), w.drop (m 0)), ⟨rfl, ?_, ?_, List.take_append_drop (m 0) w⟩, ?_⟩
    · funext i; fin_cases i; change (w.take (m 0)).length = m 0; rw [List.length_take]; omega
    · funext i; fin_cases i; change (w.drop (m 0)).length = n 0; rw [List.length_drop]; omega
    · rintro ⟨u, v⟩ ⟨_, hdu, _, hcomp⟩
      have hu : u.length = m 0 := congrFun hdu 0
      exact Prod.ext (by rw [← hcomp, ← hu, List.take_left])
        (by rw [← hcomp, ← hu, List.drop_left])
  rowSlice v n := if v = [] then threeLoopWords (n 0) else ∅
  mem_rowSlice {v n μ} := by
    by_cases hv : v = []
    · subst hv
      simp only [↓reduceIte, mem_threeLoopWords]
      exact ⟨fun hlen ↦ ⟨by funext _; rfl, trivial, by funext i; fin_cases i; exact hlen⟩,
        fun ⟨_, _, hd⟩ ↦ congrFun hd 0⟩
    · simp only [hv, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hdv, _, _⟩
      exact hv (List.eq_nil_of_length_eq_zero (congrFun hdv 0))
  rowSlice_nonempty {v} hv n := by
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (congrFun hv 0)
    subst hv0
    exact ⟨List.replicate (n 0) 0, by simp [mem_threeLoopWords]⟩

/-- Unique-vertex structure on `threeLoopKGraph`. -/
@[instance_reducible]
def instSingleVertexKGraphThreeLoop : SingleVertexKGraph threeLoopKGraph where
  v₀ := []
  d_v₀ := by funext _; rfl
  eq_v₀ {v} hv := List.eq_nil_of_length_eq_zero (congrFun hv 0)

/-- Trivial self-similar $1$-graph structure on `threeLoopKGraph` with trivial group `PUnit`. -/
def threeLoopSelfSimilar : SelfSimilarKGraph PUnit.{1} threeLoopKGraph :=
  trivialSelfSimilar threeLoopKGraph PUnit.{1}

/-- Literal reading of Definition 2.1 (`main.tex:123-131`) without `[pin13, Definition 3.1]`
off-diagonal orthogonality `ck3_orth` ($s_\mu^* s_\nu = 0$ for $d(\mu) = d(\nu)$, $\mu \neq \nu$).
-/
structure IsLiteralKumjianPaskFamily {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    (Γ : KGraph k Λ) {A : Type w} [NonUnitalRing A] [StarRing A] (s : Λ → A) : Prop where
  /-- Every $s_\mu$ is a partial isometry: $s_\mu s_\mu^* s_\mu = s_\mu$. -/
  partial_isometry : ∀ μ : Λ, s μ * star (s μ) * s μ = s μ
  /-- (CK1a) $s_v^2 = s_v$ for $v \in \Lambda^0$. -/
  ck1_idem : ∀ {v : Λ}, Γ.d v = 0 → s v * s v = s v
  /-- (CK1b) $s_v^* = s_v$ for $v \in \Lambda^0$. -/
  ck1_star : ∀ {v : Λ}, Γ.d v = 0 → star (s v) = s v
  /-- (CK1c) $s_v s_w = 0$ for distinct $v, w \in \Lambda^0$. -/
  ck1_orth : ∀ {v w : Λ}, Γ.d v = 0 → Γ.d w = 0 → v ≠ w → s v * s w = 0
  /-- (CK2) $s_{\mu\nu} = s_\mu s_\nu$ when $s(\mu) = r(\nu)$. -/
  ck2 : ∀ {μ ν : Λ}, Γ.s μ = Γ.r ν → s (Γ.comp μ ν) = s μ * s ν
  /-- (CK3) $s_\mu^* s_\mu = s_{s(\mu)}$ for all $\mu \in \Lambda$. -/
  ck3 : ∀ μ : Λ, star (s μ) * s μ = s (Γ.s μ)
  /-- (CK4) $s_v = \sum_{\mu \in v\Lambda^n} s_\mu s_\mu^*$ for $v \in \Lambda^0$,
  $n \in \mathbb{N}^k$. -/
  ck4 : ∀ {v : Λ}, Γ.d v = 0 → ∀ n : Fin k → ℕ,
    s v = ∑ μ ∈ Γ.rowSlice v n, s μ * star (s μ)

/-- Discrepancy 1 (`main.tex:123-131`): the literal Definition 2.1 conditions without `ck3_orth`
do not imply $s_\mu^* s_\nu = 0$ for distinct equal-degree paths, witnessed on `threeLoopKGraph`
over $\mathbb{Z}/2\mathbb{Z}$ by $s_\mu := 1$. -/
theorem def21_literal_not_implies_ck3_orth :
    ∃ (R : Type) (_ : CommRing R) (_ : StarRing R) (_ : Nontrivial R)
      (s : List (Fin 3) → R),
      IsLiteralKumjianPaskFamily threeLoopKGraph s ∧
        star (s [(0 : Fin 3)]) * s [(1 : Fin 3)] ≠ 0 ∧
        ¬ IsKumjianPaskFamily threeLoopKGraph s := by
  let _instStar : StarRing (ZMod 2) := starRingOfComm
  let s : List (Fin 3) → ZMod 2 := fun _ ↦ 1
  have hlit : IsLiteralKumjianPaskFamily threeLoopKGraph s :=
    { partial_isometry := fun _ ↦ by simp [s]
      ck1_idem := fun _ ↦ by simp [s]
      ck1_star := fun _ ↦ by simp [s]
      ck1_orth := fun hv hw hne ↦ by
        exfalso
        exact hne ((List.eq_nil_of_length_eq_zero (congrFun hv 0)).trans
          (List.eq_nil_of_length_eq_zero (congrFun hw 0)).symm)
      ck2 := fun _ ↦ by simp [s]
      ck3 := fun _ ↦ by simp [s]
      ck4 := fun {v} hv n ↦ by
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (congrFun hv 0)
        subst hv0
        change (1 : ZMod 2) = ∑ _μ ∈ threeLoopWords (n 0), (1 : ZMod 2) * star (1 : ZMod 2)
        simp only [star_one, mul_one, Finset.sum_const, nsmul_eq_mul, card_threeLoopWords,
          Nat.cast_pow]
        have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
        rw [h3, one_pow] }
  have hne0 : star (s [(0 : Fin 3)]) * s [(1 : Fin 3)] ≠ 0 := by simp [s]
  have hnkp : ¬ IsKumjianPaskFamily threeLoopKGraph s := by
    intro hkp
    have hd : threeLoopKGraph.d [(0 : Fin 3)] = threeLoopKGraph.d [(1 : Fin 3)] := by
      funext _; rfl
    have h01 : ([(0 : Fin 3)] : List (Fin 3)) ≠ [1] := by decide
    exact hne0 (hkp.ck3_orth hd h01)
  exact ⟨ZMod 2, inferInstance, _instStar, inferInstance, s, hlit, hne0, hnkp⟩

/-- Complementary boundary-quotient orthogonality (`main.tex:324-374`): in
$\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ for `threeLoopSelfSimilar`, the image of
$s_{[0]}^* s_{[1]}$ is always $0$ via `t_q_star_t`, `q_mul_q`, and `q_empty`. -/
theorem def21_literal_boundaryQuotient_orth (R : Type w) [CommRing R] [StarRing R] :
    let : SingleVertexKGraph threeLoopKGraph := instSingleVertexKGraphThreeLoop
    star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct threeLoopSelfSimilar)
        ⟨[(0 : Fin 3)], PUnit.unit⟩) *
      BoundaryQuotientAlgebra.t R (ZappaSzepProduct threeLoopSelfSimilar)
        ⟨[(1 : Fin 3)], PUnit.unit⟩ = 0 := by
  let : SingleVertexKGraph threeLoopKGraph := instSingleVertexKGraphThreeLoop
  let a := BoundaryQuotientAlgebra.t R (ZappaSzepProduct threeLoopSelfSimilar)
    ⟨[(0 : Fin 3)], PUnit.unit⟩
  let b := BoundaryQuotientAlgebra.t R (ZappaSzepProduct threeLoopSelfSimilar)
    ⟨[(1 : Fin 3)], PUnit.unit⟩
  have hproj : (a * star a) * (b * star b) = 0 :=
    t_one_proj_orth (R := R) (S := threeLoopSelfSimilar)
      (by funext _; rfl) (by decide : ([(0 : Fin 3)] : List (Fin 3)) ≠ [1])
  have h1 : star a * ((a * star a) * (b * star b)) * b = 0 := by
    rw [hproj, mul_zero, zero_mul]
  have h2 : star a * ((a * star a) * (b * star b)) * b =
      (star a * a) * (star a * b) * (star b * b) := by noncomm_ring
  rw [h2, BoundaryQuotientAlgebra.star_t_mul_t, BoundaryQuotientAlgebra.star_t_mul_t,
    one_mul, mul_one] at h1
  exact h1

/-! ## 2. Proposition 2.9 (`main.tex:246-257`): missing $u_{e_G} = \sum_{v \in \Lambda^0} s_v$ -/

/-- Literal reading of Proposition 2.9 (`main.tex:246-257`) in a unital $*$-algebra $A$,
omitting the identity $u_{e_G} = \sum_{v \in \Lambda^0} s_v$. -/
structure IsLiteralUnitalExelPardoFamily {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ]
    [DecidableEq Λ] {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)
    {A : Type*} [Ring A] [StarRing A] (s : Λ → A) (u : G → A) : Prop where
  /-- (1) $\{s_\mu : \mu \in \Lambda\}$ is a Kumjian-Pask $\Lambda$-family. -/
  kp : IsKumjianPaskFamily Γ s
  /-- Unital group-representation identity $u_{e_G} = 1_A$. -/
  u_one_ring : u 1 = 1
  /-- (2a) $u_g u_h = u_{gh}$ for all $g, h \in G$. -/
  u_mul : ∀ g h : G, u g * u h = u (g * h)
  /-- (2b) $u_g^* = u_{g^{-1}}$ for all $g \in G$. -/
  star_u : ∀ g : G, star (u g) = u g⁻¹
  /-- (3) $u_g s_\mu = s_{g \cdot \mu} u_{\varphi(g, \mu)}$ for all $g \in G$ and $\mu \in \Lambda$.
  -/
  u_mul_s : ∀ (g : G) (μ : Λ), u g * s μ = s (S.act g μ) * u (S.phi g μ)

/-- Single-vertex one-loop $1$-graph $\Lambda = \mathbb{N}$ with $r(n) = s(n) = 0$ and
$d(n) = n$. -/
def oneLoopKGraph : KGraph 1 ℕ where
  r _ := 0
  s _ := 0
  d n _ := n
  comp m n := m + n
  d_r _ := by funext _; rfl
  d_s _ := by funext _; rfl
  r_of_d_eq_zero {v} hv := (congrFun hv 0).symm
  s_of_d_eq_zero {v} hv := (congrFun hv 0).symm
  r_comp _ := rfl
  s_comp _ := rfl
  d_comp _ := by funext _; rfl
  comp_assoc _ _ := Nat.add_assoc _ _ _
  r_comp_self _ := Nat.zero_add _
  comp_s_self _ := Nat.add_zero _
  unique_factorization w m n h := by
    have hlen : w = m 0 + n 0 := congrFun h 0
    refine ⟨(m 0, n 0), ⟨rfl, ?_, ?_, hlen.symm⟩, ?_⟩
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl
    · rintro ⟨u, v⟩ ⟨_, hdu, hdv, _⟩
      exact Prod.ext (congrFun hdu 0) (congrFun hdv 0)
  rowSlice v n := if v = 0 then {n 0} else ∅
  mem_rowSlice {v n μ} := by
    by_cases hv : v = 0
    · subst hv
      simp only [↓reduceIte, Finset.mem_singleton]
      exact ⟨fun h ↦ ⟨by funext _; rfl, trivial, by funext i; fin_cases i; exact h⟩,
        fun ⟨_, _, hd⟩ ↦ congrFun hd 0⟩
    · simp only [hv, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hdv, _, _⟩
      exact hv (congrFun hdv 0)
  rowSlice_nonempty {v} hv n := by
    have hv0 : v = 0 := congrFun hv 0
    subst hv0
    simp

/-- Trivial self-similar $1$-graph structure on `oneLoopKGraph` with $G = \mathbb{Z}$. -/
def oneLoopSelfSimilar : SelfSimilarKGraph (Multiplicative ℤ) oneLoopKGraph :=
  trivialSelfSimilar oneLoopKGraph (Multiplicative ℤ)

/-- Discrepancy 2 (`main.tex:246-257`): the literal Proposition 2.9 conditions do not force
$u_{e_G} = \sum_{v \in \Lambda^0} s_v$ or yield a $*$-homomorphism out of
$\mathrm{EP}_{\mathbb{Z}}(G, \Lambda)$, witnessed on `oneLoopSelfSimilar` in
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem prop29_literal_not_implies_u_one :
    ∃ (hfin : oneLoopKGraph.vertices.Finite)
      (s : ℕ → ℤ × ℤ)
      (u : Multiplicative ℤ → ℤ × ℤ),
      IsLiteralUnitalExelPardoFamily oneLoopSelfSimilar s u ∧
        s 0 ≠ 0 ∧
        u 1 ≠ ∑ v ∈ hfin.toFinset, s v ∧
        ¬ ∃ φ : ExelPardoAlgebra ℤ oneLoopSelfSimilar →⋆ₙₐ[ℤ] ℤ × ℤ,
          (∀ μ : ℕ, φ (ExelPardoAlgebra.s ℤ oneLoopSelfSimilar μ) = s μ) ∧
          (∀ g : Multiplicative ℤ,
            φ (ExelPardoAlgebra.unitalU ℤ oneLoopSelfSimilar hfin g) = u g) := by
  have hfin : oneLoopKGraph.vertices.Finite :=
    (Set.finite_singleton (0 : ℕ)).subset fun v hv ↦ by
      rw [Set.mem_singleton_iff]
      rw [KGraph.mem_vertices] at hv
      exact congrFun hv 0
  let s : ℕ → ℤ × ℤ := fun _ ↦ (0, 1)
  let u : Multiplicative ℤ → ℤ × ℤ := fun _ ↦ (1, 1)
  have hlit : IsLiteralUnitalExelPardoFamily oneLoopSelfSimilar s u :=
    { kp :=
        { partial_isometry := fun _ ↦ by simp [s]
          ck1_idem := fun _ ↦ by simp [s]
          ck1_star := fun _ ↦ by simp [s]
          ck1_orth := fun hv hw hne ↦
            (hne ((congrFun hv 0).trans (congrFun hw 0).symm)).elim
          ck2 := fun _ ↦ by simp [s]
          ck3 := fun _ ↦ by simp [s]
          ck3_orth := fun hd hne ↦ (hne (congrFun hd 0)).elim
          ck4 := fun {v} hv n ↦ by
            have hv0 : v = 0 := congrFun hv 0
            subst hv0
            change ((0 : ℤ), (1 : ℤ)) = ∑ _μ ∈ ({n 0} : Finset ℕ), ((0 : ℤ), (1 : ℤ)) *
              star ((0 : ℤ), (1 : ℤ))
            simp }
      u_one_ring := rfl
      u_mul := fun _ _ ↦ by simp [u]
      star_u := fun _ ↦ by simp [u]
      u_mul_s := fun _ _ ↦ by simp [s, u] }
  have hsne : s 0 ≠ 0 := by simp [s]
  have hfinset : hfin.toFinset = {0} := by
    ext v
    simp only [Set.Finite.mem_toFinset, KGraph.mem_vertices, Finset.mem_singleton]
    exact ⟨fun hv ↦ congrFun hv 0, fun hv ↦ by subst hv; funext _; rfl⟩
  have hune : u 1 ≠ ∑ v ∈ hfin.toFinset, s v := by
    rw [hfinset]
    simp [u, s]
  have hnohom : ¬ ∃ φ : ExelPardoAlgebra ℤ oneLoopSelfSimilar →⋆ₙₐ[ℤ] ℤ × ℤ,
      (∀ μ : ℕ, φ (ExelPardoAlgebra.s ℤ oneLoopSelfSimilar μ) = s μ) ∧
      (∀ g : Multiplicative ℤ,
        φ (ExelPardoAlgebra.unitalU ℤ oneLoopSelfSimilar hfin g) = u g) := by
    rintro ⟨φ, hφs, hφu⟩
    have hu1 := (ExelPardoAlgebra.isUnitalExelPardoFamily ℤ oneLoopSelfSimilar hfin).u_one
    have hcongr := congrArg φ hu1
    rw [hφu 1, map_sum] at hcongr
    have hsum : (∑ v ∈ hfin.toFinset, φ (ExelPardoAlgebra.s ℤ oneLoopSelfSimilar v)) =
        ∑ v ∈ hfin.toFinset, s v :=
      Finset.sum_congr rfl fun v _ ↦ hφs v
    exact hune (hcongr.trans hsum)
  exact ⟨hfin, s, u, hlit, hsne, hune, hnohom⟩

/-! ## 3. Section 1.1 (`main.tex:109`): literal "source" condition $v\Lambda^{e_i} = \emptyset$ -/

/-- Degree map $d(m) = (m, 0) \in \mathbb{N}^2$ on the degenerate single-vertex $2$-graph
$\Lambda = \mathbb{N}$. -/
def degenerateTwoDeg (m : ℕ) : Fin 2 → ℕ :=
  Pi.single (0 : Fin 2) m

/-- Path slice $0\Lambda^n = \{\mu \in \mathbb{N} : d(\mu) = n\}$ for $d(m) = (m, 0)$. -/
def degenerateTwoSlice (n : Fin 2 → ℕ) : Finset ℕ :=
  if n 1 = 0 then {n 0} else ∅

theorem mem_degenerateTwoSlice {n : Fin 2 → ℕ} {μ : ℕ} :
    μ ∈ degenerateTwoSlice n ↔ degenerateTwoDeg μ = n := by
  by_cases h1 : n 1 = 0
  · simp only [degenerateTwoSlice, h1, ↓reduceIte, Finset.mem_singleton]
    constructor
    · rintro rfl
      ext i
      fin_cases i
      · rfl
      · exact h1.symm
    · intro h
      exact congrFun h 0
  · simp only [degenerateTwoSlice, h1, ↓reduceIte, Finset.notMem_empty, false_iff]
    intro h
    exact h1 (congrFun h 1).symm

theorem degenerateTwo_not_literal_source :
    ¬ (∀ i : Fin 2, degenerateTwoSlice (stdBasis 2 i) = ∅) := by
  intro h
  have h0 := h 0
  have hmem : (1 : ℕ) ∈ degenerateTwoSlice (stdBasis 2 0) :=
    mem_degenerateTwoSlice.mpr (by ext i; fin_cases i <;> simp [degenerateTwoDeg, stdBasis_apply])
  rw [h0] at hmem
  exact Finset.notMem_empty _ hmem

/-- Discrepancy 3 (`main.tex:109`): requiring $v\Lambda^{e_i} = \emptyset$ for *all* $i$ (so
`degenerateTwoSlice` is not a literal source, even though $0\Lambda^{e_2} = \emptyset$) forces
every Kumjian-Pask family on $\mathbb{N}$ with $d(m) = (m, 0)$ to vanish identically. -/
theorem noSource_literal_collapses_kpFamily {A : Type w} [NonUnitalRing A] [StarRing A]
    {s : ℕ → A}
    (hck2 : ∀ m n : ℕ, s (m + n) = s m * s n)
    (hck4 : ∀ n : Fin 2 → ℕ, s 0 = ∑ μ ∈ degenerateTwoSlice n, s μ * star (s μ)) :
    ∀ m : ℕ, s m = 0 := by
  have hs0 : s 0 = 0 := by
    have h := hck4 (stdBasis 2 1)
    have hempty : degenerateTwoSlice (stdBasis 2 1) = ∅ := by
      simp [degenerateTwoSlice, stdBasis_apply]
    rw [hempty, Finset.sum_empty] at h
    exact h
  intro m
  rw [← Nat.add_zero m, hck2 m 0, hs0, mul_zero]

/-! ## 4. Remark 2.4 (`main.tex:156`): $\varphi(g, \mu) \cdot v = g \cdot v$ for $v \neq s(\mu)$ -/

/-- Three disjoint vertices each with one loop: $\Lambda = \mathrm{Fin}\, 3 \times \mathbb{N}$
with $r(c, n) = s(c, n) = (c, 0)$ and $d(c, n) = n$. -/
def threeVertexLoopKGraph : KGraph 1 (Fin 3 × ℕ) where
  r p := (p.1, 0)
  s p := (p.1, 0)
  d p _ := p.2
  comp p q := if p.1 = q.1 then (p.1, p.2 + q.2) else p
  d_r _ := by funext _; rfl
  d_s _ := by funext _; rfl
  r_of_d_eq_zero {v} hv := Prod.ext rfl (congrFun hv 0).symm
  s_of_d_eq_zero {v} hv := Prod.ext rfl (congrFun hv 0).symm
  r_comp {p q} h := by
    have hpq : p.1 = q.1 := (Prod.mk.inj h).1
    simp [hpq]
  s_comp {p q} h := by
    have hpq : p.1 = q.1 := (Prod.mk.inj h).1
    simp [hpq]
  d_comp {p q} h := by
    have hpq : p.1 = q.1 := (Prod.mk.inj h).1
    funext _; simp [hpq]
  comp_assoc {p q t} hpq hqt := by
    have h1 : p.1 = q.1 := (Prod.mk.inj hpq).1
    have h2 : q.1 = t.1 := (Prod.mk.inj hqt).1
    simp [h1, h2, Nat.add_assoc]
  r_comp_self p := by simp
  comp_s_self p := by simp
  unique_factorization w m n h := by
    have hlen : w.2 = m 0 + n 0 := congrFun h 0
    refine ⟨((w.1, m 0), (w.1, n 0)), ⟨rfl, ?_, ?_, by simp [← hlen]⟩, ?_⟩
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i; rfl
    · rintro ⟨u, v⟩ ⟨hs, hdu, hdv, hcomp⟩
      have huv : u.1 = v.1 := (Prod.mk.inj hs).1
      have hu1 : u.1 = w.1 := by rw [← hcomp]; simp [huv]
      have hv1 : v.1 = w.1 := huv.symm.trans hu1
      exact Prod.ext (Prod.ext hu1 (congrFun hdu 0)) (Prod.ext hv1 (congrFun hdv 0))
  rowSlice v n := if v.2 = 0 then {(v.1, n 0)} else ∅
  mem_rowSlice {v n μ} := by
    by_cases hv : v.2 = 0
    · simp only [hv, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨by funext _; rfl, Prod.ext rfl hv.symm, by funext i; fin_cases i; rfl⟩
      · rintro ⟨_, hr, hd⟩
        have hr1 : μ.1 = v.1 := by rw [← hr]
        exact Prod.ext hr1 (congrFun hd 0)
    · simp only [hv, ↓reduceIte, Finset.notMem_empty, false_iff]
      rintro ⟨hdv, _, _⟩
      exact hv (congrFun hdv 0)
  rowSlice_nonempty {v} hv n := by
    have hv0 : v.2 = 0 := congrFun hv 0
    simp [hv0]

private def swapFin3 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

private theorem zmod2_mul_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h (Multiplicative.toAdd g) with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective (by simpa using h0))
  · exact Or.inr (Multiplicative.toAdd.injective (by simpa using h1))

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Self-similar action of $\mathbb{Z}/2\mathbb{Z}$ on `threeVertexLoopKGraph` fixing component
$0$, swapping $1 \leftrightarrow 2$, and setting $\varphi(\tau, (0, n+1)) = 1$ while keeping
$\varphi(g, \mu) = g$ elsewhere. -/
def threeVertexLoopSelfSimilar :
    SelfSimilarKGraph (Multiplicative (ZMod 2)) threeVertexLoopKGraph where
  act g μ := if Multiplicative.toAdd g = 0 then μ else (swapFin3 μ.1, μ.2)
  phi g μ := if Multiplicative.toAdd g = 1 ∧ μ.1 = 0 ∧ 0 < μ.2 then 1 else g
  one_act μ := by simp
  mul_act g h μ := by
    rcases μ with ⟨c, n⟩
    rcases zmod2_mul_cases g with rfl | rfl <;>
      rcases zmod2_mul_cases h with rfl | rfl <;>
      fin_cases c <;> simp [swapFin3, ← ofAdd_add, zmod2_one_add_one]
  d_act g μ := by split_ifs <;> rfl
  r_act g μ := by split_ifs <;> rfl
  s_act g μ := by split_ifs <;> rfl
  phi_mul g h μ := by
    rcases μ with ⟨c, n⟩
    rcases zmod2_mul_cases g with rfl | rfl <;>
      rcases zmod2_mul_cases h with rfl | rfl <;>
      cases n <;> fin_cases c <;> simp [swapFin3, ← ofAdd_add, zmod2_one_add_one]
  act_comp g {μ ν} h := by
    rcases μ with ⟨c, m⟩
    rcases ν with ⟨c', n⟩
    have h1 : c = c' := (Prod.mk.inj h).1
    subst h1
    rcases zmod2_mul_cases g with rfl | rfl <;>
      cases m <;> fin_cases c <;> simp [threeVertexLoopKGraph, swapFin3]
  phi_act_s g μ := by
    rcases μ with ⟨c, n⟩
    rcases zmod2_mul_cases g with rfl | rfl <;>
      cases n <;> fin_cases c <;> simp [threeVertexLoopKGraph, swapFin3]
  phi_comp g {μ ν} h := by
    rcases μ with ⟨c, m⟩
    rcases ν with ⟨c', n⟩
    have h1 : c = c' := (Prod.mk.inj h).1
    subst h1
    rcases zmod2_mul_cases g with rfl | rfl <;>
      cases m <;> cases n <;> fin_cases c <;> simp [threeVertexLoopKGraph]
  phi_vertex g {v} hv := by
    have hv0 : v.2 = 0 := congrFun hv 0
    simp [hv0]

/-- Discrepancy 4 (`main.tex:156`): $\varphi(g, \mu) \cdot v = g \cdot v$ fails in general for
vertices $v \neq s(\mu)$ on disconnected self-similar $k$-graphs. -/
theorem remark24_literal_false :
    threeVertexLoopKGraph.d ((1 : Fin 3), 0) = 0 ∧
      threeVertexLoopSelfSimilar.act
          (threeVertexLoopSelfSimilar.phi (Multiplicative.ofAdd (1 : ZMod 2)) ((0 : Fin 3), 1))
          ((1 : Fin 3), 0) ≠
        threeVertexLoopSelfSimilar.act (Multiplicative.ofAdd (1 : ZMod 2)) ((1 : Fin 3), 0) := by
  refine ⟨by funext _; rfl, ?_⟩
  simp [threeVertexLoopSelfSimilar, swapFin3]

end

end Papers.arxiv_2202_06906
