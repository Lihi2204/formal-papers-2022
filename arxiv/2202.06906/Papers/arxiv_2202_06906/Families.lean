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

public import Papers.arxiv_2202_06906.Defs
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Tactic.NoncommRing

/-!
# Section 2.1: Kumjian-Pask Families, Self-Similar $k$-Graphs, and Exel-Pardo Families

This module formalizes Section 2.1 and Lemma 2.6 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v2`):

* Definition 2.1: Kumjian-Pask $\Lambda$-families in a $*$-algebra over a unital commutative
  $*$-ring $R$ and their Cuntz-Krieger multiplication identities (`[pin13, Remark 3.2(c)]` and
  `[pin13, Lemma 3.3]`).
* Definition 2.2 and Remarks 2.3–2.4: Self-similar $k$-graphs
  $(G, \Lambda, \varphi)$.
* Definition 2.5 (, family relations): Exel-Pardo $(G, \Lambda)$-families
  $\{s_\mu : \mu \in \Lambda\} \cup \{u_{v, g} : v \in \Lambda^0, g \in G\}$ in a $*$-algebra.
* Lemma 2.6 and the spanning-monomial multiplication and involution rules
  used in Proposition 2.7.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Section 2: Kumjian-Pask $\Lambda$-families (Definition 2.1) -/

/-- Definition 2.1 (`main.tex:123-131`, citing `[pin13, Definition 3.1]`):
Let $\Lambda$ be a row-finite $k$-graph without sources. A *Kumjian-Pask $\Lambda$-family*
in a $*$-algebra $A$ is a family $\{s_\mu : \mu \in \Lambda\}$ of partial isometries satisfying:
* (KP1) $\{s_v : v \in \Lambda^0\}$ is a family of pairwise orthogonal projections;
* (KP2) $s_{\mu\nu} = s_\mu s_\nu$ for all $\mu, \nu \in \Lambda$ with $s(\mu) = r(\nu)$;
* (KP3) $s_\mu^* s_\mu = s_{s(\mu)}$ for all $\mu \in \Lambda$ (and $s_\mu^* s_\nu = 0$ for
  distinct paths $\mu \neq \nu$ of equal degree $d(\mu) = d(\nu)$, cf. `[pin13, Definition 3.1]`
  and `main.tex:371, 419`); and
* (KP4) $s_v = \sum_{\mu \in v\Lambda^n} s_\mu s_\mu^*$ for all $v \in \Lambda^0$ and
  $n \in \mathbb{N}^k$. -/
structure IsKumjianPaskFamily {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    (Γ : KGraph k Λ) {A : Type w} [NonUnitalRing A] [StarRing A] (s : Λ → A) : Prop where
  /-- Every $s_\mu$ is a partial isometry: $s_\mu s_\mu^* s_\mu = s_\mu$. -/
  partial_isometry : ∀ μ : Λ, s μ * star (s μ) * s μ = s μ
  /-- (KP1a) For $v \in \Lambda^0$, $s_v^2 = s_v$. -/
  ck1_idem : ∀ {v : Λ}, Γ.d v = 0 → s v * s v = s v
  /-- (KP1b) For $v \in \Lambda^0$, $s_v^* = s_v$. -/
  ck1_star : ∀ {v : Λ}, Γ.d v = 0 → star (s v) = s v
  /-- (KP1c) For distinct $v, w \in \Lambda^0$, $s_v s_w = 0$. -/
  ck1_orth : ∀ {v w : Λ}, Γ.d v = 0 → Γ.d w = 0 → v ≠ w → s v * s w = 0
  /-- (KP2) $s_{\mu\nu} = s_\mu s_\nu$ whenever $s(\mu) = r(\nu)$. -/
  ck2 : ∀ {μ ν : Λ}, Γ.s μ = Γ.r ν → s (Γ.comp μ ν) = s μ * s ν
  /-- (KP3a) $s_\mu^* s_\mu = s_{s(\mu)}$ for all $\mu \in \Lambda$. -/
  ck3 : ∀ μ : Λ, star (s μ) * s μ = s (Γ.s μ)
  /-- (KP3b) For distinct paths $\mu \neq \nu$ of the same degree $d(\mu) = d(\nu)$,
  $s_\mu^* s_\nu = 0$ (`[pin13, Definition 3.1]`, `main.tex:419`). -/
  ck3_orth : ∀ {μ ν : Λ}, Γ.d μ = Γ.d ν → μ ≠ ν → star (s μ) * s ν = 0
  /-- (KP4) $s_v = \sum_{\mu \in v\Lambda^n} s_\mu s_\mu^*$ for all $v \in \Lambda^0$ and
  $n \in \mathbb{N}^k$. -/
  ck4 : ∀ {v : Λ}, Γ.d v = 0 → ∀ n : Fin k → ℕ,
    s v = ∑ μ ∈ Γ.rowSlice v n, s μ * star (s μ)

namespace IsKumjianPaskFamily

variable {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ] {Γ : KGraph k Λ}
variable {A : Type w} [NonUnitalRing A] [StarRing A] {s : Λ → A}

/-- Notice that (KP3) and (KP2) automatically imply the partial isometry relation
$s_\mu s_\mu^* s_\mu = s_\mu$. -/
theorem partial_isometry_of_ck2_ck3
    (hck2 : ∀ {μ ν : Λ}, Γ.s μ = Γ.r ν → s (Γ.comp μ ν) = s μ * s ν)
    (hck3 : ∀ μ : Λ, star (s μ) * s μ = s (Γ.s μ)) (μ : Λ) :
    s μ * star (s μ) * s μ = s μ := by
  calc
    s μ * star (s μ) * s μ = s μ * (star (s μ) * s μ) := by noncomm_ring
    _ = s μ * s (Γ.s μ) := by rw [hck3]
    _ = s (Γ.comp μ (Γ.s μ)) := (hck2 (Γ.r_s μ).symm).symm
    _ = s μ := by rw [Γ.comp_s_self]

omit [Countable Λ] [DecidableEq Λ] in
private theorem rangeProj_star (μ : Λ) : star (s μ * star (s μ)) = s μ * star (s μ) := by
  simp [star_mul]

variable (hKP : IsKumjianPaskFamily Γ s)
include hKP

theorem s_mul_s_source (μ : Λ) : s μ * s (Γ.s μ) = s μ := by
  rw [← hKP.ck2 (Γ.r_s μ).symm, Γ.comp_s_self]

theorem s_range_mul_s (μ : Λ) : s (Γ.r μ) * s μ = s μ := by
  rw [← hKP.ck2 (Γ.s_r μ), Γ.r_comp_self]

theorem star_s_mul_s_range (μ : Λ) : star (s μ) * s (Γ.r μ) = star (s μ) := by
  have h := congrArg star (hKP.s_range_mul_s μ)
  rw [star_mul, hKP.ck1_star (Γ.d_r μ)] at h
  exact h

theorem s_source_mul_star_s (μ : Λ) : s (Γ.s μ) * star (s μ) = star (s μ) := by
  have h := congrArg star (hKP.s_mul_s_source μ)
  rw [star_mul, hKP.ck1_star (Γ.d_s μ)] at h
  exact h

theorem rangeProj_idem (μ : Λ) :
    (s μ * star (s μ)) * (s μ * star (s μ)) = s μ * star (s μ) := by
  calc
    (s μ * star (s μ)) * (s μ * star (s μ))
        = (s μ * star (s μ) * s μ) * star (s μ) := by noncomm_ring
    _ = s μ * star (s μ) := by rw [hKP.partial_isometry]

/-- Range projections $s_\mu s_\mu^*$ and $s_\nu s_\nu^*$ for distinct paths $\mu \neq \nu$ of
the same degree $d(\mu) = d(\nu)$ are pairwise orthogonal (`[pin13, Remark 3.2(c)]`,
`main.tex:371`). -/
theorem rangeProj_mul_rangeProj_of_d_eq_of_ne {μ ν : Λ}
    (hd : Γ.d μ = Γ.d ν) (hne : μ ≠ ν) :
    (s μ * star (s μ)) * (s ν * star (s ν)) = 0 := by
  calc
    (s μ * star (s μ)) * (s ν * star (s ν))
        = s μ * (star (s μ) * s ν) * star (s ν) := by noncomm_ring
    _ = 0 := by rw [hKP.ck3_orth hd hne, mul_zero, zero_mul]

/-- Expand $s_\mu$ via (KP4) at degree $m \in \mathbb{N}^k$:
$s_\mu = \sum_{\alpha \in s(\mu)\Lambda^m} s_{\mu\alpha} s_\alpha^*$. -/
theorem s_eq_sum_rowSlice (μ : Λ) (m : Fin k → ℕ) :
    s μ = ∑ α ∈ Γ.rowSlice (Γ.s μ) m, s (Γ.comp μ α) * star (s α) := by
  calc
    s μ = s μ * s (Γ.s μ) := (hKP.s_mul_s_source μ).symm
    _ = s μ * ∑ α ∈ Γ.rowSlice (Γ.s μ) m, s α * star (s α) := by
      rw [← hKP.ck4 (Γ.d_s μ) m]
    _ = ∑ α ∈ Γ.rowSlice (Γ.s μ) m, (s μ * s α) * star (s α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      noncomm_ring
    _ = ∑ α ∈ Γ.rowSlice (Γ.s μ) m, s (Γ.comp μ α) * star (s α) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [Γ.mem_rowSlice] at hα
      rw [hKP.ck2 hα.2.1.symm]

/-- The Kumjian-Pask multiplication formula (`[pin13, Lemma 3.3]`, cited in `main.tex:358`):
for all $\mu, \nu \in \Lambda$,
$$s_\mu^* s_\nu = \sum_{(\alpha, \beta) \in \Lambda^{\mathrm{min}}(\mu, \nu)} s_\alpha s_\beta^*.$$
-/
theorem star_s_mul_s_eq_sum_minExt (μ ν : Λ) :
    star (s μ) * s ν =
      ∑ p ∈ Γ.minExtFinset μ ν, s p.1 * star (s p.2) := by
  let m := (Γ.d μ ⊔ Γ.d ν) - Γ.d μ
  let n := (Γ.d μ ⊔ Γ.d ν) - Γ.d ν
  have hμ := hKP.s_eq_sum_rowSlice μ m
  have hν := hKP.s_eq_sum_rowSlice ν n
  have hstar_μ : star (s μ) =
      ∑ α ∈ Γ.rowSlice (Γ.s μ) m, s α * star (s (Γ.comp μ α)) := by
    have h := congrArg star hμ
    rw [star_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [star_mul]
  rw [hstar_μ, hν, Finset.sum_mul]
  trans ∑ α ∈ Γ.rowSlice (Γ.s μ) m, ∑ β ∈ Γ.rowSlice (Γ.s ν) n,
      if Γ.comp μ α = Γ.comp ν β then s α * star (s β) else 0
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [Γ.mem_rowSlice] at hα hβ
    have hdμα : Γ.d (Γ.comp μ α) = Γ.d μ ⊔ Γ.d ν := by
      rw [Γ.d_comp hα.2.1.symm, hα.2.2]
      ext i; dsimp [m]; exact Nat.add_sub_of_le (le_sup_left (a := Γ.d μ) (b := Γ.d ν) i)
    have hdνβ : Γ.d (Γ.comp ν β) = Γ.d μ ⊔ Γ.d ν := by
      rw [Γ.d_comp hβ.2.1.symm, hβ.2.2]
      ext i; dsimp [n]; exact Nat.add_sub_of_le (le_sup_right (a := Γ.d μ) (b := Γ.d ν) i)
    have hdeq : Γ.d (Γ.comp μ α) = Γ.d (Γ.comp ν β) := hdμα.trans hdνβ.symm
    have hassoc : (s α * star (s (Γ.comp μ α))) * (s (Γ.comp ν β) * star (s β)) =
        s α * (star (s (Γ.comp μ α)) * s (Γ.comp ν β)) * star (s β) := by
      noncomm_ring
    rw [hassoc]
    by_cases hcomp : Γ.comp μ α = Γ.comp ν β
    · simp only [hcomp, ↓reduceIte]
      rw [hKP.ck3, ← hcomp, Γ.s_comp hα.2.1.symm, hKP.s_mul_s_source]
    · simp only [hcomp, ↓reduceIte]
      rw [hKP.ck3_orth hdeq hcomp, mul_zero, zero_mul]
  · rw [← Finset.sum_product', Γ.minExtFinset_def, Finset.sum_filter]

end IsKumjianPaskFamily

/-! ## Section 2.1: Self-similar $k$-graphs (Definition 2.2) -/

/-- Definition 2.2 (`main.tex:136-149`, , citing `[li18]`):
Let $\Lambda$ be a row-finite $k$-graph without sources and $G$ a discrete group with identity
$1$. A triple $(G, \Lambda, \varphi)$ is a *self-similar $k$-graph* whenever:
1. $G$ acts on $\Lambda$ by $k$-graph automorphisms $g \mapsto (g \cdot -)$ preserving degree,
   range, and source;
2. $\varphi : G \times \Lambda \to G$ is a $1$-cocycle for $G \curvearrowright \Lambda$ such that
   for every $g, h \in G$, composable $\mu, \nu \in \Lambda$ ($s(\mu) = r(\nu)$), and
   $v \in \Lambda^0$:
   * (a) $\varphi(gh, \mu) = \varphi(g, h \cdot \mu)\varphi(h, \mu)$ (the $1$-cocycle property),
   * (b) $g \cdot (\mu\nu) = (g \cdot \mu)(\varphi(g, \mu) \cdot \nu)$ (the self-similar equation),
   * (c) $\varphi(g, \mu\nu) = \varphi(\varphi(g, \mu), \nu)$, and
   * (d) $\varphi(g, v) = g$. -/
structure SelfSimilarKGraph {k : ℕ} (G : Type v) [Group G] {Λ : Type u} [Countable Λ]
    [DecidableEq Λ] (Γ : KGraph k Λ) where
  /-- Action $(g, \mu) \mapsto g \cdot \mu$ of $G$ on $\Lambda$. -/
  act : G → Λ → Λ
  /-- The $1$-cocycle / restriction map $\varphi : G \times \Lambda \to G$. -/
  phi : G → Λ → G
  /-- Identity action $e_G \cdot \mu = \mu$. -/
  one_act : ∀ μ : Λ, act 1 μ = μ
  /-- Multiplicativity of action $(gh) \cdot \mu = g \cdot (h \cdot \mu)$. -/
  mul_act : ∀ (g h : G) (μ : Λ), act (g * h) μ = act g (act h μ)
  /-- Action preserves degrees: $d(g \cdot \mu) = d(\mu)$. -/
  d_act : ∀ (g : G) (μ : Λ), Γ.d (act g μ) = Γ.d μ
  /-- Action commutes with range: $r(g \cdot \mu) = g \cdot r(\mu)$. -/
  r_act : ∀ (g : G) (μ : Λ), Γ.r (act g μ) = act g (Γ.r μ)
  /-- Action commutes with source: $s(g \cdot \mu) = g \cdot s(\mu)$. -/
  s_act : ∀ (g : G) (μ : Λ), Γ.s (act g μ) = act g (Γ.s μ)
  /-- (2)(a) The $1$-cocycle property:
  $\varphi(gh, \mu) = \varphi(g, h \cdot \mu)\varphi(h, \mu)$. -/
  phi_mul : ∀ (g h : G) (μ : Λ), phi (g * h) μ = phi g (act h μ) * phi h μ
  /-- (2)(b) The self-similar equation:
  $g \cdot (\mu\nu) = (g \cdot \mu)(\varphi(g, \mu) \cdot \nu)$ when $s(\mu) = r(\nu)$. -/
  act_comp : ∀ (g : G) {μ ν : Λ}, Γ.s μ = Γ.r ν →
    act g (Γ.comp μ ν) = Γ.comp (act g μ) (act (phi g μ) ν)
  /-- Compatibility of source and range in the self-similar equation (`main.tex:156`,
  citing `[li18, Lemma 3.5(ii)]`): $\varphi(g, \mu) \cdot s(\mu) = g \cdot s(\mu)$. -/
  phi_act_s : ∀ (g : G) (μ : Λ), act (phi g μ) (Γ.s μ) = act g (Γ.s μ)
  /-- (2)(c) Multiplicativity of $\varphi$ along paths:
  $\varphi(g, \mu\nu) = \varphi(\varphi(g, \mu), \nu)$ when $s(\mu) = r(\nu)$. -/
  phi_comp : ∀ (g : G) {μ ν : Λ}, Γ.s μ = Γ.r ν →
    phi g (Γ.comp μ ν) = phi (phi g μ) ν
  /-- (2)(d) For every vertex $v \in \Lambda^0$, $\varphi(g, v) = g$. -/
  phi_vertex : ∀ (g : G) {v : Λ}, Γ.d v = 0 → phi g v = g

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}
variable (S : SelfSimilarKGraph G Γ)
include S

@[simp]
theorem act_inv_act (g : G) (μ : Λ) : S.act g⁻¹ (S.act g μ) = μ := by
  rw [← S.mul_act, inv_mul_cancel, S.one_act]

@[simp]
theorem act_act_inv (g : G) (μ : Λ) : S.act g (S.act g⁻¹ μ) = μ := by
  rw [← S.mul_act, mul_inv_cancel, S.one_act]

theorem act_injective (g : G) : Function.Injective (S.act g) := by
  intro μ ν h
  have h1 := congrArg (S.act g⁻¹) h
  simpa using h1

@[simp]
theorem act_eq_iff (g : G) {μ ν : Λ} : S.act g μ = S.act g ν ↔ μ = ν :=
  (S.act_injective g).eq_iff

theorem act_bijective (g : G) : Function.Bijective (S.act g) :=
  ⟨S.act_injective g, fun μ ↦ ⟨S.act g⁻¹ μ, S.act_act_inv g μ⟩⟩

/-- Remark 2.4 (`main.tex:155-157`): Setting $g = h = e_G$ in Definition 2.2(2)(a) gives
$\varphi(e_G, \mu) = e_G$ for every $\mu \in \Lambda$. -/
@[simp]
theorem phi_one (μ : Λ) : S.phi 1 μ = 1 := by
  have h := S.phi_mul 1 1 μ
  rw [one_mul, S.one_act] at h
  exact mul_left_cancel (h.symm.trans (mul_one (S.phi 1 μ)).symm)

/-- From the $1$-cocycle property (2)(a), $\varphi(g^{-1}, g \cdot \mu) = \varphi(g, \mu)^{-1}$. -/
@[simp]
theorem phi_inv_act (g : G) (μ : Λ) : S.phi g⁻¹ (S.act g μ) = (S.phi g μ)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← S.phi_mul, inv_mul_cancel, S.phi_one]

@[simp]
theorem phi_act_inv (g : G) (μ : Λ) : S.phi g (S.act g⁻¹ μ) = (S.phi g⁻¹ μ)⁻¹ := by
  have h := S.phi_inv_act g⁻¹ μ
  simpa using h

/-- For composable $\mu, \nu \in \Lambda$ ($s(\mu) = r(\nu)$), $s(g \cdot \mu) =
r(\varphi(g, \mu) \cdot \nu)$. -/
theorem s_act_eq_r_phi_act (g : G) {μ ν : Λ} (h : Γ.s μ = Γ.r ν) :
    Γ.s (S.act g μ) = Γ.r (S.act (S.phi g μ) ν) := by
  rw [S.s_act, S.r_act, ← h, S.phi_act_s]

@[simp]
theorem prefixOf_act (g : G) (μ : Λ) {m : Fin k → ℕ} (hm : m ≤ Γ.d μ) :
    Γ.prefixOf (S.act g μ) m = S.act g (Γ.prefixOf μ m) := by
  have hs := Γ.s_prefixOf hm
  have hcomp := Γ.comp_prefixOf_suffixOf hm
  have hact := S.act_comp g hs
  rw [hcomp] at hact
  have hs' := S.s_act_eq_r_phi_act g hs
  have hd' : Γ.d (S.act g (Γ.prefixOf μ m)) = m := by
    rw [S.d_act, Γ.d_prefixOf hm]
  exact (Γ.eq_prefixOf_and_eq_suffixOf hs' hd' hact.symm).1.symm

@[simp]
theorem suffixOf_act (g : G) (μ : Λ) {m : Fin k → ℕ} (hm : m ≤ Γ.d μ) :
    Γ.suffixOf (S.act g μ) m = S.act (S.phi g (Γ.prefixOf μ m)) (Γ.suffixOf μ m) := by
  have hs := Γ.s_prefixOf hm
  have hcomp := Γ.comp_prefixOf_suffixOf hm
  have hact := S.act_comp g hs
  rw [hcomp] at hact
  have hs' := S.s_act_eq_r_phi_act g hs
  have hd' : Γ.d (S.act g (Γ.prefixOf μ m)) = m := by
    rw [S.d_act, Γ.d_prefixOf hm]
  exact (Γ.eq_prefixOf_and_eq_suffixOf hs' hd' hact.symm).2.symm

theorem segmentOf_act (g : G) (μ : Λ) {m n : Fin k → ℕ} (hmn : m ≤ n) (hn : n ≤ Γ.d μ) :
    Γ.segmentOf (S.act g μ) m n =
      S.act (S.phi g (Γ.prefixOf μ m)) (Γ.segmentOf μ m n) := by
  have hmn' : m ≤ Γ.d (Γ.prefixOf μ n) := by rw [Γ.d_prefixOf hn]; exact hmn
  rw [Γ.segmentOf_def, Γ.segmentOf_def, S.prefixOf_act g μ hn,
    S.suffixOf_act g (Γ.prefixOf μ n) hmn', Γ.prefixOf_prefixOf hmn hn]

/-- Action of $G$ on infinite paths $\Lambda^\infty$ (`main.tex:447-449`, citing
`[li18, Lemma 3.7]`):
$$(g \cdot x)(m, n) := \varphi(g, x(0, m)) \cdot x(m, n) \qquad ((m, n) \in \Omega_k).$$ -/
def actInfinitePath (g : G) (x : Γ.InfinitePath) : Γ.InfinitePath where
  seg m n :=
    if m ≤ n then S.act (S.phi g (x.seg 0 m)) (x.seg m n) else S.act g (x.seg 0 0)
  d_seg {m n} hmn := by
    simp only [hmn, ↓reduceIte, S.d_act, x.d_seg hmn]
  s_seg_eq_r_seg {m n l} hmn hnl := by
    simp only [hmn, hnl, ↓reduceIte, S.s_act, S.r_act]
    have h0m : (0 : Fin k → ℕ) ≤ m := fun i ↦ Nat.zero_le (m i)
    have hcomp := x.comp_seg h0m hmn
    have hs0m := x.s_seg_eq_r_seg h0m hmn
    rw [← hcomp, S.phi_comp g hs0m, ← x.s_seg_eq_r_seg hmn hnl, S.phi_act_s]
  comp_seg {m n l} hmn hnl := by
    have hml : m ≤ l := le_trans hmn hnl
    simp only [hmn, hnl, hml, ↓reduceIte]
    have h0m : (0 : Fin k → ℕ) ≤ m := fun i ↦ Nat.zero_le (m i)
    have hcomp := x.comp_seg h0m hmn
    have hs0m := x.s_seg_eq_r_seg h0m hmn
    have hsmn := x.s_seg_eq_r_seg hmn hnl
    rw [← x.comp_seg hmn hnl, S.act_comp _ hsmn, ← S.phi_comp g hs0m, hcomp]
  seg_of_not_le {m n} hmn := by
    simp only [hmn, ↓reduceIte, le_rfl, S.phi_vertex g (x.d_seg_self 0)]

@[simp]
theorem actInfinitePath_seg (g : G) (x : Γ.InfinitePath) {m n : Fin k → ℕ} (hmn : m ≤ n) :
    (S.actInfinitePath g x).seg m n = S.act (S.phi g (x.seg 0 m)) (x.seg m n) := by
  simp [actInfinitePath, hmn]

theorem actInfinitePath_seg_zero (g : G) (x : Γ.InfinitePath) (n : Fin k → ℕ) :
    (S.actInfinitePath g x).seg 0 n = S.act g (x.seg 0 n) := by
  have h0n : (0 : Fin k → ℕ) ≤ n := fun i ↦ Nat.zero_le (n i)
  rw [S.actInfinitePath_seg g x h0n, S.phi_vertex g (x.d_seg_self 0)]

@[simp]
theorem r_actInfinitePath (g : G) (x : Γ.InfinitePath) :
    (S.actInfinitePath g x).r = S.act g x.r := by
  rw [← (S.actInfinitePath g x).r_seg_zero 0, ← x.r_seg_zero 0, S.actInfinitePath_seg_zero,
    S.r_act]

@[simp]
theorem one_actInfinitePath (x : Γ.InfinitePath) : S.actInfinitePath 1 x = x := by
  ext n
  rw [S.actInfinitePath_seg_zero, S.one_act]

theorem mul_actInfinitePath (g h : G) (x : Γ.InfinitePath) :
    S.actInfinitePath (g * h) x = S.actInfinitePath g (S.actInfinitePath h x) := by
  ext n
  rw [S.actInfinitePath_seg_zero, S.actInfinitePath_seg_zero, S.actInfinitePath_seg_zero,
    S.mul_act]

@[simp]
theorem actInfinitePath_inv_actInfinitePath (g : G) (x : Γ.InfinitePath) :
    S.actInfinitePath g⁻¹ (S.actInfinitePath g x) = x := by
  rw [← S.mul_actInfinitePath, inv_mul_cancel, S.one_actInfinitePath]

@[simp]
theorem actInfinitePath_actInfinitePath_inv (g : G) (x : Γ.InfinitePath) :
    S.actInfinitePath g (S.actInfinitePath g⁻¹ x) = x := by
  rw [← S.mul_actInfinitePath, mul_inv_cancel, S.one_actInfinitePath]

theorem shift_actInfinitePath (g : G) (x : Γ.InfinitePath) (p : Fin k → ℕ) :
    (S.actInfinitePath g x).shift p =
      S.actInfinitePath (S.phi g (x.seg 0 p)) (x.shift p) := by
  ext n
  have h0n : (0 : Fin k → ℕ) ≤ n := fun i ↦ Nat.zero_le (n i)
  have hpn : p + 0 ≤ p + n := fun i ↦ Nat.add_le_add_left (Nat.zero_le (n i)) (p i)
  rw [KGraph.InfinitePath.shift_seg _ p h0n, S.actInfinitePath_seg_zero,
    KGraph.InfinitePath.shift_seg x p h0n, S.actInfinitePath_seg g x hpn, add_zero]

theorem actInfinitePath_prepend (g : G) (μ : Λ) (x : Γ.InfinitePath) (h : Γ.s μ = x.r) :
    S.actInfinitePath g (x.prepend μ h) =
      (S.actInfinitePath (S.phi g μ) x).prepend (S.act g μ)
        (by rw [S.s_act, S.r_actInfinitePath, ← h, S.phi_act_s]) := by
  ext n
  have hle : n ≤ Γ.d μ + n := fun i ↦ Nat.le_add_left (n i) (Γ.d μ i)
  have hbig : (S.actInfinitePath g (x.prepend μ h)).seg 0 (Γ.d μ + n) =
      ((S.actInfinitePath (S.phi g μ) x).prepend (S.act g μ)
        (by rw [S.s_act, S.r_actInfinitePath, ← h, S.phi_act_s])).seg 0 (Γ.d μ + n) := by
    rw [S.actInfinitePath_seg_zero, x.prepend_seg_zero_add μ h n]
    have hd_eq : Γ.d μ + n = Γ.d (S.act g μ) + n := by rw [S.d_act]
    rw [hd_eq, KGraph.InfinitePath.prepend_seg_zero_add]
    have hs : Γ.s μ = Γ.r (x.seg 0 n) := by rw [h, x.r_seg_zero]
    rw [S.act_comp g hs, S.actInfinitePath_seg_zero]
  have h1 := (S.actInfinitePath g (x.prepend μ h)).prefixOf_seg_zero hle
  have h2 := ((S.actInfinitePath (S.phi g μ) x).prepend (S.act g μ)
    (by rw [S.s_act, S.r_actInfinitePath, ← h, S.phi_act_s])).prefixOf_seg_zero hle
  rw [← h1, ← h2, hbig]

end SelfSimilarKGraph

/-! ## Section 2.1: Exel-Pardo $(G, \Lambda)$-families (Definition 2.5) and Lemma 2.6 -/

/-- Definition 2.5 (`main.tex:161-173`, ):
Let $(G, \Lambda)$ be a self-similar $k$-graph. An *Exel-Pardo $(G, \Lambda)$-family*
(or briefly *$(G, \Lambda)$-family*) in a $*$-algebra $A$ is a pair of families
$\{s_\mu : \mu \in \Lambda\}$ and $\{u_{v, g} : v \in \Lambda^0, g \in G\}$ satisfying:
1. $\{s_\mu : \mu \in \Lambda\}$ is a Kumjian-Pask $\Lambda$-family;
2. $u_{v, e_G} = s_v$ for all $v \in \Lambda^0$;
3. $u_{v, g}^* = u_{g^{-1} \cdot v, g^{-1}}$ for all $v \in \Lambda^0$ and $g \in G$;
4. $u_{v, g} s_\mu = \delta_{v, g \cdot r(\mu)} s_{g \cdot \mu} u_{g \cdot s(\mu), \varphi(g, \mu)}$
   for all $v \in \Lambda^0$, $\mu \in \Lambda$, and $g \in G$;
5. $u_{v, g} u_{w, h} = \delta_{v, g \cdot w} u_{v, gh}$ for all $v, w \in \Lambda^0$ and
   $g, h \in G$. -/
structure IsExelPardoFamily {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ]
    [DecidableEq Λ] {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)
    {A : Type w} [NonUnitalRing A] [StarRing A]
    (s : Λ → A) (u : Λ → G → A) : Prop where
  /-- (1) $\{s_\mu : \mu \in \Lambda\}$ is a Kumjian-Pask $\Lambda$-family. -/
  kp : IsKumjianPaskFamily Γ s
  /-- Guard on $u_{v, g}$: $u_{v, g}$ is supported on vertices $v \in \Lambda^0$ ($d(v) = 0$). -/
  u_of_d_ne_zero : ∀ {v : Λ} (g : G), Γ.d v ≠ 0 → u v g = 0
  /-- (2) $u_{v, e_G} = s_v$ for all $v \in \Lambda^0$. -/
  u_one : ∀ {v : Λ}, Γ.d v = 0 → u v 1 = s v
  /-- (3) $u_{v, g}^* = u_{g^{-1} \cdot v, g^{-1}}$ for all $v \in \Lambda^0$ and $g \in G$. -/
  star_u : ∀ {v : Λ}, Γ.d v = 0 → ∀ g : G, star (u v g) = u (S.act g⁻¹ v) g⁻¹
  /-- (4) $u_{v, g} s_\mu = \delta_{v, g \cdot r(\mu)} s_{g \cdot \mu}
  u_{g \cdot s(\mu), \varphi(g, \mu)}$ for all $v \in \Lambda^0$, $\mu \in \Lambda$, $g \in G$. -/
  u_mul_s : ∀ {v : Λ}, Γ.d v = 0 → ∀ (g : G) (μ : Λ),
    u v g * s μ =
      if v = S.act g (Γ.r μ) then s (S.act g μ) * u (S.act g (Γ.s μ)) (S.phi g μ) else 0
  /-- (5) $u_{v, g} u_{w, h} = \delta_{v, g \cdot w} u_{v, gh}$ for all $v, w \in \Lambda^0$ and
  $g, h \in G$. -/
  u_mul_u : ∀ {v w : Λ}, Γ.d v = 0 → Γ.d w = 0 → ∀ (g h : G),
    u v g * u w h = if v = S.act g w then u v (g * h) else 0

namespace IsExelPardoFamily

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}
variable {S : SelfSimilarKGraph G Γ}
variable {A : Type w} [NonUnitalRing A] [StarRing A] {s : Λ → A} {u : Λ → G → A}
variable (hEP : IsExelPardoFamily S s u)
include hEP

theorem s_mul_u {v w : Λ} (hv : Γ.d v = 0) (hw : Γ.d w = 0) (g : G) :
    s v * u w g = if v = w then u v g else 0 := by
  rw [← hEP.u_one hv, hEP.u_mul_u hv hw 1 g, S.one_act, one_mul]

theorem u_mul_s_vertex {v w : Λ} (hv : Γ.d v = 0) (hw : Γ.d w = 0) (g : G) :
    u v g * s w = if v = S.act g w then u v g else 0 := by
  rw [← hEP.u_one hw, hEP.u_mul_u hv hw g 1, mul_one]

/-- Lemma 2.6 (`main.tex:189-207`, ):
Let $(G, \Lambda)$ be a self-similar $k$-graph and $\{S, U\}$ a $(G, \Lambda)$-family.
If $S_\mu U_{v, g} S_\nu^* \neq 0$ where $\mu, \nu \in \Lambda$, $v \in \Lambda^0$, and $g \in G$,
then $s(\mu) = v = g \cdot s(\nu)$. -/
theorem source_eq_of_s_mul_u_mul_star_s_ne_zero
    {μ ν v : Λ} {g : G} (hv : Γ.d v = 0)
    (hne : s μ * u v g * star (s ν) ≠ 0) :
    Γ.s μ = v ∧ v = S.act g (Γ.s ν) := by
  have h1 : s μ * u v g * star (s ν) =
      if Γ.s μ = v then s μ * u (Γ.s μ) g * star (s ν) else 0 := by
    calc
      s μ * u v g * star (s ν)
          = (s μ * s (Γ.s μ)) * u v g * star (s ν) := by rw [hEP.kp.s_mul_s_source]
      _ = s μ * (s (Γ.s μ) * u v g) * star (s ν) := by noncomm_ring
      _ = s μ * (if Γ.s μ = v then u (Γ.s μ) g else 0) * star (s ν) := by
        rw [hEP.s_mul_u (Γ.d_s μ) hv]
      _ = if Γ.s μ = v then s μ * u (Γ.s μ) g * star (s ν) else 0 := by
        split_ifs with h
        · subst h; rfl
        · simp
  have hμv : Γ.s μ = v := by
    by_contra hne1
    simp only [hne1, ↓reduceIte] at h1
    exact hne h1
  have h2 : s μ * u v g * star (s ν) =
      if v = S.act g (Γ.s ν) then s μ * u v g * star (s ν) else 0 := by
    calc
      s μ * u v g * star (s ν)
          = s μ * u v g * (s (Γ.s ν) * star (s ν)) := by rw [hEP.kp.s_source_mul_star_s]
      _ = s μ * (u v g * s (Γ.s ν)) * star (s ν) := by noncomm_ring
      _ = s μ * (if v = S.act g (Γ.s ν) then u v g else 0) * star (s ν) := by
        rw [hEP.u_mul_s_vertex hv (Γ.d_s ν)]
      _ = if v = S.act g (Γ.s ν) then s μ * u v g * star (s ν) else 0 := by
        split_ifs <;> simp
  have hvν : v = S.act g (Γ.s ν) := by
    by_contra hne2
    simp only [hne2, ↓reduceIte] at h2
    exact hne h2
  exact ⟨hμv, hvν⟩

/-- Adjoint of $u_{v, g} s_\mu$: $s_\nu^* u_{w, h} =
\delta_{w, r(\nu)} u_{\varphi(h^{-1}, \nu)^{-1} \cdot (h^{-1} \cdot s(\nu)),
\varphi(h^{-1}, \nu)^{-1}} s_{h^{-1} \cdot \nu}^*$. -/
theorem star_s_mul_u {w : Λ} (hw : Γ.d w = 0) (h : G) (ν : Λ) :
    star (s ν) * u w h =
      if w = Γ.r ν then
        u (S.act (S.phi h⁻¹ ν)⁻¹ (S.act h⁻¹ (Γ.s ν))) (S.phi h⁻¹ ν)⁻¹ *
          star (s (S.act h⁻¹ ν))
      else 0 := by
  have h1 : star (u w h) * s ν =
      if S.act h⁻¹ w = S.act h⁻¹ (Γ.r ν) then
        s (S.act h⁻¹ ν) * u (S.act h⁻¹ (Γ.s ν)) (S.phi h⁻¹ ν)
      else 0 := by
    rw [hEP.star_u hw h, hEP.u_mul_s (by rw [S.d_act]; exact hw)]
  have h2 := congrArg star h1
  rw [star_mul, star_star] at h2
  rw [h2]
  simp only [S.act_eq_iff]
  split_ifs with hwr
  · rw [star_mul, hEP.star_u (by rw [S.d_act]; exact Γ.d_s ν)]
  · simp

/-- Involution of a spanning monomial (`main.tex:225`):
$(s_\mu u_{s(\mu), g} s_\nu^*)^* = s_\nu u_{g^{-1} \cdot s(\mu), g^{-1}} s_\mu^*$. -/
theorem star_monomial (μ ν : Λ) (g : G) :
    star (s μ * u (Γ.s μ) g * star (s ν)) =
      s ν * u (S.act g⁻¹ (Γ.s μ)) g⁻¹ * star (s μ) := by
  rw [star_mul, star_mul, star_star, hEP.star_u (Γ.d_s μ), mul_assoc]

/-- Generator identity (`main.tex:227`): $s_\mu = s_\mu u_{s(\mu), e_G} s_{s(\mu)}^*$ with
$s(\mu) = e_G \cdot s(s(\mu))$. -/
theorem s_eq_monomial (μ : Λ) :
    s μ = s μ * u (Γ.s μ) 1 * star (s (Γ.s μ)) := by
  rw [hEP.u_one (Γ.d_s μ), hEP.kp.ck1_star (Γ.d_s μ), hEP.kp.s_mul_s_source,
    hEP.kp.s_mul_s_source]

/-- Generator identity (`main.tex:227`): for $v \in \Lambda^0$ and $g \in G$,
$u_{v, g} = s_v u_{v, g} s_{g^{-1} \cdot v}^*$ with $s(v) = v = g \cdot s(g^{-1} \cdot v)$. -/
theorem u_eq_monomial {v : Λ} (hv : Γ.d v = 0) (g : G) :
    u v g = s v * u v g * star (s (S.act g⁻¹ v)) := by
  classical
  have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act]; exact hv
  rw [hEP.s_mul_u hv hv g]
  simp only [↓reduceIte]
  rw [hEP.kp.ck1_star hgv, hEP.u_mul_s_vertex hv hgv g, S.act_act_inv]
  simp only [↓reduceIte]

/-- Product of two spanning monomials (`main.tex:218-224` and `[pin13, Lemma 3.3]`):
$(s_\mu u_{s(\mu), g} s_\nu^*)(s_\alpha u_{s(\alpha), h} s_\beta^*)$ expands as a finite sum of
spanning monomials indexed by $(\alpha', \nu') \in \Lambda^{\mathrm{min}}(\nu, \alpha)$. -/
theorem monomial_mul_monomial (μ ν α β : Λ) (g h : G)
    (hμν : Γ.s μ = S.act g (Γ.s ν)) (hαβ : Γ.s α = S.act h (Γ.s β)) :
    (s μ * u (Γ.s μ) g * star (s ν)) * (s α * u (Γ.s α) h * star (s β)) =
      ∑ p ∈ Γ.minExtFinset ν α,
        s (Γ.comp μ (S.act g p.1)) *
          u (Γ.s (Γ.comp μ (S.act g p.1))) (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹) *
          star (s (Γ.comp β (S.act h⁻¹ p.2))) := by
  classical
  calc
    (s μ * u (Γ.s μ) g * star (s ν)) * (s α * u (Γ.s α) h * star (s β))
        = s μ * u (Γ.s μ) g * (star (s ν) * s α) * u (Γ.s α) h * star (s β) := by
          noncomm_ring
    _ = s μ * u (Γ.s μ) g *
          (∑ p ∈ Γ.minExtFinset ν α, s p.1 * star (s p.2)) *
          u (Γ.s α) h * star (s β) := by
          rw [hEP.kp.star_s_mul_s_eq_sum_minExt]
    _ = ∑ p ∈ Γ.minExtFinset ν α,
          s μ * (u (Γ.s μ) g * s p.1) * (star (s p.2) * u (Γ.s α) h) * star (s β) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          noncomm_ring
    _ = ∑ p ∈ Γ.minExtFinset ν α,
          s (Γ.comp μ (S.act g p.1)) *
            u (Γ.s (Γ.comp μ (S.act g p.1))) (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹) *
            star (s (Γ.comp β (S.act h⁻¹ p.2))) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Γ.mem_minExtFinset, Γ.mem_minExt] at hp
          rcases hp with ⟨hr1, hr2, hcomp, _⟩
          have h1 : Γ.s μ = S.act g (Γ.r p.1) := by rw [hμν, hr1]
          rw [hEP.u_mul_s (Γ.d_s μ) g p.1]
          simp only [h1, ↓reduceIte]
          rw [hEP.star_s_mul_u (Γ.d_s α) h p.2]
          simp only [hr2, ↓reduceIte]
          have hs_comp : Γ.s (Γ.comp ν p.1) = Γ.s (Γ.comp α p.2) := congrArg Γ.s hcomp
          rw [Γ.s_comp hr1, Γ.s_comp hr2] at hs_comp
          have hs_μg : Γ.s μ = Γ.r (S.act g p.1) := by rw [S.r_act, h1]
          have hs_βh : Γ.s β = Γ.r (S.act h⁻¹ p.2) := by
            rw [S.r_act, ← hr2, ← S.act_inv_act h (Γ.s β), ← hαβ]
          have hck_left : s μ * s (S.act g p.1) = s (Γ.comp μ (S.act g p.1)) :=
            (hEP.kp.ck2 hs_μg).symm
          have hck_right : star (s (S.act h⁻¹ p.2)) * star (s β) =
              star (s (Γ.comp β (S.act h⁻¹ p.2))) := by
            rw [← star_mul, hEP.kp.ck2 hs_βh]
          have hu_match : S.act g (Γ.s p.1) =
              S.act (S.phi g p.1)
                (S.act (S.phi h⁻¹ p.2)⁻¹ (S.act h⁻¹ (Γ.s p.2))) := by
            rw [← S.mul_act, ← S.mul_act, ← hs_comp]
            have hphi1 := S.phi_act_s h⁻¹ p.2
            have hphi2 : S.act (S.phi h⁻¹ p.2)⁻¹ (S.act h⁻¹ (Γ.s p.1)) = Γ.s p.1 := by
              rw [hs_comp, ← hphi1, S.act_inv_act]
            have hphi2' : S.act ((S.phi h⁻¹ p.2)⁻¹ * h⁻¹) (Γ.s p.1) = Γ.s p.1 := by
              rw [S.mul_act]; exact hphi2
            rw [mul_assoc, S.mul_act, hphi2', S.phi_act_s]
          have hd_u1 : Γ.d (S.act g (Γ.s p.1)) = 0 := by rw [S.d_act]; exact Γ.d_s p.1
          have hd_u2 : Γ.d (S.act (S.phi h⁻¹ p.2)⁻¹ (S.act h⁻¹ (Γ.s p.2))) = 0 := by
            rw [S.d_act, S.d_act]; exact Γ.d_s p.2
          have hu_prod : u (S.act g (Γ.s p.1)) (S.phi g p.1) *
              u (S.act (S.phi h⁻¹ p.2)⁻¹ (S.act h⁻¹ (Γ.s p.2))) (S.phi h⁻¹ p.2)⁻¹ =
              u (Γ.s (Γ.comp μ (S.act g p.1))) (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹) := by
            rw [hEP.u_mul_u hd_u1 hd_u2, Γ.s_comp hs_μg, S.s_act]
            split_ifs
            rfl
          calc
            s μ * (s (S.act g p.1) * u (S.act g (Γ.s p.1)) (S.phi g p.1)) *
                (u (S.act (S.phi h⁻¹ p.2)⁻¹ (S.act h⁻¹ (Γ.s p.2))) (S.phi h⁻¹ p.2)⁻¹ *
                  star (s (S.act h⁻¹ p.2))) * star (s β)
                = (s μ * s (S.act g p.1)) *
                  (u (S.act g (Γ.s p.1)) (S.phi g p.1) *
                    u (S.act (S.phi h⁻¹ p.2)⁻¹ (S.act h⁻¹ (Γ.s p.2))) (S.phi h⁻¹ p.2)⁻¹) *
                  (star (s (S.act h⁻¹ p.2)) * star (s β)) := by noncomm_ring
            _ = s (Γ.comp μ (S.act g p.1)) *
                  u (Γ.s (Γ.comp μ (S.act g p.1))) (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹) *
                  star (s (Γ.comp β (S.act h⁻¹ p.2))) := by
                  rw [hck_left, hu_prod, hck_right]

end IsExelPardoFamily

end

end Papers.arxiv_2202_06906
