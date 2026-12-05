module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Qing Ren, "Notes on finite
   totally $2$-closed permutation groups", arXiv:2202.09765, https://arxiv.org/abs/2202.09765.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# Wielandt $k$-Closures, $2$-Closures, Permutation Isomorphisms, and Initial Preliminaries

Foundational definitions and initial preliminary results for the formalization of Gang Chen and
Qing Ren, *Notes on finite totally $2$-closed permutation groups* (`arXiv:2202.09765v1`), proved in
standard Lean axioms.

Given a group $G$ acting on a set $\Omega$, Wielandt's $k$-closure $G^{(k),\Omega}$ is defined as
the largest subgroup of $\mathrm{Sym}(\Omega)$ leaving invariant every $G$-orbit on $\Omega^k$.
Specializing to $k = 2$ gives the $2$-closure $G^{(2),\Omega}$ on $\Omega \times \Omega$, whose
membership is characterized pointwise on pairs $(\alpha, \beta) \in \Omega^2$. A group $G$ is
totally $k$-closed (respectively, totally $2$-closed) when $G^{(k),\Omega}$ (respectively,
$G^{(2),\Omega}$) coincides with the permutation image of $G$ for every finite faithful $G$-set
$\Omega$.

This module also develops equivariant permutation isomorphisms between group actions, proves that
every permutation isomorphism extends canonically to $2$-closures, establishes universe-polymorphic
transfer and group-isomorphism invariance of total $2$-closure, proves that centralizers of
subgroups in totally $2$-closed groups are $2$-closed in every finite faithful action, and shows
that direct products $C_n \times C_m$ with $n \ge 2$ and $n \mid m$ are not totally $2$-closed.

## Main declarations

- `Papers.arxiv_2202_09765.kClosure`, `Papers.arxiv_2202_09765.kClosure_def`,
  `Papers.arxiv_2202_09765.le_kClosure_iff`, `Papers.arxiv_2202_09765.mem_kClosure_iff`,
  `Papers.arxiv_2202_09765.range_toPermHom_le_kClosure`: Wielandt's $k$-closure on
  `Fin k → Ω` as the supremum of $G$-orbit-preserving permutation subgroups, together with its
  pointwise tuple characterization.
- `Papers.arxiv_2202_09765.IsTotallyKClosed`, `Papers.arxiv_2202_09765.isTotallyKClosed_def`,
  `Papers.arxiv_2202_09765.isTotallyKClosed_iff`: total $k$-closure of a group across all finite
  faithful actions.
- `Papers.arxiv_2202_09765.twoClosure`, `Papers.arxiv_2202_09765.twoClosure_def`,
  `Papers.arxiv_2202_09765.le_twoClosure_iff`, `Papers.arxiv_2202_09765.mem_twoClosure_iff`,
  `Papers.arxiv_2202_09765.mem_twoClosure_prod_iff`,
  `Papers.arxiv_2202_09765.twoClosure_eq_kClosure_two`: Wielandt's $2$-closure on `Ω × Ω`,
  pointwise pair characterization, monotonicity, subgroup inclusion, and agreement with
  `kClosure 2`.
- `Papers.arxiv_2202_09765.IsTotallyTwoClosed`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_iff_isTotallyKClosed_two`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_of_subsingleton`: total $2$-closure and its
  equivalence with `IsTotallyKClosed 2`.
- `Papers.arxiv_2202_09765.PermIso`, `Papers.arxiv_2202_09765.PermIso.twoClosureMulEquiv`,
  `Papers.arxiv_2202_09765.PermIso.twoClosure`,
  `Papers.arxiv_2202_09765.PermIso.twoClosureSubgroup`,
  `Papers.arxiv_2202_09765.normal_twoClosure_of_normal`: permutation isomorphisms, canonical
  extension to $2$-closures, and conjugation invariance of $2$-closures of normalized subgroups.
- `Papers.arxiv_2202_09765.IsTotallyTwoClosed.twoClosure_eq_range`,
  `Papers.arxiv_2202_09765.IsTotallyTwoClosed.of_mulEquiv`,
  `Papers.arxiv_2202_09765.MulEquiv.isTotallyTwoClosed_iff`,
  `Papers.arxiv_2202_09765.IsTotallyTwoClosed.twoClosure_subgroup_eq`: universe-polymorphic
  elimination and isomorphism invariance of `IsTotallyTwoClosed`.
- `Papers.arxiv_2202_09765.twoClosure_centralizer_eq_range`: $2$-closedness of centralizers
  $C_G(N)$ in any finite faithful $G$-set when $G$ is totally $2$-closed.
- `Papers.arxiv_2202_09765.not_isTotallyTwoClosed_zmod_prod`,
  `Papers.arxiv_2202_09765.not_isTotallyTwoClosed_prod_of_isCyclic`: failure of total
  $2$-closure for $C_n \times C_m$ when $2 \le n$ and $n \mid m$.

## Source correspondence

- Section 1 (`main.tex`, lines 229–231): `kClosure`, `IsTotallyKClosed`, `twoClosure`,
  `IsTotallyTwoClosed`.
- Section 2, Lemma 2.1 (, lines 307–313): `twoClosure`, `mem_twoClosure_iff`,
  `mem_twoClosure_prod_iff`, `range_toPermHom_le_twoClosure`, `subgroup_le_twoClosure`.
- Section 2, Lemma 2.2 (, line 315): `PermIso`, `PermIso.twoClosureMulEquiv`,
  `PermIso.twoClosure`, `PermIso.twoClosureSubgroup`, `normal_twoClosure_of_normal`.
- Section 2, Lemma 2.3 (, line 321): `twoClosure_centralizer_eq_range`.
- Section 2, Lemma 2.4 (, lines 326–334): `not_isTotallyTwoClosed_zmod_prod` and
  `not_isTotallyTwoClosed_prod_of_isCyclic`, making the Section 1 standing nontriviality assumption
  explicit on the factor $C_n$ ($n \ge 2$ / `[Nontrivial H]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09765

universe u v

/-! ### Wielandt's $k$-closure and total $k$-closure -/

/-- Wielandt's $k$-closure $G^{(k),\Omega}$ of a group $G$ acting on $\Omega$, defined as the
supremum of all subgroups of $\mathrm{Sym}(\Omega)$ leaving invariant every $G$-orbit on
$\Omega^k = (\mathrm{Fin}\,k \to \Omega)$. -/
def kClosure (k : ℕ) (G Ω : Type*) [Group G] [MulAction G Ω] : Subgroup (Equiv.Perm Ω) :=
  sSup { H : Subgroup (Equiv.Perm Ω) |
    ∀ O ∈ Set.range (MulAction.orbit G (α := Fin k → Ω)), ∀ x ∈ H,
      (fun t : Fin k → Ω ↦ x ∘ t) '' O = O }

/-- Definitional unfolding of `kClosure` as a supremum of orbit-preserving subgroups. -/
theorem kClosure_def (k : ℕ) (G Ω : Type*) [Group G] [MulAction G Ω] :
    kClosure k G Ω = sSup { H : Subgroup (Equiv.Perm Ω) |
      ∀ O ∈ Set.range (MulAction.orbit G (α := Fin k → Ω)), ∀ x ∈ H,
        (fun t : Fin k → Ω ↦ x ∘ t) '' O = O } := by
  rfl

/-- Auxiliary subgroup of permutations matching $G$ on every $k$-tuple; shown equal to
`kClosure k G Ω` below. -/
private def kClosureCandidate (k : ℕ) (G Ω : Type*) [Group G] [MulAction G Ω] :
    Subgroup (Equiv.Perm Ω) where
  carrier := { x : Equiv.Perm Ω | ∀ t : Fin k → Ω, ∃ g : G, ∀ i : Fin k, x (t i) = g • t i }
  one_mem' _ := ⟨1, fun _ ↦ (one_smul G _).symm⟩
  mul_mem' {x y} hx hy t := by
    obtain ⟨g₁, hg₁⟩ := hy t
    obtain ⟨g₂, hg₂⟩ := hx (g₁ • t)
    exact ⟨g₂ * g₁, fun i ↦ by
      change x (y (t i)) = (g₂ * g₁) • t i
      rw [hg₁ i, mul_smul]
      exact hg₂ i⟩
  inv_mem' {x} hx t := by
    obtain ⟨g, hg⟩ := hx (fun i ↦ x⁻¹ (t i))
    refine ⟨g⁻¹, fun i ↦ ?_⟩
    have hi : t i = g • x⁻¹ (t i) := by simpa using hg i
    simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hi.symm

private theorem kClosureCandidate_preserves_orbits (k : ℕ) (G Ω : Type*) [Group G]
    [MulAction G Ω] :
    ∀ O ∈ Set.range (MulAction.orbit G (α := Fin k → Ω)), ∀ x ∈ kClosureCandidate k G Ω,
      (fun t : Fin k → Ω ↦ x ∘ t) '' O = O := by
  rintro _ ⟨t₀, rfl⟩ x hx
  ext s
  constructor
  · rintro ⟨_, ⟨g₀, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := hx (g₀ • t₀)
    exact ⟨g * g₀, (mul_smul g g₀ t₀).trans (funext hg).symm⟩
  · rintro ⟨g₀, rfl⟩
    obtain ⟨g, hg⟩ := (kClosureCandidate k G Ω).inv_mem hx (g₀ • t₀)
    exact ⟨fun i ↦ x⁻¹ ((g₀ • t₀) i), ⟨g * g₀, (mul_smul g g₀ t₀).trans (funext hg).symm⟩,
      funext fun i ↦ x.apply_symm_apply _⟩

private theorem kClosure_eq_candidate (k : ℕ) (G Ω : Type*) [Group G] [MulAction G Ω] :
    kClosure k G Ω = kClosureCandidate k G Ω := by
  apply le_antisymm
  · refine sSup_le fun H hH x hx t ↦ ?_
    have hmem : (fun s : Fin k → Ω ↦ x ∘ s) t ∈ MulAction.orbit G t := by
      rw [← hH (MulAction.orbit G t) ⟨t, rfl⟩ x hx]
      exact ⟨t, MulAction.mem_orbit_self t, rfl⟩
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, fun i ↦ (congrFun hg i).symm⟩
  · exact le_sSup (kClosureCandidate_preserves_orbits k G Ω)

/-- Universal property of Wielandt's $k$-closure: a subgroup $H \le \mathrm{Sym}(\Omega)$ lies in
`kClosure k G Ω` if and only if every element of $H$ leaves every $G$-orbit on $\Omega^k$
invariant. -/
theorem le_kClosure_iff {k : ℕ} {G Ω : Type*} [Group G] [MulAction G Ω]
    {H : Subgroup (Equiv.Perm Ω)} :
    H ≤ kClosure k G Ω ↔
      ∀ O ∈ Set.range (MulAction.orbit G (α := Fin k → Ω)), ∀ x ∈ H,
        (fun t : Fin k → Ω ↦ x ∘ t) '' O = O := by
  refine ⟨fun hH O hO x hx ↦ ?_, fun h ↦ le_sSup h⟩
  rw [kClosure_eq_candidate] at hH
  exact kClosureCandidate_preserves_orbits k G Ω O hO x (hH hx)

/-- Pointwise characterization of membership in Wielandt's $k$-closure: a permutation
$x \in \mathrm{Sym}(\Omega)$ belongs to `kClosure k G Ω` if and only if on every $k$-tuple
$t \colon \mathrm{Fin}\,k \to \Omega$ it agrees with the action of some element of $G$. -/
@[simp, grind =]
theorem mem_kClosure_iff {k : ℕ} {G Ω : Type*} [Group G] [MulAction G Ω] {x : Equiv.Perm Ω} :
    x ∈ kClosure k G Ω ↔ ∀ t : Fin k → Ω, ∃ g : G, ∀ i : Fin k, x (t i) = g • t i := by
  rw [kClosure_eq_candidate]
  rfl

/-- The permutation image of $G$ in $\mathrm{Sym}(\Omega)$ is contained in its $k$-closure. -/
theorem range_toPermHom_le_kClosure (k : ℕ) (G Ω : Type*) [Group G] [MulAction G Ω] :
    (MulAction.toPermHom G Ω).range ≤ kClosure k G Ω := by
  rintro _ ⟨g, rfl⟩
  rw [mem_kClosure_iff]
  exact fun _ ↦ ⟨g, fun _ ↦ rfl⟩

/-- A group $G$ is totally $k$-closed if for every finite faithful $G$-set $\Omega$, its
$k$-closure $G^{(k),\Omega}$ equals the permutation image of $G$ in $\mathrm{Sym}(\Omega)$. -/
def IsTotallyKClosed (k : ℕ) (G : Type u) [Group G] : Prop :=
  ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
    kClosure k G Ω = (MulAction.toPermHom G Ω).range

/-- Definitional unfolding of `IsTotallyKClosed`. -/
theorem isTotallyKClosed_def (k : ℕ) (G : Type u) [Group G] :
    IsTotallyKClosed k G =
      ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
        kClosure k G Ω = (MulAction.toPermHom G Ω).range := by
  rfl

/-- Equivalence unfolding `IsTotallyKClosed`. -/
@[simp, grind =]
theorem isTotallyKClosed_iff {k : ℕ} {G : Type u} [Group G] :
    IsTotallyKClosed k G ↔
      ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
        kClosure k G Ω = (MulAction.toPermHom G Ω).range := by
  rfl

/-! ### Wielandt's $2$-closure and total $2$-closure -/

/-- Wielandt's $2$-closure $G^{(2),\Omega}$ of a group $G$ acting on $\Omega$, defined as the
supremum of all subgroups of $\mathrm{Sym}(\Omega)$ leaving invariant every $G$-orbit on
$\Omega \times \Omega$. -/
def twoClosure (G Ω : Type*) [Group G] [MulAction G Ω] : Subgroup (Equiv.Perm Ω) :=
  sSup { H : Subgroup (Equiv.Perm Ω) |
    ∀ O ∈ Set.range (MulAction.orbit G (α := Ω × Ω)), ∀ x ∈ H, Prod.map x x '' O = O }

/-- Definitional unfolding of `twoClosure` as a supremum of binary-orbit-preserving subgroups. -/
theorem twoClosure_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoClosure G Ω = sSup { H : Subgroup (Equiv.Perm Ω) |
      ∀ O ∈ Set.range (MulAction.orbit G (α := Ω × Ω)), ∀ x ∈ H, Prod.map x x '' O = O } := by
  rfl

/-- Auxiliary subgroup of permutations matching $G$ on every ordered pair; shown equal to
`twoClosure G Ω` below. -/
private def twoClosureCandidate (G Ω : Type*) [Group G] [MulAction G Ω] :
    Subgroup (Equiv.Perm Ω) where
  carrier := { x : Equiv.Perm Ω | ∀ α β : Ω, ∃ g : G, x α = g • α ∧ x β = g • β }
  one_mem' _ _ := ⟨1, (one_smul G _).symm, (one_smul G _).symm⟩
  mul_mem' {x y} hx hy α β := by
    obtain ⟨g₁, hα₁, hβ₁⟩ := hy α β
    obtain ⟨g₂, hα₂, hβ₂⟩ := hx (g₁ • α) (g₁ • β)
    refine ⟨g₂ * g₁, ?_, ?_⟩
    · change x (y α) = (g₂ * g₁) • α
      rw [hα₁, mul_smul, hα₂]
    · change x (y β) = (g₂ * g₁) • β
      rw [hβ₁, mul_smul, hβ₂]
  inv_mem' {x} hx α β := by
    obtain ⟨g, hα, hβ⟩ := hx (x⁻¹ α) (x⁻¹ β)
    refine ⟨g⁻¹, ?_, ?_⟩
    · have hα' : α = g • x⁻¹ α := by simpa using hα
      simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hα'.symm
    · have hβ' : β = g • x⁻¹ β := by simpa using hβ
      simpa [inv_smul_smul] using congrArg (g⁻¹ • ·) hβ'.symm

private theorem twoClosureCandidate_preserves_orbits (G Ω : Type*) [Group G] [MulAction G Ω] :
    ∀ O ∈ Set.range (MulAction.orbit G (α := Ω × Ω)), ∀ x ∈ twoClosureCandidate G Ω,
      Prod.map x x '' O = O := by
  rintro _ ⟨p₀, rfl⟩ x hx
  ext p
  constructor
  · rintro ⟨_, ⟨g₀, rfl⟩, rfl⟩
    obtain ⟨g, h₁, h₂⟩ := hx (g₀ • p₀).1 (g₀ • p₀).2
    exact ⟨g * g₀, (mul_smul g g₀ p₀).trans (Prod.ext h₁.symm h₂.symm)⟩
  · rintro ⟨g₀, rfl⟩
    obtain ⟨g, h₁, h₂⟩ := (twoClosureCandidate G Ω).inv_mem hx (g₀ • p₀).1 (g₀ • p₀).2
    exact ⟨Prod.map (⇑x⁻¹) (⇑x⁻¹) (g₀ • p₀),
      ⟨g * g₀, (mul_smul g g₀ p₀).trans (Prod.ext h₁.symm h₂.symm)⟩,
      Prod.ext (x.apply_symm_apply _) (x.apply_symm_apply _)⟩

private theorem twoClosure_eq_candidate (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoClosure G Ω = twoClosureCandidate G Ω := by
  apply le_antisymm
  · refine sSup_le fun H hH x hx α β ↦ ?_
    have hmem : Prod.map x x (α, β) ∈ MulAction.orbit G (α, β) := by
      rw [← hH (MulAction.orbit G (α, β)) ⟨(α, β), rfl⟩ x hx]
      exact ⟨(α, β), MulAction.mem_orbit_self (α, β), rfl⟩
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g, (Prod.ext_iff.mp hg).1.symm, (Prod.ext_iff.mp hg).2.symm⟩
  · exact le_sSup (twoClosureCandidate_preserves_orbits G Ω)

/-- Universal property of Wielandt's $2$-closure: a subgroup $H \le \mathrm{Sym}(\Omega)$ lies in
`twoClosure G Ω` if and only if every element of $H$ leaves every $G$-orbit on
$\Omega \times \Omega$ invariant. -/
theorem le_twoClosure_iff {G Ω : Type*} [Group G] [MulAction G Ω]
    {H : Subgroup (Equiv.Perm Ω)} :
    H ≤ twoClosure G Ω ↔
      ∀ O ∈ Set.range (MulAction.orbit G (α := Ω × Ω)), ∀ x ∈ H, Prod.map x x '' O = O := by
  refine ⟨fun hH O hO x hx ↦ ?_, fun h ↦ le_sSup h⟩
  rw [twoClosure_eq_candidate] at hH
  exact twoClosureCandidate_preserves_orbits G Ω O hO x (hH hx)

/-- Pointwise pair characterization of Wielandt's $2$-closure: a permutation
$x \in \mathrm{Sym}(\Omega)$ belongs to `twoClosure G Ω` if and only if for every pair
$\alpha, \beta \in \Omega$ there exists $g \in G$ with $x(\alpha) = g \cdot \alpha$ and
$x(\beta) = g \cdot \beta$. -/
@[simp, grind =]
theorem mem_twoClosure_iff {G Ω : Type*} [Group G] [MulAction G Ω] {x : Equiv.Perm Ω} :
    x ∈ twoClosure G Ω ↔ ∀ α β : Ω, ∃ g : G, x α = g • α ∧ x β = g • β := by
  rw [twoClosure_eq_candidate]
  rfl

/-- Product-action formulation of membership in `twoClosure G Ω` via ordered pairs in
$\Omega \times \Omega$. -/
theorem mem_twoClosure_prod_iff {G Ω : Type*} [Group G] [MulAction G Ω] {x : Equiv.Perm Ω} :
    x ∈ twoClosure G Ω ↔ ∀ α β : Ω, ∃ g : G, (x α, x β) = g • (α, β) := by
  simp [mem_twoClosure_iff, Prod.ext_iff]

/-- The permutation image of $G$ in $\mathrm{Sym}(\Omega)$ is contained in its $2$-closure. -/
theorem range_toPermHom_le_twoClosure (G Ω : Type*) [Group G] [MulAction G Ω] :
    (MulAction.toPermHom G Ω).range ≤ twoClosure G Ω := by
  rintro _ ⟨g, rfl⟩
  rw [mem_twoClosure_iff]
  exact fun _ _ ↦ ⟨g, rfl, rfl⟩

/-- Monotonicity of `twoClosure` with respect to subgroup inclusion $H \le K$ inside an acting
group $G$. -/
theorem le_of_subgroup {G Ω : Type*} [Group G] [MulAction G Ω] {H K : Subgroup G} (h : H ≤ K) :
    twoClosure H Ω ≤ twoClosure K Ω := by
  intro x hx
  rw [mem_twoClosure_iff] at hx ⊢
  intro α β
  obtain ⟨g, hα, hβ⟩ := hx α β
  exact ⟨⟨g.1, h g.2⟩, hα, hβ⟩

/-- The $2$-closure of any subgroup $H \le G$ is contained in the $2$-closure of $G$. -/
theorem twoClosure_subgroup_le {G : Type*} [Group G] (H : Subgroup G) (Ω : Type*)
    [MulAction G Ω] : twoClosure H Ω ≤ twoClosure G Ω := by
  intro x hx
  rw [mem_twoClosure_iff] at hx ⊢
  intro α β
  obtain ⟨g, hα, hβ⟩ := hx α β
  exact ⟨g.1, hα, hβ⟩

/-- For a concrete permutation subgroup $G \le \mathrm{Sym}(\Omega)$, the range of
`MulAction.toPermHom G Ω` is $G$ itself. -/
@[simp]
theorem range_toPermHom_subgroup {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) :
    (MulAction.toPermHom G Ω).range = G := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have hxeq : MulAction.toPermHom G Ω g = (g : Equiv.Perm Ω) := Equiv.ext fun _ ↦ rfl
    rw [hxeq]
    exact g.2
  · intro hx
    exact ⟨⟨x, hx⟩, Equiv.ext fun _ ↦ rfl⟩

/-- Every concrete permutation subgroup $G \le \mathrm{Sym}(\Omega)$ is contained in its
$2$-closure `twoClosure G Ω`. -/
theorem subgroup_le_twoClosure {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) :
    G ≤ twoClosure G Ω := by
  intro x hx
  have hx' : x ∈ (MulAction.toPermHom G Ω).range := by
    rw [range_toPermHom_subgroup]
    exact hx
  exact range_toPermHom_le_twoClosure G Ω hx'

/-- Wielandt's $2$-closure on $\Omega \times \Omega$ coincides with `kClosure 2` on
$\mathrm{Fin}\,2 \to \Omega$. -/
theorem twoClosure_eq_kClosure_two (G Ω : Type*) [Group G] [MulAction G Ω] :
    twoClosure G Ω = kClosure 2 G Ω := by
  ext x
  simp only [mem_twoClosure_iff, mem_kClosure_iff]
  constructor
  · intro hx t
    obtain ⟨g, h₀, h₁⟩ := hx (t 0) (t 1)
    exact ⟨g, Fin.forall_fin_two.mpr ⟨h₀, h₁⟩⟩
  · intro hx α β
    obtain ⟨g, hg⟩ := hx (fun i ↦ if i = 0 then α else β)
    exact ⟨g, hg 0, hg 1⟩

/-- A group $G$ is totally $2$-closed if for every finite faithful $G$-set $\Omega$, its
$2$-closure $G^{(2),\Omega}$ equals the permutation image of $G$ in $\mathrm{Sym}(\Omega)$. -/
def IsTotallyTwoClosed (G : Type u) [Group G] : Prop :=
  ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
    twoClosure G Ω = (MulAction.toPermHom G Ω).range

/-- Definitional unfolding of `IsTotallyTwoClosed`. -/
theorem isTotallyTwoClosed_def (G : Type u) [Group G] :
    IsTotallyTwoClosed G =
      ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
        twoClosure G Ω = (MulAction.toPermHom G Ω).range := by
  rfl

/-- Equivalence unfolding `IsTotallyTwoClosed`. -/
theorem isTotallyTwoClosed_iff {G : Type u} [Group G] :
    IsTotallyTwoClosed G ↔
      ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
        twoClosure G Ω = (MulAction.toPermHom G Ω).range := by
  rfl

/-- Total $2$-closure is equivalent to `IsTotallyKClosed 2`. -/
theorem isTotallyTwoClosed_iff_isTotallyKClosed_two {G : Type u} [Group G] :
    IsTotallyTwoClosed G ↔ IsTotallyKClosed 2 G := by
  simp only [isTotallyTwoClosed_iff, isTotallyKClosed_iff, twoClosure_eq_kClosure_two]

/-- Every trivial (subsingleton) group is totally $2$-closed. -/
theorem isTotallyTwoClosed_of_subsingleton {G : Type u} [Group G] [Subsingleton G] :
    IsTotallyTwoClosed G := by
  intro Ω _ _ _
  apply le_antisymm _ (range_toPermHom_le_twoClosure G Ω)
  intro x hx
  rw [mem_twoClosure_iff] at hx
  refine ⟨1, Equiv.ext fun ω ↦ ?_⟩
  obtain ⟨g, hω, _⟩ := hx ω ω
  rw [Subsingleton.elim g 1, one_smul] at hω
  simpa using hω.symm

/-! ### Permutation isomorphisms, extension to $2$-closures, and universe transfer -/

/-- A permutation isomorphism between group actions $(G, \Omega)$ and $(H, \Gamma)$, consisting of
a group isomorphism `mulEquiv : G ≃* H` and a bijection `equiv : Ω ≃ Γ` intertwined with the
scalar actions. -/
@[ext]
structure PermIso (G Ω H Γ : Type*) [Group G] [MulAction G Ω] [Group H] [MulAction H Γ] where
  /-- The underlying group isomorphism between acting groups. -/
  mulEquiv : G ≃* H
  /-- The underlying bijection between acted-upon sets. -/
  equiv : Ω ≃ Γ
  /-- Equivariance of the underlying bijection with respect to `mulEquiv`. -/
  map_smul' : ∀ (g : G) (ω : Ω), equiv (g • ω) = mulEquiv g • equiv ω

/-- Equivariance law for a permutation isomorphism `φ : PermIso G Ω H Γ`. -/
@[simp, grind =]
theorem PermIso.map_smul {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H] [MulAction H Γ]
    (φ : PermIso G Ω H Γ) (g : G) (ω : Ω) :
    φ.equiv (g • ω) = φ.mulEquiv g • φ.equiv ω :=
  φ.map_smul' g ω

/-- Identity permutation isomorphism on $(G, \Omega)$. -/
def PermIso.refl (G Ω : Type*) [Group G] [MulAction G Ω] : PermIso G Ω G Ω where
  mulEquiv := MulEquiv.refl G
  equiv := Equiv.refl Ω
  map_smul' _ _ := rfl

@[simp]
theorem PermIso.refl_mulEquiv (G Ω : Type*) [Group G] [MulAction G Ω] :
    (PermIso.refl G Ω).mulEquiv = MulEquiv.refl G := by
  rfl

@[simp]
theorem PermIso.refl_equiv (G Ω : Type*) [Group G] [MulAction G Ω] :
    (PermIso.refl G Ω).equiv = Equiv.refl Ω := by
  rfl

/-- Inverse of a permutation isomorphism. -/
def PermIso.symm {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H] [MulAction H Γ]
    (φ : PermIso G Ω H Γ) : PermIso H Γ G Ω where
  mulEquiv := φ.mulEquiv.symm
  equiv := φ.equiv.symm
  map_smul' h γ := φ.equiv.symm_apply_eq.mpr (by simp)

@[simp]
theorem PermIso.symm_mulEquiv {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    φ.symm.mulEquiv = φ.mulEquiv.symm := by
  rfl

@[simp]
theorem PermIso.symm_equiv {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    φ.symm.equiv = φ.equiv.symm := by
  rfl

/-- Composition of two permutation isomorphisms. -/
def PermIso.trans {G Ω H Γ K Δ : Type*} [Group G] [MulAction G Ω] [Group H] [MulAction H Γ]
    [Group K] [MulAction K Δ] (φ : PermIso G Ω H Γ) (ψ : PermIso H Γ K Δ) :
    PermIso G Ω K Δ where
  mulEquiv := φ.mulEquiv.trans ψ.mulEquiv
  equiv := φ.equiv.trans ψ.equiv
  map_smul' g ω := by simp

@[simp]
theorem PermIso.trans_mulEquiv {G Ω H Γ K Δ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] [Group K] [MulAction K Δ] (φ : PermIso G Ω H Γ) (ψ : PermIso H Γ K Δ) :
    (φ.trans ψ).mulEquiv = φ.mulEquiv.trans ψ.mulEquiv := by
  rfl

@[simp]
theorem PermIso.trans_equiv {G Ω H Γ K Δ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] [Group K] [MulAction K Δ] (φ : PermIso G Ω H Γ) (ψ : PermIso H Γ K Δ) :
    (φ.trans ψ).equiv = φ.equiv.trans ψ.equiv := by
  rfl

/-- Conjugating `MulAction.toPerm g` by `φ.equiv` yields `MulAction.toPerm (φ.mulEquiv g)`. -/
theorem PermIso.permCongr_toPerm {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) (g : G) :
    φ.equiv.permCongr (MulAction.toPerm g) = MulAction.toPerm (φ.mulEquiv g) := by
  ext γ
  simp [Equiv.permCongr_apply]

/-- A permutation isomorphism maps the permutation image of $G$ onto the permutation image of
$H$ under `Equiv.permCongrHom`. -/
theorem PermIso.map_range_toPermHom {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    (MulAction.toPermHom G Ω).range.map φ.equiv.permCongrHom.toMonoidHom =
      (MulAction.toPermHom H Γ).range := by
  ext y
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨φ.mulEquiv g, (φ.permCongr_toPerm g).symm⟩
  · rintro ⟨h, rfl⟩
    refine ⟨MulAction.toPerm (φ.mulEquiv.symm h), ⟨φ.mulEquiv.symm h, rfl⟩, ?_⟩
    simpa using φ.permCongr_toPerm (φ.mulEquiv.symm h)

private theorem PermIso.map_twoClosure_le {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    (Papers.arxiv_2202_09765.twoClosure G Ω).map φ.equiv.permCongrHom.toMonoidHom ≤
      Papers.arxiv_2202_09765.twoClosure H Γ := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Papers.arxiv_2202_09765.twoClosure G Ω at hx
  rw [mem_twoClosure_iff] at hx ⊢
  intro γ₁ γ₂
  obtain ⟨g, h₁, h₂⟩ := hx (φ.equiv.symm γ₁) (φ.equiv.symm γ₂)
  refine ⟨φ.mulEquiv g, ?_, ?_⟩
  · simp [Equiv.permCongr_apply, h₁]
  · simp [Equiv.permCongr_apply, h₂]

/-- A permutation isomorphism maps `twoClosure G Ω` onto `twoClosure H Γ` under
`Equiv.permCongrHom`. -/
theorem PermIso.map_twoClosure {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    (Papers.arxiv_2202_09765.twoClosure G Ω).map φ.equiv.permCongrHom.toMonoidHom =
      Papers.arxiv_2202_09765.twoClosure H Γ := by
  apply le_antisymm φ.map_twoClosure_le
  intro y hy
  have hy' : φ.symm.equiv.permCongrHom y ∈ Papers.arxiv_2202_09765.twoClosure G Ω :=
    φ.symm.map_twoClosure_le ⟨y, hy, rfl⟩
  refine ⟨φ.symm.equiv.permCongrHom y, hy', ?_⟩
  ext γ
  simp [Equiv.permCongr_apply]

/-- Group isomorphism between $2$-closures `twoClosure G Ω ≃* twoClosure H Γ` induced by a
permutation isomorphism `φ : PermIso G Ω H Γ` via `Equiv.permCongrHom φ.equiv`. -/
def PermIso.twoClosureMulEquiv {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    Papers.arxiv_2202_09765.twoClosure G Ω ≃* Papers.arxiv_2202_09765.twoClosure H Γ :=
  (φ.equiv.permCongrHom.subgroupMap (Papers.arxiv_2202_09765.twoClosure G Ω)).trans
    (MulEquiv.subgroupCongr φ.map_twoClosure)

/-- Underlying permutation of `φ.twoClosureMulEquiv x` in `Equiv.Perm Γ`. -/
@[simp, grind =]
theorem PermIso.coe_twoClosureMulEquiv {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) (x : Papers.arxiv_2202_09765.twoClosure G Ω) :
    (φ.twoClosureMulEquiv x : Equiv.Perm Γ) = φ.equiv.permCongr (x : Equiv.Perm Ω) := by
  rfl

/-- Underlying permutation of `φ.twoClosureMulEquiv.symm y` in `Equiv.Perm Ω`. -/
@[simp, grind =]
theorem PermIso.coe_twoClosureMulEquiv_symm {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) (y : Papers.arxiv_2202_09765.twoClosure H Γ) :
    (φ.twoClosureMulEquiv.symm y : Equiv.Perm Ω) = φ.equiv.symm.permCongr (y : Equiv.Perm Γ) := by
  rfl

/-- Canonical extension of a permutation isomorphism `φ : PermIso G Ω H Γ` to a permutation
isomorphism between the $2$-closures `(twoClosure G Ω, Ω)` and `(twoClosure H Γ, Γ)` with the
same underlying bijection `φ.equiv`. -/
def PermIso.twoClosure {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H] [MulAction H Γ]
    (φ : PermIso G Ω H Γ) :
    PermIso (Papers.arxiv_2202_09765.twoClosure G Ω) Ω
      (Papers.arxiv_2202_09765.twoClosure H Γ) Γ where
  mulEquiv := φ.twoClosureMulEquiv
  equiv := φ.equiv
  map_smul' x ω := by
    change φ.equiv ((x : Equiv.Perm Ω) ω) = (φ.twoClosureMulEquiv x : Equiv.Perm Γ) (φ.equiv ω)
    simp [Equiv.permCongr_apply]

@[simp]
theorem PermIso.twoClosure_mulEquiv {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    φ.twoClosure.mulEquiv = φ.twoClosureMulEquiv := by
  rfl

@[simp]
theorem PermIso.twoClosure_equiv {G Ω H Γ : Type*} [Group G] [MulAction G Ω] [Group H]
    [MulAction H Γ] (φ : PermIso G Ω H Γ) :
    φ.twoClosure.equiv = φ.equiv := by
  rfl

/-- Compatibility of `PermIso.twoClosure` with `MulAction.toPerm`: on elements arising from $G$,
`φ.twoClosure.mulEquiv` agrees with `φ.mulEquiv`. -/
theorem PermIso.twoClosure_mulEquiv_toPerm {G Ω H Γ : Type*} [Group G] [MulAction G Ω]
    [Group H] [MulAction H Γ] (φ : PermIso G Ω H Γ) (g : G) :
    (φ.twoClosure.mulEquiv
      ⟨MulAction.toPerm g, range_toPermHom_le_twoClosure G Ω ⟨g, rfl⟩⟩ : Equiv.Perm Γ) =
      MulAction.toPerm (φ.mulEquiv g) :=
  φ.permCongr_toPerm g

/-- Specialization of `PermIso.twoClosure` to concrete permutation subgroups
$G \le \mathrm{Sym}(\Omega)$ and $H \le \mathrm{Sym}(\Gamma)$. -/
def PermIso.twoClosureSubgroup {Ω Γ : Type*} {G : Subgroup (Equiv.Perm Ω)}
    {H : Subgroup (Equiv.Perm Γ)} (φ : PermIso G Ω H Γ) :
    PermIso (Papers.arxiv_2202_09765.twoClosure G Ω) Ω
      (Papers.arxiv_2202_09765.twoClosure H Γ) Γ :=
  φ.twoClosure

@[simp]
theorem PermIso.twoClosureSubgroup_mulEquiv {Ω Γ : Type*} {G : Subgroup (Equiv.Perm Ω)}
    {H : Subgroup (Equiv.Perm Γ)} (φ : PermIso G Ω H Γ) :
    φ.twoClosureSubgroup.mulEquiv = φ.twoClosureMulEquiv := by
  rfl

@[simp]
theorem PermIso.twoClosureSubgroup_equiv {Ω Γ : Type*} {G : Subgroup (Equiv.Perm Ω)}
    {H : Subgroup (Equiv.Perm Γ)} (φ : PermIso G Ω H Γ) :
    φ.twoClosureSubgroup.equiv = φ.equiv := by
  rfl

/-- Restriction compatibility for `PermIso.twoClosureSubgroup`: on elements of $G$, the extended
group isomorphism agrees with `φ.mulEquiv`. -/
theorem PermIso.twoClosureSubgroup_mulEquiv_coe {Ω Γ : Type*} {G : Subgroup (Equiv.Perm Ω)}
    {H : Subgroup (Equiv.Perm Γ)} (φ : PermIso G Ω H Γ) (g : G) :
    ((φ.twoClosureSubgroup.mulEquiv ⟨g.1, subgroup_le_twoClosure G g.2⟩ :
        Papers.arxiv_2202_09765.twoClosure H Γ) :
      Equiv.Perm Γ) = (φ.mulEquiv g : H) := by
  ext γ
  have h := φ.map_smul g (φ.equiv.symm γ)
  simpa [PermIso.twoClosureSubgroup, Equiv.permCongr_apply, Subgroup.smul_def] using h

/-- If a permutation subgroup $G \le \mathrm{Sym}(\Omega)$ normalizes $N \le \mathrm{Sym}(\Omega)$,
then $G$ also normalizes the $2$-closure `twoClosure N Ω`. -/
theorem normal_twoClosure_of_normal {Ω : Type*} (G : Subgroup (Equiv.Perm Ω))
    (N : Subgroup (Equiv.Perm Ω)) (hNG : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    ∀ g ∈ G, ∀ x ∈ twoClosure N Ω, g * x * g⁻¹ ∈ twoClosure N Ω := by
  intro g hg x hx
  rw [mem_twoClosure_iff] at hx ⊢
  intro α β
  obtain ⟨n, hα, hβ⟩ := hx (g⁻¹ α) (g⁻¹ β)
  refine ⟨⟨g * n.1 * g⁻¹, hNG g hg n.1 n.2⟩, ?_, ?_⟩
  · change g (x (g⁻¹ α)) = g (n.1 (g⁻¹ α))
    exact congrArg g hα
  · change g (x (g⁻¹ β)) = g (n.1 (g⁻¹ β))
    exact congrArg g hβ

/-- Universe-polymorphic elimination for `IsTotallyTwoClosed`: if $G$ in `Type u` is totally
$2$-closed, then `twoClosure G Ω = (MulAction.toPermHom G Ω).range` holds for every finite
faithful $G$-set $\Omega$ in an arbitrary universe `Type v`. -/
theorem IsTotallyTwoClosed.twoClosure_eq_range {G : Type u} {Ω : Type v} [Group G]
    (hG : IsTotallyTwoClosed G) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω] :
    twoClosure G Ω = (MulAction.toPermHom G Ω).range := by
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin Ω
  let e : Ω ≃ ULift.{u} (Fin n) := e₀.trans Equiv.ulift.symm
  let actΓ : MulAction G (ULift.{u} (Fin n)) :=
    { smul := fun g γ ↦ e (g • e.symm γ)
      one_smul := fun γ ↦ by change e ((1 : G) • e.symm γ) = γ; simp
      mul_smul := fun g₁ g₂ γ ↦ by
        change e ((g₁ * g₂) • e.symm γ) = e (g₁ • e.symm (e (g₂ • e.symm γ)))
        simp [mul_smul] }
  have hfaith : @FaithfulSMul G (ULift.{u} (Fin n)) actΓ.toSMul :=
    { eq_of_smul_eq_smul := fun {g₁ g₂} h ↦
        eq_of_smul_eq_smul (α := Ω) fun ω ↦ by
          have hω : e (g₁ • e.symm (e ω)) = e (g₂ • e.symm (e ω)) := h (e ω)
          simpa using e.injective hω }
  let φ : @PermIso G Ω G (ULift.{u} (Fin n)) _ _ _ actΓ :=
    { mulEquiv := MulEquiv.refl G
      equiv := e
      map_smul' := fun g ω ↦ by
        change e (g • ω) = e (g • e.symm (e ω))
        simp }
  have hΓ : @twoClosure G (ULift.{u} (Fin n)) _ actΓ =
      (@MulAction.toPermHom G (ULift.{u} (Fin n)) _ actΓ).range :=
    @hG (ULift.{u} (Fin n)) inferInstance actΓ hfaith
  calc
    twoClosure G Ω
      = (@twoClosure G (ULift.{u} (Fin n)) _ actΓ).map
          φ.symm.equiv.permCongrHom.toMonoidHom := φ.symm.map_twoClosure.symm
    _ = (@MulAction.toPermHom G (ULift.{u} (Fin n)) _ actΓ).range.map
          φ.symm.equiv.permCongrHom.toMonoidHom := by rw [hΓ]
    _ = (MulAction.toPermHom G Ω).range := φ.symm.map_range_toPermHom

/-- Transfer of `IsTotallyTwoClosed` along a group isomorphism `G ≃* H` across arbitrary
universes. -/
theorem IsTotallyTwoClosed.of_mulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsTotallyTwoClosed G) (e : G ≃* H) : IsTotallyTwoClosed H := by
  intro Ω _ _ _
  let actG : MulAction G Ω := MulAction.compHom Ω e.toMonoidHom
  have hfaith : @FaithfulSMul G Ω actG.toSMul :=
    { eq_of_smul_eq_smul := fun {g₁ g₂} h ↦
        e.injective (eq_of_smul_eq_smul (α := Ω) h) }
  let φ : @PermIso G Ω H Ω _ actG _ _ :=
    { mulEquiv := e
      equiv := Equiv.refl Ω
      map_smul' := fun _ _ ↦ rfl }
  have hGΩ : @twoClosure G Ω _ actG = (@MulAction.toPermHom G Ω _ actG).range :=
    @IsTotallyTwoClosed.twoClosure_eq_range G Ω _ hG _ actG hfaith
  calc
    twoClosure H Ω
      = (@twoClosure G Ω _ actG).map φ.equiv.permCongrHom.toMonoidHom := φ.map_twoClosure.symm
    _ = (@MulAction.toPermHom G Ω _ actG).range.map φ.equiv.permCongrHom.toMonoidHom := by
        rw [hGΩ]
    _ = (MulAction.toPermHom H Ω).range := φ.map_range_toPermHom

/-- Group-isomorphism invariance of `IsTotallyTwoClosed` across arbitrary universes. -/
theorem MulEquiv.isTotallyTwoClosed_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : IsTotallyTwoClosed G ↔ IsTotallyTwoClosed H :=
  ⟨fun hG ↦ hG.of_mulEquiv e, fun hH ↦ hH.of_mulEquiv e.symm⟩

/-- If a concrete permutation subgroup $G \le \mathrm{Sym}(\Omega)$ on a finite set $\Omega$ is
totally $2$-closed as an abstract group, then its $2$-closure in $\mathrm{Sym}(\Omega)$ equals
$G$. -/
theorem IsTotallyTwoClosed.twoClosure_subgroup_eq {Ω : Type*} [Finite Ω]
    (G : Subgroup (Equiv.Perm Ω)) (hG : IsTotallyTwoClosed G) :
    twoClosure G Ω = G := by
  have : FaithfulSMul G Ω := ⟨fun h ↦ Subtype.ext (Equiv.ext h)⟩
  rw [hG.twoClosure_eq_range, range_toPermHom_subgroup]

/-! ### Centralizers in totally $2$-closed groups -/

/-- If $G$ is totally $2$-closed and $N \le G$ is any subgroup, then for every finite faithful
$G$-set $\Omega$ (which in particular forces $G$ to be finite), the $2$-closure of the centralizer
$C_G(N)$ on $\Omega$ equals the permutation image of $C_G(N)$. -/
theorem twoClosure_centralizer_eq_range {G : Type u} {Ω : Type v} [Group G]
    (hG : IsTotallyTwoClosed G) (N : Subgroup G)
    [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω] :
    twoClosure (Subgroup.centralizer (N : Set G)) Ω =
      (MulAction.toPermHom (Subgroup.centralizer (N : Set G)) Ω).range := by
  let C := Subgroup.centralizer (N : Set G)
  apply le_antisymm _ (range_toPermHom_le_twoClosure C Ω)
  intro x hx
  have hxG : x ∈ twoClosure G Ω := twoClosure_subgroup_le C Ω hx
  rw [hG.twoClosure_eq_range] at hxG
  obtain ⟨g, hg⟩ := hxG
  have hgC : g ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    intro n hn
    apply eq_of_smul_eq_smul (α := Ω)
    intro ω
    rw [mem_twoClosure_iff] at hx
    obtain ⟨c, hc₁, hc₂⟩ := hx ω (n • ω)
    have hxω : x ω = g • ω := (DFunLike.congr_fun hg ω).symm
    have hxnω : x (n • ω) = g • (n • ω) := (DFunLike.congr_fun hg (n • ω)).symm
    have hcomm : n * c.1 = c.1 * n := Subgroup.mem_centralizer_iff.mp c.2 n hn
    calc
      (n * g) • ω = n • (g • ω) := mul_smul n g ω
      _ = n • (c.1 • ω) := by rw [← hxω, hc₁]; rfl
      _ = (n * c.1) • ω := (mul_smul n c.1 ω).symm
      _ = (c.1 * n) • ω := by rw [hcomm]
      _ = c.1 • (n • ω) := mul_smul c.1 n ω
      _ = g • (n • ω) := hc₂.symm.trans hxnω
      _ = (g * n) • ω := (mul_smul g n ω).symm
  refine ⟨⟨g, hgC⟩, ?_⟩
  ext ω
  exact DFunLike.congr_fun hg ω

/-! ### Non-total $2$-closure of $C_n \times C_m$ when $n \mid m$ -/

/-- Three-orbit carrier of size $2n + m$ on which $C_n \times C_m$ acts faithfully with a strictly
larger $2$-closure whenever $2 \le n$, $0 < m$, and $n \mid m$. -/
private inductive ZModProdSet (n m : ℕ) (hdvd : n ∣ m) : Type
  | first : ZMod n → ZModProdSet n m hdvd
  | second : ZMod n → ZModProdSet n m hdvd
  | third : ZMod m → ZModProdSet n m hdvd

private def zmodProdSetEquiv {n m : ℕ} (hdvd : n ∣ m) :
    ((ZMod n ⊕ ZMod n) ⊕ ZMod m) ≃ ZModProdSet n m hdvd where
  toFun
    | Sum.inl (Sum.inl x) => .first x
    | Sum.inl (Sum.inr y) => .second y
    | Sum.inr z => .third z
  invFun
    | .first x => Sum.inl (Sum.inl x)
    | .second y => Sum.inl (Sum.inr y)
    | .third z => Sum.inr z
  left_inv ω := by rcases ω with (x | y) | z <;> rfl
  right_inv ω := by cases ω <;> rfl

private instance {n m : ℕ} [NeZero n] [NeZero m] (hdvd : n ∣ m) :
    Finite (ZModProdSet n m hdvd) :=
  Finite.of_equiv ((ZMod n ⊕ ZMod n) ⊕ ZMod m) (zmodProdSetEquiv hdvd)

private instance {n m : ℕ} (hdvd : n ∣ m) :
    MulAction (Multiplicative (ZMod n) × Multiplicative (ZMod m)) (ZModProdSet n m hdvd) where
  smul g ω :=
    let a : ZMod n := Multiplicative.toAdd g.1
    let b : ZMod m := Multiplicative.toAdd g.2
    let π : ZMod m →+* ZMod n := ZMod.castHom hdvd (ZMod n)
    match ω with
    | .first x => .first (a - π b + x)
    | .second y => .second (a + y)
    | .third z => .third (b + z)
  one_smul ω := by
    cases ω <;> dsimp only [HSMul.hSMul, SMul.smul] <;> simp [-ZMod.castHom_apply]
  mul_smul g₁ g₂ ω := by
    cases ω <;> dsimp only [HSMul.hSMul, SMul.smul] <;> simp [-ZMod.castHom_apply] <;> ring_nf

@[simp]
private theorem zmodProdSet_smul_first {n m : ℕ} (hdvd : n ∣ m)
    (g : Multiplicative (ZMod n) × Multiplicative (ZMod m)) (x : ZMod n) :
    g • (ZModProdSet.first x : ZModProdSet n m hdvd) =
      ZModProdSet.first
        (Multiplicative.toAdd g.1 - ZMod.castHom hdvd (ZMod n) (Multiplicative.toAdd g.2) + x) :=
  rfl

@[simp]
private theorem zmodProdSet_smul_second {n m : ℕ} (hdvd : n ∣ m)
    (g : Multiplicative (ZMod n) × Multiplicative (ZMod m)) (y : ZMod n) :
    g • (ZModProdSet.second y : ZModProdSet n m hdvd) =
      ZModProdSet.second (Multiplicative.toAdd g.1 + y) :=
  rfl

@[simp]
private theorem zmodProdSet_smul_third {n m : ℕ} (hdvd : n ∣ m)
    (g : Multiplicative (ZMod n) × Multiplicative (ZMod m)) (z : ZMod m) :
    g • (ZModProdSet.third z : ZModProdSet n m hdvd) =
      ZModProdSet.third (Multiplicative.toAdd g.2 + z) :=
  rfl

private instance {n m : ℕ} (hdvd : n ∣ m) :
    FaithfulSMul (Multiplicative (ZMod n) × Multiplicative (ZMod m)) (ZModProdSet n m hdvd) where
  eq_of_smul_eq_smul {g₁ g₂} h := by
    have h₁ := h (.second 0)
    have h₂ := h (.third 0)
    simp only [zmodProdSet_smul_second, zmodProdSet_smul_third, add_zero,
      ZModProdSet.second.injEq, ZModProdSet.third.injEq] at h₁ h₂
    exact Prod.ext (Multiplicative.toAdd.injective h₁) (Multiplicative.toAdd.injective h₂)

/-- Permutation of `ZModProdSet n m hdvd` shifting only the first `ZMod n` orbit by `+1` and
fixing the remaining $n + m$ points. -/
private def zmodProdWitnessPerm {n m : ℕ} (hdvd : n ∣ m) :
    Equiv.Perm (ZModProdSet n m hdvd) where
  toFun
    | .first x => .first (1 + x)
    | .second y => .second y
    | .third z => .third z
  invFun
    | .first x => .first (-1 + x)
    | .second y => .second y
    | .third z => .third z
  left_inv ω := by cases ω <;> simp
  right_inv ω := by cases ω <;> simp

/-- For integers $n \ge 2$ and $m > 0$ with $n \mid m$, the direct product
$C_n \times C_m = \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/m\mathbb{Z})$ is not totally $2$-closed. -/
theorem not_isTotallyTwoClosed_zmod_prod {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hdvd : n ∣ m) :
    ¬ IsTotallyTwoClosed (Multiplicative (ZMod n) × Multiplicative (ZMod m)) := by
  intro hclosed
  have : Fact (1 < n) := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have hmem : zmodProdWitnessPerm hdvd ∈
      twoClosure (Multiplicative (ZMod n) × Multiplicative (ZMod m)) (ZModProdSet n m hdvd) := by
    rw [mem_twoClosure_iff]
    intro α β
    cases α <;> cases β
    · exact ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0),
        by simp [-ZMod.castHom_apply, zmodProdWitnessPerm],
        by simp [-ZMod.castHom_apply, zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd (-1)),
        by simp [-ZMod.castHom_apply, zmodProdWitnessPerm],
        by simp [zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0),
        by simp [-ZMod.castHom_apply, zmodProdWitnessPerm],
        by simp [zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd (-1)),
        by simp [zmodProdWitnessPerm],
        by simp [-ZMod.castHom_apply, zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0),
        by simp [zmodProdWitnessPerm], by simp [zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0),
        by simp [zmodProdWitnessPerm], by simp [zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0),
        by simp [zmodProdWitnessPerm],
        by simp [-ZMod.castHom_apply, zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0),
        by simp [zmodProdWitnessPerm], by simp [zmodProdWitnessPerm]⟩
    · exact ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0),
        by simp [zmodProdWitnessPerm], by simp [zmodProdWitnessPerm]⟩
  rw [hclosed (ZModProdSet n m hdvd)] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hy := DFunLike.congr_fun hg (.second 0)
  have hz := DFunLike.congr_fun hg (.third 0)
  have hx := DFunLike.congr_fun hg (.first 0)
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, zmodProdSet_smul_first,
    zmodProdSet_smul_second, zmodProdSet_smul_third, zmodProdWitnessPerm, Equiv.coe_fn_mk,
    add_zero, ZModProdSet.first.injEq, ZModProdSet.second.injEq,
    ZModProdSet.third.injEq] at hy hz hx
  rw [hy, hz, map_zero, sub_zero] at hx
  exact zero_ne_one hx

/-- If $H$ and $K$ are finite cyclic groups with $H$ nontrivial and $|H| \mid |K|$, then the
direct product $H \times K$ is not totally $2$-closed. -/
theorem not_isTotallyTwoClosed_prod_of_isCyclic {H K : Type*} [Group H] [Finite H] [IsCyclic H]
    [Nontrivial H] [Group K] [Finite K] [IsCyclic K] (hdvd : Nat.card H ∣ Nat.card K) :
    ¬ IsTotallyTwoClosed (H × K) := by
  intro hHK
  have hn : 2 ≤ Nat.card H := Finite.one_lt_card
  have hm : 0 < Nat.card K := Nat.card_pos
  let e : Multiplicative (ZMod (Nat.card H)) × Multiplicative (ZMod (Nat.card K)) ≃* H × K :=
    (zmodCyclicMulEquiv ‹IsCyclic H›).prodCongr (zmodCyclicMulEquiv ‹IsCyclic K›)
  exact not_isTotallyTwoClosed_zmod_prod hn hm hdvd ((MulEquiv.isTotallyTwoClosed_iff e).mpr hHK)

end Papers.arxiv_2202_09765
