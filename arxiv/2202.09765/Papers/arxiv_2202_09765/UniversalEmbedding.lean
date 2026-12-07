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

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2202_09765.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Krasner–Kaloujnine Universal Embedding, Fiber Twist, and Normal Abelian Subgroups

Formalization of the universal wreath embedding, the fiberwise $2$-closure descent analysis, and
the cyclicity of normal abelian subgroups of finite totally $2$-closed groups from Gang Chen and
Qing Ren, *Notes on finite totally $2$-closed permutation groups* (`arXiv:2202.09765v2`), proved in
standard Lean axioms.

Given a group $G$, a normal subgroup $N \trianglelefteq G$, a surjective homomorphism
$\psi \colon G \to K$ with kernel $N$, and a coset section $t \colon K \to G$ satisfying
$\psi(t(u)) = u$, the Krasner–Kaloujnine construction embeds $G$ into the regular wreath product
$N \wr_r K$ via the left-coset cocycle $c_x(u) = t(u)^{-1} x t(\psi(x)^{-1} u) \in N$. Pulling back
the action of $N \wr_r K$ on $\Delta \times K$ equips `WreathProductSet ψ hker ht Δ` with a
$G$-action that is faithful whenever $\Delta$ is a nonempty faithful $N$-set and restricts on each
coset fiber $\Delta_u$ to $(N, \Delta)$ twisted by conjugation by $t(u)^{-1}$.

## Main declarations

- `Papers.arxiv_2202_09765.wreathCocycle`, `Papers.arxiv_2202_09765.universalWreathEmbedding`,
  `Papers.arxiv_2202_09765.universalWreathEmbedding_injective`: Krasner–Kaloujnine cocycle and
  injective homomorphism $G \hookrightarrow N \wr_r K$.
- `Papers.arxiv_2202_09765.WreathProductSet`, `Papers.arxiv_2202_09765.QuotientWreathSet`,
  `Papers.arxiv_2202_09765.quotientWreathEmbedding`,
  `Papers.arxiv_2202_09765.wreathProductSetPermIso`: induced wreath $G$-set modeled on
  $\Delta \times K$, its specialization to $K = G / N$, faithfulness for $G$ and $N$, and
  $G$-equivariant permutation isomorphism across quotient presentations and transversals.
- `Papers.arxiv_2202_09765.WreathFiber`, `Papers.arxiv_2202_09765.fiberConjMulEquiv`,
  `Papers.arxiv_2202_09765.fiberPermIso`: $N$-invariant coset fibers $\Delta_u$ and the fiber
  permutation isomorphism $(N, \Delta_u) \to (N, \Delta)$ via $n \mapsto t(u)^{-1} n t(u)$.
- `Papers.arxiv_2202_09765.CounterexampleBase`, `Papers.arxiv_2202_09765.CounterexampleGroup`,
  `Papers.arxiv_2202_09765.counterexampleNormal`,
  `Papers.arxiv_2202_09765.CounterexampleDelta`,
  `Papers.arxiv_2202_09765.counterexample_theoremA_unguarded`,
  `Papers.arxiv_2202_09765.exists_counterexample_theoremA_unguarded`: finite nontrivial
  counterexample of order $16$ ($N \cong C_2^3$, $G = N \rtimes C_2$, $|\Delta| = 8$,
  $|\Omega| = 16$) with $G^{(2),\Omega} = G$ and $N^{(2),\Omega} = N$ while $N^{(2),\Delta} \neq N$.
- `Papers.arxiv_2202_09765.sup_centralizer_eq_top_iff`,
  `Papers.arxiv_2202_09765.twoClosure_eq_range_of_wreathProductSet`,
  `Papers.arxiv_2202_09765.twoClosure_eq_range_of_wreathProductSet_of_inner`,
  `Papers.arxiv_2202_09765.twoClosure_eq_range_of_quotientWreathSet`: descent of $2$-closedness
  from $\Omega$ to $\Delta$ whenever $G = N C_G(N)$.
- `Papers.arxiv_2202_09765.isCyclic_of_normal_abelian_of_isTotallyTwoClosed`: every normal
  abelian subgroup of a finite totally $2$-closed group is cyclic.

## Source correspondence

- Section 3, Theorem 3.1 (, `main.tex`, lines 383–385): `wreathCocycle`,
  `universalWreathEmbedding`, `universalWreathEmbedding_injective`, `WreathProductSet`,
  `QuotientWreathSet`, `quotientWreathEmbedding_injective`.
- Section 3, fiber permutation isomorphism (`main.tex`, lines 386–402): `WreathFiber`,
  `fiberConjMulEquiv`, `fiberPermIso`, and `(fiberPermIso ...).twoClosure`.
- Section 3, Theorem 3.2 / Theorem A (, `main.tex`, lines 413–431):
  `counterexample_theoremA_unguarded`, `twoClosure_eq_range_of_wreathProductSet`,
  `twoClosure_eq_range_of_wreathProductSet_of_inner`, `twoClosure_eq_range_of_quotientWreathSet`.
- Section 3, Theorem 3.3 / Theorem B (, `main.tex`, lines 450–453):
  `isCyclic_of_normal_abelian_of_isTotallyTwoClosed`.

## Formalization Notes

- Section 3, Theorem 3.2 / Theorem A (, `arXiv:2202.09765v2`, lines 404–431): as
  stated without restriction on the conjugation action of $G$ on $N$, the implication
  $N^{(2),\Omega} = N \implies N^{(2),\Delta} = N$ does not hold for arbitrary finite nontrivial
  groups $G$ and normal subgroups $N$. On each coset fiber $\Delta_u$, an element $m \in N$ acts
  through $\theta_u(m) = t(u)^{-1} m t(u)$, whereas the diagonal lift
  $\tilde{x}(\delta, u) = (x(\delta), u)$ of $x \in N^{(2),\Delta}$ in lines 424–426 applies a
  single $n \in N$ across distinct fibers $u_1, u_2$. When $G \neq N C_G(N)$, coset representatives
  can induce outer automorphisms of $N$ not preserving $(N, \Delta)$, as realized by
  `CounterexampleGroup` ($N = C_2^3$, $G = N \rtimes C_2$ of order $16$, $|\Delta| = 8$,
  $|\Omega| = 16$). Under $G = N C_G(N)$, twisting $\tilde{x}$ on fiber $u$ by the inner factor of
  $t(u)$ yields `twoClosure_eq_range_of_wreathProductSet`, while Theorem 3.3 / Theorem B
  (`isCyclic_of_normal_abelian_of_isTotallyTwoClosed`) holds unconditionally via a direct coset
  construction on index-$p$ subgroups of the normal $p$-torsion subgroup.
-/

public section

namespace Papers.arxiv_2202_09765

/-! ### Krasner–Kaloujnine universal wreath embedding -/

section UniversalEmbedding

variable {G : Type*} [Group G] {N : Subgroup G} {K : Type*} [Group K]

/-- Left-coset Krasner–Kaloujnine cocycle associated to `ψ : G →* K` with kernel `N` and right
inverse `t : K → G` (`∀ u, ψ (t u) = u`), mapping `(x, u)` to `(t u)⁻¹ * x * t ((ψ x)⁻¹ * u)`. -/
def wreathCocycle (ψ : G →* K) (hker : ψ.ker = N) {t : K → G} (ht : ∀ u : K, ψ (t u) = u)
    (x : G) (u : K) : N :=
  ⟨(t u)⁻¹ * x * t ((ψ x)⁻¹ * u), hker ▸ MonoidHom.mem_ker.mpr (by simp [ht])⟩

/-- Definitional unfolding of `wreathCocycle`. -/
theorem wreathCocycle_def (ψ : G →* K) (hker : ψ.ker = N) {t : K → G} (ht : ∀ u : K, ψ (t u) = u)
    (x : G) (u : K) : (wreathCocycle ψ hker ht x u : G) = (t u)⁻¹ * x * t ((ψ x)⁻¹ * u) := by rfl

/-- Coercion of `wreathCocycle ψ hker ht x u` to the ambient group `G`. -/
@[simp, grind =] theorem coe_wreathCocycle (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (x : G) (u : K) :
    (wreathCocycle ψ hker ht x u : G) = (t u)⁻¹ * x * t ((ψ x)⁻¹ * u) := by rfl

/-- At `x = 1`, the Krasner–Kaloujnine cocycle evaluates identically to `1`. -/
@[simp, grind =] theorem wreathCocycle_one (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (u : K) : wreathCocycle ψ hker ht 1 u = 1 := by ext; simp

/-- Multiplicative twisted-cocycle identity for `wreathCocycle`. -/
@[simp, grind =] theorem wreathCocycle_mul (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (x y : G) (u : K) :
    wreathCocycle ψ hker ht (x * y) u =
      wreathCocycle ψ hker ht x u * wreathCocycle ψ hker ht y ((ψ x)⁻¹ * u) := by
  ext; simp only [Subgroup.coe_mul, coe_wreathCocycle, map_mul, mul_inv_rev]; group

/-- For `n ∈ N`, `ψ n = 1` and `wreathCocycle` reduces to conjugation of `n` by `(t u)⁻¹`. -/
theorem coe_wreathCocycle_of_mem (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) {n : G} (hn : n ∈ N) (u : K) :
    (wreathCocycle ψ hker ht n u : G) = (t u)⁻¹ * n * t u := by
  have hψn : ψ n = 1 := MonoidHom.mem_ker.mp (by rwa [hker]); simp [hψn]

/-- Krasner–Kaloujnine universal embedding `G →* (N ≀ᵣ K)` sending `x : G` to
`⟨wreathCocycle ψ hker ht x, ψ x⟩`. -/
def universalWreathEmbedding (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) : G →* (N ≀ᵣ K) where
  toFun x := ⟨wreathCocycle ψ hker ht x, ψ x⟩
  map_one' := by ext u <;> simp
  map_mul' x y := by ext u <;> simp

/-- Definitional unfolding of `universalWreathEmbedding`. -/
theorem universalWreathEmbedding_def (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (x : G) :
    universalWreathEmbedding ψ hker ht x = ⟨wreathCocycle ψ hker ht x, ψ x⟩ := by rfl

/-- Left (base-function) component of `universalWreathEmbedding`. -/
@[simp, grind =] theorem universalWreathEmbedding_left (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (x : G) :
    (universalWreathEmbedding ψ hker ht x).left = wreathCocycle ψ hker ht x := by rfl

/-- Right (quotient) component of `universalWreathEmbedding`. -/
@[simp, grind =] theorem universalWreathEmbedding_right (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (x : G) :
    (universalWreathEmbedding ψ hker ht x).right = ψ x := by rfl

/-- The Krasner–Kaloujnine homomorphism `universalWreathEmbedding ψ hker ht : G →* (N ≀ᵣ K)` is
injective. -/
theorem universalWreathEmbedding_injective (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) :
    Function.Injective (universalWreathEmbedding ψ hker ht) := by
  intro x y hxy
  have hψ : ψ x = ψ y := congrArg RegularWreathProduct.right hxy
  have hc : (wreathCocycle ψ hker ht x 1 : G) = wreathCocycle ψ hker ht y 1 :=
    congrArg Subtype.val (congrFun (congrArg RegularWreathProduct.left hxy) 1)
  simp only [coe_wreathCocycle, mul_one, hψ] at hc
  exact mul_left_cancel (mul_right_cancel hc)

/-- Pullback `MulAction G (Δ × K)` obtained directly along `universalWreathEmbedding`. -/
@[instance_reducible] def universalWreathMulAction (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) [MulAction N Δ] : MulAction G (Δ × K) :=
  MulAction.compHom (Δ × K) (universalWreathEmbedding ψ hker ht)

/-- When `Δ` is a nonempty faithful `N`-set, composing `RegularWreathProduct.toPerm` with
`universalWreathEmbedding` yields an injective permutation representation
`G →* Equiv.Perm (Δ × K)`. -/
theorem universalWreathEmbedding_toPerm_injective (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) [MulAction N Δ] [FaithfulSMul N Δ] [Nonempty Δ] :
    Function.Injective
      ((RegularWreathProduct.toPerm N K Δ).comp (universalWreathEmbedding ψ hker ht)) :=
  (RegularWreathProduct.toPermInj N K Δ).comp (universalWreathEmbedding_injective ψ hker ht)

/-- Carrier of the Krasner–Kaloujnine induced $G$-set modeled on $\Delta \times K$, equipped with
automatic `MulAction G` (and `MulAction N` via `N ≤ G`) without orphan instances on `Prod`. -/
@[ext] structure WreathProductSet (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) where
  /-- Fiber coordinate in `Δ`. -/
  fst : Δ
  /-- Coset coordinate in `K`. -/
  snd : K

/-- Canonical bijection between `WreathProductSet ψ hker ht Δ` and the Cartesian product `Δ × K`. -/
def WreathProductSet.equivProd (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) : WreathProductSet ψ hker ht Δ ≃ Δ × K :=
  ⟨fun p ↦ (p.fst, p.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem WreathProductSet.equivProd_apply (ψ : G →* K) (hker : ψ.ker = N)
    {t : K → G} (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} (p : WreathProductSet ψ hker ht Δ) :
    WreathProductSet.equivProd ψ hker ht Δ p = (p.fst, p.snd) := by rfl

@[simp, grind =] theorem WreathProductSet.equivProd_symm_apply (ψ : G →* K) (hker : ψ.ker = N)
    {t : K → G} (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} (p : Δ × K) :
    (WreathProductSet.equivProd ψ hker ht Δ).symm p = ⟨p.1, p.2⟩ := by rfl

section WreathProductSetInstances

variable {ψ : G →* K} {hker : ψ.ker = N} {t : K → G} {ht : ∀ u : K, ψ (t u) = u} {Δ : Type*}

instance [Finite Δ] [Finite K] : Finite (WreathProductSet ψ hker ht Δ) :=
  Finite.of_equiv (Δ × K) (WreathProductSet.equivProd ψ hker ht Δ).symm

instance [Nonempty Δ] : Nonempty (WreathProductSet ψ hker ht Δ) :=
  let ⟨δ⟩ := ‹Nonempty Δ›; ⟨⟨δ, 1⟩⟩

instance [DecidableEq Δ] [DecidableEq K] : DecidableEq (WreathProductSet ψ hker ht Δ) :=
  fun p q ↦ decidable_of_iff ((p.fst, p.snd) = (q.fst, q.snd)) (by simp [WreathProductSet.ext_iff])

/-- Cardinality of `WreathProductSet ψ hker ht Δ`. -/
theorem WreathProductSet.card (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) :
    Nat.card (WreathProductSet ψ hker ht Δ) = Nat.card Δ * Nat.card K := by
  rw [Nat.card_congr (WreathProductSet.equivProd ψ hker ht Δ), Nat.card_prod]

/-- Natural Krasner–Kaloujnine left action of `G` on `WreathProductSet ψ hker ht Δ`, transported
from the action of `N ≀ᵣ K` on `Δ × K` along `universalWreathEmbedding ψ hker ht`. -/
instance [MulAction N Δ] : MulAction G (WreathProductSet ψ hker ht Δ) where
  smul x p := ⟨wreathCocycle ψ hker ht x (ψ x * p.snd) • p.fst, ψ x * p.snd⟩
  one_smul p := by
    ext
    · change wreathCocycle ψ hker ht 1 (ψ 1 * p.snd) • p.fst = p.fst; simp
    · change ψ 1 * p.snd = p.snd; simp
  mul_smul x y p := by
    ext
    · change wreathCocycle ψ hker ht (x * y) (ψ (x * y) * p.snd) • p.fst =
        wreathCocycle ψ hker ht x (ψ x * (ψ y * p.snd)) •
          (wreathCocycle ψ hker ht y (ψ y * p.snd) • p.fst)
      simp [mul_smul, mul_assoc]
    · change ψ (x * y) * p.snd = ψ x * (ψ y * p.snd); simp [mul_assoc]

/-- Explicit action formula for `G` on `WreathProductSet ψ hker ht Δ`. -/
theorem WreathProductSet.smul_def [MulAction N Δ] (x : G) (p : WreathProductSet ψ hker ht Δ) :
    x • p = ⟨wreathCocycle ψ hker ht x (ψ x * p.snd) • p.fst, ψ x * p.snd⟩ := by rfl

@[simp, grind =] theorem WreathProductSet.smul_fst [MulAction N Δ] (x : G)
    (p : WreathProductSet ψ hker ht Δ) :
    (x • p).fst = wreathCocycle ψ hker ht x (ψ x * p.snd) • p.fst := by rfl

@[simp, grind =] theorem WreathProductSet.smul_snd [MulAction N Δ] (x : G)
    (p : WreathProductSet ψ hker ht Δ) : (x • p).snd = ψ x * p.snd := by rfl

/-- Compatibility between the `G`-action on `WreathProductSet ψ hker ht Δ` and the action of
`universalWreathEmbedding ψ hker ht x` on `Δ × K`. -/
theorem WreathProductSet.equivProd_smul [MulAction N Δ] (x : G)
    (p : WreathProductSet ψ hker ht Δ) :
    WreathProductSet.equivProd ψ hker ht Δ (x • p) =
      universalWreathEmbedding ψ hker ht x • WreathProductSet.equivProd ψ hker ht Δ p := by rfl

/-- An element `n : N` preserves the coset coordinate `p.snd` of `WreathProductSet`. -/
@[simp, grind =] theorem WreathProductSet.subgroup_smul_snd [MulAction N Δ] (n : N)
    (p : WreathProductSet ψ hker ht Δ) : (n • p).snd = p.snd := by
  have hψ : ψ (n : G) = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact n.2)
  change ψ (n : G) * p.snd = p.snd; rw [hψ, one_mul]

/-- Fiber coordinate of `n • p` for `n : N` acting on `WreathProductSet`. -/
@[simp, grind =] theorem WreathProductSet.subgroup_smul_fst [MulAction N Δ] (n : N)
    (p : WreathProductSet ψ hker ht Δ) :
    (n • p).fst = wreathCocycle ψ hker ht (n : G) p.snd • p.fst := by
  have hψ : ψ (n : G) = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact n.2)
  change wreathCocycle ψ hker ht (n : G) (ψ (n : G) * p.snd) • p.fst = _; rw [hψ, one_mul]

/-- When `N` acts faithfully on a nonempty set `Δ`, `G` acts faithfully on
`WreathProductSet ψ hker ht Δ`. -/
instance [MulAction N Δ] [FaithfulSMul N Δ] [Nonempty Δ] :
    FaithfulSMul G (WreathProductSet ψ hker ht Δ) where
  eq_of_smul_eq_smul h :=
    universalWreathEmbedding_toPerm_injective ψ hker ht Δ (Equiv.ext fun ⟨δ, k⟩ ↦ Prod.ext
      (congrArg WreathProductSet.fst (h ⟨δ, k⟩)) (congrArg WreathProductSet.snd (h ⟨δ, k⟩)))

/-- When `N` acts faithfully on `Δ`, the restricted `N`-action on `WreathProductSet ψ hker ht Δ`
is faithful (without requiring `Nonempty Δ`). -/
instance [MulAction N Δ] [FaithfulSMul N Δ] :
    FaithfulSMul N (WreathProductSet ψ hker ht Δ) where
  eq_of_smul_eq_smul {n₁ n₂} h := by
    have hm : wreathCocycle ψ hker ht (n₁ : G) 1 = wreathCocycle ψ hker ht (n₂ : G) 1 :=
      eq_of_smul_eq_smul (α := Δ) fun δ ↦ by simpa using congrArg WreathProductSet.fst (h ⟨δ, 1⟩)
    have hc := congrArg Subtype.val hm
    rw [coe_wreathCocycle_of_mem ψ hker ht n₁.2 1, coe_wreathCocycle_of_mem ψ hker ht n₂.2 1] at hc
    exact Subtype.ext (mul_left_cancel (mul_right_cancel hc))

end WreathProductSetInstances

/-- Every faithful `N`-set of a nontrivial group `N` is automatically nonempty, so `G` acts
faithfully on `WreathProductSet ψ hker ht Δ` under `[Nontrivial N]`. -/
theorem faithfulSMul_wreathProductSet_of_nontrivial (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) [MulAction N Δ] [FaithfulSMul N Δ] [Nontrivial N] :
    FaithfulSMul G (WreathProductSet ψ hker ht Δ) := by
  have : Nonempty Δ := by
    by_contra! hemp; obtain ⟨n₁, n₂, hne⟩ := exists_pair_ne N
    exact hne (eq_of_smul_eq_smul fun δ : Δ ↦ hemp.elim δ)
  infer_instance

/-! ### Canonical quotient specialization (`K = G ⧸ N`) and transversal independence -/

/-- Canonical coset section `G ⧸ N → G` chosen via `Quotient.out`. -/
noncomputable def quotientWreathTransversal (N : Subgroup G) : G ⧸ N → G := Quotient.out

/-- Quotient projection `QuotientGroup.mk (quotientWreathTransversal N u)` simplifies to `u`. -/
@[simp, grind =] theorem mk_quotientWreathTransversal (N : Subgroup G) (u : G ⧸ N) :
    QuotientGroup.mk (quotientWreathTransversal N u) = u := Quotient.out_eq' u

/-- Right-inverse property `QuotientGroup.mk' N (quotientWreathTransversal N u) = u`. -/
theorem quotientWreathTransversal_spec (N : Subgroup G) [N.Normal] (u : G ⧸ N) :
    QuotientGroup.mk' N (quotientWreathTransversal N u) = u := Quotient.out_eq' u

/-- Canonical Krasner–Kaloujnine embedding `G →* (N ≀ᵣ (G ⧸ N))` associated to a normal subgroup
`N` of `G`. -/
noncomputable def quotientWreathEmbedding (N : Subgroup G) [N.Normal] : G →* (N ≀ᵣ (G ⧸ N)) :=
  universalWreathEmbedding (QuotientGroup.mk' N) (QuotientGroup.ker_mk' N)
    (quotientWreathTransversal_spec N)

/-- Injectivity of `quotientWreathEmbedding N`. -/
theorem quotientWreathEmbedding_injective (N : Subgroup G) [N.Normal] :
    Function.Injective (quotientWreathEmbedding N) :=
  universalWreathEmbedding_injective (QuotientGroup.mk' N) (QuotientGroup.ker_mk' N)
    (quotientWreathTransversal_spec N)

/-- Canonical induced $G$-set on $\Delta \times (G / N)$ attached to a normal subgroup $N \le G$
and an $N$-set $\Delta$. -/
abbrev QuotientWreathSet (N : Subgroup G) [N.Normal] (Δ : Type*) : Type _ :=
  WreathProductSet (QuotientGroup.mk' N) (QuotientGroup.ker_mk' N)
    (quotientWreathTransversal_spec N) Δ

private def quotientSectionMulEquiv {K₁ K₂ : Type*} [Group K₁] [Group K₂]
    (ψ₁ : G →* K₁) (hker₁ : ψ₁.ker = N) {t₁ : K₁ → G} (ht₁ : ∀ u : K₁, ψ₁ (t₁ u) = u)
    (ψ₂ : G →* K₂) (hker₂ : ψ₂.ker = N) {t₂ : K₂ → G} (ht₂ : ∀ v : K₂, ψ₂ (t₂ v) = v) :
    K₁ ≃* K₂ := by
  have hcomp₁ : ∀ g : G, ψ₂ (t₁ (ψ₁ g)) = ψ₂ g := fun g ↦ by
    have hmem : (t₁ (ψ₁ g))⁻¹ * g ∈ ψ₂.ker := by rw [hker₂, ← hker₁, MonoidHom.mem_ker]; simp [ht₁]
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem
  have hcomp₂ : ∀ g : G, ψ₁ (t₂ (ψ₂ g)) = ψ₁ g := fun g ↦ by
    have hmem : (t₂ (ψ₂ g))⁻¹ * g ∈ ψ₁.ker := by rw [hker₁, ← hker₂, MonoidHom.mem_ker]; simp [ht₂]
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem
  exact ⟨⟨fun u ↦ ψ₂ (t₁ u), fun v ↦ ψ₁ (t₂ v),
      fun u ↦ by dsimp only; rw [hcomp₂ (t₁ u), ht₁],
      fun v ↦ by dsimp only; rw [hcomp₁ (t₂ v), ht₂]⟩,
    fun u₁ u₂ ↦ by
      calc ψ₂ (t₁ (u₁ * u₂)) = ψ₂ (t₁ (ψ₁ (t₁ u₁ * t₁ u₂))) := by simp [ht₁]
        _ = ψ₂ (t₁ u₁ * t₁ u₂) := hcomp₁ (t₁ u₁ * t₁ u₂)
        _ = ψ₂ (t₁ u₁) * ψ₂ (t₁ u₂) := map_mul ψ₂ _ _⟩

/-- Any two quotient presentations and coset sections `(ψ₁, t₁)` and `(ψ₂, t₂)` for the same
normal subgroup `N` yield $G$-equivariantly permutation-isomorphic wreath $G$-sets (with the
identity automorphism `MulEquiv.refl G` on `G`). -/
def wreathProductSetPermIso {K₁ K₂ : Type*} [Group K₁] [Group K₂]
    (ψ₁ : G →* K₁) (hker₁ : ψ₁.ker = N) {t₁ : K₁ → G} (ht₁ : ∀ u : K₁, ψ₁ (t₁ u) = u)
    (ψ₂ : G →* K₂) (hker₂ : ψ₂.ker = N) {t₂ : K₂ → G} (ht₂ : ∀ v : K₂, ψ₂ (t₂ v) = v)
    (Δ : Type*) [MulAction N Δ] :
    PermIso G (WreathProductSet ψ₁ hker₁ ht₁ Δ) G (WreathProductSet ψ₂ hker₂ ht₂ Δ) := by
  let κ : K₁ ≃* K₂ := quotientSectionMulEquiv ψ₁ hker₁ ht₁ ψ₂ hker₂ ht₂
  have hκ : ∀ g : G, κ (ψ₁ g) = ψ₂ g := fun g ↦ by
    have hmem : (t₁ (ψ₁ g))⁻¹ * g ∈ ψ₂.ker := by rw [hker₂, ← hker₁, MonoidHom.mem_ker]; simp [ht₁]
    rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hmem
  let c : K₁ → N := fun u ↦ ⟨(t₂ (κ u))⁻¹ * t₁ u, hker₂ ▸ MonoidHom.mem_ker.mpr
    (by have hκu : ψ₂ (t₁ u) = κ u := rfl; simp [ht₂, hκu])⟩
  refine ⟨MulEquiv.refl G, ⟨fun p ↦ ⟨c p.snd • p.fst, κ p.snd⟩,
      fun q ↦ ⟨(c (κ.symm q.snd))⁻¹ • q.fst, κ.symm q.snd⟩,
      fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩, fun x p ↦ ?_⟩
  ext
  · simp only [MulEquiv.refl_apply, Equiv.coe_fn_mk, WreathProductSet.smul_fst,
      WreathProductSet.smul_snd, ← mul_smul]
    congr 1; ext; simp only [Subgroup.coe_mul, coe_wreathCocycle, c, map_mul, hκ]; group
  · simp only [MulEquiv.refl_apply, Equiv.coe_fn_mk, WreathProductSet.smul_snd, map_mul, hκ]

/-- Restriction of `wreathProductSetPermIso` to an $N$-equivariant permutation isomorphism (with
`MulEquiv.refl N` on `N`) between any two wreath presentations of $(N, \Delta)$. -/
def wreathProductSetSubgroupPermIso {K₁ K₂ : Type*} [Group K₁] [Group K₂]
    (ψ₁ : G →* K₁) (hker₁ : ψ₁.ker = N) {t₁ : K₁ → G} (ht₁ : ∀ u : K₁, ψ₁ (t₁ u) = u)
    (ψ₂ : G →* K₂) (hker₂ : ψ₂.ker = N) {t₂ : K₂ → G} (ht₂ : ∀ v : K₂, ψ₂ (t₂ v) = v)
    (Δ : Type*) [MulAction N Δ] :
    PermIso N (WreathProductSet ψ₁ hker₁ ht₁ Δ) N (WreathProductSet ψ₂ hker₂ ht₂ Δ) :=
  ⟨MulEquiv.refl N, (wreathProductSetPermIso ψ₁ hker₁ ht₁ ψ₂ hker₂ ht₂ Δ).equiv,
    fun n p ↦ (wreathProductSetPermIso ψ₁ hker₁ ht₁ ψ₂ hker₂ ht₂ Δ).map_smul (n : G) p⟩

/-! ### Fiber structure and fiber permutation isomorphism -/

/-- Coset fiber $\Delta_u = \{ (\delta, k) \in \Omega \mid k = u \}$ of
`WreathProductSet ψ hker ht Δ` over `u : K`. -/
abbrev WreathFiber (ψ : G →* K) (hker : ψ.ker = N) {t : K → G} (ht : ∀ u : K, ψ (t u) = u)
    (Δ : Type*) (u : K) : Type _ :=
  { p : WreathProductSet ψ hker ht Δ // p.snd = u }

/-- Natural `N`-action on the invariant fiber `WreathFiber ψ hker ht Δ u`. -/
instance {ψ : G →* K} {hker : ψ.ker = N} {t : K → G} {ht : ∀ u : K, ψ (t u) = u} {Δ : Type*}
    [MulAction N Δ] {u : K} : MulAction N (WreathFiber ψ hker ht Δ u) where
  smul n q := ⟨n • q.1, by rw [WreathProductSet.subgroup_smul_snd, q.2]⟩
  one_smul q := Subtype.ext (one_smul N q.1)
  mul_smul n₁ n₂ q := Subtype.ext (mul_smul n₁ n₂ q.1)

@[simp, grind =] theorem WreathFiber.coe_smul {ψ : G →* K} {hker : ψ.ker = N} {t : K → G}
    {ht : ∀ u : K, ψ (t u) = u} {Δ : Type*} [MulAction N Δ] {u : K} (n : N)
    (q : WreathFiber ψ hker ht Δ u) :
    ((n • q : WreathFiber ψ hker ht Δ u) : WreathProductSet ψ hker ht Δ) = n • (q : _) := by rfl

instance {ψ : G →* K} {hker : ψ.ker = N} {t : K → G} {ht : ∀ u : K, ψ (t u) = u} {Δ : Type*}
    [MulAction N Δ] [FaithfulSMul N Δ] {u : K} :
    FaithfulSMul N (WreathFiber ψ hker ht Δ u) where
  eq_of_smul_eq_smul {n₁ n₂} h := by
    have hm : wreathCocycle ψ hker ht (n₁ : G) u = wreathCocycle ψ hker ht (n₂ : G) u :=
      eq_of_smul_eq_smul (α := Δ) fun δ ↦ by
        simpa using congrArg (fun q : WreathFiber ψ hker ht Δ u ↦ q.1.fst) (h ⟨⟨δ, u⟩, rfl⟩)
    have hc := congrArg Subtype.val hm
    rw [coe_wreathCocycle_of_mem ψ hker ht n₁.2 u, coe_wreathCocycle_of_mem ψ hker ht n₂.2 u] at hc
    exact Subtype.ext (mul_left_cancel (mul_right_cancel hc))

/-- Group automorphism `N ≃* N` given by conjugation `n ↦ (t u)⁻¹ * n * t u` on the normal
subgroup `N = ψ.ker`. -/
def fiberConjMulEquiv (ψ : G →* K) (hker : ψ.ker = N) {t : K → G} (ht : ∀ u : K, ψ (t u) = u)
    (u : K) : N ≃* N := by
  have hconj_mem : ∀ m : N, t u * (m : G) * (t u)⁻¹ ∈ N := fun m ↦ by
    have hm : ψ (m : G) = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact m.2)
    exact hker ▸ MonoidHom.mem_ker.mpr (by simp [ht, hm])
  exact ⟨⟨fun n ↦ wreathCocycle ψ hker ht (n : G) u, fun m ↦ ⟨t u * (m : G) * (t u)⁻¹, hconj_mem m⟩,
      fun n ↦ by ext; dsimp only; rw [coe_wreathCocycle_of_mem ψ hker ht n.2 u]; group,
      fun m ↦ by ext; dsimp only; rw [coe_wreathCocycle_of_mem ψ hker ht (hconj_mem m) u]; group⟩,
    fun n₁ n₂ ↦ by
      ext; dsimp only [Subgroup.coe_mul]
      rw [coe_wreathCocycle_of_mem ψ hker ht (N.mul_mem n₁.2 n₂.2) u,
        coe_wreathCocycle_of_mem ψ hker ht n₁.2 u, coe_wreathCocycle_of_mem ψ hker ht n₂.2 u]
      group⟩

@[simp, grind =] theorem coe_fiberConjMulEquiv (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (u : K) (n : N) :
    (fiberConjMulEquiv ψ hker ht u n : G) = (t u)⁻¹ * (n : G) * t u :=
  coe_wreathCocycle_of_mem ψ hker ht n.2 u

@[simp, grind =] theorem coe_fiberConjMulEquiv_symm (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (u : K) (m : N) :
    ((fiberConjMulEquiv ψ hker ht u).symm m : G) = t u * (m : G) * (t u)⁻¹ := by rfl

/-- Fiber permutation isomorphism `(N, WreathFiber ψ hker ht Δ u) → (N, Δ)` intertwining the
projection `⟨⟨δ, u⟩, _⟩ ↦ δ` with the conjugation automorphism `fiberConjMulEquiv ψ hker ht u`. -/
def fiberPermIso (ψ : G →* K) (hker : ψ.ker = N) {t : K → G} (ht : ∀ u : K, ψ (t u) = u)
    (Δ : Type*) [MulAction N Δ] (u : K) : PermIso N (WreathFiber ψ hker ht Δ u) N Δ :=
  ⟨fiberConjMulEquiv ψ hker ht u,
    ⟨fun q ↦ q.1.fst, fun δ ↦ ⟨⟨δ, u⟩, rfl⟩, fun ⟨⟨_, _⟩, hsnd⟩ ↦ by subst hsnd; rfl, fun _ ↦ rfl⟩,
    fun n q ↦ by
      simp only [Equiv.coe_fn_mk, WreathFiber.coe_smul, WreathProductSet.subgroup_smul_fst, q.2]
      rfl⟩

@[simp, grind =] theorem fiberPermIso_mulEquiv (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) (Δ : Type*) [MulAction N Δ] (u : K) :
    (fiberPermIso ψ hker ht Δ u).mulEquiv = fiberConjMulEquiv ψ hker ht u := by rfl

@[simp, grind =] theorem fiberPermIso_equiv_apply (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} [MulAction N Δ] {u : K}
    (q : WreathFiber ψ hker ht Δ u) : (fiberPermIso ψ hker ht Δ u).equiv q = q.1.fst := by rfl

@[simp, grind =] theorem fiberPermIso_equiv_symm_apply (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} [MulAction N Δ] (u : K) (δ : Δ) :
    (fiberPermIso ψ hker ht Δ u).equiv.symm δ = ⟨⟨δ, u⟩, rfl⟩ := by rfl

/-- Any permutation in `twoClosure G (WreathProductSet ψ hker ht Δ)` that fixes the coset
coordinate of a single point automatically belongs to
`twoClosure N (WreathProductSet ψ hker ht Δ)`. -/
theorem mem_twoClosure_subgroup_of_snd_eq (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} [MulAction N Δ]
    {τ : Equiv.Perm (WreathProductSet ψ hker ht Δ)}
    (hτ : τ ∈ twoClosure G (WreathProductSet ψ hker ht Δ))
    {p₀ : WreathProductSet ψ hker ht Δ} (hp₀ : (τ p₀).snd = p₀.snd) :
    τ ∈ twoClosure N (WreathProductSet ψ hker ht Δ) := by
  rw [mem_twoClosure_iff] at hτ ⊢
  have hsnd : ∀ q : WreathProductSet ψ hker ht Δ, (τ q).snd = q.snd := fun q ↦ by
    obtain ⟨g, hg₀, hgq⟩ := hτ p₀ q
    have hψg : ψ g = 1 := mul_right_cancel
      (((congrArg WreathProductSet.snd hg₀).symm.trans hp₀).trans (one_mul p₀.snd).symm)
    exact (congrArg WreathProductSet.snd hgq).trans (by change ψ g * q.snd = _; rw [hψg, one_mul])
  intro q₁ q₂; obtain ⟨g, h₁, h₂⟩ := hτ q₁ q₂
  have h₁' : ψ g * q₁.snd = 1 * q₁.snd :=
    ((congrArg WreathProductSet.snd h₁).symm.trans (hsnd q₁)).trans (one_mul q₁.snd).symm
  exact ⟨⟨g, hker ▸ MonoidHom.mem_ker.mpr (mul_right_cancel h₁')⟩, h₁, h₂⟩

end UniversalEmbedding

/-! ### Finite nontrivial counterexample to unguarded fiberwise $2$-closure descent -/

section Counterexample

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  interval_cases h : a.val
  · left; exact ZMod.val_injective 2 (h.trans ZMod.val_zero.symm)
  · right; exact ZMod.val_injective 2 h

/-- Elementary abelian $2$-group $C_2^3$ of order $8$, serving as the normal subgroup carrier in
the order-$16$ counterexample to unguarded fiberwise $2$-closure descent. -/
abbrev CounterexampleBase : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-- Involutive outer automorphism of `CounterexampleBase` swapping the second and third `ZMod 2`
coordinates `(a, b, c) ↦ (a, c, b)`. -/
def counterexampleSwapAut : MulAut CounterexampleBase where
  toFun x := let p := Multiplicative.toAdd x; Multiplicative.ofAdd (p.1, p.2.2, p.2.1)
  invFun x := let p := Multiplicative.toAdd x; Multiplicative.ofAdd (p.1, p.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
private theorem toAdd_counterexampleSwapAut (x : CounterexampleBase) :
    Multiplicative.toAdd (counterexampleSwapAut x) =
      ((Multiplicative.toAdd x).1, (Multiplicative.toAdd x).2.2, (Multiplicative.toAdd x).2.1) :=
  rfl

private theorem counterexampleSwapAut_sq :
    counterexampleSwapAut * counterexampleSwapAut = 1 := by ext x <;> rfl

/-- Homomorphism `Multiplicative (ZMod 2) →* MulAut CounterexampleBase` sending the generator to
`counterexampleSwapAut`. -/
def counterexampleTwist : Multiplicative (ZMod 2) →* MulAut CounterexampleBase where
  toFun u := if Multiplicative.toAdd u = 0 then 1 else counterexampleSwapAut
  map_one' := rfl
  map_mul' u v := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective v
    simp only [← ofAdd_add, toAdd_ofAdd]
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact (mul_one 1).symm
    · exact (one_mul counterexampleSwapAut).symm
    · exact (mul_one counterexampleSwapAut).symm
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rw [ite_eq_left_iff.mpr fun h ↦ (h h11).elim, ite_eq_right_iff.mpr fun h ↦ (h10 h).elim,
        counterexampleSwapAut_sq]

/-- Finite nontrivial group $C_2^3 \rtimes C_2$ of order $16$ witnessing failure of unguarded
fiberwise $2$-closure descent when $G \neq N C_G(N)$. -/
abbrev CounterexampleGroup : Type :=
  CounterexampleBase ⋊[counterexampleTwist] Multiplicative (ZMod 2)

instance : Finite CounterexampleGroup := Finite.of_equiv _ SemidirectProduct.equivProd.symm

instance : Nontrivial CounterexampleGroup :=
  ⟨⟨1, SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2)), fun h ↦
    zero_ne_one (congrArg (fun g : CounterexampleGroup ↦ Multiplicative.toAdd g.right) h)⟩⟩

/-- Cardinality of `CounterexampleGroup` is $16$. -/
theorem counterexampleGroup_card : Nat.card CounterexampleGroup = 16 := by
  rw [SemidirectProduct.card]; simp

/-- Normal subgroup $N \cong C_2^3$ of order $8$ inside `CounterexampleGroup`, defined as the range
of `SemidirectProduct.inl`. -/
def counterexampleNormal : Subgroup CounterexampleGroup := SemidirectProduct.inl.range

theorem counterexample_ker_rightHom :
    (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2)).ker =
      counterexampleNormal :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

instance : counterexampleNormal.Normal :=
  counterexample_ker_rightHom ▸ SemidirectProduct.rightHom.normal_ker

instance : Nontrivial counterexampleNormal :=
  ⟨⟨1, ⟨SemidirectProduct.inl (Multiplicative.ofAdd (1, 0, 0)), ⟨_, rfl⟩⟩, fun h ↦
    zero_ne_one (congrArg (fun x : counterexampleNormal ↦ (Multiplicative.toAdd x.1.left).1) h)⟩⟩

private theorem counterexampleNormal_right_eq_one (n : counterexampleNormal) : n.1.right = 1 :=
  MonoidHom.mem_ker.mp (by rw [counterexample_ker_rightHom]; exact n.2)

/-- Explicit group isomorphism `counterexampleNormal ≃* CounterexampleBase`. -/
def counterexampleNormalMulEquiv : counterexampleNormal ≃* CounterexampleBase where
  toFun n := n.1.left
  invFun b := ⟨SemidirectProduct.inl b, ⟨b, rfl⟩⟩
  left_inv n := Subtype.ext (SemidirectProduct.ext rfl (counterexampleNormal_right_eq_one n).symm)
  right_inv _ := rfl
  map_mul' n₁ n₂ := by
    change n₁.1.left * counterexampleTwist n₁.1.right n₂.1.left = n₁.1.left * n₂.1.left
    rw [counterexampleNormal_right_eq_one n₁, map_one, MulAut.one_apply]

/-- Cardinality of `counterexampleNormal` is $8$. -/
theorem counterexampleNormal_card : Nat.card counterexampleNormal = 8 := by
  rw [Nat.card_congr counterexampleNormalMulEquiv.toEquiv]; simp

/-- In `CounterexampleGroup`, `counterexampleNormal` is self-centralizing:
$C_G(N) = N$. -/
theorem centralizer_counterexampleNormal_eq :
    Subgroup.centralizer (counterexampleNormal : Set CounterexampleGroup) =
      counterexampleNormal := by
  apply le_antisymm
  · intro g hg
    rw [← counterexample_ker_rightHom, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]
    obtain ⟨u, hu⟩ := Multiplicative.ofAdd.surjective g.right
    rcases zmod2_eq_zero_or_one u with rfl | rfl
    · exact hu.symm
    · exfalso
      let b₀ : CounterexampleBase := Multiplicative.ofAdd (0, 1, 0)
      have hc := Subgroup.mem_centralizer_iff.mp hg (SemidirectProduct.inl b₀) ⟨b₀, rfl⟩
      have hleft := congrArg SemidirectProduct.left hc
      change b₀ * counterexampleTwist 1 g.left = g.left * counterexampleTwist g.right b₀ at hleft
      rw [map_one, MulAut.one_apply, ← hu, mul_comm b₀ g.left] at hleft
      have hb := mul_left_cancel hleft
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have h2 := congrArg (fun x : CounterexampleBase ↦ (Multiplicative.toAdd x).2.1) hb
      simp [b₀, counterexampleTwist, h10] at h2
  · rintro _ ⟨a, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]

/-- Eight-element faithful `counterexampleNormal`-set decomposing into three orbits of sizes
$4$, $2$, and $2$, canonically equivalent to `(ZMod 2 × ZMod 2) ⊕ ZMod 2 ⊕ ZMod 2`. -/
inductive CounterexampleDelta : Type
  | first : ZMod 2 → ZMod 2 → CounterexampleDelta
  | second : ZMod 2 → CounterexampleDelta
  | third : ZMod 2 → CounterexampleDelta
  deriving DecidableEq

/-- Canonical bijection `CounterexampleDelta ≃ (ZMod 2 × ZMod 2) ⊕ ZMod 2 ⊕ ZMod 2`. -/
def CounterexampleDelta.equivSum :
    CounterexampleDelta ≃ (ZMod 2 × ZMod 2) ⊕ ZMod 2 ⊕ ZMod 2 where
  toFun | .first x y => Sum.inl (x, y) | .second z => Sum.inr (Sum.inl z)
        | .third w => Sum.inr (Sum.inr w)
  invFun | Sum.inl (x, y) => .first x y | Sum.inr (Sum.inl z) => .second z
         | Sum.inr (Sum.inr w) => .third w
  left_inv δ := by cases δ <;> rfl
  right_inv s := by rcases s with ⟨x, y⟩ | z | w <;> rfl

instance : Finite CounterexampleDelta := Finite.of_equiv _ CounterexampleDelta.equivSum.symm
instance : Nonempty CounterexampleDelta := ⟨.first 0 0⟩

/-- Cardinality of `CounterexampleDelta` is $8$. -/
theorem counterexampleDelta_card : Nat.card CounterexampleDelta = 8 := by
  rw [Nat.card_congr CounterexampleDelta.equivSum]; simp

instance : MulAction counterexampleNormal CounterexampleDelta where
  smul n δ :=
    let p := Multiplicative.toAdd n.1.left
    match δ with
    | .first x y => .first (x + p.1) (y + p.2.1)
    | .second z => .second (z + p.2.2)
    | .third w => .third (w + p.1 + p.2.2)
  one_smul δ := by cases δ <;> dsimp only [HSMul.hSMul, SMul.smul] <;> simp
  mul_smul n₁ n₂ δ := by
    have hm : (n₁ * n₂).1.left = n₁.1.left * n₂.1.left :=
      counterexampleNormalMulEquiv.map_mul n₁ n₂
    cases δ <;> dsimp only [HSMul.hSMul, SMul.smul] <;> rw [hm]
    · simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, CounterexampleDelta.first.injEq]
      constructor <;> ring
    · simp only [toAdd_mul, Prod.snd_add, CounterexampleDelta.second.injEq]; ring
    · simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, CounterexampleDelta.third.injEq]; ring

@[simp] private theorem counterexampleDelta_smul_first (n : counterexampleNormal) (x y : ZMod 2) :
    n • CounterexampleDelta.first x y = CounterexampleDelta.first
      (x + (Multiplicative.toAdd n.1.left).1) (y + (Multiplicative.toAdd n.1.left).2.1) := by rfl

@[simp] private theorem counterexampleDelta_smul_second (n : counterexampleNormal) (z : ZMod 2) :
    n • CounterexampleDelta.second z =
      CounterexampleDelta.second (z + (Multiplicative.toAdd n.1.left).2.2) := by rfl

@[simp] private theorem counterexampleDelta_smul_third (n : counterexampleNormal) (w : ZMod 2) :
    n • CounterexampleDelta.third w = CounterexampleDelta.third
      (w + (Multiplicative.toAdd n.1.left).1 + (Multiplicative.toAdd n.1.left).2.2) := by rfl

instance : FaithfulSMul counterexampleNormal CounterexampleDelta where
  eq_of_smul_eq_smul {n₁ n₂} h := by
    apply counterexampleNormalMulEquiv.injective; apply Multiplicative.toAdd.injective
    have h₁ := h (.first 0 0); have h₂ := h (.second 0)
    simp only [counterexampleDelta_smul_first, counterexampleDelta_smul_second, zero_add,
      CounterexampleDelta.first.injEq, CounterexampleDelta.second.injEq] at h₁ h₂
    ext
    · exact h₁.1
    · exact h₁.2
    · exact h₂

private def counterexampleDeltaWitnessPerm : Equiv.Perm CounterexampleDelta where
  toFun | .first x y => .first x y | .second z => .second (z + 1) | .third w => .third w
  invFun | .first x y => .first x y | .second z => .second (z + 1) | .third w => .third w
  left_inv
    | .first _ _ | .third _ => rfl
    | .second z => congrArg CounterexampleDelta.second (by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [add_assoc, h11, add_zero])
  right_inv
    | .first _ _ | .third _ => rfl
    | .second z => congrArg CounterexampleDelta.second (by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [add_assoc, h11, add_zero])

private def mkNormal (a b c : ZMod 2) : counterexampleNormal :=
  ⟨SemidirectProduct.inl (Multiplicative.ofAdd (a, b, c)), ⟨_, rfl⟩⟩

@[simp] private theorem mkNormal_toAdd (a b c : ZMod 2) :
    Multiplicative.toAdd (mkNormal a b c).1.left = (a, b, c) := by rfl

/-- On `CounterexampleDelta`, the $2$-closure of `counterexampleNormal` strictly contains its
permutation image. -/
theorem twoClosure_counterexampleNormal_delta_ne_range :
    twoClosure counterexampleNormal CounterexampleDelta ≠
      (MulAction.toPermHom counterexampleNormal CounterexampleDelta).range := by
  intro heq
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hmem : counterexampleDeltaWitnessPerm ∈
      twoClosure counterexampleNormal CounterexampleDelta := by
    rw [mem_twoClosure_iff]; intro α β; cases α <;> cases β
    · exact ⟨mkNormal 0 0 0, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 0 0 1, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 0 0 0, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 0 0 1, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 0 0 1, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 1 0 1, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm, add_assoc, h11]⟩
    · exact ⟨mkNormal 0 0 0, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 1 0 1, by simp [counterexampleDeltaWitnessPerm, add_assoc, h11],
        by simp [counterexampleDeltaWitnessPerm]⟩
    · exact ⟨mkNormal 0 0 0, by simp [counterexampleDeltaWitnessPerm],
        by simp [counterexampleDeltaWitnessPerm]⟩
  rw [heq] at hmem; obtain ⟨n, hn⟩ := hmem
  have hxy := DFunLike.congr_fun hn (.first 0 0)
  have hz := DFunLike.congr_fun hn (.second 0)
  have hw := DFunLike.congr_fun hn (.third 0)
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, counterexampleDelta_smul_first,
    counterexampleDelta_smul_second, counterexampleDelta_smul_third,
    counterexampleDeltaWitnessPerm, Equiv.coe_fn_mk, zero_add, CounterexampleDelta.first.injEq,
    CounterexampleDelta.second.injEq, CounterexampleDelta.third.injEq] at hxy hz hw
  rw [hxy.1, hz, zero_add] at hw; exact one_ne_zero hw

private abbrev CounterexampleSemidirectOmega : Type :=
  WreathProductSet
    (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
    counterexample_ker_rightHom SemidirectProduct.rightHom_inr CounterexampleDelta

private theorem counterexampleCocycle_normal_left (n : counterexampleNormal)
    (u : Multiplicative (ZMod 2)) :
    (wreathCocycle
      (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
      counterexample_ker_rightHom SemidirectProduct.rightHom_inr (n : CounterexampleGroup) u).1.left
      = if Multiplicative.toAdd u = 0 then n.1.left else counterexampleSwapAut n.1.left := by
  have hn : (n : CounterexampleGroup) = SemidirectProduct.inl n.1.left :=
    SemidirectProduct.ext rfl (counterexampleNormal_right_eq_one n)
  have hc := coe_wreathCocycle_of_mem
    (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
    counterexample_ker_rightHom SemidirectProduct.rightHom_inr n.2 u
  rw [hn, ← map_inv, ← SemidirectProduct.inl_aut_inv] at hc
  have hleft := congrArg SemidirectProduct.left hc
  simp only [SemidirectProduct.left_inl] at hleft
  rw [hn, hleft]
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective u
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

private theorem twoClosure_counterexampleNormal_semidirectOmega_eq_range :
    twoClosure counterexampleNormal CounterexampleSemidirectOmega =
      (MulAction.toPermHom counterexampleNormal CounterexampleSemidirectOmega).range := by
  apply le_antisymm _ (range_toPermHom_le_twoClosure _ _)
  intro τ hτ; rw [mem_twoClosure_iff] at hτ
  let u₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 0
  let u₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let p₀ : CounterexampleSemidirectOmega := ⟨.first 0 0, u₀⟩
  let p₁ : CounterexampleSemidirectOmega := ⟨.first 0 0, u₁⟩
  obtain ⟨n₀, hp₀, hp₁⟩ := hτ p₀ p₁
  refine ⟨n₀, Equiv.ext fun q ↦ ?_⟩; change n₀ • q = τ q; symm
  have hcoc₀ (m : counterexampleNormal) :
      (wreathCocycle (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
        counterexample_ker_rightHom SemidirectProduct.rightHom_inr
        (m : CounterexampleGroup) u₀).1.left = m.1.left := by
    rw [counterexampleCocycle_normal_left]; rfl
  have hcoc₁ (m : counterexampleNormal) :
      (wreathCocycle (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
        counterexample_ker_rightHom SemidirectProduct.rightHom_inr
        (m : CounterexampleGroup) u₁).1.left = counterexampleSwapAut m.1.left := by
    rw [counterexampleCocycle_normal_left]
    have h10 : Multiplicative.toAdd u₁ ≠ 0 := by decide
    simp [h10]
  have hab_of_p₀ {m : counterexampleNormal} (hm : τ p₀ = m • p₀) :
      (Multiplicative.toAdd m.1.left).1 = (Multiplicative.toAdd n₀.1.left).1 ∧
        (Multiplicative.toAdd m.1.left).2.1 = (Multiplicative.toAdd n₀.1.left).2.1 := by
    have heq : (m • p₀).fst = (n₀ • p₀).fst := congrArg WreathProductSet.fst (hm.symm.trans hp₀)
    simpa only [p₀, WreathProductSet.subgroup_smul_fst, counterexampleDelta_smul_first, hcoc₀,
      zero_add, CounterexampleDelta.first.injEq] using heq
  have hac_of_p₁ {m : counterexampleNormal} (hm : τ p₁ = m • p₁) :
      (Multiplicative.toAdd m.1.left).1 = (Multiplicative.toAdd n₀.1.left).1 ∧
        (Multiplicative.toAdd m.1.left).2.2 = (Multiplicative.toAdd n₀.1.left).2.2 := by
    have heq : (m • p₁).fst = (n₀ • p₁).fst := congrArg WreathProductSet.fst (hm.symm.trans hp₁)
    simpa only [p₁, WreathProductSet.subgroup_smul_fst, counterexampleDelta_smul_first, hcoc₁,
      toAdd_counterexampleSwapAut, zero_add, CounterexampleDelta.first.injEq] using heq
  rcases q with ⟨δ, u⟩; obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective u
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · change τ ⟨δ, u₀⟩ = n₀ • ⟨δ, u₀⟩
    cases δ with
    | first x y =>
      obtain ⟨m, hm₀, hmq⟩ := hτ p₀ ⟨.first x y, u₀⟩; obtain ⟨ha, hb⟩ := hab_of_p₀ hm₀
      rw [hmq]; ext <;> simp only [WreathProductSet.subgroup_smul_fst,
        WreathProductSet.subgroup_smul_snd, counterexampleDelta_smul_first, hcoc₀, ha, hb]
    | second z =>
      obtain ⟨m, hm₁, hmq⟩ := hτ p₁ ⟨.second z, u₀⟩; obtain ⟨_, hc⟩ := hac_of_p₁ hm₁
      rw [hmq]; ext <;> simp only [WreathProductSet.subgroup_smul_fst,
        WreathProductSet.subgroup_smul_snd, counterexampleDelta_smul_second, hcoc₀, hc]
    | third w =>
      obtain ⟨m, hm₁, hmq⟩ := hτ p₁ ⟨.third w, u₀⟩; obtain ⟨ha, hc⟩ := hac_of_p₁ hm₁
      rw [hmq]; ext <;> simp only [WreathProductSet.subgroup_smul_fst,
        WreathProductSet.subgroup_smul_snd, counterexampleDelta_smul_third, hcoc₀, ha, hc]
  · change τ ⟨δ, u₁⟩ = n₀ • ⟨δ, u₁⟩
    cases δ with
    | first x y =>
      obtain ⟨m, hm₁, hmq⟩ := hτ p₁ ⟨.first x y, u₁⟩; obtain ⟨ha, hc⟩ := hac_of_p₁ hm₁
      rw [hmq]; ext <;> simp only [WreathProductSet.subgroup_smul_fst,
        WreathProductSet.subgroup_smul_snd, counterexampleDelta_smul_first, hcoc₁,
        toAdd_counterexampleSwapAut, ha, hc]
    | second z =>
      obtain ⟨m, hm₀, hmq⟩ := hτ p₀ ⟨.second z, u₁⟩; obtain ⟨_, hb⟩ := hab_of_p₀ hm₀
      rw [hmq]; ext <;> simp only [WreathProductSet.subgroup_smul_fst,
        WreathProductSet.subgroup_smul_snd, counterexampleDelta_smul_second, hcoc₁,
        toAdd_counterexampleSwapAut, hb]
    | third w =>
      obtain ⟨m, hm₀, hmq⟩ := hτ p₀ ⟨.third w, u₁⟩; obtain ⟨ha, hb⟩ := hab_of_p₀ hm₀
      rw [hmq]; ext <;> simp only [WreathProductSet.subgroup_smul_fst,
        WreathProductSet.subgroup_smul_snd, counterexampleDelta_smul_third, hcoc₁,
        toAdd_counterexampleSwapAut, ha, hb]

private theorem twoClosure_counterexampleGroup_semidirectOmega_eq_range :
    twoClosure CounterexampleGroup CounterexampleSemidirectOmega =
      (MulAction.toPermHom CounterexampleGroup CounterexampleSemidirectOmega).range := by
  apply le_antisymm _ (range_toPermHom_le_twoClosure _ _)
  intro τ hτ
  let p₀ : CounterexampleSemidirectOmega := ⟨.first 0 0, 1⟩
  let g₀ : CounterexampleGroup := SemidirectProduct.inr (τ p₀).snd⁻¹
  let τ' : Equiv.Perm CounterexampleSemidirectOmega := MulAction.toPerm g₀ * τ
  have hτ' : τ' ∈ twoClosure CounterexampleGroup CounterexampleSemidirectOmega :=
    (twoClosure CounterexampleGroup CounterexampleSemidirectOmega).mul_mem
      (range_toPermHom_le_twoClosure _ _ ⟨g₀, rfl⟩) hτ
  have hp₀' : (τ' p₀).snd = p₀.snd := by change (g₀ • τ p₀).snd = 1; simp [g₀]
  have hτ'N : τ' ∈ twoClosure counterexampleNormal CounterexampleSemidirectOmega :=
    mem_twoClosure_subgroup_of_snd_eq SemidirectProduct.rightHom counterexample_ker_rightHom
      SemidirectProduct.rightHom_inr hτ' hp₀'
  rw [twoClosure_counterexampleNormal_semidirectOmega_eq_range] at hτ'N
  obtain ⟨n, hn⟩ := hτ'N
  refine ⟨g₀⁻¹ * (n : CounterexampleGroup), ?_⟩
  calc
    MulAction.toPermHom CounterexampleGroup CounterexampleSemidirectOmega
        (g₀⁻¹ * (n : CounterexampleGroup))
      = (MulAction.toPerm g₀)⁻¹ * MulAction.toPerm (n : CounterexampleGroup) := by
          rw [map_mul, map_inv]; rfl
    _ = (MulAction.toPerm g₀)⁻¹ * τ' := congrArg ((MulAction.toPerm g₀)⁻¹ * ·) hn
    _ = τ := inv_mul_cancel_left _ _

/-- For any quotient presentation and section `(ψ, t)` of `CounterexampleGroup` with kernel
`counterexampleNormal`, the $2$-closure of `counterexampleNormal` on
`WreathProductSet ψ hker ht CounterexampleDelta` equals its permutation image. -/
theorem twoClosure_counterexampleNormal_wreathProductSet_eq_range {K : Type*} [Group K]
    (ψ : CounterexampleGroup →* K) (hker : ψ.ker = counterexampleNormal)
    {t : K → CounterexampleGroup} (ht : ∀ u : K, ψ (t u) = u) :
    twoClosure counterexampleNormal (WreathProductSet ψ hker ht CounterexampleDelta) =
      (MulAction.toPermHom counterexampleNormal
        (WreathProductSet ψ hker ht CounterexampleDelta)).range := by
  let φ := wreathProductSetSubgroupPermIso
    (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
    counterexample_ker_rightHom SemidirectProduct.rightHom_inr ψ hker ht CounterexampleDelta
  rw [← φ.map_twoClosure, twoClosure_counterexampleNormal_semidirectOmega_eq_range,
    φ.map_range_toPermHom]

/-- For any quotient presentation and section `(ψ, t)` of `CounterexampleGroup` with kernel
`counterexampleNormal`, the $2$-closure of `CounterexampleGroup` on
`WreathProductSet ψ hker ht CounterexampleDelta` equals its permutation image. -/
theorem twoClosure_counterexampleGroup_wreathProductSet_eq_range {K : Type*} [Group K]
    (ψ : CounterexampleGroup →* K) (hker : ψ.ker = counterexampleNormal)
    {t : K → CounterexampleGroup} (ht : ∀ u : K, ψ (t u) = u) :
    twoClosure CounterexampleGroup (WreathProductSet ψ hker ht CounterexampleDelta) =
      (MulAction.toPermHom CounterexampleGroup
        (WreathProductSet ψ hker ht CounterexampleDelta)).range := by
  let φ := wreathProductSetPermIso
    (SemidirectProduct.rightHom : CounterexampleGroup →* Multiplicative (ZMod 2))
    counterexample_ker_rightHom SemidirectProduct.rightHom_inr ψ hker ht CounterexampleDelta
  rw [← φ.map_twoClosure, twoClosure_counterexampleGroup_semidirectOmega_eq_range,
    φ.map_range_toPermHom]

/-- On `QuotientWreathSet counterexampleNormal CounterexampleDelta`, both `CounterexampleGroup` and
`counterexampleNormal` are $2$-closed while `counterexampleNormal` is not $2$-closed on
`CounterexampleDelta`. -/
theorem counterexample_theoremA_unguarded :
    let Ω := QuotientWreathSet counterexampleNormal CounterexampleDelta
    twoClosure CounterexampleGroup Ω = (MulAction.toPermHom CounterexampleGroup Ω).range ∧
      twoClosure counterexampleNormal Ω = (MulAction.toPermHom counterexampleNormal Ω).range ∧
      twoClosure counterexampleNormal CounterexampleDelta ≠
        (MulAction.toPermHom counterexampleNormal CounterexampleDelta).range :=
  ⟨twoClosure_counterexampleGroup_wreathProductSet_eq_range _ _ _,
    twoClosure_counterexampleNormal_wreathProductSet_eq_range _ _ _,
    twoClosure_counterexampleNormal_delta_ne_range⟩

/-- Existential witness that unguarded fiberwise $2$-closure descent fails on genuine finite
nontrivial groups and nonempty finite faithful actions. -/
theorem exists_counterexample_theoremA_unguarded :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (_ : Nontrivial G)
      (N : Subgroup G) (_ : N.Normal) (_ : Nontrivial N)
      (Δ : Type) (_ : Finite Δ) (_ : Nonempty Δ) (_ : MulAction N Δ) (_ : FaithfulSMul N Δ),
      twoClosure G (QuotientWreathSet N Δ) =
          (MulAction.toPermHom G (QuotientWreathSet N Δ)).range ∧
        twoClosure N (QuotientWreathSet N Δ) =
          (MulAction.toPermHom N (QuotientWreathSet N Δ)).range ∧
        twoClosure N Δ ≠ (MulAction.toPermHom N Δ).range :=
  ⟨CounterexampleGroup, inferInstance, inferInstance, inferInstance, counterexampleNormal,
    inferInstance, inferInstance, CounterexampleDelta, inferInstance, inferInstance, inferInstance,
    inferInstance, counterexample_theoremA_unguarded⟩

end Counterexample

/-! ### Repaired fiberwise $2$-closure descent under $G = N C_G(N)$ -/

section RepairedTheoremA

private def mulCentralizerSubgroup {G : Type*} [Group G] (N : Subgroup G) : Subgroup G where
  carrier := { g : G | ∃ n ∈ N, ∃ c ∈ Subgroup.centralizer (N : Set G), g = n * c }
  one_mem' := ⟨1, N.one_mem, 1, (Subgroup.centralizer (N : Set G)).one_mem, (mul_one 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨n₁, hn₁, c₁, hc₁, rfl⟩ ⟨n₂, hn₂, c₂, hc₂, rfl⟩
    have hcomm : n₂ * c₁ = c₁ * n₂ := Subgroup.mem_centralizer_iff.mp hc₁ n₂ hn₂
    refine ⟨n₁ * n₂, N.mul_mem hn₁ hn₂, c₁ * c₂,
      (Subgroup.centralizer (N : Set G)).mul_mem hc₁ hc₂, ?_⟩
    calc
      (n₁ * c₁) * (n₂ * c₂) = n₁ * (c₁ * n₂) * c₂ := by group
      _ = n₁ * (n₂ * c₁) * c₂ := by rw [hcomm]
      _ = (n₁ * n₂) * (c₁ * c₂) := by group
  inv_mem' := by
    rintro _ ⟨n, hn, c, hc, rfl⟩
    have hcomm : n⁻¹ * c⁻¹ = c⁻¹ * n⁻¹ :=
      Subgroup.mem_centralizer_iff.mp ((Subgroup.centralizer (N : Set G)).inv_mem hc) n⁻¹
        (N.inv_mem hn)
    exact ⟨n⁻¹, N.inv_mem hn, c⁻¹, (Subgroup.centralizer (N : Set G)).inv_mem hc,
      (mul_inv_rev n c).trans hcomm.symm⟩

/-- Equivalence between `N ⊔ Subgroup.centralizer (N : Set G) = ⊤` and the condition that every
element of `G` conjugates `N` via an inner automorphism of `N`. -/
theorem sup_centralizer_eq_top_iff {G : Type*} [Group G] (N : Subgroup G) :
    N ⊔ Subgroup.centralizer (N : Set G) = ⊤ ↔
      ∀ g : G, ∃ n ∈ N, ∀ m ∈ N, g * m * g⁻¹ = n * m * n⁻¹ := by
  constructor
  · intro hsup g
    have hle : N ⊔ Subgroup.centralizer (N : Set G) ≤ mulCentralizerSubgroup N :=
      sup_le (fun n hn ↦ ⟨n, hn, 1, (Subgroup.centralizer (N : Set G)).one_mem, (mul_one n).symm⟩)
        (fun c hc ↦ ⟨1, N.one_mem, c, hc, (one_mul c).symm⟩)
    obtain ⟨n, hn, c, hc, rfl⟩ := hle (hsup ▸ Subgroup.mem_top g)
    refine ⟨n, hn, fun m hm ↦ ?_⟩
    have hmc : m * c = c * m := Subgroup.mem_centralizer_iff.mp hc m hm
    calc
      (n * c) * m * (n * c)⁻¹ = n * (c * m) * c⁻¹ * n⁻¹ := by group
      _ = n * (m * c) * c⁻¹ * n⁻¹ := by rw [hmc]
      _ = n * m * n⁻¹ := by group
  · intro hinner
    rw [eq_top_iff]
    intro g _
    obtain ⟨n, hn, hconj⟩ := hinner g
    have hc : n⁻¹ * g ∈ Subgroup.centralizer (N : Set G) :=
      Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
        calc
          m * (n⁻¹ * g) = n⁻¹ * (n * m * n⁻¹) * g := by group
          _ = n⁻¹ * (g * m * g⁻¹) * g := by rw [hconj m hm]
          _ = (n⁻¹ * g) * m := by group
    have hdecomp : g = n * (n⁻¹ * g) := by group
    rw [hdecomp]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hc)

/-- Repaired fiberwise $2$-closure descent on `WreathProductSet`: if $G = N C_G(N)$ and the
$2$-closure of $N$ on `WreathProductSet ψ hker ht Δ` equals its permutation image, then the
$2$-closure of $N$ on $\Delta$ also equals its permutation image. -/
theorem twoClosure_eq_range_of_wreathProductSet {G : Type*} [Group G] {N : Subgroup G}
    {K : Type*} [Group K] (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} [MulAction N Δ]
    (hInner : N ⊔ Subgroup.centralizer (N : Set G) = ⊤)
    (hΩ : twoClosure N (WreathProductSet ψ hker ht Δ) =
      (MulAction.toPermHom N (WreathProductSet ψ hker ht Δ)).range) :
    twoClosure N Δ = (MulAction.toPermHom N Δ).range := by
  apply le_antisymm _ (range_toPermHom_le_twoClosure N Δ)
  intro x hx
  have hconj_all := (sup_centralizer_eq_top_iff N).mp hInner
  choose n_val hn_mem hconj using fun u : K ↦ hconj_all (t u)
  let ν : K → N := fun u ↦ ⟨n_val u, hn_mem u⟩
  have hcocycle (m : N) (u : K) :
      wreathCocycle ψ hker ht (m : G) u = (ν u)⁻¹ * m * ν u := by
    ext
    rw [coe_wreathCocycle_of_mem ψ hker ht m.2 u]
    have hm' : (ν u : G)⁻¹ * (m : G) * (ν u : G) ∈ N :=
      N.mul_mem (N.mul_mem (N.inv_mem (ν u).2) m.2) (ν u).2
    have hc := hconj u ((ν u : G)⁻¹ * (m : G) * (ν u : G)) hm'
    calc
      (t u)⁻¹ * (m : G) * t u
        = (t u)⁻¹ * (n_val u * ((ν u : G)⁻¹ * (m : G) * (ν u : G)) * (n_val u)⁻¹) * t u := by
            simp [ν]; group
      _ = (t u)⁻¹ * (t u * ((ν u : G)⁻¹ * (m : G) * (ν u : G)) * (t u)⁻¹) * t u := by rw [← hc]
      _ = (ν u : G)⁻¹ * (m : G) * (ν u : G) := by group
  let xTilde : Equiv.Perm (WreathProductSet ψ hker ht Δ) :=
    { toFun := fun p ↦ ⟨(ν p.snd)⁻¹ • x (ν p.snd • p.fst), p.snd⟩
      invFun := fun p ↦ ⟨(ν p.snd)⁻¹ • x⁻¹ (ν p.snd • p.fst), p.snd⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  have hxTilde : xTilde ∈ twoClosure N (WreathProductSet ψ hker ht Δ) := by
    rw [mem_twoClosure_iff] at hx ⊢
    intro p₁ p₂
    obtain ⟨m, hm₁, hm₂⟩ := hx (ν p₁.snd • p₁.fst) (ν p₂.snd • p₂.fst)
    refine ⟨m, ?_, ?_⟩
    · ext
      · simp only [xTilde, Equiv.coe_fn_mk, WreathProductSet.subgroup_smul_fst, hm₁, hcocycle,
          mul_smul]
      · simp [xTilde]
    · ext
      · simp only [xTilde, Equiv.coe_fn_mk, WreathProductSet.subgroup_smul_fst, hm₂, hcocycle,
          mul_smul]
      · simp [xTilde]
  rw [hΩ] at hxTilde
  obtain ⟨m₀, hm₀⟩ := hxTilde
  refine ⟨m₀, Equiv.ext fun δ ↦ ?_⟩
  have hδ := congrArg WreathProductSet.fst (DFunLike.congr_fun hm₀ ⟨(ν 1)⁻¹ • δ, 1⟩)
  simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply,
    WreathProductSet.subgroup_smul_fst, xTilde, Equiv.coe_fn_mk, hcocycle, smul_inv_smul] at hδ
  simpa [mul_smul] using congrArg (ν 1 • ·) hδ

/-- Equivalent inner-conjugation binder formulation of
`twoClosure_eq_range_of_wreathProductSet`. -/
theorem twoClosure_eq_range_of_wreathProductSet_of_inner {G : Type*} [Group G] {N : Subgroup G}
    {K : Type*} [Group K] (ψ : G →* K) (hker : ψ.ker = N) {t : K → G}
    (ht : ∀ u : K, ψ (t u) = u) {Δ : Type*} [MulAction N Δ]
    (hInner : ∀ g : G, ∃ n ∈ N, ∀ m ∈ N, g * m * g⁻¹ = n * m * n⁻¹)
    (hΩ : twoClosure N (WreathProductSet ψ hker ht Δ) =
      (MulAction.toPermHom N (WreathProductSet ψ hker ht Δ)).range) :
    twoClosure N Δ = (MulAction.toPermHom N Δ).range :=
  twoClosure_eq_range_of_wreathProductSet ψ hker ht ((sup_centralizer_eq_top_iff N).mpr hInner) hΩ

/-- Quotient-wreath specialization of `twoClosure_eq_range_of_wreathProductSet` on
`QuotientWreathSet N Δ`. -/
theorem twoClosure_eq_range_of_quotientWreathSet {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] {Δ : Type*} [MulAction N Δ]
    (hInner : N ⊔ Subgroup.centralizer (N : Set G) = ⊤)
    (hΩ : twoClosure N (QuotientWreathSet N Δ) =
      (MulAction.toPermHom N (QuotientWreathSet N Δ)).range) :
    twoClosure N Δ = (MulAction.toPermHom N Δ).range :=
  twoClosure_eq_range_of_wreathProductSet (QuotientGroup.mk' N) (QuotientGroup.ker_mk' N)
    (quotientWreathTransversal_spec N) hInner hΩ

end RepairedTheoremA

/-! ### Unconditional cyclicity of normal abelian subgroups of finite totally $2$-closed groups -/

section NormalAbelianCyclic

private structure CommView (A : Type*) where
  ofVal ::
  val : A

private instance {A : Type*} [Group A] [IsMulCommutative A] : CommGroup (CommView A) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := congrArg CommView.ofVal (mul_assoc x.val y.val z.val)
  one_mul x := congrArg CommView.ofVal (one_mul x.val)
  mul_one x := congrArg CommView.ofVal (mul_one x.val)
  inv_mul_cancel x := congrArg CommView.ofVal (inv_mul_cancel x.val)
  mul_comm x y := congrArg CommView.ofVal (‹IsMulCommutative A›.is_comm.comm x.val y.val)

private instance {A : Type*} [Finite A] : Finite (CommView A) :=
  Finite.of_equiv A ⟨CommView.ofVal, CommView.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def commViewMulEquiv (A : Type*) [Group A] [IsMulCommutative A] : A ≃* CommView A :=
  ⟨⟨CommView.ofVal, CommView.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private theorem isCyclic_of_prime_torsion_card_le {A : Type*} [CommGroup A] [Finite A]
    (hp_le : ∀ p : ℕ, p.Prime → Nat.card ((powMonoidHom (α := A) p).ker) ≤ p) :
    IsCyclic A := by
  classical
  cases nonempty_fintype A
  let T : ℕ → Subgroup A := fun n ↦ (powMonoidHom (α := A) n).ker
  have hT_le : ∀ n : ℕ, 0 < n → Nat.card (T n) ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
      · have hbot : T 1 = ⊥ := by ext a; simp [T, powMonoidHom]
        rw [hbot, Subgroup.card_bot]
      · let p : ℕ := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1.ne'
        obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd n
        have hm_pos : 0 < m := by by_contra! hm0; simp [Nat.le_zero.mp hm0] at hm_eq; omega
        have hm_lt : m < n := by
          calc m < 2 * m := by omega
            _ ≤ p * m := Nat.mul_le_mul_right m hp.two_le
            _ = n := hm_eq.symm
        let f : T n →* T p :=
          { toFun := fun x ↦ ⟨x.1 ^ m, by
              change (x.1 ^ m) ^ p = 1; rw [← pow_mul, mul_comm, ← hm_eq]; exact x.2⟩
            map_one' := by ext; simp
            map_mul' := fun x y ↦ by ext; simp [mul_pow] }
        have hker_le : Nat.card f.ker ≤ Nat.card (T m) :=
          Nat.card_le_card_of_injective
            (fun x : f.ker ↦ (⟨x.1.1, congrArg Subtype.val x.2⟩ : T m))
            fun x y hxy ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
        have hrange_le : Nat.card f.range ≤ Nat.card (T p) :=
          Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
        calc
          Nat.card (T n) = Nat.card (T n ⧸ f.ker) * Nat.card f.ker :=
                Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
          _ = Nat.card f.range * Nat.card f.ker := by
                rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
          _ ≤ p * m := Nat.mul_le_mul (hrange_le.trans (hp_le p hp))
                (hker_le.trans (ih m hm_lt hm_pos))
          _ = n := hm_eq.symm
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  have hcard_eq : (Finset.univ.filter fun a : A ↦ a ^ n = 1).card = Nat.card (T n) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
      fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard_eq]; exact hT_le n hn

@[instance_reducible]
private def zmodModuleOfPrimeExp {E : Type*} [CommGroup E] (p : ℕ) [hp : Fact p.Prime]
    (hexp : ∀ x : E, x ^ p = 1) : Module (ZMod p) (Additive E) := by
  have hp0 : ∀ v : Additive E, p • v = 0 := fun v ↦
    Additive.toMul.injective (by simpa using hexp (Additive.toMul v))
  have hmod : ∀ (k : ℕ) (v : Additive E), (k % p) • v = k • v := fun k v ↦ by
    conv_rhs => rw [← Nat.div_add_mod k p]
    rw [add_nsmul, mul_nsmul, hp0, nsmul_zero, zero_add]
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : (1 : ZMod p).val = 1 := by have := Fact.mk hp.out.one_lt; exact ZMod.val_one p
  exact
    { smul := fun a v ↦ a.val • v
      one_smul := fun v ↦ by change (1 : ZMod p).val • v = v; rw [h1, one_nsmul]
      mul_smul := fun a b v ↦ by
        change (a * b).val • v = a.val • (b.val • v)
        rw [ZMod.val_mul, hmod, Nat.mul_comm, mul_nsmul]
      smul_zero := fun a ↦ nsmul_zero a.val
      smul_add := fun a v w ↦ nsmul_add v w a.val
      add_smul := fun a b v ↦ by
        change (a + b).val • v = a.val • v + b.val • v; rw [ZMod.val_add, hmod, add_nsmul]
      zero_smul := fun v ↦ by change (0 : ZMod p).val • v = 0; rw [ZMod.val_zero, zero_nsmul] }

private theorem exists_two_index_prime_not_mem {E : Type*} [Group E] [IsMulCommutative E]
    [Finite E] (p : ℕ) [hp : Fact p.Prime] (hexp : ∀ x : E, x ^ p = 1) (hcard : p < Nat.card E)
    {e : E} (he : e ≠ 1) :
    ∃ M₁ M₂ : Subgroup E, M₁.index = p ∧ M₂.index = p ∧ M₁ ≠ M₂ ∧ e ∉ M₁ ∧ e ∉ M₂ := by
  classical
  let E' := CommView E; let eqv : E ≃* E' := commViewMulEquiv E
  have hexp' : ∀ x : E', x ^ p = 1 := fun x ↦ by
    rw [← eqv.apply_symm_apply x, ← map_pow, hexp, map_one]
  let _ : Module (ZMod p) (Additive E') := zmodModuleOfPrimeExp p hexp'
  let b := Module.Basis.ofVectorSpace (ZMod p) (Additive E')
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive E')
  let φ : Additive E' ≃ₗ[ZMod p] (ι → ZMod p) := b.equivFun
  have hcard_E : Nat.card E = p ^ Nat.card ι := by
    rw [Nat.card_congr eqv.toEquiv, show Nat.card E' = Nat.card (Additive E') from rfl,
      Nat.card_congr φ.toEquiv, Nat.card_fun, Nat.card_zmod]
  have hp_gt1 : 1 < p := hp.out.one_lt
  have hrank : 2 ≤ Nat.card ι := by
    by_contra! hlt; rw [hcard_E] at hcard; interval_cases Nat.card ι
    · simp at hcard; omega
    · simp at hcard
  let v : Additive E' := Additive.ofMul (eqv e)
  have hv : φ v ≠ 0 := fun h0 ↦
    he (eqv.injective (Additive.ofMul.injective (φ.injective (h0.trans (map_zero φ).symm))))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, φ v i₀ ≠ 0 := by by_contra! hall; exact hv (funext hall)
  have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  let ψ₁ : E →* Multiplicative (ZMod p) :=
    ⟨⟨fun x ↦ Multiplicative.ofAdd (φ (Additive.ofMul (eqv x)) i₀), by simp⟩,
      fun x y ↦ by simp [← ofAdd_add]⟩
  let ψ₂ : E →* Multiplicative (ZMod p) :=
    if φ v i₁ = 0 then
      { toFun := fun x ↦ Multiplicative.ofAdd
          (φ (Additive.ofMul (eqv x)) i₀ + φ (Additive.ofMul (eqv x)) i₁)
        map_one' := by simp
        map_mul' := fun x y ↦ by
          change Multiplicative.ofAdd (φ (Additive.ofMul (eqv x) + Additive.ofMul (eqv y)) i₀ +
              φ (Additive.ofMul (eqv x) + Additive.ofMul (eqv y)) i₁) = _
          simp only [map_add, Pi.add_apply, ← ofAdd_add]; congr 1; ring }
    else
      ⟨⟨fun x ↦ Multiplicative.ofAdd (φ (Additive.ofMul (eqv x)) i₁), by simp⟩,
        fun x y ↦ by simp [← ofAdd_add]⟩
  have hsurj₁ : Function.Surjective ψ₁ := fun y ↦
    ⟨eqv.symm (Additive.toMul (φ.symm (Function.update 0 i₀ (Multiplicative.toAdd y)))),
      by simp [ψ₁]⟩
  have hsurj₂ : Function.Surjective ψ₂ := fun y ↦ by
    refine ⟨eqv.symm (Additive.toMul (φ.symm (Function.update 0 i₁ (Multiplicative.toAdd y)))), ?_⟩
    dsimp only [ψ₂]; split_ifs <;> simp [hi₁.symm]
  have hind₁ : ψ₁.ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj₁, Subgroup.card_top]
    exact Nat.card_zmod p
  have hind₂ : ψ₂.ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj₂, Subgroup.card_top]
    exact Nat.card_zmod p
  have he₁ : e ∉ ψ₁.ker := fun h0 ↦ hi₀ (Multiplicative.ofAdd.injective (MonoidHom.mem_ker.mp h0))
  have he₂ : e ∉ ψ₂.ker := by
    rw [MonoidHom.mem_ker]; dsimp only [ψ₂]; split_ifs with hv₁
    · intro h0; have hsum : φ v i₀ + φ v i₁ = 0 := Multiplicative.ofAdd.injective h0
      rw [hv₁, add_zero] at hsum; exact hi₀ hsum
    · exact fun h0 ↦ hv₁ (Multiplicative.ofAdd.injective h0)
  have hne : ψ₁.ker ≠ ψ₂.ker := by
    let u : E := eqv.symm (Additive.toMul (φ.symm (Function.update 0 i₁ 1)))
    intro heq
    have hu₁ : u ∈ ψ₁.ker := by rw [MonoidHom.mem_ker]; simp [ψ₁, u, hi₁.symm]
    have hu₂ : u ∉ ψ₂.ker := by
      rw [MonoidHom.mem_ker]; dsimp only [ψ₂]; split_ifs
      · intro h0
        have h1 : (0 : ZMod p) + 1 = 0 := by
          simpa [u, hi₁.symm] using Multiplicative.ofAdd.injective h0
        rw [zero_add] at h1; exact one_ne_zero h1
      · intro h0
        have h1 : (1 : ZMod p) = 0 := by simpa [u] using Multiplicative.ofAdd.injective h0
        exact one_ne_zero h1
    exact hu₂ (heq ▸ hu₁)
  exact ⟨ψ₁.ker, ψ₂.ker, hind₁, hind₂, hne, he₁, he₂⟩

private theorem sup_eq_top_of_index_prime_ne {E : Type*} [Group E] [Finite E] {p : ℕ}
    (hp : p.Prime) {K₁ K₂ : Subgroup E} (h₁ : K₁.index = p) (h₂ : K₂.index = p) (hne : K₁ ≠ K₂) :
    K₁ ⊔ K₂ = ⊤ := by
  classical
  cases nonempty_fintype E
  have hcard₁ : K₁.index * Nat.card K₁ = Nat.card E := Subgroup.index_mul_card K₁
  have hcard₂ : K₂.index * Nat.card K₂ = Nat.card E := Subgroup.index_mul_card K₂
  have hcard_eq : Nat.card K₁ = Nat.card K₂ := Nat.mul_left_cancel hp.pos
    (by calc p * Nat.card K₁ = Nat.card E := h₁ ▸ hcard₁
      _ = p * Nat.card K₂ := h₂ ▸ hcard₂.symm)
  have hnot_le : ¬ (K₂ ≤ K₁) := fun hle ↦
    hne (SetLike.ext' (Set.eq_of_subset_of_card_le hle
      (by simp only [SetLike.coe_sort_coe, ← Nat.card_eq_fintype_card, hcard_eq, le_rfl]))).symm
  obtain ⟨x, hx₂, hx₁⟩ := Set.not_subset.mp hnot_le
  have hssub : (K₁ : Set E) ⊂ ((K₁ ⊔ K₂ : Subgroup E) : Set E) :=
    ⟨SetLike.coe_subset_coe.mpr le_sup_left, fun hsub ↦ hx₁ (hsub (Subgroup.mem_sup_right hx₂))⟩
  have hlt : Nat.card K₁ < Nat.card ↥(K₁ ⊔ K₂) := by
    simpa [Nat.card_eq_fintype_card] using Set.card_lt_card hssub
  obtain ⟨d, hd⟩ := Subgroup.card_dvd_of_le (le_sup_left : K₁ ≤ K₁ ⊔ K₂)
  have hpos₁ : 0 < Nat.card K₁ := Nat.card_pos
  have hd_gt : 1 < d := by
    by_contra! hd1
    have : Nat.card ↥(K₁ ⊔ K₂) ≤ Nat.card K₁ := by
      rw [hd]; simpa using Nat.mul_le_mul_left (Nat.card K₁) hd1
    omega
  have hsup_eq : (K₁ ⊔ K₂).index * Nat.card ↥(K₁ ⊔ K₂) = p * Nat.card K₁ := by
    rw [Subgroup.index_mul_card, ← hcard₁, h₁]
  rw [hd] at hsup_eq
  have hmul_p : (K₁ ⊔ K₂).index * d = p := Nat.mul_right_cancel hpos₁
    (by calc (K₁ ⊔ K₂).index * d * Nat.card K₁ = (K₁ ⊔ K₂).index * (Nat.card K₁ * d) := by ring
      _ = p * Nat.card K₁ := hsup_eq)
  rcases hp.eq_one_or_self_of_dvd d ⟨(K₁ ⊔ K₂).index, by rw [mul_comm, hmul_p]⟩ with rfl | rfl
  · omega
  · exact Subgroup.index_eq_one.mp (Nat.mul_right_cancel hp.pos (by simpa using hmul_p))

private theorem mem_sup_of_isMulCommutative {E : Type*} [Group E] [IsMulCommutative E]
    {K₁ K₂ : Subgroup E} {x : E} (hx : x ∈ K₁ ⊔ K₂) :
    ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, x = k₁ * k₂ := by
  have hcomm : ∀ a b : E, a * b = b * a := ‹IsMulCommutative E›.is_comm.comm
  let S : Subgroup E :=
    { carrier := { y : E | ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, y = k₁ * k₂ }
      one_mem' := ⟨1, K₁.one_mem, 1, K₂.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₁, K₁.mul_mem ha₁ hb₁, a₂ * b₂, K₂.mul_mem ha₂ hb₂, ?_⟩
        calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
          _ = a₁ * (b₁ * a₂) * b₂ := by rw [hcomm a₂ b₁]
          _ = (a₁ * b₁) * (a₂ * b₂) := by group
      inv_mem' := by
        rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        exact ⟨a₁⁻¹, K₁.inv_mem ha₁, a₂⁻¹, K₂.inv_mem ha₂,
          (mul_inv_rev a₁ a₂).trans (hcomm a₂⁻¹ a₁⁻¹)⟩ }
  exact (sup_le (fun a ha ↦ ⟨a, ha, 1, K₂.one_mem, (mul_one a).symm⟩)
    (fun b hb ↦ ⟨1, K₁.one_mem, b, hb, (one_mul b).symm⟩) : K₁ ⊔ K₂ ≤ S) hx

private structure ElemAbCosetSet {G : Type*} [Group G] (E : Subgroup G) (p : ℕ) where
  hyp : { M : Subgroup E // M.index = p }
  coset : G ⧸ (hyp.1.map E.subtype)

private instance {G : Type*} [Group G] [Finite G] {E : Subgroup G} {p : ℕ} :
    Finite (ElemAbCosetSet E p) := by
  have : Finite (Subgroup E) := Finite.of_injective SetLike.coe SetLike.coe_injective
  exact Finite.of_equiv (Σ M : { M : Subgroup E // M.index = p }, G ⧸ (M.1.map E.subtype))
    ⟨fun ω ↦ ⟨ω.1, ω.2⟩, fun ω ↦ ⟨ω.hyp, ω.coset⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance {G : Type*} [Group G] {E : Subgroup G} {p : ℕ} :
    MulAction G (ElemAbCosetSet E p) where
  smul g ω := ⟨ω.hyp, g • ω.coset⟩
  one_smul ω := by cases ω; exact congrArg _ (one_smul G _)
  mul_smul g₁ g₂ ω := by cases ω; exact congrArg _ (mul_smul g₁ g₂ _)

private theorem elemAbCosetSet_smul_mk_eq_iff {G : Type*} [Group G] {E : Subgroup G} {p : ℕ}
    (M : { M : Subgroup E // M.index = p }) (g : G) (q₁ q₂ : G ⧸ (M.1.map E.subtype)) :
    g • (⟨M, q₁⟩ : ElemAbCosetSet E p) = ⟨M, q₂⟩ ↔ g • q₁ = q₂ :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (ElemAbCosetSet.mk M) h⟩

private theorem not_normal_prime_exp_card_gt {G : Type*} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) (E : Subgroup G) [E.Normal] [IsMulCommutative E]
    (p : ℕ) [hp : Fact p.Prime] (hexp : ∀ e : E, e ^ p = 1) (hcard : p < Nat.card E) :
    False := by
  classical
  have hcommE : ∀ a b : E, a * b = b * a := ‹IsMulCommutative E›.is_comm.comm
  have : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (lt_trans hp.out.one_lt hcard)
  obtain ⟨e_init, he_init⟩ := exists_ne (1 : E)
  obtain ⟨M_init, _, hM_init_idx, _, _, _, _⟩ :=
    exists_two_index_prime_not_mem p hexp hcard he_init
  let M₀ : { M : Subgroup E // M.index = p } := ⟨M_init, hM_init_idx⟩
  have hM₀_ne_top : M₀.1 ≠ ⊤ := fun htop ↦
    hp.out.ne_one (M₀.2.symm.trans (htop ▸ Subgroup.index_top))
  obtain ⟨e₀, he₀_not_mem⟩ : ∃ e₀ : E, e₀ ∉ M₀.1 := by
    by_contra! hall; exact hM₀_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  let Ω := ElemAbCosetSet E p
  have hcoset_one_iff (M : { M : Subgroup E // M.index = p }) (g : G) :
      g • (QuotientGroup.mk 1 : G ⧸ (M.1.map E.subtype)) = QuotientGroup.mk 1 ↔
        g ∈ M.1.map E.subtype := by
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 ↔ _
    rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  have : FaithfulSMul G Ω :=
    { eq_of_smul_eq_smul := fun {g₁ g₂} h ↦ by
        let g : G := g₂⁻¹ * g₁
        have hg_fix : ∀ ω : Ω, g • ω = ω := fun ω ↦ by
          change (g₂⁻¹ * g₁) • ω = ω; rw [mul_smul, inv_smul_eq_iff, (h ω).symm]
        have hg_M₀ : g ∈ M₀.1.map E.subtype := (hcoset_one_iff M₀ g).mp
          ((elemAbCosetSet_smul_mk_eq_iff M₀ g _ _).mp (hg_fix ⟨M₀, QuotientGroup.mk 1⟩))
        let e : E := ⟨g, Subgroup.map_subtype_le M₀.1 hg_M₀⟩
        have he1 : e = 1 := by
          by_contra he_ne
          obtain ⟨K₁, K₂, hK₁, hK₂, _, heK₁, heK₂⟩ :=
            exists_two_index_prime_not_mem p hexp hcard he_ne
          let M : { M : Subgroup E // M.index = p } :=
            if K₁ = M₀.1 then ⟨K₂, hK₂⟩ else ⟨K₁, hK₁⟩
          have he_not_M : e ∉ M.1 := by dsimp only [M]; split_ifs <;> assumption
          obtain ⟨m, hm, hmeq⟩ := (hcoset_one_iff M g).mp
            ((elemAbCosetSet_smul_mk_eq_iff M g _ _).mp (hg_fix ⟨M, QuotientGroup.mk 1⟩))
          exact he_not_M ((Subtype.ext hmeq : m = e) ▸ hm)
        exact (inv_mul_eq_one.mp (congrArg Subtype.val he1)).symm }
  let stabE : Ω → Subgroup E := fun ω ↦ MulAction.stabilizer E ω
  have hstab_smul : ∀ (x : E) (ω : Ω), stabE (x • ω) = stabE ω := fun x ω ↦ by
    ext y; simp only [stabE, MulAction.mem_stabilizer_iff]
    rw [← mul_smul, hcommE y x, mul_smul]
    exact ⟨fun h ↦ by simpa using congrArg (x⁻¹ • ·) h, congrArg (x • ·)⟩
  have hstab_one : ∀ M : { M : Subgroup E // M.index = p },
      stabE ⟨M, QuotientGroup.mk 1⟩ = M.1 := fun M ↦ by
    ext y; simp only [stabE, MulAction.mem_stabilizer_iff]
    exact (elemAbCosetSet_smul_mk_eq_iff M (y : G) _ _).trans ((hcoset_one_iff M (y : G)).trans
      ⟨fun ⟨m, hm, hmeq⟩ ↦ (Subtype.ext hmeq : m = y) ▸ hm, fun hy ↦ ⟨y, hy, rfl⟩⟩)
  have hstab_index : ∀ ω : Ω, (stabE ω).index = p := by
    rintro ⟨M, q⟩; refine QuotientGroup.induction_on q fun t ↦ ?_
    let conjT : E ≃* E :=
      { toFun := fun x ↦ ⟨t⁻¹ * (x : G) * t, by simpa using ‹E.Normal›.conj_mem (x : G) x.2 t⁻¹⟩
        invFun := fun x ↦ ⟨t * (x : G) * t⁻¹, ‹E.Normal›.conj_mem (x : G) x.2 t⟩
        left_inv := fun x ↦ by ext; group
        right_inv := fun x ↦ by ext; group
        map_mul' := fun x y ↦ by ext; simp; group }
    have hstab_eq : stabE ⟨M, QuotientGroup.mk t⟩ = M.1.comap conjT.toMonoidHom := by
      ext y; simp only [stabE, MulAction.mem_stabilizer_iff, Subgroup.mem_comap,
        MulEquiv.coe_toMonoidHom]
      rw [Subgroup.smul_def, elemAbCosetSet_smul_mk_eq_iff M (y : G),
        show (y : G) • QuotientGroup.mk t =
          (QuotientGroup.mk ((y : G) * t) : G ⧸ (M.1.map E.subtype)) from rfl, QuotientGroup.eq,
        ← Subgroup.inv_mem_iff (M.1.map E.subtype),
        show (((y : G) * t)⁻¹ * t)⁻¹ = t⁻¹ * (y : G) * t by group]
      exact ⟨fun ⟨m, hm, hmeq⟩ ↦ (Subtype.ext hmeq : m = conjT y) ▸ hm,
        fun hy ↦ ⟨conjT y, hy, rfl⟩⟩
    rw [hstab_eq, Subgroup.index_comap_of_surjective M.1 conjT.surjective, M.2]
  let σ : Equiv.Perm Ω :=
    { toFun := fun ω ↦ if stabE ω = M₀.1 then e₀ • ω else ω
      invFun := fun ω ↦ if stabE ω = M₀.1 then e₀⁻¹ • ω else ω
      left_inv := fun ω ↦ by
        dsimp only; split_ifs with h₁ h₂
        · exact inv_smul_smul e₀ ω
        · exact False.elim (h₂ ((hstab_smul e₀ ω).trans h₁))
        · rfl
      right_inv := fun ω ↦ by
        dsimp only; split_ifs with h₁ h₂
        · exact smul_inv_smul e₀ ω
        · exact False.elim (h₂ ((hstab_smul e₀⁻¹ ω).trans h₁))
        · rfl }
  have hσ_pair (u v : Ω) (hu : stabE u = M₀.1) (hv : stabE v ≠ M₀.1) :
      ∃ m : E, σ u = m • u ∧ σ v = m • v := by
    have hsup : M₀.1 ⊔ stabE v = ⊤ :=
      sup_eq_top_of_index_prime_ne hp.out M₀.2 (hstab_index v) (Ne.symm hv)
    obtain ⟨m₀, hm₀, m₁, hm₁, he₀_eq⟩ :=
      mem_sup_of_isMulCommutative (hsup ▸ Subgroup.mem_top e₀)
    have hm₀_mem : m₀ ∈ stabE u := by rwa [hu]
    have hm₀_fix : m₀ • u = u := hm₀_mem
    have hm₁_fix : m₁ • v = v := hm₁
    refine ⟨m₁, ?_, ?_⟩
    · dsimp only [σ, Equiv.coe_fn_mk]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim, he₀_eq, hcommE m₀ m₁, mul_smul, hm₀_fix]
    · dsimp only [σ, Equiv.coe_fn_mk]
      rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim, hm₁_fix]
  have hσ_mem : σ ∈ twoClosure G Ω := by
    rw [mem_twoClosure_iff]; intro u v
    by_cases hu : stabE u = M₀.1 <;> by_cases hv : stabE v = M₀.1
    · refine ⟨(e₀ : G), ?_, ?_⟩
      · dsimp only [σ, Equiv.coe_fn_mk]; rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim]; rfl
      · dsimp only [σ, Equiv.coe_fn_mk]; rw [ite_eq_left_iff.mpr fun h ↦ (h hv).elim]; rfl
    · obtain ⟨m, hmu, hmv⟩ := hσ_pair u v hu hv; exact ⟨(m : G), hmu, hmv⟩
    · obtain ⟨m, hmv, hmu⟩ := hσ_pair v u hv hu; exact ⟨(m : G), hmu, hmv⟩
    · refine ⟨1, ?_, ?_⟩
      · dsimp only [σ, Equiv.coe_fn_mk]; rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, one_smul]
      · dsimp only [σ, Equiv.coe_fn_mk]; rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim, one_smul]
  rw [hG.twoClosure_eq_range] at hσ_mem; obtain ⟨g, hg⟩ := hσ_mem
  let ω₀ : Ω := ⟨M₀, QuotientGroup.mk 1⟩
  have hω₀_eq : g • ω₀ = (e₀ : G) • ω₀ := by
    have h := DFunLike.congr_fun hg ω₀
    simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, σ, Equiv.coe_fn_mk, ω₀,
      hstab_one M₀, ite_true] at h
    exact h
  have hge₀_mem : (e₀ : G)⁻¹ * g ∈ M₀.1.map E.subtype := by
    apply (hcoset_one_iff M₀ ((e₀ : G)⁻¹ * g)).mp
    simpa [mul_smul] using
      congrArg ((e₀ : G)⁻¹ • ·) ((elemAbCosetSet_smul_mk_eq_iff M₀ g _ _).mp hω₀_eq)
  have hgE : g ∈ E := by simpa using E.mul_mem e₀.2 (Subgroup.map_subtype_le M₀.1 hge₀_mem)
  let eg : E := ⟨g, hgE⟩
  have heg_one : eg = 1 := by
    by_contra heg_ne
    obtain ⟨K₁, K₂, hK₁, hK₂, hKne, heK₁, heK₂⟩ :=
      exists_two_index_prime_not_mem p hexp hcard heg_ne
    let M : { M : Subgroup E // M.index = p } :=
      if K₁ = M₀.1 then ⟨K₂, hK₂⟩ else ⟨K₁, hK₁⟩
    have hM_ne : M.1 ≠ M₀.1 := by
      dsimp only [M]; split_ifs with h₁
      · exact h₁ ▸ hKne.symm
      · exact h₁
    have heg_not_M : eg ∉ M.1 := by dsimp only [M]; split_ifs <;> assumption
    let ωM : Ω := ⟨M, QuotientGroup.mk 1⟩
    have hωM_eq : g • ωM = ωM := by
      have := DFunLike.congr_fun hg ωM; simpa [σ, ωM, hstab_one M, hM_ne] using this
    obtain ⟨m, hm, hmeq⟩ :=
      (hcoset_one_iff M g).mp ((elemAbCosetSet_smul_mk_eq_iff M g _ _).mp hωM_eq)
    exact heg_not_M ((Subtype.ext hmeq : m = eg) ▸ hm)
  have hg1 : g = 1 := congrArg Subtype.val heg_one
  rw [hg1, one_smul] at hω₀_eq
  have he₀_stab : e₀ ∈ stabE ω₀ := hω₀_eq.symm
  rw [hstab_one M₀] at he₀_stab
  exact he₀_not_mem he₀_stab

/-- Every normal abelian subgroup of a finite totally $2$-closed group is cyclic. -/
theorem isCyclic_of_normal_abelian_of_isTotallyTwoClosed {G : Type*} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    IsCyclic N := by
  have hcommN : ∀ x y : N, x * y = y * x := ‹IsMulCommutative N›.is_comm.comm
  by_contra hnot_cyc
  have hnot_cyc' : ¬ IsCyclic (CommView N) := fun hcyc ↦
    hnot_cyc (isCyclic_of_surjective (commViewMulEquiv N).symm (commViewMulEquiv N).symm.surjective)
  have hex_p : ∃ p : ℕ, p.Prime ∧ p < Nat.card ((powMonoidHom (α := CommView N) p).ker) := by
    by_contra! hall; exact hnot_cyc' (isCyclic_of_prime_torsion_card_le hall)
  obtain ⟨p, hp, hp_lt⟩ := hex_p
  let _ : Fact p.Prime := ⟨hp⟩
  let E : Subgroup G :=
    { carrier := { g : G | g ∈ N ∧ g ^ p = 1 }
      one_mem' := ⟨N.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ⟨haN, hap⟩ ⟨hbN, hbp⟩ ↦ by
        refine ⟨N.mul_mem haN hbN, ?_⟩
        have hcomm : Commute a b := congrArg (Subtype.val : N → G) (hcommN ⟨a, haN⟩ ⟨b, hbN⟩)
        rw [hcomm.mul_pow, hap, hbp, one_mul]
      inv_mem' := fun {a} ⟨haN, hap⟩ ↦ ⟨N.inv_mem haN, by rw [inv_pow, hap, inv_one]⟩ }
  have : E.Normal :=
    { conj_mem := fun g ⟨hgN, hgp⟩ x ↦
        ⟨‹N.Normal›.conj_mem g hgN x, by rw [conj_pow, hgp, mul_one, mul_inv_cancel]⟩ }
  have : IsMulCommutative E :=
    ⟨⟨fun a b ↦ Subtype.ext
      (congrArg (Subtype.val : N → G) (hcommN ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩))⟩⟩
  have hexp_E : ∀ e : E, e ^ p = 1 := fun e ↦ Subtype.ext e.2.2
  let eqvN : N ≃* CommView N := commViewMulEquiv N
  have hcard_E : p < Nat.card E := by
    have heq : Nat.card ((powMonoidHom (α := CommView N) p).ker) = Nat.card E :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨(eqvN.symm x.1).1, (eqvN.symm x.1).2, by
            have hxp : x.1 ^ p = 1 := x.2
            have hnp : eqvN.symm x.1 ^ p = 1 := by rw [← map_pow, hxp, map_one]
            exact congrArg (Subtype.val : N → G) hnp⟩
          invFun := fun y ↦ ⟨eqvN ⟨y.1, y.2.1⟩, by
            change eqvN ⟨y.1, y.2.1⟩ ^ p = 1
            have hnp : (⟨y.1, y.2.1⟩ : N) ^ p = 1 := Subtype.ext y.2.2
            rw [← map_pow, hnp, map_one]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rwa [← heq]
  exact not_normal_prime_exp_card_gt hG E p hexp_E hcard_E

end NormalAbelianCyclic

end Papers.arxiv_2202_09765
