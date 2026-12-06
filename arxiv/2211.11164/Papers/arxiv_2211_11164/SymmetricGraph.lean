module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunyo Moon, Hyungkee Yoo, "On the Laplacian
   spectrum of k-symmetric graphs", arXiv:2211.11164, https://arxiv.org/abs/2211.11164, DOI:
   https://doi.org/10.1016/j.disc.2023.113681. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Defs.Unbundled
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $k$-Symmetric Graphs, Bases, and $k$-Symmetric Joins

Section 3 of Sunyo Moon and Hyungkee Yoo, *On the Laplacian spectrum of $k$-symmetric graphs*
(`arXiv:2211.11164`), formalized under standard Lean axioms.

## Main declarations

- `IsSymmetricGraph`, `IsKSymmetric`, `IsKSymmetricAut` (`isKSymmetric_iff_exists_aut`).
- `IsKSymmetric.isHamiltonian_or_compl_of_card_ne_two`, `proposition_3_2_counterexample_card_two`.
- `petersenRot5`, `isKSymmetric_petersenGraph_five`, `isSymmetricGraph_petersenGraph`,
  `not_isHamiltonian_petersenGraph`, `not_isKSymmetric_petersenGraph_ten`.
- `IsKSymmetric.of_dvd`, `IsKSymmetric.sum`, `IsKSymmetric.sigmaGraph`, `IsKSymmetric.boxProd`.
- `orbitUnion`, `IsSymmBase`, `kSymmJoin`, `kSymmJoinFamily`, and the $5$-cycle join examples.

## Source correspondence

- Section 3 (`main_arxiv.tex` lines 278–435): Definition 3.1, Propositions
  3.2–3.5, bases $B_\varphi$, Definition 3.6, and Figures 1 & 2.

## Formalization Notes

- Proposition 3.2 (`main_arxiv.tex` lines 314–318) omits $n \ne 2$; $K_2$ is a counterexample at
  $n = 2$ (`proposition_3_2_counterexample_card_two`). Repaired for $n \ne 2$
  (`IsKSymmetric.isHamiltonian_or_compl_of_card_ne_two`).
- Propositions 3.4 and 3.5 (`main_arxiv.tex` lines 365–367 and 382–384) make the paper's implicit
  nonemptiness conventions explicit via `[Nonempty ι]` (`IsKSymmetric.sigmaGraph`) and
  `[Nonempty W]` / `[Nonempty V]` (`IsKSymmetric.boxProd`, `IsKSymmetric.boxProdRight`); without
  `[Nonempty W]`, $G \square H$ has empty vertex set and fails to be $k$-symmetric for $k \ge 2$.
-/

public section

namespace Papers.arxiv_2211_11164

open SimpleGraph

private lemma pow_mod_eq_of_pow_eq_one {α : Type*} [Monoid α] {g : α} {k : ℕ}
    (hpow : g ^ k = 1) (m : ℕ) : g ^ (m % k) = g ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m k]
  rw [pow_add, pow_mul, hpow, one_pow, mul_one]

private lemma fin_ofNat_succ (n : ℕ) [NeZero n] (m : ℕ) :
    Fin.ofNat n (m + 1) = Fin.ofNat n m + 1 := by
  ext; simp [Fin.add_def, Nat.mod_add_mod, Nat.add_mod_mod]

/-! ### Symmetric graphs, $k$-symmetric graphs, and $k$-symmetric automorphisms -/

section SymmetricDefs
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {φ : G ≃g G}

/-- A simple graph $G$ is *symmetric* if its automorphism group acts transitively both on vertices
and on ordered pairs of adjacent vertices. -/
def IsSymmetricGraph (G : SimpleGraph V) : Prop :=
  (∀ u v : V, ∃ φ : G ≃g G, φ u = v) ∧
    ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ φ : G ≃g G, φ u₁ = u₂ ∧ φ v₁ = v₂
theorem isSymmetricGraph_def (G : SimpleGraph V) :
    IsSymmetricGraph G = ((∀ u v : V, ∃ φ : G ≃g G, φ u = v) ∧
      ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ φ : G ≃g G, φ u₁ = u₂ ∧ φ v₁ = v₂) := by
  rfl
@[simp] theorem isSymmetricGraph_iff :
    IsSymmetricGraph G ↔ (∀ u v : V, ∃ φ : G ≃g G, φ u = v) ∧
      ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → ∃ φ : G ≃g G, φ u₁ = u₂ ∧ φ v₁ = v₂ := by
  rfl

private lemma iso_degree_eq [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v := by
  simp only [← card_neighborSet_eq_degree]; exact Fintype.card_congr (e.mapNeighborSet v).symm

private lemma exists_isRegularOfDegree_of_vertexTransitive [Fintype V] [DecidableRel G.Adj]
    (htrans : ∀ u v : V, ∃ ψ : G ≃g G, ψ u = v) : ∃ d : ℕ, G.IsRegularOfDegree d := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    exact ⟨G.degree v₀, fun v ↦ let ⟨ψ, hψ⟩ := htrans v₀ v; hψ ▸ iso_degree_eq ψ v₀⟩
  · exact ⟨0, fun v ↦ (hV ⟨v⟩).elim⟩

/-- Every finite symmetric graph is regular. -/
theorem IsSymmetricGraph.exists_isRegularOfDegree [Fintype V] [DecidableRel G.Adj]
    (hG : IsSymmetricGraph G) : ∃ d : ℕ, G.IsRegularOfDegree d :=
  exists_isRegularOfDegree_of_vertexTransitive hG.1

/-- A graph $G$ is *$k$-symmetric* if $k > 0$ and $\mathrm{Aut}(G)$ has a subgroup isomorphic to
$\mathbb{Z}_k$ acting freely on $V$. -/
def IsKSymmetric (G : SimpleGraph V) (k : ℕ) : Prop :=
  0 < k ∧ ∃ K : Subgroup (G ≃g G),
    Nonempty (K ≃* Multiplicative (ZMod k)) ∧ ∀ (g : K) (v : V), (g : G ≃g G) v = v → g = 1
theorem isKSymmetric_def (G : SimpleGraph V) (k : ℕ) :
    IsKSymmetric G k = (0 < k ∧ ∃ K : Subgroup (G ≃g G),
      Nonempty (K ≃* Multiplicative (ZMod k)) ∧
        ∀ (g : K) (v : V), (g : G ≃g G) v = v → g = 1) := by rfl
@[simp] theorem isKSymmetric_iff :
    IsKSymmetric G k ↔ 0 < k ∧ ∃ K : Subgroup (G ≃g G),
      Nonempty (K ≃* Multiplicative (ZMod k)) ∧
        ∀ (g : K) (v : V), (g : G ≃g G) v = v → g = 1 := by rfl

/-- An automorphism $\varphi \in \mathrm{Aut}(G)$ is a *$k$-symmetric automorphism* if $k > 0$,
$\mathrm{orderOf}(\varphi) = k$, and $\varphi^j(v) \ne v$ for all $0 < j < k$ and $v \in V$. -/
def IsKSymmetricAut (G : SimpleGraph V) (k : ℕ) (φ : G ≃g G) : Prop :=
  0 < k ∧ orderOf φ = k ∧ ∀ (j : ℕ) (v : V), 0 < j → j < k → (φ ^ j) v ≠ v
theorem isKSymmetricAut_def (G : SimpleGraph V) (k : ℕ) (φ : G ≃g G) :
    IsKSymmetricAut G k φ =
      (0 < k ∧ orderOf φ = k ∧ ∀ (j : ℕ) (v : V), 0 < j → j < k → (φ ^ j) v ≠ v) := by rfl
@[simp] theorem isKSymmetricAut_iff :
    IsKSymmetricAut G k φ ↔
      0 < k ∧ orderOf φ = k ∧ ∀ (j : ℕ) (v : V), 0 < j → j < k → (φ ^ j) v ≠ v := by rfl

theorem IsKSymmetricAut.pow_eq_one (h : IsKSymmetricAut G k φ) : φ ^ k = 1 :=
  h.2.1 ▸ pow_orderOf_eq_one φ

/-- On a nonempty vertex set, $\varphi^k = 1$ with $k > 0$ and no fixed points for $0 < j < k$
implies $\mathrm{orderOf}(\varphi) = k$, hence `IsKSymmetricAut G k φ`. -/
theorem isKSymmetricAut_of_pow_eq_one [Nonempty V] (hk : 0 < k) (hpow : φ ^ k = 1)
    (hfree : ∀ (j : ℕ) (v : V), 0 < j → j < k → (φ ^ j) v ≠ v) : IsKSymmetricAut G k φ := by
  refine ⟨hk, ?_, hfree⟩
  have hle : orderOf φ ≤ k := orderOf_le_of_pow_eq_one hk hpow
  have hpos : 0 < orderOf φ := (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩).orderOf_pos
  by_contra hne; obtain ⟨v₀⟩ := ‹Nonempty V›
  exact hfree (orderOf φ) v₀ hpos (lt_of_le_of_ne hle hne) (by simp [pow_orderOf_eq_one])

private lemma orderOf_multiplicative_ofAdd_one (k : ℕ) :
    orderOf (Multiplicative.ofAdd (1 : ZMod k)) = k := by
  let x : Multiplicative (ZMod k) := Multiplicative.ofAdd (1 : ZMod k)
  have hpow : ∀ m : ℕ, x ^ m = 1 ↔ k ∣ m := fun m ↦ by
    have hm : x ^ m = Multiplicative.ofAdd (m : ZMod k) := by
      induction m with | zero => simp [x] | succ m ih => simp [pow_succ, ih, x, ← ofAdd_add]
    rw [hm, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hpow k).mpr dvd_rfl))
    ((hpow (orderOf x)).mp (pow_orderOf_eq_one x))

/-- The cyclic subgroup generated by a $k$-symmetric automorphism is isomorphic to $\mathbb{Z}_k$
and acts freely on $V$. -/
theorem IsKSymmetricAut.zpowers_isKSymmetric (hφ : IsKSymmetricAut G k φ) :
    Nonempty (Subgroup.zpowers φ ≃* Multiplicative (ZMod k)) ∧
      ∀ (g : Subgroup.zpowers φ) (v : V), (g : G ≃g G) v = v → g = 1 := by
  obtain ⟨hk, hord, hfree⟩ := hφ
  let K : Subgroup (G ≃g G) := Subgroup.zpowers φ
  let g₀ : K := ⟨φ, Subgroup.mem_zpowers φ⟩
  have hg : ∀ x : K, x ∈ Subgroup.zpowers g₀ := fun x ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.2
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext (by simpa [g₀] using hm)⟩
  refine ⟨⟨(zmodMulEquivOfGenerator hg (by simp [K, hord])).symm⟩, fun g v hgv ↦ ?_⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp g.2
  have hkZ : (0 : ℤ) < k := Nat.cast_pos.mpr hk
  let r : ℕ := (m % (k : ℤ)).toNat
  have hr_cast : (r : ℤ) = m % (k : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hkZ.ne')
  have hr_lt : r < k := by have := Int.emod_lt_of_pos m hkZ; omega
  have hφk : φ ^ (k : ℤ) = 1 := by rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
  have hφm : φ ^ m = φ ^ r := by
    conv_lhs => rw [← Int.emod_add_mul_ediv m k, ← hr_cast]
    rw [zpow_add, zpow_mul, hφk, one_zpow, mul_one, zpow_natCast]
  have hr0 : r = 0 := by
    by_contra hne; exact hfree r v (Nat.pos_of_ne_zero hne) hr_lt (by rwa [← hφm, hm])
  exact Subtype.ext (by change (g : G ≃g G) = 1; rw [← hm, hφm, hr0, pow_zero])

/-- A graph $G$ is $k$-symmetric if and only if it admits a $k$-symmetric automorphism. -/
theorem isKSymmetric_iff_exists_aut :
    IsKSymmetric G k ↔ ∃ φ : G ≃g G, IsKSymmetricAut G k φ := by
  refine ⟨fun ⟨hk, K, ⟨e⟩, hfree⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦ ⟨hφ.1, Subgroup.zpowers φ,
    hφ.zpowers_isKSymmetric⟩⟩
  let g₀ : K := e.symm (Multiplicative.ofAdd (1 : ZMod k))
  have hord : orderOf g₀ = k :=
    (MulEquiv.orderOf_eq e.symm _).trans (orderOf_multiplicative_ofAdd_one k)
  refine ⟨(g₀ : G ≃g G), hk, (Subgroup.orderOf_coe g₀).trans hord, fun j v hj₀ hjk hv ↦ ?_⟩
  exact pow_ne_one_of_lt_orderOf hj₀.ne' (hord ▸ hjk) (hfree (g₀ ^ j) v (by simpa using hv))

theorem IsKSymmetricAut.isKSymmetric (hφ : IsKSymmetricAut G k φ) : IsKSymmetric G k :=
  isKSymmetric_iff_exists_aut.mpr ⟨φ, hφ⟩
theorem isKSymmetricAut_one (G : SimpleGraph V) : IsKSymmetricAut G 1 (.refl : G ≃g G) :=
  ⟨Nat.one_pos, orderOf_one, fun _ _ hj₀ hj₁ ↦ by omega⟩
/-- Every simple graph is $1$-symmetric. -/
theorem isKSymmetric_one (G : SimpleGraph V) : IsKSymmetric G 1 :=
  (isKSymmetricAut_one G).isKSymmetric

private def isoAutConj (e : G ≃g H) : (G ≃g G) ≃* (H ≃g H) where
  toFun α := (e.symm.trans α).trans e
  invFun β := (e.trans β).trans e.symm
  left_inv α := by ext v; simp
  right_inv β := by ext w; simp
  map_mul' α₁ α₂ := by ext w; simp [RelIso.mul_def]

private lemma isoAutConj_apply (e : G ≃g H) (α : G ≃g G) (w : W) :
    isoAutConj e α w = e (α (e.symm w)) := by rfl

private lemma isKSymmetricAut_conj (e : G ≃g H) :
    IsKSymmetricAut H k (isoAutConj e φ) ↔ IsKSymmetricAut G k φ := by
  simp only [isKSymmetricAut_iff, MulEquiv.orderOf_eq (isoAutConj e) φ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h j v hj₀ hjk hv ↦ h j (e v) hj₀ hjk ?_, fun h j w hj₀ hjk hw ↦ ?_⟩
  · rw [← map_pow (isoAutConj e) φ j, isoAutConj_apply, RelIso.symm_apply_apply, hv]
  · rw [← map_pow (isoAutConj e) φ j, isoAutConj_apply] at hw
    exact h j (e.symm w) hj₀ hjk (by simpa using congrArg e.symm hw)

/-- $k$-symmetry is invariant under graph isomorphism. -/
theorem Iso.isKSymmetric_iff (e : G ≃g H) : IsKSymmetric G k ↔ IsKSymmetric H k := by
  simp only [isKSymmetric_iff_exists_aut]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨isoAutConj e α, (isKSymmetricAut_conj e).mpr hα⟩,
    fun ⟨β, hβ⟩ ↦ ⟨isoAutConj e.symm β, (isKSymmetricAut_conj e.symm).mpr hβ⟩⟩

private def complAutMulEquiv (G : SimpleGraph V) : (G ≃g G) ≃* (Gᶜ ≃g Gᶜ) where
  toFun := Iso.compl
  invFun ψ :=
    { toEquiv := ψ.toEquiv
      map_rel_iff' := fun {u v} ↦ by
        by_cases huv : u = v
        · subst huv; simp
        · have h := ψ.map_adj_iff (v := u) (w := v)
          have huv' : ψ u ≠ ψ v := ψ.injective.ne huv
          simp only [compl_adj, ne_eq, huv, huv', not_false_eq_true, true_and, not_iff_not] at h
          exact h }
  left_inv _ := by ext v; rfl
  right_inv _ := by ext v; rfl
  map_mul' _ _ := by ext v; rfl

private lemma complAutMulEquiv_apply (G : SimpleGraph V) (α : G ≃g G) (v : V) :
    complAutMulEquiv G α v = α v := by rfl

theorem isKSymmetricAut_compl_iff :
    IsKSymmetricAut Gᶜ k φ.compl ↔ IsKSymmetricAut G k φ := by
  change IsKSymmetricAut Gᶜ k (complAutMulEquiv G φ) ↔ IsKSymmetricAut G k φ
  simp [isKSymmetricAut_iff, MulEquiv.orderOf_eq (complAutMulEquiv G) φ, ← map_pow,
    complAutMulEquiv_apply]

/-- A graph complement $G^c$ is $k$-symmetric if and only if $G$ is $k$-symmetric. -/
theorem isKSymmetric_compl_iff : IsKSymmetric Gᶜ k ↔ IsKSymmetric G k := by
  simp only [isKSymmetric_iff_exists_aut]
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(complAutMulEquiv G).symm ψ, ?_⟩,
    fun ⟨α, hα⟩ ↦ ⟨α.compl, isKSymmetricAut_compl_iff.mpr hα⟩⟩
  rw [← isKSymmetricAut_compl_iff]
  change IsKSymmetricAut Gᶜ k (complAutMulEquiv G ((complAutMulEquiv G).symm ψ))
  simpa using hψ
end SymmetricDefs

/-! ### $n$-symmetric graphs on $n$ vertices and Hamiltonian cycles -/

section NSymmetric

variable {V : Type*} {G : SimpleGraph V} {φ : G ≃g G}

theorem IsKSymmetricAut.injective_orbitMap {k : ℕ} (hφ : IsKSymmetricAut G k φ) (v₀ : V) :
    Function.Injective (fun i : Fin k ↦ (φ ^ (i : ℕ)) v₀) := by
  intro i j hij; dsimp at hij; by_contra hne
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this hij.symm (Ne.symm hne)
      (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
  have hsub : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_cancel' hlt.le).symm
  have hfix : (φ ^ ((j : ℕ) - (i : ℕ))) v₀ = v₀ :=
    (φ ^ (i : ℕ)).injective (by rw [← RelIso.mul_apply, ← pow_add, ← hsub, hij])
  exact hφ.2.2 _ v₀ (Nat.sub_pos_of_lt hlt) (Nat.sub_lt_of_lt j.isLt) hfix

/-- Orbit bijection $\mathrm{Fin}\,|V| \simeq V$ induced by an $n$-symmetric automorphism on $n$
vertices. -/
noncomputable def IsKSymmetricAut.orbitEquivOfCard [Fintype V]
    (hφ : IsKSymmetricAut G (Fintype.card V) φ) (v₀ : V) : Fin (Fintype.card V) ≃ V :=
  Equiv.ofBijective (fun i : Fin (Fintype.card V) ↦ (φ ^ (i : ℕ)) v₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hφ.injective_orbitMap v₀, Fintype.card_fin _⟩)

@[simp] theorem IsKSymmetricAut.orbitEquivOfCard_apply [Fintype V]
    (hφ : IsKSymmetricAut G (Fintype.card V) φ) (v₀ : V) (i : Fin (Fintype.card V)) :
    hφ.orbitEquivOfCard v₀ i = (φ ^ (i : ℕ)) v₀ := by rfl

theorem IsKSymmetricAut.orbitEquivOfCard_add_one [Fintype V]
    (hφ : IsKSymmetricAut G (Fintype.card V) φ) (v₀ : V) [NeZero (Fintype.card V)]
    (i : Fin (Fintype.card V)) :
    hφ.orbitEquivOfCard v₀ (i + 1) = φ (hφ.orbitEquivOfCard v₀ i) := by
  simp only [IsKSymmetricAut.orbitEquivOfCard_apply]
  have hval : (((i + 1 : Fin (Fintype.card V)) : ℕ)) = ((i : ℕ) + 1) % Fintype.card V := by
    rcases eq_or_ne (Fintype.card V) 1 with h1 | h1
    · have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp (h1 ▸ i.2)
      have hi1 : (((i + 1 : Fin (Fintype.card V)) : ℕ)) = 0 := Nat.lt_one_iff.mp (h1 ▸ (i + 1).2)
      simp [hi, hi1, h1]
    · simp [Fin.add_def, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hφ.1) h1.symm)]
  rw [hval, pow_mod_eq_of_pow_eq_one hφ.pow_eq_one, pow_succ', RelIso.mul_apply]

theorem IsKSymmetricAut.exists_pow_apply_eq [Fintype V]
    (hφ : IsKSymmetricAut G (Fintype.card V) φ) (u v : V) :
    ∃ j < Fintype.card V, (φ ^ j) u = v := by
  let i := (hφ.orbitEquivOfCard u).symm v
  have hi : hφ.orbitEquivOfCard u i = v := (hφ.orbitEquivOfCard u).apply_symm_apply v
  exact ⟨i.1, i.2, by rwa [IsKSymmetricAut.orbitEquivOfCard_apply] at hi⟩

/-- The automorphism group of an $n$-symmetric graph on $n$ vertices acts transitively on $V$. -/
theorem IsKSymmetric.exists_aut_apply_eq [Fintype V]
    (hG : IsKSymmetric G (Fintype.card V)) (u v : V) : ∃ ψ : G ≃g G, ψ u = v := by
  obtain ⟨α, hα⟩ := isKSymmetric_iff_exists_aut.mp hG
  obtain ⟨j, _, hj⟩ := hα.exists_pow_apply_eq u v
  exact ⟨α ^ j, hj⟩

/-- Every $n$-symmetric graph on $n$ vertices is regular. -/
theorem IsKSymmetric.exists_isRegularOfDegree [Fintype V] [DecidableRel G.Adj]
    (hG : IsKSymmetric G (Fintype.card V)) : ∃ d : ℕ, G.IsRegularOfDegree d :=
  exists_isRegularOfDegree_of_vertexTransitive hG.exists_aut_apply_eq

private lemma copy_cycleGraph_of_adj_orbit [Fintype V]
    (hφ : IsKSymmetricAut G (Fintype.card V) φ) (v₀ : V) (hcard : 3 ≤ Fintype.card V)
    (hadj : G.Adj v₀ (φ v₀)) : cycleGraph (Fintype.card V) ⊑ G := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let e := hφ.orbitEquivOfCard v₀
  have hstep : ∀ i : Fin (Fintype.card V), G.Adj (e i) (e (i + 1)) := fun i ↦ by
    change G.Adj (hφ.orbitEquivOfCard v₀ i) (hφ.orbitEquivOfCard v₀ (i + 1))
    rw [hφ.orbitEquivOfCard_add_one v₀ i, IsKSymmetricAut.orbitEquivOfCard_apply]
    have hcomm : φ ((φ ^ (i : ℕ)) v₀) = (φ ^ (i : ℕ)) (φ v₀) := by
      rw [← RelIso.mul_apply, ← pow_succ', pow_succ, RelIso.mul_apply]
    exact hcomm ▸ (φ ^ (i : ℕ)).map_adj_iff.mpr hadj
  refine ⟨⟨⟨e, fun {i j} hij ↦ ?_⟩, e.injective⟩⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
  · exact hstep i
  · exact (hstep j).symm

/-- If a finite graph $G$ on $n \ne 2$ vertices is $n$-symmetric, then either $G$ or its complement
$G^c$ is Hamiltonian. -/
theorem IsKSymmetric.isHamiltonian_or_compl_of_card_ne_two [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V ≠ 2) (hG : IsKSymmetric G (Fintype.card V)) :
    G.IsHamiltonian ∨ Gᶜ.IsHamiltonian := by
  obtain ⟨α, hα⟩ := isKSymmetric_iff_exists_aut.mp hG
  rcases eq_or_ne (Fintype.card V) 1 with h1 | h1
  · exact Or.inl (SimpleGraph.IsHamiltonian.of_card_eq_one h1)
  · have h3 : 3 ≤ Fintype.card V := by have := hα.1; omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hα.1
    by_cases hadj : G.Adj v₀ (α v₀)
    · exact Or.inl ((SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3).mpr
        (copy_cycleGraph_of_adj_orbit hα v₀ h3 hadj))
    · have hne : v₀ ≠ α v₀ := fun heq ↦ hα.2.2 1 v₀ Nat.one_pos (by omega) (by simpa using heq.symm)
      exact Or.inr ((SimpleGraph.isHamiltonian_iff_cycleGraph_isContained h3).mpr
        (copy_cycleGraph_of_adj_orbit (isKSymmetricAut_compl_iff.mpr hα) v₀ h3 ⟨hne, hadj⟩))

/-- Every $n$-symmetric graph on $n \ge 3$ vertices has a Hamiltonian cycle in $G$ or $G^c$. -/
theorem IsKSymmetric.isHamiltonian_or_compl_of_three_le [Fintype V] [DecidableEq V]
    (hcard : 3 ≤ Fintype.card V) (hG : IsKSymmetric G (Fintype.card V)) :
    G.IsHamiltonian ∨ Gᶜ.IsHamiltonian :=
  hG.isHamiltonian_or_compl_of_card_ne_two (by omega)

private lemma fin_add_one_pow {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)} {α : H ≃g H}
    (hα : ∀ i : Fin n, α i = i + 1) (m : ℕ) (i : Fin n) :
    (α ^ m) i = i + Fin.ofNat n m := by
  induction m generalizing i with
  | zero => simp [Fin.ofNat]
  | succ m ih => rw [pow_succ', RelIso.mul_apply, ih, hα, fin_ofNat_succ, add_assoc]

private lemma isKSymmetricAut_of_fin_add_one {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)}
    {α : H ≃g H} (hα : ∀ i : Fin n, α i = i + 1) : IsKSymmetricAut H n α := by
  have hn : 0 < n := NeZero.pos n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine isKSymmetricAut_of_pow_eq_one hn
    (RelIso.ext fun i ↦ by simp [fin_add_one_pow hα, Fin.ofNat]) ?_
  intro j i hj₀ hjn heq
  rw [fin_add_one_pow hα, add_eq_left] at heq
  exact hj₀.ne' (Nat.mod_eq_of_lt hjn ▸ congrArg Fin.val heq)

/-- Cyclic shift $i \mapsto i + 1$ as an automorphism of $\overline{K}_n$ on $\mathrm{Fin}\,n$. -/
def botFinRot (n : ℕ) [NeZero n] : (⊥ : SimpleGraph (Fin n)) ≃g (⊥ : SimpleGraph (Fin n)) where
  toEquiv := Equiv.addRight (1 : Fin n)
  map_rel_iff' := by simp

theorem botFinRot_def (n : ℕ) [NeZero n] :
    (botFinRot n).toEquiv = Equiv.addRight (1 : Fin n) := by rfl
@[simp] theorem botFinRot_apply (n : ℕ) [NeZero n] (i : Fin n) : botFinRot n i = i + 1 := by rfl
@[simp] theorem botFinRot_pow_apply (n : ℕ) [NeZero n] (m : ℕ) (i : Fin n) :
    ((botFinRot n) ^ m) i = i + Fin.ofNat n m :=
  fin_add_one_pow (botFinRot_apply n) m i

theorem isKSymmetricAut_botFinRot (n : ℕ) [NeZero n] :
    IsKSymmetricAut (⊥ : SimpleGraph (Fin n)) n (botFinRot n) :=
  isKSymmetricAut_of_fin_add_one (botFinRot_apply n)

/-- Cyclic shift $i \mapsto i + 1$ as an automorphism of $K_n$ (`completeGraph (Fin n)`). -/
def completeGraphFinRot (n : ℕ) [NeZero n] : completeGraph (Fin n) ≃g completeGraph (Fin n) :=
  Iso.completeGraph (Equiv.addRight (1 : Fin n))

theorem completeGraphFinRot_def (n : ℕ) [NeZero n] :
    completeGraphFinRot n = Iso.completeGraph (Equiv.addRight (1 : Fin n)) := by rfl
@[simp] theorem completeGraphFinRot_apply (n : ℕ) [NeZero n] (i : Fin n) :
    completeGraphFinRot n i = i + 1 := by rfl
@[simp] theorem completeGraphFinRot_pow_apply (n : ℕ) [NeZero n] (m : ℕ) (i : Fin n) :
    ((completeGraphFinRot n) ^ m) i = i + Fin.ofNat n m :=
  fin_add_one_pow (completeGraphFinRot_apply n) m i

theorem isKSymmetricAut_completeGraphFinRot (n : ℕ) [NeZero n] :
    IsKSymmetricAut (completeGraph (Fin n)) n (completeGraphFinRot n) :=
  isKSymmetricAut_of_fin_add_one (completeGraphFinRot_apply n)

theorem isKSymmetric_completeGraph_fin (n : ℕ) [NeZero n] :
    IsKSymmetric (completeGraph (Fin n)) n :=
  (isKSymmetricAut_completeGraphFinRot n).isKSymmetric

/-- Counterexample at $n = 2$: $K_2$ (`completeGraph (Fin 2)`) is $2$-symmetric on $2$ vertices,
yet neither $K_2$ nor $K_2^c$ is Hamiltonian. -/
theorem proposition_3_2_counterexample_card_two :
    IsKSymmetric (completeGraph (Fin 2)) 2 ∧ Fintype.card (Fin 2) = 2 ∧
      ¬ (completeGraph (Fin 2)).IsHamiltonian ∧ ¬ (completeGraph (Fin 2))ᶜ.IsHamiltonian :=
  ⟨isKSymmetric_completeGraph_fin 2, Fintype.card_fin 2,
    SimpleGraph.not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2),
    SimpleGraph.not_isHamiltonian_of_card_eq_two (Fintype.card_fin 2)⟩

end NSymmetric

/-! ### The Petersen graph: $5$-symmetry, full symmetry, and non-$10$-symmetry -/

section Petersen

/-- The $5$-fold rotational automorphism $(i, b) \mapsto (i + 1, b)$ of the Petersen graph. -/
def petersenRot5 : petersenGraph ≃g petersenGraph where
  toEquiv := (Equiv.addRight (1 : Fin 5)).prodCongr (Equiv.refl Bool)
  map_rel_iff' := by intro x y; fin_cases x <;> fin_cases y <;> decide
theorem petersenRot5_def :
    petersenRot5.toEquiv = (Equiv.addRight (1 : Fin 5)).prodCongr (Equiv.refl Bool) := by rfl
@[simp] theorem petersenRot5_apply (x : Fin 5 × Bool) : petersenRot5 x = (x.1 + 1, x.2) := by rfl
@[simp] theorem petersenRot5_pow_apply (m : ℕ) (x : Fin 5 × Bool) :
    (petersenRot5 ^ m) x = (x.1 + Fin.ofNat 5 m, x.2) := by
  induction m generalizing x with
  | zero => rcases x with ⟨i, b⟩; simp [Fin.ofNat]
  | succ m ih => rw [pow_succ', RelIso.mul_apply, ih, petersenRot5_apply, fin_ofNat_succ, add_assoc]

/-- `petersenRot5` is a $5$-symmetric automorphism of the Petersen graph. -/
theorem isKSymmetricAut_petersenRot5 : IsKSymmetricAut petersenGraph 5 petersenRot5 := by
  refine isKSymmetricAut_of_pow_eq_one (by decide) (by ext ⟨i, b⟩ <;> simp [Fin.ofNat]) ?_
  intro j ⟨i, b⟩ hj₀ hj₅ heq; rw [petersenRot5_pow_apply, Prod.mk.injEq, add_eq_left] at heq
  have hval : j % 5 = 0 := congrArg Fin.val heq.1; omega

/-- The Petersen graph is $5$-symmetric. -/
theorem isKSymmetric_petersenGraph_five : IsKSymmetric petersenGraph 5 :=
  isKSymmetricAut_petersenRot5.isKSymmetric

private def petersenRefl : petersenGraph ≃g petersenGraph where
  toFun x := (-x.1, x.2); invFun x := (-x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_rel_iff' := by intro x y; fin_cases x <;> fin_cases y <;> decide

private def petersenSwap : petersenGraph ≃g petersenGraph where
  toFun x := (2 * x.1, !x.2); invFun x := (3 * x.1, !x.2)
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide
  map_rel_iff' := by intro x y; fin_cases x <;> fin_cases y <;> decide

private def petersenPivotFun : Fin 5 × Bool → Fin 5 × Bool
  | (0, false) => (0, false) | (1, false) => (0, true) | (2, false) => (3, true)
  | (3, false) => (3, false) | (4, false) => (4, false) | (0, true) => (1, false)
  | (1, true) => (2, true)   | (2, true) => (1, true)   | (3, true) => (2, false)
  | (4, true) => (4, true)

private def petersenPivot : petersenGraph ≃g petersenGraph where
  toFun := petersenPivotFun; invFun := petersenPivotFun
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide
  map_rel_iff' := by intro x y; fin_cases x <;> fin_cases y <;> decide

private lemma exists_petersen_aut_to_origin (u : Fin 5 × Bool) :
    ∃ φ : petersenGraph ≃g petersenGraph, φ u = (0, false) := by
  rcases u with ⟨i, b⟩; cases b
  · exact ⟨petersenRot5 ^ (5 - i.1), by fin_cases i <;> decide⟩
  · exact ⟨(petersenRot5 ^ (5 - (2 * i).1)) * petersenSwap, by fin_cases i <;> decide⟩

private lemma exists_petersen_aut_to_base_arc {u v : Fin 5 × Bool} (h : petersenGraph.Adj u v) :
    ∃ φ : petersenGraph ≃g petersenGraph, φ u = (0, false) ∧ φ v = (1, false) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_petersen_aut_to_origin u
  have hadj : petersenGraph.Adj (0, false) (φ₀ v) := hφ₀ ▸ φ₀.map_adj_iff.mpr h
  have hw : φ₀ v = (1, false) ∨ φ₀ v = (4, false) ∨ φ₀ v = (0, true) := by
    generalize φ₀ v = w at hadj; fin_cases w <;> revert hadj <;> decide
  rcases hw with hw | hw | hw
  · exact ⟨φ₀, hφ₀, hw⟩
  · exact ⟨petersenRefl * φ₀, by simp [RelIso.mul_apply, hφ₀, petersenRefl],
      by rw [RelIso.mul_apply, hw]; decide⟩
  · exact ⟨petersenPivot * φ₀, by simp [RelIso.mul_apply, hφ₀, petersenPivot, petersenPivotFun],
      by rw [RelIso.mul_apply, hw]; decide⟩

/-- The Petersen graph is a symmetric (vertex- and arc-transitive) graph. -/
theorem isSymmetricGraph_petersenGraph : IsSymmetricGraph petersenGraph := by
  refine ⟨fun u v ↦ ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ ?_⟩
  · obtain ⟨φ₁, hφ₁⟩ := exists_petersen_aut_to_origin u
    obtain ⟨φ₂, hφ₂⟩ := exists_petersen_aut_to_origin v
    exact ⟨φ₂⁻¹ * φ₁, by rw [RelIso.mul_apply, hφ₁, ← hφ₂, RelIso.inv_apply_self]⟩
  · obtain ⟨φ₁, hu₁, hv₁⟩ := exists_petersen_aut_to_base_arc h₁
    obtain ⟨φ₂, hu₂, hv₂⟩ := exists_petersen_aut_to_base_arc h₂
    exact ⟨φ₂⁻¹ * φ₁, by rw [RelIso.mul_apply, hu₁, ← hu₂, RelIso.inv_apply_self],
      by rw [RelIso.mul_apply, hv₁, ← hv₂, RelIso.inv_apply_self]⟩

private def petersenNeighbors : Fin 5 × Bool → List (Fin 5 × Bool)
  | (i, false) => [(i + 1, false), (i + 4, false), (i, true)]
  | (i, true) => [(i + 2, true), (i + 3, true), (i, false)]
private lemma mem_petersenNeighbors_iff (x y : Fin 5 × Bool) :
    y ∈ petersenNeighbors x ↔ petersenGraph.Adj x y := by fin_cases x <;> fin_cases y <;> decide

private def existsPetersenTail : ℕ → Fin 5 × Bool → List (Fin 5 × Bool) → Bool
  | 0, curr, _ => decide (petersenGraph.Adj curr (0, false))
  | k + 1, curr, seen => (petersenNeighbors curr).any fun nxt ↦
      (!seen.contains nxt) && existsPetersenTail k nxt (nxt :: seen)

private lemma existsPetersenTail_of_chain {g : ℕ → Fin 5 × Bool}
    (hadj : ∀ t < 9, petersenGraph.Adj (g t) (g (t + 1)))
    (hclose : petersenGraph.Adj (g 9) (0, false)) :
    ∀ k ≤ 8, ∀ seen : List (Fin 5 × Bool), (∀ s, 9 - k < s → s ≤ 9 → g s ∉ seen) →
      (∀ s₁ s₂, 9 - k ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 → g s₁ ≠ g s₂) →
      existsPetersenTail k (g (9 - k)) seen = true := by
  intro k; induction k with
  | zero => intro _ _ _ _; simpa [existsPetersenTail] using hclose
  | succ k ih =>
    intro hk seen hdisj hinj
    have hsub : 9 - (k + 1) + 1 = 9 - k := by omega
    have hmem : g (9 - k) ∈ petersenNeighbors (g (9 - (k + 1))) :=
      (mem_petersenNeighbors_iff _ _).mpr (hsub ▸ hadj (9 - (k + 1)) (by omega))
    have hrec := ih (by omega) (g (9 - k) :: seen)
      (fun s hs₁ hs₂ ↦ List.mem_cons.not.mpr (not_or.mpr
        ⟨fun hEq ↦ hinj (9 - k) s (by omega) hs₁ hs₂ hEq.symm, hdisj s (by omega) hs₂⟩))
      (fun s₁ s₂ hs₁ hs₁₂ hs₂ ↦ hinj s₁ s₂ (by omega) hs₁₂ hs₂)
    simp only [existsPetersenTail, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not]
    exact ⟨g (9 - k), hmem, hdisj (9 - k) (by omega) (by omega), hrec⟩

/-- The Petersen graph is not Hamiltonian. -/
theorem not_isHamiltonian_petersenGraph : ¬ petersenGraph.IsHamiltonian := by
  have hcard : Fintype.card (Fin 5 × Bool) = 10 := by decide
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  rintro ⟨f⟩
  obtain ⟨φ, hφ0, hφ1⟩ := exists_petersen_aut_to_base_arc
    (f.toHom.map_adj (TauCeti.cycleGraph_adj_add_one (by decide) 0))
  let g : ℕ → Fin 5 × Bool := fun t ↦ φ (f (Fin.ofNat 10 t))
  have hg_inj : ∀ s₁ s₂, s₁ ≤ 9 → s₂ ≤ 9 → g s₁ = g s₂ → s₁ = s₂ := fun s₁ s₂ _ _ hEq ↦ by
    have hval : s₁ % 10 = s₂ % 10 := congrArg Fin.val ((φ.injective.comp f.injective) hEq); omega
  have hg_step : ∀ t, petersenGraph.Adj (g t) (g (t + 1)) := fun t ↦ by
    dsimp only [g]; rw [fin_ofNat_succ]
    exact φ.map_adj_iff.mpr (f.toHom.map_adj
      (TauCeti.cycleGraph_adj_add_one (by decide) (Fin.ofNat 10 t)))
  have hg0 : g 0 = (0, false) := by simpa [g, Fin.ofNat] using hφ0
  have hg1 : g 1 = (1, false) := by simpa [g, Fin.ofNat] using hφ1
  have hg10 : g 10 = (0, false) := by simpa [g, Fin.ofNat] using hφ0
  have htrue : existsPetersenTail 8 (g (9 - 8)) [(1, false), (0, false)] = true := by
    refine existsPetersenTail_of_chain (fun t _ ↦ hg_step t) (hg10 ▸ hg_step 9) 8 le_rfl _ ?_ ?_
    · intro s hs₁ hs₂; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h ↦ by have := hg_inj s 1 hs₂ (by omega) (h.trans hg1.symm); omega,
        fun h ↦ by have := hg_inj s 0 hs₂ (by omega) (h.trans hg0.symm); omega⟩
    · intro s₁ s₂ _ hs₁₂ hs₂ hEq; have := hg_inj s₁ s₂ (by omega) hs₂ hEq; omega
  change existsPetersenTail 8 (g 1) [(1, false), (0, false)] = true at htrue
  have hfalse : existsPetersenTail 8 (1, false) [(1, false), (0, false)] = false := rfl
  exact Bool.false_ne_true (hfalse.symm.trans (hg1 ▸ htrue))

private lemma petersen_not_adj_of_common_adj {u x y : Fin 5 × Bool}
    (hx : petersenGraph.Adj u x) (hy : petersenGraph.Adj u y) : ¬ petersenGraph.Adj x y := by
  obtain ⟨α, hα⟩ := exists_petersen_aut_to_origin u
  have hx' : petersenGraph.Adj (0, false) (α x) := hα ▸ α.map_adj_iff.mpr hx
  have hy' : petersenGraph.Adj (0, false) (α y) := hα ▸ α.map_adj_iff.mpr hy
  intro hxy
  have hxy' : petersenGraph.Adj (α x) (α y) := α.map_adj_iff.mpr hxy
  generalize α x = x', α y = y' at hx' hy' hxy'
  fin_cases x' <;> fin_cases y' <;> revert hx' hy' hxy' <;> decide

private lemma petersen_existsUnique_common_neighbor {u w : Fin 5 × Bool}
    (huw : u ≠ w) (hnadj : ¬ petersenGraph.Adj u w) :
    ∃! c : Fin 5 × Bool, petersenGraph.Adj u c ∧ petersenGraph.Adj w c := by
  obtain ⟨α, hα⟩ := exists_petersen_aut_to_origin u
  have hw0 : α w ≠ (0, false) := fun h ↦ huw (α.injective (hα.trans h.symm))
  have hnw : ¬ petersenGraph.Adj (0, false) (α w) :=
    fun h ↦ hnadj (α.map_adj_iff.mp (hα.symm ▸ h))
  have hex : ∃ c' : Fin 5 × Bool, petersenGraph.Adj (0, false) c' ∧ petersenGraph.Adj (α w) c' := by
    generalize α w = z at hw0 hnw; fin_cases z <;> revert hw0 hnw <;> decide
  have huniq : ∀ c₁ c₂ : Fin 5 × Bool,
      petersenGraph.Adj (0, false) c₁ → petersenGraph.Adj (α w) c₁ →
      petersenGraph.Adj (0, false) c₂ → petersenGraph.Adj (α w) c₂ → c₁ = c₂ := by
    have hz : α w = (2, false) ∨ α w = (3, false) ∨ α w = (1, true) ∨ α w = (2, true) ∨
        α w = (3, true) ∨ α w = (4, true) := by
      generalize α w = z at hw0 hnw; fin_cases z <;> revert hw0 hnw <;> decide
    have hc0 : ∀ c : Fin 5 × Bool, petersenGraph.Adj (0, false) c →
        c = (1, false) ∨ c = (4, false) ∨ c = (0, true) := fun c hc ↦ by
      fin_cases c <;> revert hc <;> decide
    intro c₁ c₂ hc₁ hw₁ hc₂ hw₂
    rcases hc0 c₁ hc₁ with rfl | rfl | rfl <;> rcases hc0 c₂ hc₂ with rfl | rfl | rfl <;>
      rcases hz with hzw | hzw | hzw | hzw | hzw | hzw <;> rw [hzw] at hw₁ hw₂ <;>
      revert hw₁ hw₂ <;> decide
  obtain ⟨c', hc'0, hc'w⟩ := hex
  refine ⟨α.symm c', ⟨α.map_adj_iff.mp (by simpa [hα] using hc'0),
    α.map_adj_iff.mp (by simpa using hc'w)⟩, fun d ⟨hdu, hdw⟩ ↦ α.injective ?_⟩
  rw [RelIso.apply_symm_apply]
  exact huniq (α d) c' (hα ▸ α.map_adj_iff.mpr hdu) (α.map_adj_iff.mpr hdw) hc'0 hc'w

private lemma not_petersen_invol_fixedPointFree (τ : petersenGraph ≃g petersenGraph)
    (hinv : ∀ u, τ (τ u) = u) (hfree : ∀ u, τ u ≠ u) : False := by
  have hadj : ∀ u, petersenGraph.Adj u (τ u) := fun u ↦ by
    by_contra hn
    obtain ⟨c, ⟨huc, hτuc⟩, huniq⟩ := petersen_existsUnique_common_neighbor (hfree u).symm hn
    exact hfree c (huniq (τ c) ⟨hinv u ▸ τ.map_adj_iff.mpr hτuc, τ.map_adj_iff.mpr huc⟩)
  let v : Fin 5 × Bool := (0, false)
  let x : Fin 5 × Bool := if τ v = (1, false) then (4, false) else (1, false)
  have hvx : petersenGraph.Adj v x := by dsimp [v, x]; split_ifs <;> decide
  have hx_ne : x ≠ τ v := by
    intro hEq; dsimp [x] at hEq; split_ifs at hEq with h
    · exact absurd (hEq.trans h) (by decide)
    · exact h hEq.symm
  obtain ⟨c, _, huniq⟩ := petersen_existsUnique_common_neighbor hx_ne
    (petersen_not_adj_of_common_adj hvx (hadj v))
  have hτxv : τ x = v :=
    (huniq (τ x) ⟨hadj x, τ.map_adj_iff.mpr hvx⟩).trans (huniq v ⟨hvx.symm, (hadj v).symm⟩).symm
  exact hx_ne (by have := congrArg τ hτxv; rwa [hinv] at this)

/-- The Petersen graph is not $10$-symmetric. -/
theorem not_isKSymmetric_petersenGraph_ten : ¬ IsKSymmetric petersenGraph 10 := by
  intro h10
  obtain ⟨φ, hφ⟩ := isKSymmetric_iff_exists_aut.mp h10
  refine not_petersen_invol_fixedPointFree (φ ^ 5) (fun u ↦ ?_) (fun u ↦ hφ.2.2 5 u
    (by decide) (by decide))
  rw [← RelIso.mul_apply, ← pow_add, show 5 + 5 = 10 by rfl, hφ.pow_eq_one, RelIso.one_apply]

/-- The Petersen graph is symmetric and $3$-regular on $10$ vertices, yet not $10$-symmetric. -/
theorem petersenGraph_symmetric_not_ten_symmetric :
    IsSymmetricGraph petersenGraph ∧ petersenGraph.IsRegularOfDegree 3 ∧
      Fintype.card (Fin 5 × Bool) = 10 ∧ ¬ IsKSymmetric petersenGraph 10 :=
  ⟨isSymmetricGraph_petersenGraph, isRegularOfDegree_petersenGraph, by decide,
    not_isKSymmetric_petersenGraph_ten⟩

end Petersen

/-! ### Closure under divisors, disjoint unions, and Cartesian products -/

private lemma isKSymmetricAut_of_sum_pow {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {H : SimpleGraph (V₁ ⊕ V₂)} {k : ℕ}
    {φ₁ : G₁ ≃g G₁} {φ₂ : G₂ ≃g G₂} {ψ : H ≃g H}
    (hinl : ∀ m u, (ψ ^ m) (.inl u) = .inl ((φ₁ ^ m) u))
    (hinr : ∀ m w, (ψ ^ m) (.inr w) = .inr ((φ₂ ^ m) w))
    (h₁ : IsKSymmetricAut G₁ k φ₁) (h₂ : IsKSymmetricAut G₂ k φ₂) :
    IsKSymmetricAut H k ψ := by
  have hpow : ψ ^ k = 1 := RelIso.ext fun
    | .inl u => by rw [hinl, h₁.pow_eq_one]; rfl
    | .inr w => by rw [hinr, h₂.pow_eq_one]; rfl
  refine ⟨h₁.1, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) ?_, fun j x hj₀ hjk heq ↦ ?_⟩
  · have hdiv : orderOf φ₁ ∣ orderOf ψ := orderOf_dvd_of_pow_eq_one (RelIso.ext fun u ↦ by
      have h := congrArg (fun α : H ≃g H ↦ α (.inl u)) (pow_orderOf_eq_one ψ)
      rw [hinl, RelIso.one_apply] at h; exact Sum.inl.inj h)
    rwa [h₁.2.1] at hdiv
  · cases x with
    | inl u => rw [hinl] at heq; exact h₁.2.2 j u hj₀ hjk (Sum.inl.inj heq)
    | inr w => rw [hinr] at heq; exact h₂.2.2 j w hj₀ hjk (Sum.inr.inj heq)

private lemma isKSymmetricAut_of_sigma_pow {ι : Type*} [Nonempty ι] {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} {H : SimpleGraph (Σ i : ι, V i)} {k : ℕ}
    {φ : ∀ i : ι, G i ≃g G i} {ψ : H ≃g H}
    (hpow_apply : ∀ m i u, (ψ ^ m) ⟨i, u⟩ = ⟨i, ((φ i) ^ m) u⟩)
    (hφ : ∀ i : ι, IsKSymmetricAut (G i) k (φ i)) :
    IsKSymmetricAut H k ψ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpow : ψ ^ k = 1 := RelIso.ext fun ⟨i, u⟩ ↦ by rw [hpow_apply, (hφ i).pow_eq_one]; rfl
  refine ⟨(hφ i₀).1, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) ?_,
    fun j ⟨i, u⟩ hj₀ hjk heq ↦ ?_⟩
  · have hdiv : orderOf (φ i₀) ∣ orderOf ψ := orderOf_dvd_of_pow_eq_one (RelIso.ext fun u ↦ by
      have h1 := congrArg (fun α : H ≃g H ↦ α ⟨i₀, u⟩) (pow_orderOf_eq_one ψ)
      rw [hpow_apply] at h1; exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
    rwa [(hφ i₀).2.1] at hdiv
  · rw [hpow_apply, Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact (hφ i).2.2 j u hj₀ hjk heq.2

section Operations

variable {V V₁ V₂ W : Type*}

/-- If $\varphi$ is a $k$-symmetric automorphism of $G$ and $d \mid k$, then $\varphi^{k/d}$ is a
$d$-symmetric automorphism of $G$. -/
theorem IsKSymmetricAut.pow_div {G : SimpleGraph V} {d k : ℕ} {φ : G ≃g G}
    (hdk : d ∣ k) (hφ : IsKSymmetricAut G k φ) : IsKSymmetricAut G d (φ ^ (k / d)) := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdk hφ.1
  have hkd : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hφ.1 hdk) hd
  refine ⟨hd, ?_, fun j v hj₀ hjd ↦ ?_⟩
  · rw [orderOf_pow' φ hkd.ne', hφ.2.1,
      Nat.gcd_eq_right ⟨d, (Nat.div_mul_cancel hdk).symm⟩, Nat.div_div_self hdk hφ.1.ne']
  · rw [← pow_mul]
    exact hφ.2.2 _ v (Nat.mul_pos hkd hj₀)
      ((Nat.mul_lt_mul_of_pos_left hjd hkd).trans_eq (Nat.div_mul_cancel hdk))

/-- If $G$ is $k$-symmetric and $d \mid k$, then $G$ is $d$-symmetric. -/
theorem IsKSymmetric.of_dvd {G : SimpleGraph V} {d k : ℕ}
    (hdk : d ∣ k) (hG : IsKSymmetric G k) : IsKSymmetric G d := by
  obtain ⟨φ, hφ⟩ := isKSymmetric_iff_exists_aut.mp hG
  exact (hφ.pow_div hdk).isKSymmetric

private lemma sumCongr_pow {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ₁ : G₁ ≃g G₁) (φ₂ : G₂ ≃g G₂) (j : ℕ) :
    (Iso.sumCongr φ₁ φ₂) ^ j = Iso.sumCongr (φ₁ ^ j) (φ₂ ^ j) := by
  induction j with
  | zero => ext x; cases x <;> rfl
  | succ j ih => ext x; cases x <;> simp [pow_succ', RelIso.mul_apply, ih]

/-- For $k$-symmetric automorphisms $\varphi_1, \varphi_2$ of $G_1, G_2$, $\varphi_1 + \varphi_2$
is a $k$-symmetric automorphism of $G_1 \oplus_g G_2$. -/
theorem IsKSymmetricAut.sumCongr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    {φ₁ : G₁ ≃g G₁} {φ₂ : G₂ ≃g G₂}
    (h₁ : IsKSymmetricAut G₁ k φ₁) (h₂ : IsKSymmetricAut G₂ k φ₂) :
    IsKSymmetricAut (G₁ ⊕g G₂) k (Iso.sumCongr φ₁ φ₂) :=
  isKSymmetricAut_of_sum_pow (fun m u ↦ by simp [sumCongr_pow])
    (fun m w ↦ by simp [sumCongr_pow]) h₁ h₂

/-- The disjoint union $G_1 \oplus_g G_2$ of two $k$-symmetric graphs is $k$-symmetric. -/
theorem IsKSymmetric.sum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k : ℕ}
    (h₁ : IsKSymmetric G₁ k) (h₂ : IsKSymmetric G₂ k) : IsKSymmetric (G₁ ⊕g G₂) k := by
  obtain ⟨φ₁, hφ₁⟩ := isKSymmetric_iff_exists_aut.mp h₁
  obtain ⟨φ₂, hφ₂⟩ := isKSymmetric_iff_exists_aut.mp h₂
  exact (hφ₁.sumCongr hφ₂).isKSymmetric

/-- Fiberwise automorphism $\sum_{i : \iota} \varphi_i$ of `SimpleGraph.sigmaGraph G`. -/
def sigmaAut {ι : Type*} {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i))
    (φ : ∀ i : ι, G i ≃g G i) : SimpleGraph.sigmaGraph G ≃g SimpleGraph.sigmaGraph G :=
  SimpleGraph.sigmaGraphCongrIso (Equiv.refl ι) φ

theorem sigmaAut_def {ι : Type*} {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i))
    (φ : ∀ i : ι, G i ≃g G i) :
    sigmaAut G φ = SimpleGraph.sigmaGraphCongrIso (Equiv.refl ι) φ := by rfl
@[simp] theorem sigmaAut_apply {ι : Type*} {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i))
    (φ : ∀ i : ι, G i ≃g G i) (i : ι) (u : V i) : sigmaAut G φ ⟨i, u⟩ = ⟨i, φ i u⟩ := by rfl

@[simp] theorem sigmaAut_pow_apply {ι : Type*} {V : ι → Type*} (G : ∀ i : ι, SimpleGraph (V i))
    (φ : ∀ i : ι, G i ≃g G i) (m : ℕ) (i : ι) (u : V i) :
    ((sigmaAut G φ) ^ m) ⟨i, u⟩ = ⟨i, ((φ i) ^ m) u⟩ := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => simp [pow_succ', RelIso.mul_apply, ih]

theorem IsKSymmetricAut.sigmaAut {ι : Type*} [Nonempty ι] {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} {k : ℕ} {φ : ∀ i : ι, G i ≃g G i}
    (hφ : ∀ i : ι, IsKSymmetricAut (G i) k (φ i)) :
    IsKSymmetricAut (SimpleGraph.sigmaGraph G) k (Papers.arxiv_2211_11164.sigmaAut G φ) :=
  isKSymmetricAut_of_sigma_pow (sigmaAut_pow_apply G φ) hφ

/-- A nonempty indexed disjoint union of $k$-symmetric graphs is $k$-symmetric. -/
theorem IsKSymmetric.sigmaGraph {ι : Type*} [Nonempty ι] {V : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (V i)} {k : ℕ} (hG : ∀ i : ι, IsKSymmetric (G i) k) :
    IsKSymmetric (SimpleGraph.sigmaGraph G) k := by
  choose φ hφ using fun i ↦ isKSymmetric_iff_exists_aut.mp (hG i)
  exact (IsKSymmetricAut.sigmaAut hφ).isKSymmetric

/-- Product isomorphism $\varphi \times \psi$ between Cartesian products $G_1 \square H_1$ and
$G_2 \square H_2$. -/
def boxProdCongr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W} {W' : Type*} {H₂ : SimpleGraph W'}
    (φ : G₁ ≃g G₂) (ψ : H₁ ≃g H₂) : G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := φ.toEquiv.prodCongr ψ.toEquiv
  map_rel_iff' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp [boxProd_adj, φ.map_adj_iff, ψ.map_adj_iff, φ.injective.eq_iff, ψ.injective.eq_iff]

theorem boxProdCongr_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W} {W' : Type*} {H₂ : SimpleGraph W'}
    (φ : G₁ ≃g G₂) (ψ : H₁ ≃g H₂) :
    (boxProdCongr φ ψ).toEquiv = φ.toEquiv.prodCongr ψ.toEquiv := by rfl
@[simp] theorem boxProdCongr_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W} {W' : Type*} {H₂ : SimpleGraph W'}
    (φ : G₁ ≃g G₂) (ψ : H₁ ≃g H₂) (x : V₁ × W) : boxProdCongr φ ψ x = (φ x.1, ψ x.2) := by rfl

@[simp] theorem boxProdCongr_pow_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g G) (ψ : H ≃g H) (m : ℕ) (x : V × W) :
    ((boxProdCongr φ ψ) ^ m) x = ((φ ^ m) x.1, (ψ ^ m) x.2) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [pow_succ', RelIso.mul_apply, ih]

/-- For a $k$-symmetric automorphism $\varphi$ of $G$ and nonempty $H$,
$\varphi \times \mathrm{id}_H$ is a $k$-symmetric automorphism of $G \square H$. -/
theorem IsKSymmetricAut.boxProdLeft [Nonempty W] {G : SimpleGraph V} {k : ℕ} {φ : G ≃g G}
    (hφ : IsKSymmetricAut G k φ) (H : SimpleGraph W) :
    IsKSymmetricAut (G □ H) k (boxProdCongr φ (.refl : H ≃g H)) := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  let f : (G ≃g G) →* ((G □ H) ≃g (G □ H)) :=
    { toFun := fun α ↦ boxProdCongr α (.refl : H ≃g H)
      map_one' := RelIso.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ RelIso.ext fun _ ↦ rfl }
  have hfinj : Function.Injective f := fun _ _ hab ↦
    RelIso.ext fun v ↦ congrArg (fun γ ↦ (γ (v, w₀)).1) hab
  refine ⟨hφ.1, ?_, fun j ⟨v, w⟩ hj₀ hjk heq ↦ ?_⟩
  · change orderOf (f φ) = k; rw [orderOf_injective f hfinj φ, hφ.2.1]
  · rw [boxProdCongr_pow_apply, Prod.mk.injEq] at heq; exact hφ.2.2 j v hj₀ hjk heq.1

/-- For any $k$-symmetric graph $G$ and nonempty graph $H$, $G \square H$ is $k$-symmetric. -/
theorem IsKSymmetric.boxProd [Nonempty W] {G : SimpleGraph V} {k : ℕ}
    (hG : IsKSymmetric G k) (H : SimpleGraph W) : IsKSymmetric (G □ H) k := by
  obtain ⟨φ, hφ⟩ := isKSymmetric_iff_exists_aut.mp hG
  exact (hφ.boxProdLeft H).isKSymmetric

theorem IsKSymmetric.boxProdRight [Nonempty V] (G : SimpleGraph V) {H : SimpleGraph W} {k : ℕ}
    (hH : IsKSymmetric H k) : IsKSymmetric (G □ H) k :=
  (Iso.isKSymmetric_iff (SimpleGraph.boxProdComm (G := G) (H := H))).mpr (hH.boxProd G)

end Operations

/-! ### Bases of $k$-symmetric automorphisms -/

section SymmBase

variable {V : Type*} {G : SimpleGraph V} {k : ℕ} {φ : G ≃g G} {B : Set V}

/-- The union $\bigcup_{i=0}^{k-1} \varphi^i(B)$ of the first $k$ images of $B \subseteq V$. -/
def orbitUnion (φ : G ≃g G) (k : ℕ) (B : Set V) : Set V :=
  ⋃ i : Fin k, (⇑(φ ^ (i : ℕ))) '' B

theorem orbitUnion_def (φ : G ≃g G) (k : ℕ) (B : Set V) :
    orbitUnion φ k B = ⋃ i : Fin k, (⇑(φ ^ (i : ℕ))) '' B := by rfl
@[simp] theorem mem_orbitUnion {v : V} :
    v ∈ orbitUnion φ k B ↔ ∃ i : Fin k, v ∈ (⇑(φ ^ (i : ℕ))) '' B := by simp [orbitUnion_def]

/-- Vertex-wise orbit union
$\bigcup_{i=0}^{k-1} \varphi^i(B) = \bigcup_{v \in B} \mathbb{Z}_k \cdot v$. -/
theorem orbitUnion_eq_biUnion_orbit (φ : G ≃g G) (k : ℕ) (B : Set V) :
    orbitUnion φ k B = ⋃ v ∈ B, Set.range (fun i : Fin k ↦ (φ ^ (i : ℕ)) v) := by
  ext w; simp only [mem_orbitUnion, Set.mem_image, Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨i, v, hv, hvw⟩ ↦ ⟨v, hv, i, hvw⟩, fun ⟨v, hv, i, hvw⟩ ↦ ⟨i, v, hv, hvw⟩⟩

/-- A subset $B \subseteq V$ is a *base* of $\varphi$ if $B$ is a minimal subset of $V$ whose $k$
translates $\varphi^0(B), \dots, \varphi^{k-1}(B)$ cover $V$. -/
def IsSymmBase (G : SimpleGraph V) (k : ℕ) (φ : G ≃g G) (B : Set V) : Prop :=
  Minimal (fun S : Set V ↦ orbitUnion φ k S = Set.univ) B

theorem isSymmBase_def (G : SimpleGraph V) (k : ℕ) (φ : G ≃g G) (B : Set V) :
    IsSymmBase G k φ B = Minimal (fun S : Set V ↦ orbitUnion φ k S = Set.univ) B := by rfl
@[simp] theorem isSymmBase_iff :
    IsSymmBase G k φ B ↔
      orbitUnion φ k B = Set.univ ∧ ∀ ⦃S : Set V⦄, orbitUnion φ k S = Set.univ → S ⊆ B → B ⊆ S := by
  rfl

/-- Under a $k$-symmetric automorphism $\varphi$, $B \subseteq V$ is a base if and only if its $k$
translates cover $V$ and are pairwise disjoint. -/
theorem IsKSymmetricAut.isSymmBase_iff_pairwise_disjoint (hφ : IsKSymmetricAut G k φ) :
    IsSymmBase G k φ B ↔
      orbitUnion φ k B = Set.univ ∧
        Pairwise fun i j : Fin k ↦ Disjoint ((⇑(φ ^ (i : ℕ))) '' B) ((⇑(φ ^ (j : ℕ))) '' B) := by
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦ ?_⟩
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this j i hij.symm hvj hvi
        (lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_ne_of_ne hij.symm))
    rcases hvi with ⟨b₁, hb₁, rfl⟩; rcases hvj with ⟨b₂, hb₂, heq⟩
    have hsub : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := (Nat.add_sub_cancel' hlt.le).symm
    set d : ℕ := (j : ℕ) - (i : ℕ)
    have hb₁_eq : b₁ = (φ ^ d) b₂ :=
      (φ ^ (i : ℕ)).injective (by rw [← RelIso.mul_apply, ← pow_add, ← hsub, heq])
    have hb_ne : b₁ ≠ b₂ := fun hsame ↦
      hφ.2.2 d b₂ (Nat.sub_pos_of_lt hlt) (Nat.sub_lt_of_lt j.isLt) (hsame ▸ hb₁_eq.symm)
    have hS_cov : orbitUnion φ k (B \ {b₁}) = Set.univ := by
      ext w; simp only [Set.mem_univ, iff_true, mem_orbitUnion]
      rcases mem_orbitUnion.mp (hcov ▸ Set.mem_univ w) with ⟨m, b, hb, rfl⟩
      by_cases hbb : b = b₁
      · refine ⟨⟨((m : ℕ) + d) % k, Nat.mod_lt _ hφ.1⟩, b₂, ⟨hb₂, hb_ne.symm⟩, ?_⟩
        dsimp; rw [pow_mod_eq_of_pow_eq_one hφ.pow_eq_one, pow_add, RelIso.mul_apply, ← hb₁_eq, hbb]
      · exact ⟨m, b, ⟨hb, hbb⟩, rfl⟩
    exact ((hmin hS_cov Set.sdiff_subset) hb₁).2 rfl
  · rintro ⟨hcov, hdisj⟩
    refine ⟨hcov, fun S hScov hSB b hb ↦ ?_⟩
    let i₀ : Fin k := ⟨0, hφ.1⟩
    rcases mem_orbitUnion.mp (hScov ▸ Set.mem_univ b) with ⟨i, s, hs, his⟩
    have hi0 : i = i₀ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) ⟨s, hSB hs, his⟩ ⟨b, hb, by simp [i₀]⟩
    subst hi0; simpa [i₀] using his ▸ hs

theorem IsKSymmetricAut.pairwise_disjoint_of_isSymmBase (hφ : IsKSymmetricAut G k φ)
    (hB : IsSymmBase G k φ B) :
    Pairwise fun i j : Fin k ↦ Disjoint ((⇑(φ ^ (i : ℕ))) '' B) ((⇑(φ ^ (j : ℕ))) '' B) :=
  (hφ.isSymmBase_iff_pairwise_disjoint.mp hB).2

/-- Canonical orbit equivalence $\mathrm{Fin}\,k \times B \simeq V$ for a base $B$ of $\varphi$. -/
noncomputable def IsKSymmetricAut.symmBaseOrbitEquiv (hφ : IsKSymmetricAut G k φ)
    (hB : IsSymmBase G k φ B) : Fin k × B ≃ V :=
  Equiv.ofBijective (fun p : Fin k × B ↦ (φ ^ (p.1 : ℕ)) p.2.1)
    ⟨by
      rintro ⟨i, b₁, hb₁⟩ ⟨j, b₂, hb₂⟩ heq; dsimp at heq
      have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hφ.pairwise_disjoint_of_isSymmBase hB hne)
          ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq.symm⟩
      subst hij; exact Prod.ext rfl (Subtype.ext ((φ ^ (i : ℕ)).injective heq)),
     fun v ↦ by
      rcases mem_orbitUnion.mp (hB.1 ▸ Set.mem_univ v) with ⟨i, b, hb, rfl⟩
      exact ⟨(i, ⟨b, hb⟩), rfl⟩⟩

@[simp] theorem IsKSymmetricAut.symmBaseOrbitEquiv_apply (hφ : IsKSymmetricAut G k φ)
    (hB : IsSymmBase G k φ B) (p : Fin k × B) :
    hφ.symmBaseOrbitEquiv hB p = (φ ^ (p.1 : ℕ)) p.2.1 := by rfl

theorem IsKSymmetricAut.existsUnique_mem_orbit_of_isSymmBase (hφ : IsKSymmetricAut G k φ)
    (hB : IsSymmBase G k φ B) (v : V) : ∃! j : Fin k, v ∈ (⇑(φ ^ (j : ℕ))) '' B := by
  let p := (hφ.symmBaseOrbitEquiv hB).symm v
  have hp : (φ ^ (p.1 : ℕ)) p.2.1 = v := (hφ.symmBaseOrbitEquiv hB).apply_symm_apply v
  refine ⟨p.1, ⟨p.2.1, p.2.2, hp⟩, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hφ.pairwise_disjoint_of_isSymmBase hB hne) hj ⟨p.2.1, p.2.2, hp⟩

/-- Every $k$-symmetric automorphism $\varphi$ admits a base $B_\varphi \subseteq V$. -/
theorem IsKSymmetricAut.exists_isSymmBase (hφ : IsKSymmetricAut G k φ) :
    ∃ B : Set V, IsSymmBase G k φ B := by
  let r : V → V → Prop := fun u v ↦ ∃ i : Fin k, (φ ^ (i : ℕ)) u = v
  have hr : Equivalence r :=
    { refl := fun u ↦ ⟨⟨0, hφ.1⟩, by simp⟩
      symm := fun ⟨i, hi⟩ ↦ ⟨⟨(k - (i : ℕ)) % k, Nat.mod_lt _ hφ.1⟩, by
        subst hi; dsimp
        rw [pow_mod_eq_of_pow_eq_one hφ.pow_eq_one, ← RelIso.mul_apply, ← pow_add,
          Nat.sub_add_cancel i.isLt.le, hφ.pow_eq_one, RelIso.one_apply]⟩
      trans := fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ⟨⟨((j : ℕ) + (i : ℕ)) % k, Nat.mod_lt _ hφ.1⟩, by
        subst hi; subst hj; dsimp
        rw [pow_mod_eq_of_pow_eq_one hφ.pow_eq_one, pow_add, RelIso.mul_apply]⟩ }
  let s : Setoid V := ⟨r, hr⟩
  refine ⟨Set.range (Quotient.out : Quotient s → V),
    hφ.isSymmBase_iff_pairwise_disjoint.mpr ⟨?_, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩⟩
  · ext v; simp only [Set.mem_univ, iff_true, mem_orbitUnion]
    let q : Quotient s := ⟦v⟧
    rcases Quotient.exact (Quotient.out_eq q) with ⟨i, hi⟩
    exact ⟨i, q.out, ⟨q, rfl⟩, hi⟩
  · rintro v ⟨b₁, ⟨q₁, rfl⟩, rfl⟩ ⟨b₂, ⟨q₂, rfl⟩, heq⟩
    have hq12 : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound (hr.trans ⟨i, rfl⟩ (hr.symm ⟨j, heq⟩))
    subst hq12; exact hij (hφ.injective_orbitMap q₁.out heq.symm)

/-- For any base $B$ of a $k$-symmetric automorphism on a finite graph, $k \cdot |B| = |V|$. -/
theorem IsKSymmetricAut.mul_card_base_eq [Fintype V] [Fintype B]
    (hφ : IsKSymmetricAut G k φ) (hB : IsSymmBase G k φ B) :
    k * Fintype.card B = Fintype.card V := by
  simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (hφ.symmBaseOrbitEquiv hB)

/-- The cardinality of any base $B$ of a $k$-symmetric automorphism on a finite graph is $|V|/k$. -/
theorem IsKSymmetricAut.card_base_eq_div [Fintype V] [Fintype B]
    (hφ : IsKSymmetricAut G k φ) (hB : IsSymmBase G k φ B) :
    Fintype.card B = Fintype.card V / k := by
  rw [← hφ.mul_card_base_eq hB, Nat.mul_div_right _ hφ.1]

theorem IsKSymmetricAut.mul_ncard_base_eq [Fintype V]
    (hφ : IsKSymmetricAut G k φ) (hB : IsSymmBase G k φ B) :
    k * B.ncard = Fintype.card V := by
  classical rw [Set.ncard_eq_toFinset_card']; simpa using hφ.mul_card_base_eq hB

theorem IsKSymmetricAut.ncard_base_eq_div [Fintype V]
    (hφ : IsKSymmetricAut G k φ) (hB : IsSymmBase G k φ B) :
    B.ncard = Fintype.card V / k := by
  rw [← hφ.mul_ncard_base_eq hB, Nat.mul_div_right _ hφ.1]

/-- Every $k$ for which a finite graph $G$ is $k$-symmetric divides $|V|$. -/
theorem IsKSymmetric.dvd_card [Fintype V] (hG : IsKSymmetric G k) : k ∣ Fintype.card V := by
  obtain ⟨α, hα⟩ := isKSymmetric_iff_exists_aut.mp hG
  obtain ⟨S, hS⟩ := hα.exists_isSymmBase
  exact ⟨S.ncard, (hα.mul_ncard_base_eq hS).symm⟩

/-- On a finite $n$-symmetric graph with $n = |V|$, every singleton $\{v_0\}$ is a base. -/
theorem IsKSymmetricAut.isSymmBase_singleton [Fintype V]
    (hφ : IsKSymmetricAut G k φ) (hk : Fintype.card V = k) (v₀ : V) :
    IsSymmBase G k φ {v₀} := by
  subst hk
  refine hφ.isSymmBase_iff_pairwise_disjoint.mpr ⟨?_, fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
  · ext v
    simp only [Set.mem_univ, iff_true, mem_orbitUnion, Set.mem_image, Set.mem_singleton_iff,
      exists_eq_left]
    let i := (hφ.orbitEquivOfCard v₀).symm v
    have hi : hφ.orbitEquivOfCard v₀ i = v := (hφ.orbitEquivOfCard v₀).apply_symm_apply v
    exact ⟨i, by rwa [IsKSymmetricAut.orbitEquivOfCard_apply] at hi⟩
  · rintro _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩
    rw [Set.mem_singleton_iff] at hb₁ hb₂; subst hb₁ hb₂
    exact hij (hφ.injective_orbitMap _ heq.symm)

theorem isSymmBase_botFinRot_singleton_zero (n : ℕ) [NeZero n] :
    IsSymmBase (⊥ : SimpleGraph (Fin n)) n (botFinRot n) {0} :=
  (isKSymmetricAut_botFinRot n).isSymmBase_singleton (Fintype.card_fin n) 0

theorem isSymmBase_completeGraphFinRot_singleton_zero (n : ℕ) [NeZero n] :
    IsSymmBase (completeGraph (Fin n)) n (completeGraphFinRot n) {0} :=
  (isKSymmetricAut_completeGraphFinRot n).isSymmBase_singleton (Fintype.card_fin n) 0

private lemma isSymmBase_of_sigma_pow {ι : Type*} [Nonempty ι] {W : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (W i)} {H : SimpleGraph (Σ i : ι, W i)} {k : ℕ}
    {φ : ∀ i : ι, G i ≃g G i} {B : ∀ i : ι, Set (W i)} {ψ : H ≃g H}
    (hpow_apply : ∀ m i u, (ψ ^ m) ⟨i, u⟩ = ⟨i, ((φ i) ^ m) u⟩)
    (hφ : ∀ i : ι, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : ι, IsSymmBase (G i) k (φ i) (B i)) :
    IsSymmBase H k ψ {x : Σ i : ι, W i | x.2 ∈ B x.1} := by
  refine (isKSymmetricAut_of_sigma_pow hpow_apply hφ).isSymmBase_iff_pairwise_disjoint.mpr ⟨?_, ?_⟩
  · ext ⟨i, u⟩; simp only [Set.mem_univ, iff_true, mem_orbitUnion, Set.mem_image]
    rcases mem_orbitUnion.mp ((hB i).1 ▸ Set.mem_univ u) with ⟨j, b, hb, rfl⟩
    exact ⟨j, ⟨i, b⟩, hb, hpow_apply (j : ℕ) i b⟩
  · intro j₁ j₂ hj; refine Set.disjoint_left.mpr ?_
    rintro ⟨i, u⟩ ⟨⟨i₁, b₁⟩, hb₁, heq₁⟩ ⟨⟨i₂, b₂⟩, hb₂, heq₂⟩
    rw [hpow_apply, Sigma.mk.inj_iff] at heq₁ heq₂
    obtain ⟨hi₁, h₁⟩ := heq₁; obtain ⟨hi₂, h₂⟩ := heq₂
    cases hi₁; cases hi₂; rw [heq_eq_eq] at h₁ h₂
    exact Set.disjoint_left.mp ((hφ _).pairwise_disjoint_of_isSymmBase (hB _) hj)
      ⟨b₁, hb₁, h₁⟩ ⟨b₂, hb₂, h₂⟩

/-- Given bases $B_i$ of $k$-symmetric automorphisms $\varphi_i$ on $G_i$, the sigma union
$\{\langle i, u \rangle \mid u \in B_i\}$ is a base of `sigmaAut G φ` on
`SimpleGraph.sigmaGraph G`. -/
theorem IsSymmBase.sigmaGraph {ι : Type*} [Nonempty ι] {W : ι → Type*}
    {G : ∀ i : ι, SimpleGraph (W i)} {k : ℕ} {φ : ∀ i : ι, G i ≃g G i} {B : ∀ i : ι, Set (W i)}
    (hφ : ∀ i : ι, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : ι, IsSymmBase (G i) k (φ i) (B i)) :
    IsSymmBase (SimpleGraph.sigmaGraph G) k
      (Papers.arxiv_2211_11164.sigmaAut G φ) {x : Σ i : ι, W i | x.2 ∈ B x.1} :=
  isSymmBase_of_sigma_pow (sigmaAut_pow_apply G φ) hφ hB

private lemma isSymmBase_petersen_pair (r : Fin 5) :
    IsSymmBase petersenGraph 5 petersenRot5 {(0, false), (r, true)} := by
  refine isKSymmetricAut_petersenRot5.isSymmBase_iff_pairwise_disjoint.mpr ⟨?_, ?_⟩
  · ext ⟨i, b⟩
    simp only [Set.mem_univ, iff_true, mem_orbitUnion, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    cases b
    · exact ⟨i, (0, false), Or.inl rfl, by fin_cases i <;> decide⟩
    · exact ⟨i - r, (r, true), Or.inr rfl, by fin_cases i <;> fin_cases r <;> decide⟩
  · intro i j hij; refine Set.disjoint_left.mpr ?_
    rintro x ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb₁ hb₂
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
      simp only [petersenRot5_pow_apply, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
        zero_add] at heq
    · exact hij (by fin_cases i <;> fin_cases j <;> simp_all [Fin.ofNat])
    · exact hij (by fin_cases i <;> fin_cases j <;> simp_all [Fin.ofNat])

/-- First two-element base $\{(0, \mathrm{false}), (0, \mathrm{true})\}$ of `petersenRot5`
(adjacent spoke pair). -/
def petersenBaseSpoke : Set (Fin 5 × Bool) := {(0, false), (0, true)}
theorem petersenBaseSpoke_def :
    petersenBaseSpoke = ({(0, false), (0, true)} : Set (Fin 5 × Bool)) := by rfl

/-- Second two-element base $\{(0, \mathrm{false}), (1, \mathrm{true})\}$ of `petersenRot5`
(non-adjacent outer-inner pair). -/
def petersenBaseSkew : Set (Fin 5 × Bool) := {(0, false), (1, true)}
theorem petersenBaseSkew_def :
    petersenBaseSkew = ({(0, false), (1, true)} : Set (Fin 5 × Bool)) := by rfl

/-- `petersenBaseSpoke` is a base of `petersenRot5`. -/
theorem isSymmBase_petersenBaseSpoke :
    IsSymmBase petersenGraph 5 petersenRot5 petersenBaseSpoke := isSymmBase_petersen_pair 0

/-- `petersenBaseSkew` is a second, distinct base of `petersenRot5`. -/
theorem isSymmBase_petersenBaseSkew :
    IsSymmBase petersenGraph 5 petersenRot5 petersenBaseSkew := isSymmBase_petersen_pair 1

theorem petersenBaseSpoke_ne_petersenBaseSkew : petersenBaseSpoke ≠ petersenBaseSkew := fun h ↦ by
  have hmem : ((0 : Fin 5), true) ∈ petersenBaseSkew := h ▸ Or.inr rfl
  simp [petersenBaseSkew_def] at hmem

end SymmBase

/-! ### $k$-symmetric joins, indexed $k$-symmetric joins, and $5$-cycle join examples -/

private lemma exists_orbit_pair_shift {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {φ₁ : G₁ ≃g G₁}
    {B₁ : Set V₁} {G₂ : SimpleGraph V₂} {φ₂ : G₂ ≃g G₂} {B₂ : Set V₂} {k : ℕ}
    (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) {u : V₁} {w : V₂} :
    (∃ j : Fin k, φ₁ u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁ ∧ φ₂ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂) ↔
      (∃ j : Fin k, u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁ ∧ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂) := by
  constructor
  · rintro ⟨j, ⟨b₁, hb₁, hub₁⟩, ⟨b₂, hb₂, hwb₂⟩⟩
    have hk : 0 < k := j.pos
    have hmod : ((j : ℕ) + (k - 1) + 1) % k = (j : ℕ) := by
      rw [Nat.add_assoc, Nat.sub_add_cancel hk, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    refine ⟨⟨((j : ℕ) + (k - 1)) % k, Nat.mod_lt _ hk⟩,
      ⟨b₁, hb₁, φ₁.injective ?_⟩, ⟨b₂, hb₂, φ₂.injective ?_⟩⟩
    · dsimp
      rw [pow_mod_eq_of_pow_eq_one h₁, ← RelIso.mul_apply, ← pow_succ',
        ← pow_mod_eq_of_pow_eq_one h₁, hmod, hub₁]
    · dsimp
      rw [pow_mod_eq_of_pow_eq_one h₂, ← RelIso.mul_apply, ← pow_succ',
        ← pow_mod_eq_of_pow_eq_one h₂, hmod, hwb₂]
  · rintro ⟨j, ⟨b₁, hb₁, rfl⟩, ⟨b₂, hb₂, rfl⟩⟩
    exact ⟨⟨((j : ℕ) + 1) % k, Nat.mod_lt _ j.pos⟩,
      ⟨b₁, hb₁, by dsimp; rw [pow_mod_eq_of_pow_eq_one h₁, pow_succ', RelIso.mul_apply]⟩,
      ⟨b₂, hb₂, by dsimp; rw [pow_mod_eq_of_pow_eq_one h₂, pow_succ', RelIso.mul_apply]⟩⟩

section BinaryJoin
variable {V₁ V₂ : Type*} {k : ℕ} {G₁ : SimpleGraph V₁} {φ₁ : G₁ ≃g G₁} {B₁ : Set V₁}
  {G₂ : SimpleGraph V₂} {φ₂ : G₂ ≃g G₂} {B₂ : Set V₂}

/-- The *$k$-symmetric join* $(G_1, \varphi_1, B_1) \vee_k (G_2, \varphi_2, B_2)$ on
$V_1 \oplus V_2$, joining every vertex in $\varphi_1^j(B_1)$ to every vertex in $\varphi_2^j(B_2)$
for each $j \in \mathrm{Fin}\,k$. -/
def kSymmJoin (k : ℕ) (G₁ : SimpleGraph V₁) (φ₁ : G₁ ≃g G₁) (B₁ : Set V₁)
    (G₂ : SimpleGraph V₂) (φ₂ : G₂ ≃g G₂) (B₂ : Set V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | .inl u, .inl v => G₁.Adj u v | .inr u, .inr v => G₂.Adj u v
    | .inl u, .inr w | .inr w, .inl u =>
        ∃ j : Fin k, u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁ ∧ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂
  symm.symm
    | .inl _, .inl _ => G₁.adj_symm | .inr _, .inr _ => G₂.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl | .inl u => G₁.loopless.irrefl u | .inr w => G₂.loopless.irrefl w
theorem kSymmJoin_def (k : ℕ) (G₁ : SimpleGraph V₁) (φ₁ : G₁ ≃g G₁) (B₁ : Set V₁)
    (G₂ : SimpleGraph V₂) (φ₂ : G₂ ≃g G₂) (B₂ : Set V₂) :
    (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G₁.Adj u v | .inr u, .inr v => G₂.Adj u v
      | .inl u, .inr w | .inr w, .inl u =>
          ∃ j : Fin k, u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁ ∧ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂ := by rfl
@[simp] theorem kSymmJoin_adj_inl {u v : V₁} :
    (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂).Adj (.inl u) (.inl v) ↔ G₁.Adj u v := by rfl
@[simp] theorem kSymmJoin_adj_inr {u v : V₂} :
    (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂).Adj (.inr u) (.inr v) ↔ G₂.Adj u v := by rfl
@[simp] theorem kSymmJoin_adj_inl_inr {u : V₁} {w : V₂} :
    (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂).Adj (.inl u) (.inr w) ↔
      ∃ j : Fin k, u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁ ∧ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂ := by rfl
@[simp] theorem kSymmJoin_adj_inr_inl {w : V₂} {u : V₁} :
    (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂).Adj (.inr w) (.inl u) ↔
      ∃ j : Fin k, u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁ ∧ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂ := by rfl

theorem kSymmJoin_adj_inl_inr_of_mem_orbit (hφ₁ : IsKSymmetricAut G₁ k φ₁)
    (hB₁ : IsSymmBase G₁ k φ₁ B₁) {j : Fin k} {u : V₁} (hu : u ∈ (⇑(φ₁ ^ (j : ℕ))) '' B₁)
    {w : V₂} :
    (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂).Adj (.inl u) (.inr w) ↔ w ∈ (⇑(φ₂ ^ (j : ℕ))) '' B₂ := by
  rw [kSymmJoin_adj_inl_inr]; refine ⟨fun ⟨j', hu', hw'⟩ ↦ ?_, fun hw ↦ ⟨j, hu, hw⟩⟩
  have hjj' : j' = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hφ₁.pairwise_disjoint_of_isSymmBase hB₁ hne) hu' hu
  exact hjj' ▸ hw'

/-- The sum automorphism $\varphi_1 + \varphi_2$ acting on a $k$-symmetric join whenever
$\varphi_1^k = 1$ and $\varphi_2^k = 1$. -/
def kSymmJoinAut (B₁ : Set V₁) (B₂ : Set V₂) (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) :
    kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂ ≃g kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂ where
  toEquiv := φ₁.toEquiv.sumCongr φ₂.toEquiv
  map_rel_iff' := by
    rintro (u | w) (u' | w')
    · exact φ₁.map_adj_iff
    · exact exists_orbit_pair_shift h₁ h₂
    · exact exists_orbit_pair_shift h₁ h₂
    · exact φ₂.map_adj_iff
theorem kSymmJoinAut_def (B₁ : Set V₁) (B₂ : Set V₂) (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) :
    (kSymmJoinAut B₁ B₂ h₁ h₂).toEquiv = φ₁.toEquiv.sumCongr φ₂.toEquiv := by rfl
@[simp] theorem kSymmJoinAut_apply_inl (B₁ : Set V₁) (B₂ : Set V₂)
    (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) (u : V₁) :
    kSymmJoinAut B₁ B₂ h₁ h₂ (.inl u) = .inl (φ₁ u) := by rfl
@[simp] theorem kSymmJoinAut_apply_inr (B₁ : Set V₁) (B₂ : Set V₂)
    (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) (w : V₂) :
    kSymmJoinAut B₁ B₂ h₁ h₂ (.inr w) = .inr (φ₂ w) := by rfl
@[simp] theorem kSymmJoinAut_pow_apply_inl (B₁ : Set V₁) (B₂ : Set V₂)
    (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) (m : ℕ) (u : V₁) :
    ((kSymmJoinAut B₁ B₂ h₁ h₂) ^ m) (.inl u) = .inl ((φ₁ ^ m) u) := by
  induction m with | zero => rfl | succ m ih => simp [pow_succ', RelIso.mul_apply, ih]
@[simp] theorem kSymmJoinAut_pow_apply_inr (B₁ : Set V₁) (B₂ : Set V₂)
    (h₁ : φ₁ ^ k = 1) (h₂ : φ₂ ^ k = 1) (m : ℕ) (w : V₂) :
    ((kSymmJoinAut B₁ B₂ h₁ h₂) ^ m) (.inr w) = .inr ((φ₂ ^ m) w) := by
  induction m with | zero => rfl | succ m ih => simp [pow_succ', RelIso.mul_apply, ih]

/-- The $k$-symmetric join preserves $k$-symmetry via $\varphi_1 + \varphi_2$. -/
theorem IsKSymmetricAut.kSymmJoinAut (B₁ : Set V₁) (B₂ : Set V₂)
    (h₁ : IsKSymmetricAut G₁ k φ₁) (h₂ : IsKSymmetricAut G₂ k φ₂) :
    IsKSymmetricAut (kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂) k
      (Papers.arxiv_2211_11164.kSymmJoinAut B₁ B₂ h₁.pow_eq_one h₂.pow_eq_one) :=
  isKSymmetricAut_of_sum_pow
    (kSymmJoinAut_pow_apply_inl B₁ B₂ h₁.pow_eq_one h₂.pow_eq_one)
    (kSymmJoinAut_pow_apply_inr B₁ B₂ h₁.pow_eq_one h₂.pow_eq_one) h₁ h₂
theorem IsKSymmetric.kSymmJoin (B₁ : Set V₁) (B₂ : Set V₂)
    (h₁ : IsKSymmetricAut G₁ k φ₁) (h₂ : IsKSymmetricAut G₂ k φ₂) :
    IsKSymmetric (Papers.arxiv_2211_11164.kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂) k :=
  (h₁.kSymmJoinAut B₁ B₂ h₂).isKSymmetric

/-- If $B_1, B_2$ are bases of $\varphi_1, \varphi_2$, then $B_1 \sqcup B_2$ is a base of
$\varphi_1 + \varphi_2$ on $(G_1, \varphi_1, B_1) \vee_k (G_2, \varphi_2, B_2)$. -/
theorem IsSymmBase.kSymmJoin (hφ₁ : IsKSymmetricAut G₁ k φ₁) (hB₁ : IsSymmBase G₁ k φ₁ B₁)
    (hφ₂ : IsKSymmetricAut G₂ k φ₂) (hB₂ : IsSymmBase G₂ k φ₂ B₂) :
    IsSymmBase (Papers.arxiv_2211_11164.kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂) k
      (kSymmJoinAut B₁ B₂ hφ₁.pow_eq_one hφ₂.pow_eq_one)
      ((Sum.inl '' B₁) ∪ (Sum.inr '' B₂)) := by
  refine (hφ₁.kSymmJoinAut B₁ B₂ hφ₂).isSymmBase_iff_pairwise_disjoint.mpr ⟨?_, ?_⟩
  · ext (u | w) <;> simp only [Set.mem_univ, iff_true, mem_orbitUnion, Set.mem_image]
    · rcases mem_orbitUnion.mp (hB₁.1 ▸ Set.mem_univ u) with ⟨j, b₁, hb₁, rfl⟩
      exact ⟨j, .inl b₁, Or.inl ⟨b₁, hb₁, rfl⟩, by simp⟩
    · rcases mem_orbitUnion.mp (hB₂.1 ▸ Set.mem_univ w) with ⟨j, b₂, hb₂, rfl⟩
      exact ⟨j, .inr b₂, Or.inr ⟨b₂, hb₂, rfl⟩, by simp⟩
  · intro i j hij; refine Set.disjoint_left.mpr ?_
    rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    rcases hy₁ with ⟨b₁, hb₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩ <;>
      rcases hy₂ with ⟨b₂, hb₂, rfl⟩ | ⟨b₂, hb₂, rfl⟩ <;>
      simp only [kSymmJoinAut_pow_apply_inl, kSymmJoinAut_pow_apply_inr, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at heq
    · exact Set.disjoint_left.mp (hφ₁.pairwise_disjoint_of_isSymmBase hB₁ hij)
        ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩
    · exact Set.disjoint_left.mp (hφ₂.pairwise_disjoint_of_isSymmBase hB₂ hij)
        ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩

/-- At $k = 1$ with identity automorphisms and universal bases, the $1$-symmetric join equals the
standard complete graph join $G_1 \vee G_2$. -/
theorem kSymmJoin_one_eq_join (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    kSymmJoin 1 G₁ .refl Set.univ G₂ .refl Set.univ = G₁.join G₂ := by
  ext (u | w) (u' | w') <;> simp
end BinaryJoin

section FamilyJoin
variable {ι : Type*} {V : ι → Type*} {k : ℕ} {G : ∀ i : ι, SimpleGraph (V i)}
  {φ : ∀ i : ι, G i ≃g G i} {B : ∀ i : ι, Set (V i)}

/-- Indexed $l$-fold $k$-symmetric join $G_1 \vee_k \cdots \vee_k G_l$ on
$\Sigma i : \iota, V_i$. -/
def kSymmJoinFamily (k : ℕ) (G : ∀ i : ι, SimpleGraph (V i)) (φ : ∀ i : ι, G i ≃g G i)
    (B : ∀ i : ι, Set (V i)) : SimpleGraph (Σ i : ι, V i) where
  Adj x y := (∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2) ∨
    (x.1 ≠ y.1 ∧ ∃ j : Fin k, x.2 ∈ (⇑((φ x.1) ^ (j : ℕ))) '' (B x.1) ∧
      y.2 ∈ (⇑((φ y.1) ^ (j : ℕ))) '' (B y.1))
  symm.symm := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ (⟨h, hadj⟩ | ⟨hne, j, hu₁, hu₂⟩)
    · cases h; exact Or.inl ⟨rfl, hadj.symm⟩
    · exact Or.inr ⟨hne.symm, j, hu₂, hu₁⟩
  loopless.irrefl := fun ⟨i, u⟩ h ↦
    h.elim (fun ⟨_, hadj⟩ ↦ (G i).loopless.irrefl u hadj) (fun ⟨hne, _⟩ ↦ hne rfl)
theorem kSymmJoinFamily_def (k : ℕ) (G : ∀ i : ι, SimpleGraph (V i)) (φ : ∀ i : ι, G i ≃g G i)
    (B : ∀ i : ι, Set (V i)) (x y : Σ i : ι, V i) :
    (kSymmJoinFamily k G φ B).Adj x y = ((∃ h : x.1 = y.1, (G y.1).Adj (h ▸ x.2) y.2) ∨
      (x.1 ≠ y.1 ∧ ∃ j : Fin k, x.2 ∈ (⇑((φ x.1) ^ (j : ℕ))) '' (B x.1) ∧
        y.2 ∈ (⇑((φ y.1) ^ (j : ℕ))) '' (B y.1))) := by rfl
@[simp] theorem kSymmJoinFamily_adj_mk_same {i : ι} {u v : V i} :
    (kSymmJoinFamily k G φ B).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).Adj u v := by simp [kSymmJoinFamily_def]
@[simp] theorem kSymmJoinFamily_adj_mk_of_ne {i i' : ι} (h : i ≠ i') {u : V i} {w : V i'} :
    (kSymmJoinFamily k G φ B).Adj ⟨i, u⟩ ⟨i', w⟩ ↔
      ∃ j : Fin k, u ∈ (⇑((φ i) ^ (j : ℕ))) '' (B i) ∧ w ∈ (⇑((φ i') ^ (j : ℕ))) '' (B i') := by
  simp [kSymmJoinFamily_def, h]

theorem kSymmJoinFamily_adj_mk_of_ne_of_mem_orbit {i i' : ι} (hne : i ≠ i')
    (hφ : IsKSymmetricAut (G i) k (φ i)) (hB : IsSymmBase (G i) k (φ i) (B i))
    {j : Fin k} {u : V i} (hu : u ∈ (⇑((φ i) ^ (j : ℕ))) '' (B i)) {w : V i'} :
    (kSymmJoinFamily k G φ B).Adj ⟨i, u⟩ ⟨i', w⟩ ↔ w ∈ (⇑((φ i') ^ (j : ℕ))) '' (B i') := by
  rw [kSymmJoinFamily_adj_mk_of_ne hne]; refine ⟨fun ⟨j', hu', hw'⟩ ↦ ?_, fun hw ↦ ⟨j, hu, hw⟩⟩
  have hjj' : j' = j := by
    by_contra hne'; exact Set.disjoint_left.mp (hφ.pairwise_disjoint_of_isSymmBase hB hne') hu' hu
  exact hjj' ▸ hw'

/-- Fiberwise automorphism $\sum_{i : \iota} \varphi_i$ acting on `kSymmJoinFamily`. -/
def kSymmJoinFamilyAut (B : ∀ i : ι, Set (V i)) (hpow : ∀ i : ι, (φ i) ^ k = 1) :
    kSymmJoinFamily k G φ B ≃g kSymmJoinFamily k G φ B where
  toFun x := ⟨x.1, φ x.1 x.2⟩; invFun x := ⟨x.1, (φ x.1).symm x.2⟩
  left_inv x := by rcases x with ⟨i, u⟩; simp
  right_inv x := by rcases x with ⟨i, u⟩; simp
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨i', w⟩
    by_cases hij : i = i'
    · subst hij; simp [(φ i).map_adj_iff]
    · change (kSymmJoinFamily k G φ B).Adj ⟨i, φ i u⟩ ⟨i', φ i' w⟩ ↔
        (kSymmJoinFamily k G φ B).Adj ⟨i, u⟩ ⟨i', w⟩
      rw [kSymmJoinFamily_adj_mk_of_ne hij, kSymmJoinFamily_adj_mk_of_ne hij]
      exact exists_orbit_pair_shift (hpow i) (hpow i')
theorem kSymmJoinFamilyAut_def (B : ∀ i : ι, Set (V i)) (hpow : ∀ i : ι, (φ i) ^ k = 1)
    (x : Σ i : ι, V i) : kSymmJoinFamilyAut B hpow x = ⟨x.1, φ x.1 x.2⟩ := by rfl
@[simp] theorem kSymmJoinFamilyAut_apply (B : ∀ i : ι, Set (V i)) (hpow : ∀ i : ι, (φ i) ^ k = 1)
    (i : ι) (u : V i) : kSymmJoinFamilyAut B hpow ⟨i, u⟩ = ⟨i, φ i u⟩ := by rfl
@[simp] theorem kSymmJoinFamilyAut_pow_apply (B : ∀ i : ι, Set (V i))
    (hpow : ∀ i : ι, (φ i) ^ k = 1) (m : ℕ) (i : ι) (u : V i) :
    ((kSymmJoinFamilyAut B hpow) ^ m) ⟨i, u⟩ = ⟨i, ((φ i) ^ m) u⟩ := by
  induction m with | zero => rfl | succ m ih => simp [pow_succ', RelIso.mul_apply, ih]

theorem IsKSymmetricAut.kSymmJoinFamilyAut [Nonempty ι] (B : ∀ i : ι, Set (V i))
    (hφ : ∀ i : ι, IsKSymmetricAut (G i) k (φ i)) :
    IsKSymmetricAut (kSymmJoinFamily k G φ B) k
      (Papers.arxiv_2211_11164.kSymmJoinFamilyAut B (fun i ↦ (hφ i).pow_eq_one)) :=
  isKSymmetricAut_of_sigma_pow (kSymmJoinFamilyAut_pow_apply B (fun i ↦ (hφ i).pow_eq_one)) hφ
theorem IsSymmBase.kSymmJoinFamily [Nonempty ι]
    (hφ : ∀ i : ι, IsKSymmetricAut (G i) k (φ i))
    (hB : ∀ i : ι, IsSymmBase (G i) k (φ i) (B i)) :
    IsSymmBase (Papers.arxiv_2211_11164.kSymmJoinFamily k G φ B) k
      (kSymmJoinFamilyAut B (fun i ↦ (hφ i).pow_eq_one)) {x : Σ i : ι, V i | x.2 ∈ B x.1} :=
  isSymmBase_of_sigma_pow (kSymmJoinFamilyAut_pow_apply B (fun i ↦ (hφ i).pow_eq_one)) hφ hB
end FamilyJoin

section CycleFiveJoins
/-- Two-element vertex family on $\mathrm{Fin}\,2$. -/
abbrev finTwoVertex.{u} (W₁ W₂ : Type u) : Fin 2 → Type u | 0 => W₁ | 1 => W₂
/-- Two-element graph family on $\mathrm{Fin}\,2$. -/
abbrev finTwoGraph.{u} {W₁ W₂ : Type u} (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) :
    ∀ i : Fin 2, SimpleGraph (finTwoVertex W₁ W₂ i) | 0 => G₁ | 1 => G₂
theorem finTwoGraph_zero.{u} {W₁ W₂ : Type u} (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) :
    finTwoGraph G₁ G₂ 0 = G₁ := by rfl
theorem finTwoGraph_one.{u} {W₁ W₂ : Type u} (G₁ : SimpleGraph W₁) (G₂ : SimpleGraph W₂) :
    finTwoGraph G₁ G₂ 1 = G₂ := by rfl
/-- Two-element automorphism family on $\mathrm{Fin}\,2$. -/
def finTwoAut.{u} {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ₁ : G₁ ≃g G₁) (φ₂ : G₂ ≃g G₂) :
    ∀ i : Fin 2, finTwoGraph G₁ G₂ i ≃g finTwoGraph G₁ G₂ i | 0 => φ₁ | 1 => φ₂
@[simp] theorem finTwoAut_zero.{u} {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ₁ : G₁ ≃g G₁) (φ₂ : G₂ ≃g G₂) : finTwoAut φ₁ φ₂ 0 = φ₁ := by rfl
@[simp] theorem finTwoAut_one.{u} {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ₁ : G₁ ≃g G₁) (φ₂ : G₂ ≃g G₂) : finTwoAut φ₁ φ₂ 1 = φ₂ := by rfl
/-- Two-element base family on $\mathrm{Fin}\,2$. -/
def finTwoBase.{u} {W₁ W₂ : Type u} (B₁ : Set W₁) (B₂ : Set W₂) :
    ∀ i : Fin 2, Set (finTwoVertex W₁ W₂ i) | 0 => B₁ | 1 => B₂
@[simp] theorem finTwoBase_zero.{u} {W₁ W₂ : Type u} (B₁ : Set W₁) (B₂ : Set W₂) :
    finTwoBase B₁ B₂ 0 = B₁ := by rfl
@[simp] theorem finTwoBase_one.{u} {W₁ W₂ : Type u} (B₁ : Set W₁) (B₂ : Set W₂) :
    finTwoBase B₁ B₂ 1 = B₂ := by rfl

/-- `kSymmJoinFamily` over $\mathrm{Fin}\,2$ is canonically isomorphic to binary `kSymmJoin`. -/
def kSymmJoinFamilyFinTwoIso.{u} {W₁ W₂ : Type u} (k : ℕ)
    (G₁ : SimpleGraph W₁) (φ₁ : G₁ ≃g G₁) (B₁ : Set W₁)
    (G₂ : SimpleGraph W₂) (φ₂ : G₂ ≃g G₂) (B₂ : Set W₂) :
    kSymmJoinFamily k (finTwoGraph G₁ G₂) (finTwoAut φ₁ φ₂) (finTwoBase B₁ B₂) ≃g
      kSymmJoin k G₁ φ₁ B₁ G₂ φ₂ B₂ :=
  SimpleGraph.Iso.symm
    { toFun := fun | .inl u => ⟨0, u⟩ | .inr w => ⟨1, w⟩
      invFun := fun | ⟨0, u⟩ => .inl u | ⟨1, w⟩ => .inr w
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨i, u⟩ ↦ by fin_cases i <;> rfl
      map_rel_iff' := by
        rintro (u | w) (u' | w')
        · exact kSymmJoinFamily_adj_mk_same
        · exact kSymmJoinFamily_adj_mk_of_ne (by decide)
        · exact (kSymmJoinFamily_adj_mk_of_ne (by decide)).trans (exists_congr fun _ ↦ and_comm)
        · exact kSymmJoinFamily_adj_mk_same }

/-- Unit rotational automorphism $i \mapsto i + 1$ of $C_5$ (`cycleGraph 5`),
corresponding to $(1, 2, 3, 4, 5)$. -/
def cycle5Rot1 : cycleGraph 5 ≃g cycleGraph 5 where
  toEquiv := Equiv.addRight (1 : Fin 5)
  map_rel_iff' := by intro u v; simp [cycleGraph_adj]
theorem cycle5Rot1_def : cycle5Rot1.toEquiv = Equiv.addRight (1 : Fin 5) := by rfl
@[simp] theorem cycle5Rot1_apply (i : Fin 5) : cycle5Rot1 i = i + 1 := by rfl
@[simp] theorem cycle5Rot1_pow_apply (m : ℕ) (i : Fin 5) : (cycle5Rot1 ^ m) i = i + Fin.ofNat 5 m :=
  fin_add_one_pow cycle5Rot1_apply m i

/-- Double-step rotational automorphism $i \mapsto i + 2$ of $C_5$, corresponding to
$(1, 3, 5, 2, 4)$. -/
def cycle5Rot2 : cycleGraph 5 ≃g cycleGraph 5 := cycle5Rot1 ^ 2
theorem cycle5Rot2_def : cycle5Rot2 = cycle5Rot1 ^ 2 := by rfl
@[simp] theorem cycle5Rot2_apply (i : Fin 5) : cycle5Rot2 i = i + 2 := by
  rw [cycle5Rot2_def, cycle5Rot1_pow_apply]; rfl
@[simp] theorem cycle5Rot2_pow_apply (m : ℕ) (i : Fin 5) :
    (cycle5Rot2 ^ m) i = i + Fin.ofNat 5 (2 * m) := by
  rw [cycle5Rot2_def, ← pow_mul, cycle5Rot1_pow_apply]

theorem isKSymmetricAut_cycle5Rot1 : IsKSymmetricAut (cycleGraph 5) 5 cycle5Rot1 :=
  isKSymmetricAut_of_fin_add_one cycle5Rot1_apply
theorem isSymmBase_cycle5Rot1_zero : IsSymmBase (cycleGraph 5) 5 cycle5Rot1 {0} :=
  isKSymmetricAut_cycle5Rot1.isSymmBase_singleton (Fintype.card_fin 5) 0
theorem isKSymmetricAut_cycle5Rot2 : IsKSymmetricAut (cycleGraph 5) 5 cycle5Rot2 := by
  refine isKSymmetricAut_of_pow_eq_one (by decide) (by ext i; fin_cases i <;> decide) ?_
  intro j i hj₀ hj₅ heq; rw [cycle5Rot2_pow_apply, add_eq_left] at heq
  have hval : (2 * j) % 5 = 0 := congrArg Fin.val heq; omega
theorem isSymmBase_cycle5Rot2_zero : IsSymmBase (cycleGraph 5) 5 cycle5Rot2 {0} :=
  isKSymmetricAut_cycle5Rot2.isSymmBase_singleton (Fintype.card_fin 5) 0

/-- Joining two $5$-cycles with $(1, 2, 3, 4, 5)$ and base $\{0\}$ yields $C_5 \square K_2$. -/
def c5JoinSameIsoBoxProd :
    kSymmJoin 5 (cycleGraph 5) cycle5Rot1 {0} (cycleGraph 5) cycle5Rot1 {0} ≃g
      cycleGraph 5 □ completeGraph (Fin 2) where
  toEquiv :=
    { toFun := fun | .inl i => (i, 0) | .inr i => (i, 1)
      invFun := fun x ↦ if x.2 = 0 then .inl x.1 else .inr x.1
      left_inv := fun x ↦ by cases x <;> simp
      right_inv := fun ⟨i, b⟩ ↦ by fin_cases b <;> simp }
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change (cycleGraph 5 □ completeGraph (Fin 2)).Adj (i, 0) (j, 0) ↔ _; simp [boxProd_adj]
    · change (cycleGraph 5 □ completeGraph (Fin 2)).Adj (i, 0) (j, 1) ↔ _
      simp only [boxProd_adj, kSymmJoin_adj_inl_inr, Set.mem_image, Set.mem_singleton_iff,
        exists_eq_left, cycle5Rot1_pow_apply, zero_add, completeGraph_eq_top, top_adj, ne_eq]
      fin_cases i <;> fin_cases j <;> decide
    · change (cycleGraph 5 □ completeGraph (Fin 2)).Adj (i, 1) (j, 0) ↔ _
      simp only [boxProd_adj, kSymmJoin_adj_inr_inl, Set.mem_image, Set.mem_singleton_iff,
        exists_eq_left, cycle5Rot1_pow_apply, zero_add, completeGraph_eq_top, top_adj, ne_eq]
      fin_cases i <;> fin_cases j <;> decide
    · change (cycleGraph 5 □ completeGraph (Fin 2)).Adj (i, 1) (j, 1) ↔ _; simp [boxProd_adj]
theorem c5JoinSameIsoBoxProd_def (x : Fin 5 ⊕ Fin 5) :
    c5JoinSameIsoBoxProd x = match x with | .inl i => (i, 0) | .inr i => (i, 1) := by rfl

/-- Joining two $5$-cycles with $(1, 2, 3, 4, 5)$ and $(1, 3, 5, 2, 4)$ yields the Petersen
graph. -/
def c5JoinSkewIsoPetersen :
    kSymmJoin 5 (cycleGraph 5) cycle5Rot1 {0} (cycleGraph 5) cycle5Rot2 {0} ≃g petersenGraph where
  toEquiv :=
    { toFun := fun | .inl i => (i, false) | .inr w => (3 * w, true)
      invFun := fun | (i, false) => .inl i | (k, true) => .inr (2 * k)
      left_inv := fun
        | .inl _ => rfl
        | .inr w => by change Sum.inr (2 * (3 * w)) = Sum.inr w; fin_cases w <;> decide
      right_inv := fun
        | (_, false) => rfl
        | (i, true) => by change (3 * (2 * i), true) = (i, true); fin_cases i <;> decide }
  map_rel_iff' := by
    rintro (i | i) (j | j)
    · change petersenGraph.Adj (i, false) (j, false) ↔ _
      simp only [kSymmJoin_adj_inl, petersenGraph_adj, cycleGraph_adj]
      fin_cases i <;> fin_cases j <;> decide
    · change petersenGraph.Adj (i, false) (3 * j, true) ↔ _
      simp only [kSymmJoin_adj_inl_inr, Set.mem_image, Set.mem_singleton_iff, exists_eq_left,
        cycle5Rot1_pow_apply, cycle5Rot2_pow_apply, zero_add, petersenGraph_adj]
      fin_cases i <;> fin_cases j <;> decide
    · change petersenGraph.Adj (3 * i, true) (j, false) ↔ _
      simp only [kSymmJoin_adj_inr_inl, Set.mem_image, Set.mem_singleton_iff, exists_eq_left,
        cycle5Rot1_pow_apply, cycle5Rot2_pow_apply, zero_add, petersenGraph_adj]
      fin_cases i <;> fin_cases j <;> decide
    · change petersenGraph.Adj (3 * i, true) (3 * j, true) ↔ _
      simp only [kSymmJoin_adj_inr, petersenGraph_adj, cycleGraph_adj]
      fin_cases i <;> fin_cases j <;> decide
theorem c5JoinSkewIsoPetersen_def (x : Fin 5 ⊕ Fin 5) :
    c5JoinSkewIsoPetersen x = match x with | .inl i => (i, false) | .inr w => (3 * w, true) := by
  rfl

private def prismTenCycle : Fin 10 → Fin 5 × Fin 2
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0) | 3 => (3, 0) | 4 => (4, 0)
  | 5 => (4, 1) | 6 => (3, 1) | 7 => (2, 1) | 8 => (1, 1) | 9 => (0, 1)

/-- The prism graph $C_5 \square K_2$ is Hamiltonian. -/
theorem isHamiltonian_c5_boxProd_k2 : (cycleGraph 5 □ completeGraph (Fin 2)).IsHamiltonian := by
  have hcard : Fintype.card (Fin 5 × Fin 2) = 10 := by decide
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega), hcard]
  have hinj : Function.Injective prismTenCycle := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hstep : ∀ i : Fin 10,
      (cycleGraph 5 □ completeGraph (Fin 2)).Adj (prismTenCycle i) (prismTenCycle (i + 1)) := by
    intro i; simp only [boxProd_adj, cycleGraph_adj, completeGraph_eq_top, top_adj]
    fin_cases i <;> decide
  refine ⟨⟨⟨prismTenCycle, fun {i j} hij ↦ ?_⟩, hinj⟩⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | rfl
  · exact hstep i
  · exact (hstep j).symm

/-- The two $5$-symmetric joins $C_5 \square K_2$ and the Petersen graph are not isomorphic. -/
theorem isEmpty_c5BoxProd_iso_petersenGraph :
    IsEmpty ((cycleGraph 5 □ completeGraph (Fin 2)) ≃g petersenGraph) := by
  refine ⟨fun e ↦ not_isHamiltonian_petersenGraph ?_⟩
  have hcard1 : Fintype.card (Fin 5 × Fin 2) = 10 := by decide
  have hcard2 : Fintype.card (Fin 5 × Bool) = 10 := by decide
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega), hcard2]
  have hcont : cycleGraph 10 ⊑ cycleGraph 5 □ completeGraph (Fin 2) := by
    rw [← hcard1, ← SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by omega)]
    exact isHamiltonian_c5_boxProd_k2
  exact hcont.trans ⟨e.toEmbedding.toCopy⟩
end CycleFiveJoins

end Papers.arxiv_2211_11164
