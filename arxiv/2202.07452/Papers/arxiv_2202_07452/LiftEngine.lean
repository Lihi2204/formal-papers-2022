module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07452.Defs
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Doubling Engine for Coding Graphs (`arXiv:2202.07452`, §3, Proposition 3.4 )

This module formalizes **Proposition 3.4 (, `main.tex:546-665`)** of
Michael C. Laskowski and Douglas S. Ulrich, *A proof of the Borel completeness of torsion free
abelian groups* (`arXiv:2202.07452v1`):

Given a tagged abelian group $M$ on universe $\bigoplus_\omega \mathbb{F}_2$ (`ℕ →₀ ZMod 2`)
satisfying Proposition 3.3, we construct the doubling tagged abelian group
$N = M \oplus M$ on universe $\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$
(`(ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 2)`) with distinguished subspaces
$V_0^N, V_1^N, W_0^N = \langle T \rangle, W_1^N = \langle Q \rangle, V_{0,n}^N, V_{1,n}^N$ and
prove:

- **Claim 1 (`main.tex:584-601`)**: For every $z \in X_1$, there is a unique $w \in W_0^N$ such that
  $\pi_1(w) = z$, and any such $w$ belongs to $T$.
- **Lifting (`main.tex:618-635`)**: Every permutation $h \in \mathrm{Sym}(X_0 / E_0)$ lifts to an
  automorphism $\sigma \in \mathrm{Aut}(N)$.
- **Claim 2 (`main.tex:640-662`)**:
  (i) For all $\sigma \in \mathrm{Aut}(N)$, $\{x, y\} \in [X_0]^2$, and $z \in X_1$ with
      $z/E_1 = k^*(\{x, y\})$, $\sigma(z)/E_1 = k^*(\{\sigma(x), \sigma(y)\})$;
  (ii) $\sigma$ preserves $E_1 \subseteq X_1^2$ setwise;
  (iii) $W_1^N \cap X_1 = Q$, hence $\sigma$ fixes $Q$ setwise;
  (iv) $\sigma$ preserves $E_0 \subseteq X_0^2$ setwise.
- **Proposition 3.4 (, `main.tex:546-557`)**: Complete construction and verification
  of the graph-coding engine $N$.
-/

public section

namespace Papers.arxiv_2202_07452

open Function Set

/-- Carrier $\bigoplus_\omega \mathbb{F}_2$ (`ℕ →₀ ZMod 2`) of Proposition 3.3. -/
abbrev F2Seq : Type := ℕ →₀ ZMod 2

/-- Carrier $\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$ of
Proposition 3.4. -/
abbrev EngineCarrier : Type := F2Seq × F2Seq

/-- In $\bigoplus_\omega \mathbb{F}_2$, every element has additive order dividing $2$
($v + v = 0$). -/
theorem f2Seq_add_self (v : F2Seq) : v + v = 0 := by
  ext i
  change v i + v i = 0
  exact CharTwo.add_self_eq_zero (v i)

/-- In $\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$, every element satisfies
$w + w = 0$. -/
theorem engineCarrier_add_self (w : EngineCarrier) : w + w = 0 :=
  Prod.ext (f2Seq_add_self w.1) (f2Seq_add_self w.2)

/-- The space $[Y]^2$ of $2$-element subsets (unordered pairs of distinct elements) of a type $Y$
(`main.tex:553, 572`). -/
@[expose] def UnorderedPair (Y : Type*) : Type _ :=
  {p : Sym2 Y // ¬ p.IsDiag}

namespace UnorderedPair

variable {Y : Type*}

/-- Construct an element of $[Y]^2$ from two distinct elements $x \neq y$. -/
@[expose] def mkOfNe {x y : Y} (h : x ≠ y) : UnorderedPair Y :=
  ⟨s(x, y), fun hd ↦ h (Sym2.mk_isDiag_iff.1 hd)⟩

@[simp]
theorem val_mkOfNe {x y : Y} (h : x ≠ y) : (mkOfNe h).1 = s(x, y) := by rfl

theorem mkOfNe_comm {x y : Y} (h : x ≠ y) : mkOfNe h = mkOfNe h.symm :=
  Subtype.ext Sym2.eq_swap

theorem exists_rep (p : UnorderedPair Y) : ∃ (x y : Y) (h : x ≠ y), p = mkOfNe h := by
  rcases p with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := fun hxy ↦ hq (Sym2.mk_isDiag_iff.2 hxy)
    exact ⟨x, y, hne, rfl⟩

private theorem isDiag_map_iff {Z : Type*} (e : Y ≃ Z) (q : Sym2 Y) :
    (q.map e).IsDiag ↔ q.IsDiag :=
  Sym2.ind (fun x y ↦ by simp [Sym2.mk_isDiag_iff]) q

/-- Transport $[Y]^2$ along an equivalence $e : Y \simeq Z$. -/
def mapEquiv {Z : Type*} (e : Y ≃ Z) : UnorderedPair Y ≃ UnorderedPair Z where
  toFun p := ⟨p.1.map e, fun h ↦ p.2 ((isDiag_map_iff e p.1).1 h)⟩
  invFun q := ⟨q.1.map e.symm, fun h ↦ q.2 ((isDiag_map_iff e.symm q.1).1 h)⟩
  left_inv p := Subtype.ext (by simp [Sym2.map_map])
  right_inv q := Subtype.ext (by simp [Sym2.map_map])

@[simp]
theorem mapEquiv_mkOfNe {Z : Type*} (e : Y ≃ Z) {x y : Y} (h : x ≠ y) :
    mapEquiv e (mkOfNe h) = mkOfNe (e.injective.ne h) := by rfl

instance instCountable [Countable Y] : Countable (UnorderedPair Y) :=
  Subtype.countable

instance instInfinite [Infinite Y] : Infinite (UnorderedPair Y) := by
  let f : ℕ ↪ Y := Infinite.natEmbedding Y
  refine Infinite.of_injective
    (fun n : ℕ ↦ mkOfNe (f.injective.ne (Nat.ne_of_lt (Nat.zero_lt_succ n)) : f 0 ≠ f (n + 1))) ?_
  intro m n h
  have hsym : (s(f 0, f (m + 1)) : Sym2 Y) = s(f 0, f (n + 1)) := congrArg Subtype.val h
  rcases Sym2.eq_iff.1 hsym with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Nat.succ.inj (f.injective h2)
  · have h0 : 0 = n + 1 := f.injective h1
    exact (Nat.succ_ne_zero n h0.symm).elim

end UnorderedPair

/-! ### 1. Specification of Proposition 3.3 data (`HerringDatum`) -/

/-- Package of a tagged abelian group $M$ on $\bigoplus_\omega \mathbb{F}_2$ satisfying the
conclusions of Proposition 3.3 (, `main.tex:348-353`). -/
structure HerringDatum where
  /-- Tagged abelian group $M$ with universe $\bigoplus_\omega \mathbb{F}_2$. -/
  M : TaggedAbelianGroup F2Seq
  /-- $X := M \setminus \bigcup \{U_n^M : n \in \omega\}$ is an $\mathbb{F}_2$-basis of $M$. -/
  basis : Module.Basis M.complementUnion (ZMod 2) F2Seq
  /-- The basis vector indexed by $x \in X$ is $x.1$. -/
  basis_apply : ∀ x : M.complementUnion, basis x = x.1
  /-- Equivalence relation $E \subseteq X^2$. -/
  E : Setoid M.complementUnion
  /-- $X / E$ has infinitely many equivalence classes. -/
  infinite_quotient : Infinite (Quotient E)
  /-- Every permutation $h \in \mathrm{Sym}(X / E)$ lifts to some $\sigma \in \mathrm{Aut}(M)$. -/
  liftsToAut : ∀ h : Equiv.Perm (Quotient E), M.LiftsToAut E h

namespace HerringDatum

variable (H : HerringDatum)

instance instInfiniteQuotient : Infinite (Quotient H.E) := H.infinite_quotient

instance instCountableComplementUnion : Countable H.M.complementUnion := Subtype.countable

instance instCountableQuotient : Countable (Quotient H.E) := Quotient.countable

instance instInfiniteComplementUnion : Infinite H.M.complementUnion :=
  Infinite.of_surjective (Quotient.mk H.E) Quotient.mk_surjective

@[simp]
theorem basis_repr_coe (x : H.M.complementUnion) :
    H.basis.repr x.1 = Finsupp.single x 1 := by
  rw [← H.basis_apply x, Module.Basis.repr_self]

/-- In $M$, for any subset $S \subseteq X^M$, $\mathrm{AddSubgroup.closure}(S) \cap X^M = S$ by
$\mathbb{F}_2$-linear independence of $X^M$. -/
theorem closure_inter_complementUnion_eq (S : Set H.M.complementUnion)
    (x : H.M.complementUnion) :
    x.1 ∈ AddSubgroup.closure (Subtype.val '' S) ↔ x ∈ S := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ AddSubgroup.subset_closure ⟨x, hx, rfl⟩⟩
  have hvanish : ∀ v ∈ AddSubgroup.closure (Subtype.val '' S),
      ∀ u : H.M.complementUnion, u ∉ S → H.basis.repr v u = 0 := by
    intro v hv
    refine AddSubgroup.closure_induction
      (p := fun v _ ↦ ∀ u : H.M.complementUnion, u ∉ S → H.basis.repr v u = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨w, hwS, rfl⟩ u huS
      rw [H.basis_repr_coe w, Finsupp.single_apply]
      have hne : w ≠ u := fun h ↦ huS (h ▸ hwS)
      simp [hne]
    · intro u _
      simp
    · intro a b _ _ ha hb u huS
      simp [map_add, ha u huS, hb u huS]
    · intro a _ ha u huS
      simp [map_neg, ha u huS]
  by_contra hxS
  have h0 := hvanish x.1 hx x hxS
  rw [H.basis_repr_coe x, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- For distinct $x, y \in X^M$, the support of $x + y$ in the basis $X^M$ is precisely
$\{x, y\}$. -/
theorem basis_repr_add_ne_zero_iff {x y : H.M.complementUnion} (hxy : x ≠ y)
    (u : H.M.complementUnion) :
    H.basis.repr (x.1 + y.1) u ≠ 0 ↔ u = x ∨ u = y := by
  classical
  rw [map_add, H.basis_repr_coe x, H.basis_repr_coe y, Finsupp.add_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  by_cases hux : u = x
  · subst hux
    have hyu : y ≠ u := hxy.symm
    simp [hyu]
  · have hxu : x ≠ u := Ne.symm hux
    by_cases huy : u = y
    · subst huy
      simp [hxy, hux]
    · have hyu : y ≠ u := Ne.symm huy
      simp [hux, huy, hxu, hyu]

/-! ### 2. Construction of the doubling group $N = M \oplus M$ (`main.tex:560-582`) -/

/-- Natural projection $\pi_0 : N \to M$ (`main.tex:564`). -/
def pi0 (w : EngineCarrier) : F2Seq := w.1

/-- Natural projection $\pi_1 : N \to M$ (`main.tex:564`). -/
def pi1 (w : EngineCarrier) : F2Seq := w.2

/-- First summand subgroup $V_0^N = M \times \{0\} \le N$ (`main.tex:564`). -/
def V0Subgroup : AddSubgroup EngineCarrier where
  carrier := {w | w.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
  neg_mem' {a} ha := by change -a.2 = 0; rw [ha, neg_zero]

@[simp]
theorem mem_V0Subgroup_iff {w : EngineCarrier} : w ∈ V0Subgroup ↔ w.2 = 0 := by rfl

/-- Second summand subgroup $V_1^N = \{0\} \times M \le N$ (`main.tex:564`). -/
def V1Subgroup : AddSubgroup EngineCarrier where
  carrier := {w | w.1 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by change a.1 + b.1 = 0; rw [ha, hb, add_zero]
  neg_mem' {a} ha := by change -a.1 = 0; rw [ha, neg_zero]

@[simp]
theorem mem_V1Subgroup_iff {w : EngineCarrier} : w ∈ V1Subgroup ↔ w.1 = 0 := by rfl

/-- Subgroup $V_{0,n}^N = U_n^M \times \{0\} \le V_0^N$ (`main.tex:565`). -/
def V0nSubgroup (n : ℕ) : AddSubgroup EngineCarrier where
  carrier := {w | w.1 ∈ H.M.subgroups n ∧ w.2 = 0}
  zero_mem' := ⟨(H.M.subgroups n).zero_mem, rfl⟩
  add_mem' {a b} ha hb := ⟨(H.M.subgroups n).add_mem ha.1 hb.1, by
    change a.2 + b.2 = 0; rw [ha.2, hb.2, add_zero]⟩
  neg_mem' {a} ha := ⟨(H.M.subgroups n).neg_mem ha.1, by
    change -a.2 = 0; rw [ha.2, neg_zero]⟩

@[simp]
theorem mem_V0nSubgroup_iff (n : ℕ) {w : EngineCarrier} :
    w ∈ H.V0nSubgroup n ↔ w.1 ∈ H.M.subgroups n ∧ w.2 = 0 := by rfl

/-- Subgroup $V_{1,n}^N = \{0\} \times U_n^M \le V_1^N$ (`main.tex:565`). -/
def V1nSubgroup (n : ℕ) : AddSubgroup EngineCarrier where
  carrier := {w | w.1 = 0 ∧ w.2 ∈ H.M.subgroups n}
  zero_mem' := ⟨rfl, (H.M.subgroups n).zero_mem⟩
  add_mem' {a b} ha hb := ⟨by change a.1 + b.1 = 0; rw [ha.1, hb.1, add_zero],
    (H.M.subgroups n).add_mem ha.2 hb.2⟩
  neg_mem' {a} ha := ⟨by change -a.1 = 0; rw [ha.1, neg_zero],
    (H.M.subgroups n).neg_mem ha.2⟩

@[simp]
theorem mem_V1nSubgroup_iff (n : ℕ) {w : EngineCarrier} :
    w ∈ H.V1nSubgroup n ↔ w.1 = 0 ∧ w.2 ∈ H.M.subgroups n := by rfl

/-- The basis subset $X_0 := V_0 \setminus \bigcup \{V_{0,n} : n \in \omega\}$ (`main.tex:567`). -/
noncomputable def X0Set : Set EngineCarrier :=
  (V0Subgroup : Set EngineCarrier) \ ⋃ n : ℕ, (H.V0nSubgroup n : Set EngineCarrier)

@[simp]
theorem mem_X0Set_iff {w : EngineCarrier} :
    w ∈ H.X0Set ↔ w.1 ∈ H.M.complementUnion ∧ w.2 = 0 := by
  simp only [X0Set, mem_sdiff, SetLike.mem_coe, mem_V0Subgroup_iff, mem_iUnion,
    mem_V0nSubgroup_iff, TaggedAbelianGroup.mem_complementUnion_iff]
  exact ⟨fun ⟨h2, hn⟩ ↦ ⟨fun n h1 ↦ hn ⟨n, h1, h2⟩, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, fun ⟨n, hn1, _⟩ ↦ h1 n hn1⟩⟩

/-- The basis subset $X_1 := V_1 \setminus \bigcup \{V_{1,n} : n \in \omega\}$ (`main.tex:567`). -/
noncomputable def X1Set : Set EngineCarrier :=
  (V1Subgroup : Set EngineCarrier) \ ⋃ n : ℕ, (H.V1nSubgroup n : Set EngineCarrier)

@[simp]
theorem mem_X1Set_iff {w : EngineCarrier} :
    w ∈ H.X1Set ↔ w.1 = 0 ∧ w.2 ∈ H.M.complementUnion := by
  simp only [X1Set, mem_sdiff, SetLike.mem_coe, mem_V1Subgroup_iff, mem_iUnion,
    mem_V1nSubgroup_iff, TaggedAbelianGroup.mem_complementUnion_iff]
  exact ⟨fun ⟨h1, hn⟩ ↦ ⟨h1, fun n h2 ↦ hn ⟨n, h1, h2⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨n, _, hn2⟩ ↦ h2 n hn2⟩⟩

/-- Canonical bijection $X_0 \simeq X^M$. -/
def x0Equiv : H.X0Set ≃ H.M.complementUnion where
  toFun x := ⟨x.1.1, (H.mem_X0Set_iff.1 x.2).1⟩
  invFun u := ⟨(u.1, 0), H.mem_X0Set_iff.2 ⟨u.2, rfl⟩⟩
  left_inv x := Subtype.ext (Prod.ext rfl (H.mem_X0Set_iff.1 x.2).2.symm)
  right_inv _ := rfl

@[simp]
theorem coe_x0Equiv (x : H.X0Set) : (H.x0Equiv x : F2Seq) = x.1.1 := by rfl

@[simp]
theorem coe_x0Equiv_symm (u : H.M.complementUnion) :
    (H.x0Equiv.symm u : EngineCarrier) = (u.1, 0) := by rfl

/-- Canonical bijection $X_1 \simeq X^M$. -/
def x1Equiv : H.X1Set ≃ H.M.complementUnion where
  toFun z := ⟨z.1.2, (H.mem_X1Set_iff.1 z.2).2⟩
  invFun u := ⟨(0, u.1), H.mem_X1Set_iff.2 ⟨rfl, u.2⟩⟩
  left_inv z := Subtype.ext (Prod.ext (H.mem_X1Set_iff.1 z.2).1.symm rfl)
  right_inv _ := rfl

@[simp]
theorem coe_x1Equiv (z : H.X1Set) : (H.x1Equiv z : F2Seq) = z.1.2 := by rfl

@[simp]
theorem coe_x1Equiv_symm (u : H.M.complementUnion) :
    (H.x1Equiv.symm u : EngineCarrier) = (0, u.1) := by rfl

/-- Equivalence relation $E_0 \subseteq X_0^2$ induced by $E$ on $X^M$ (`main.tex:567`). -/
def E0Setoid : Setoid H.X0Set := H.E.comap H.x0Equiv

@[simp]
theorem e0Setoid_rel_iff {x y : H.X0Set} :
    H.E0Setoid x y ↔ H.E (H.x0Equiv x) (H.x0Equiv y) := by rfl

/-- Equivalence relation $E_1 \subseteq X_1^2$ induced by $E$ on $X^M$ (`main.tex:567`). -/
def E1Setoid : Setoid H.X1Set := H.E.comap H.x1Equiv

@[simp]
theorem e1Setoid_rel_iff {z w : H.X1Set} :
    H.E1Setoid z w ↔ H.E (H.x1Equiv z) (H.x1Equiv w) := by rfl

/-- Quotient equivalence $X_0 / E_0 \simeq X^M / E$. -/
def quotE0Equiv : Quotient H.E0Setoid ≃ Quotient H.E where
  toFun := Quotient.lift (fun x ↦ Quotient.mk H.E (H.x0Equiv x))
    (fun _ _ h ↦ Quotient.sound h)
  invFun := Quotient.lift (fun u ↦ Quotient.mk H.E0Setoid (H.x0Equiv.symm u))
    (fun _ _ h ↦ Quotient.sound (by simpa using h))
  left_inv q := Quotient.inductionOn q fun x ↦ by simp
  right_inv q := Quotient.inductionOn q fun u ↦ by simp

@[simp]
theorem quotE0Equiv_mk (x : H.X0Set) :
    H.quotE0Equiv (Quotient.mk H.E0Setoid x) = Quotient.mk H.E (H.x0Equiv x) := by rfl

@[simp]
theorem quotE0Equiv_symm_mk (u : H.M.complementUnion) :
    H.quotE0Equiv.symm (Quotient.mk H.E u) = Quotient.mk H.E0Setoid (H.x0Equiv.symm u) := by rfl

/-- Quotient equivalence $X_1 / E_1 \simeq X^M / E$. -/
def quotE1Equiv : Quotient H.E1Setoid ≃ Quotient H.E where
  toFun := Quotient.lift (fun z ↦ Quotient.mk H.E (H.x1Equiv z))
    (fun _ _ h ↦ Quotient.sound h)
  invFun := Quotient.lift (fun u ↦ Quotient.mk H.E1Setoid (H.x1Equiv.symm u))
    (fun _ _ h ↦ Quotient.sound (by simpa using h))
  left_inv q := Quotient.inductionOn q fun z ↦ by simp
  right_inv q := Quotient.inductionOn q fun u ↦ by simp

@[simp]
theorem quotE1Equiv_mk (z : H.X1Set) :
    H.quotE1Equiv (Quotient.mk H.E1Setoid z) = Quotient.mk H.E (H.x1Equiv z) := by rfl

@[simp]
theorem quotE1Equiv_symm_mk (u : H.M.complementUnion) :
    H.quotE1Equiv.symm (Quotient.mk H.E u) = Quotient.mk H.E1Setoid (H.x1Equiv.symm u) := by rfl

instance instInfiniteQuotE0 : Infinite (Quotient H.E0Setoid) :=
  H.quotE0Equiv.infinite_iff.2 H.instInfiniteQuotient

instance instInfiniteQuotE1 : Infinite (Quotient H.E1Setoid) :=
  H.quotE1Equiv.infinite_iff.2 H.instInfiniteQuotient

instance instCountableX0Set : Countable H.X0Set := Subtype.countable

instance instCountableX1Set : Countable H.X1Set := Subtype.countable

instance instInfiniteX0Set : Infinite H.X0Set :=
  H.x0Equiv.infinite_iff.2 H.instInfiniteComplementUnion

instance instInfiniteX1Set : Infinite H.X1Set :=
  H.x1Equiv.infinite_iff.2 H.instInfiniteComplementUnion

instance instCountableQuotE0 : Countable (Quotient H.E0Setoid) := Quotient.countable

instance instCountableQuotE1 : Countable (Quotient H.E1Setoid) := Quotient.countable

/-! ### 3. Two-element sum set $S_0$ and bijections $j, k, k^*$ (`main.tex:572-574`) -/

/-- Sum map $[X_0]^2 \to N$ sending $\{x, y\} \mapsto x + y$ (`main.tex:572`). -/
noncomputable def pairSumVal (p : UnorderedPair H.X0Set) : EngineCarrier :=
  Sym2.lift ⟨fun x y : H.X0Set ↦ x.1 + y.1, fun x y ↦ add_comm x.1 y.1⟩ p.1

@[simp]
theorem pairSumVal_mkOfNe {x y : H.X0Set} (h : x ≠ y) :
    H.pairSumVal (UnorderedPair.mkOfNe h) = x.1 + y.1 := by rfl

theorem pairSumVal_snd (p : UnorderedPair H.X0Set) : (H.pairSumVal p).2 = 0 := by
  obtain ⟨x, y, h, rfl⟩ := UnorderedPair.exists_rep p
  change x.1.2 + y.1.2 = 0
  rw [(H.mem_X0Set_iff.1 x.2).2, (H.mem_X0Set_iff.1 y.2).2, add_zero]

/-- By linear independence of $X_0$, $\{x, y\} \mapsto x + y$ is injective on $[X_0]^2$
(`main.tex:572`). -/
theorem pairSumVal_injective : Injective H.pairSumVal := by
  intro p₁ p₂ hp
  obtain ⟨x₁, y₁, h₁, rfl⟩ := UnorderedPair.exists_rep p₁
  obtain ⟨x₂, y₂, h₂, rfl⟩ := UnorderedPair.exists_rep p₂
  have hfst : (H.x0Equiv x₁).1 + (H.x0Equiv y₁).1 = (H.x0Equiv x₂).1 + (H.x0Equiv y₂).1 :=
    congrArg Prod.fst hp
  have hne₁ : H.x0Equiv x₁ ≠ H.x0Equiv y₁ := H.x0Equiv.injective.ne h₁
  have hne₂ : H.x0Equiv x₂ ≠ H.x0Equiv y₂ := H.x0Equiv.injective.ne h₂
  apply Subtype.ext
  change (s(x₁, y₁) : Sym2 H.X0Set) = s(x₂, y₂)
  apply Sym2.ext
  intro z
  rw [Sym2.mem_iff, Sym2.mem_iff, ← H.x0Equiv.injective.eq_iff (a := z),
    ← H.x0Equiv.injective.eq_iff (a := z) (b := y₁),
    ← H.x0Equiv.injective.eq_iff (a := z) (b := x₂),
    ← H.x0Equiv.injective.eq_iff (a := z) (b := y₂),
    ← H.basis_repr_add_ne_zero_iff hne₁ (H.x0Equiv z), hfst,
    H.basis_repr_add_ne_zero_iff hne₂ (H.x0Equiv z)]

/-- The subset $S_0 := \{x + y : \{x, y\} \in [X_0]^2\} \subseteq V_0$ (`main.tex:572`). -/
noncomputable def S0Set : Set EngineCarrier := Set.range H.pairSumVal

/-- The bijection $j : [X_0]^2 \simeq S_0$ given by $\{x, y\} \mapsto x + y$ (`main.tex:572`). -/
noncomputable def jEquiv : UnorderedPair H.X0Set ≃ H.S0Set :=
  Equiv.ofInjective H.pairSumVal H.pairSumVal_injective

@[simp]
theorem coe_jEquiv (p : UnorderedPair H.X0Set) :
    (H.jEquiv p : EngineCarrier) = H.pairSumVal p := by rfl

instance instCountableS0Set : Countable H.S0Set :=
  Countable.of_equiv _ H.jEquiv

instance instInfiniteS0Set : Infinite H.S0Set :=
  H.jEquiv.infinite_iff.1 inferInstance

/-- Fixed bijection $k : S_0 \simeq X_1 / E_1$ between the countably infinite sets $S_0$ and
$X_1 / E_1$ (`main.tex:573`). -/
noncomputable def kEquiv : H.S0Set ≃ Quotient H.E1Setoid :=
  Classical.choice (nonempty_equiv_of_countable (α := H.S0Set) (β := Quotient H.E1Setoid))

/-- The composite bijection $k^* := k \circ j : [X_0]^2 \simeq X_1 / E_1$ (`main.tex:573-574`). -/
noncomputable def kStarEquiv : UnorderedPair H.X0Set ≃ Quotient H.E1Setoid :=
  H.jEquiv.trans H.kEquiv

@[simp]
theorem kStarEquiv_apply (p : UnorderedPair H.X0Set) :
    H.kStarEquiv p = H.kEquiv (H.jEquiv p) := by rfl

/-! ### 4. Sets $T, Q$ and subgroups $W_0^N = \langle T \rangle, W_1^N = \langle Q \rangle$
(`main.tex:575-582`) -/

/-- The unique element $s(z) \in S_0$ such that $z / E_1 = k(s(z))$ for $z \in X_1$
(`main.tex:587-588`). -/
noncomputable def sOfX1 (z : H.X1Set) : H.S0Set :=
  H.kEquiv.symm (Quotient.mk H.E1Setoid z)

@[simp]
theorem kEquiv_sOfX1 (z : H.X1Set) :
    H.kEquiv (H.sOfX1 z) = Quotient.mk H.E1Setoid z :=
  H.kEquiv.apply_symm_apply _

/-- The generating set $T := \{s + z : s \in S_0,\, z \in X_1,\, z/E_1 = k(s)\}$
(`main.tex:576`). -/
def TSet : Set EngineCarrier :=
  {w | ∃ (s : H.S0Set) (z : H.X1Set), Quotient.mk H.E1Setoid z = H.kEquiv s ∧ w = s.1 + z.1}

@[simp]
theorem mem_TSet_iff {w : EngineCarrier} :
    w ∈ H.TSet ↔
      ∃ (s : H.S0Set) (z : H.X1Set), Quotient.mk H.E1Setoid z = H.kEquiv s ∧ w = s.1 + z.1 := by
  rfl

theorem sOfX1_add_mem_TSet (z : H.X1Set) : (H.sOfX1 z).1 + z.1 ∈ H.TSet :=
  ⟨H.sOfX1 z, z, (H.kEquiv_sOfX1 z).symm, rfl⟩

/-- The distinguished subgroup $W_0^N := \langle T \rangle \le N$ (`main.tex:577`). -/
noncomputable def W0Subgroup : AddSubgroup EngineCarrier :=
  AddSubgroup.closure H.TSet

/-- The subset $Q := \{z \in X_1 : z/E_1 = k(x+y) \text{ for some } \{x, y\} \in [X_0]^2
\text{ with } E_0(x, y)\}$ (`main.tex:580`). -/
def QSubSet : Set H.X1Set :=
  {z | ∃ (x y : H.X0Set) (hxy : x ≠ y),
    H.E0Setoid x y ∧ Quotient.mk H.E1Setoid z = H.kStarEquiv (UnorderedPair.mkOfNe hxy)}

/-- Because $k^* : [X_0]^2 \to X_1 / E_1$ is a bijection, for any $x \neq y \in X_0$ and
$z \in X_1$ with $z / E_1 = k^*(\{x, y\})$, $z \in Q \iff E_0(x, y)$ (`main.tex:658`). -/
theorem mem_QSubSet_iff_of_kStarEquiv {x y : H.X0Set} (hxy : x ≠ y) {z : H.X1Set}
    (hz : Quotient.mk H.E1Setoid z = H.kStarEquiv (UnorderedPair.mkOfNe hxy)) :
    z ∈ H.QSubSet ↔ H.E0Setoid x y := by
  refine ⟨fun ⟨x', y', hxy', hE', hz'⟩ ↦ ?_, fun hE ↦ ⟨x, y, hxy, hE, hz⟩⟩
  have hpair : UnorderedPair.mkOfNe hxy = UnorderedPair.mkOfNe hxy' :=
    H.kStarEquiv.injective (hz.symm.trans hz')
  have hsym : (s(x, y) : Sym2 H.X0Set) = s(x', y') := congrArg Subtype.val hpair
  rcases Sym2.eq_iff.1 hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hE'
  · exact H.E0Setoid.symm hE'

/-- The subset $Q \subseteq X_1 \subseteq N$ viewed as a subset of $N$ (`main.tex:580`). -/
def QSet : Set EngineCarrier := Subtype.val '' H.QSubSet

/-- The distinguished subgroup $W_1^N := \langle Q \rangle \le V_1^N \le N$ (`main.tex:581`). -/
noncomputable def W1Subgroup : AddSubgroup EngineCarrier :=
  AddSubgroup.closure H.QSet

/-- The tagged abelian group $N$ with universe $\bigoplus_\omega \mathbb{F}_2 \oplus
\bigoplus_\omega \mathbb{F}_2$ (`main.tex:563-582`), indexing the predicates
$V_0^N, V_1^N, W_0^N, W_1^N, V_{0,n}^N, V_{1,n}^N$. -/
noncomputable def liftEngineGroup : TaggedAbelianGroup EngineCarrier where
  subgroups
    | 0 => V0Subgroup
    | 1 => V1Subgroup
    | 2 => H.W0Subgroup
    | 3 => H.W1Subgroup
    | k + 4 => if k % 2 = 0 then H.V0nSubgroup (k / 2) else H.V1nSubgroup (k / 2)

@[simp]
theorem liftEngineGroup_subgroups_zero : H.liftEngineGroup.subgroups 0 = V0Subgroup := by rfl

@[simp]
theorem liftEngineGroup_subgroups_one : H.liftEngineGroup.subgroups 1 = V1Subgroup := by rfl

@[simp]
theorem liftEngineGroup_subgroups_two : H.liftEngineGroup.subgroups 2 = H.W0Subgroup := by rfl

@[simp]
theorem liftEngineGroup_subgroups_three : H.liftEngineGroup.subgroups 3 = H.W1Subgroup := by rfl

@[simp]
theorem liftEngineGroup_subgroups_even_add_four (n : ℕ) :
    H.liftEngineGroup.subgroups (2 * n + 4) = H.V0nSubgroup n := by
  have hdiv : (2 * n) / 2 = n := Nat.mul_div_right n (by decide)
  simp [liftEngineGroup, hdiv]

@[simp]
theorem liftEngineGroup_subgroups_odd_add_five (n : ℕ) :
    H.liftEngineGroup.subgroups (2 * n + 5) = H.V1nSubgroup n := by
  change H.liftEngineGroup.subgroups ((2 * n + 1) + 4) = H.V1nSubgroup n
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [liftEngineGroup, hdiv]

/-- $X_0$ is $\mathrm{Aut}(N)$-invariant (`main.tex:546, 568`). -/
theorem isAutInvariantSet_X0Set : H.liftEngineGroup.IsAutInvariantSet H.X0Set := by
  rw [TaggedAbelianGroup.isAutInvariantSet_iff]
  intro σ w
  have hV0 := σ.map_mem_iff 0 w
  have hV0n (n : ℕ) := σ.map_mem_iff (2 * n + 4) w
  simp only [liftEngineGroup_subgroups_zero, mem_V0Subgroup_iff] at hV0
  simp only [liftEngineGroup_subgroups_even_add_four, mem_V0nSubgroup_iff] at hV0n
  simp only [mem_X0Set_iff, TaggedAbelianGroup.mem_complementUnion_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun n hn ↦ h1 n ((hV0n n).2 ⟨hn, hV0.1 h2⟩).1, hV0.1 h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun n hn ↦ h1 n ((hV0n n).1 ⟨hn, hV0.2 h2⟩).1, hV0.2 h2⟩⟩

/-- $X_1$ is $\mathrm{Aut}(N)$-invariant (`main.tex:546, 568`). -/
theorem isAutInvariantSet_X1Set : H.liftEngineGroup.IsAutInvariantSet H.X1Set := by
  rw [TaggedAbelianGroup.isAutInvariantSet_iff]
  intro σ w
  have hV1 := σ.map_mem_iff 1 w
  have hV1n (n : ℕ) := σ.map_mem_iff (2 * n + 5) w
  simp only [liftEngineGroup_subgroups_one, mem_V1Subgroup_iff] at hV1
  simp only [liftEngineGroup_subgroups_odd_add_five, mem_V1nSubgroup_iff] at hV1n
  simp only [mem_X1Set_iff, TaggedAbelianGroup.mem_complementUnion_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hV1.1 h1, fun n hn ↦ h2 n ((hV1n n).2 ⟨hV1.1 h1, hn⟩).2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hV1.2 h1, fun n hn ↦ h2 n ((hV1n n).1 ⟨hV1.2 h1, hn⟩).2⟩⟩

/-! ### 5. Claim 1 of Proposition 3.4 (`main.tex:584-601`) -/

/-- The unique linear map $\Psi : M \to_{\mathbb{F}_2} M$ sending each basis vector
$z_2 \in X^M$ to the first coordinate of $s((0, z_2)) \in S_0$. -/
private noncomputable def w0GraphLinearMap : F2Seq →ₗ[ZMod 2] F2Seq :=
  H.basis.constr (ZMod 2) (fun u : H.M.complementUnion ↦ (H.sOfX1 (H.x1Equiv.symm u)).1.1)

private theorem w0GraphLinearMap_apply_x1 (z : H.X1Set) :
    H.w0GraphLinearMap z.1.2 = (H.sOfX1 z).1.1 := by
  have hz : z.1.2 = H.basis (H.x1Equiv z) := (H.basis_apply (H.x1Equiv z)).symm
  rw [hz, w0GraphLinearMap, Module.Basis.constr_basis, Equiv.symm_apply_apply]

private theorem w0Subgroup_fst_eq_w0GraphLinearMap {w : EngineCarrier} (hw : w ∈ H.W0Subgroup) :
    w.1 = H.w0GraphLinearMap w.2 := by
  refine AddSubgroup.closure_induction
    (p := fun w _ ↦ w.1 = H.w0GraphLinearMap w.2) ?_ ?_ ?_ ?_ hw
  · rintro w ⟨s, z, hsz, rfl⟩
    have hs : s = H.sOfX1 z := H.kEquiv.injective (by simp [sOfX1, hsz])
    subst hs
    obtain ⟨p, hp⟩ := (H.sOfX1 z).2
    have hs2 : (H.sOfX1 z).1.2 = 0 := by rw [← hp]; exact H.pairSumVal_snd p
    have hz1 : z.1.1 = 0 := (H.mem_X1Set_iff.1 z.2).1
    change (H.sOfX1 z).1.1 + z.1.1 = H.w0GraphLinearMap ((H.sOfX1 z).1.2 + z.1.2)
    rw [hz1, add_zero, hs2, zero_add, H.w0GraphLinearMap_apply_x1 z]
  · simp
  · intro a b _ _ ha hb
    change a.1 + b.1 = H.w0GraphLinearMap (a.2 + b.2)
    rw [map_add, ha, hb]
  · intro a _ ha
    change -a.1 = H.w0GraphLinearMap (-a.2)
    rw [map_neg, ha]

/-- **Proposition 3.4, Claim 1 (`main.tex:584-601`)**: For every $z \in X_1$, there is a unique
$w \in W_0^N$ such that $\pi_1(w) = \pi_1(z)$ (i.e. $w.2 = z.1.2$), and any such $w$ belongs to
$T$ and equals $s(z) + z$. -/
theorem lift_claim1_unique_proj (z : H.X1Set) :
    (∃! w : EngineCarrier, w ∈ H.W0Subgroup ∧ w.2 = z.1.2) ∧
      ∀ w ∈ H.W0Subgroup, w.2 = z.1.2 → w = (H.sOfX1 z).1 + z.1 ∧ w ∈ H.TSet := by
  have hmem : (H.sOfX1 z).1 + z.1 ∈ H.W0Subgroup :=
    AddSubgroup.subset_closure (H.sOfX1_add_mem_TSet z)
  have hs2 : (H.sOfX1 z).1.2 = 0 := by
    obtain ⟨p, hp⟩ := (H.sOfX1 z).2
    rw [← hp]
    exact H.pairSumVal_snd p
  have hz1 : z.1.1 = 0 := (H.mem_X1Set_iff.1 z.2).1
  have hsnd : ((H.sOfX1 z).1 + z.1).2 = z.1.2 := by
    change (H.sOfX1 z).1.2 + z.1.2 = z.1.2
    rw [hs2, zero_add]
  have huniq : ∀ w ∈ H.W0Subgroup, w.2 = z.1.2 → w = (H.sOfX1 z).1 + z.1 := by
    intro w hw hw2
    have hw1 := H.w0Subgroup_fst_eq_w0GraphLinearMap hw
    rw [hw2, H.w0GraphLinearMap_apply_x1 z] at hw1
    apply Prod.ext
    · change w.1 = (H.sOfX1 z).1.1 + z.1.1
      rw [hz1, add_zero, hw1]
    · rw [hw2, hsnd]
  refine ⟨⟨(H.sOfX1 z).1 + z.1, ⟨hmem, hsnd⟩, fun w ⟨hw, hw2⟩ ↦ huniq w hw hw2⟩,
    fun w hw hw2 ↦ ⟨huniq w hw hw2, huniq w hw hw2 ▸ H.sOfX1_add_mem_TSet z⟩⟩

/-! ### 6. Lifting $h \in \mathrm{Sym}(X_0 / E_0)$ to $\mathrm{Aut}(N)$ (`main.tex:618-635`) -/

private theorem map_mem_closure_iff (σAdd : EngineCarrier ≃+ EngineCarrier)
    {S : Set EngineCarrier} (hS : ∀ w, σAdd w ∈ S ↔ w ∈ S) (w : EngineCarrier) :
    σAdd w ∈ AddSubgroup.closure S ↔ w ∈ AddSubgroup.closure S := by
  have hfwd (e : EngineCarrier ≃+ EngineCarrier) (he : ∀ v ∈ S, e v ∈ S) :
      ∀ u ∈ AddSubgroup.closure S, e u ∈ AddSubgroup.closure S := fun u hu ↦
    AddSubgroup.closure_induction
      (p := fun u _ ↦ e u ∈ AddSubgroup.closure S)
      (fun v hv ↦ AddSubgroup.subset_closure (he v hv))
      (by rw [map_zero]; exact AddSubgroup.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact AddSubgroup.add_mem _ ha hb)
      (fun a _ ha ↦ by rw [map_neg]; exact AddSubgroup.neg_mem _ ha) hu
  refine ⟨fun h ↦ ?_, fun h ↦ hfwd σAdd (fun v hv ↦ (hS v).2 hv) w h⟩
  simpa using hfwd σAdd.symm
    (fun v hv ↦ (hS (σAdd.symm v)).1 (by simpa using hv)) (σAdd w) h

/-- **Proposition 3.4(3) (`main.tex:551, 618-635`)**: Every permutation
$h \in \mathrm{Sym}(X_0 / E_0)$ lifts to an automorphism $\sigma \in \mathrm{Aut}(N)$. -/
theorem lift_liftsToAut (h : Equiv.Perm (Quotient H.E0Setoid)) :
    H.liftEngineGroup.LiftsToAut H.E0Setoid h := by
  let h0M : Equiv.Perm (Quotient H.E) := H.quotE0Equiv.symm.trans (h.trans H.quotE0Equiv)
  obtain ⟨σ0, hσ0X, hσ0Q⟩ := TaggedAbelianGroup.liftsToAut_iff.1 (H.liftsToAut h0M)
  let permX0 : Equiv.Perm H.X0Set :=
    { toFun := fun x ↦ H.x0Equiv.symm ⟨σ0 (H.x0Equiv x).1, (hσ0X _).2 (H.x0Equiv x).2⟩
      invFun := fun x ↦ H.x0Equiv.symm
        ⟨σ0.symm (H.x0Equiv x).1,
          (σ0.symm.map_mem_complementUnion_iff _).2 (H.x0Equiv x).2⟩
      left_inv := fun x ↦ by
        apply H.x0Equiv.injective
        ext; simp
      right_inv := fun x ↦ by
        apply H.x0Equiv.injective
        ext; simp }
  have hpermX0_quot (x : H.X0Set) :
      Quotient.mk H.E0Setoid (permX0 x) = h (Quotient.mk H.E0Setoid x) := by
    apply H.quotE0Equiv.injective
    simp only [quotE0Equiv_mk, permX0, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    exact (hσ0Q (H.x0Equiv x)).trans (by simp [h0M])
  have hpermX0_E0 (x y : H.X0Set) :
      H.E0Setoid (permX0 x) (permX0 y) ↔ H.E0Setoid x y := by
    rw [← Quotient.eq (r := H.E0Setoid), ← Quotient.eq (r := H.E0Setoid),
      hpermX0_quot, hpermX0_quot, h.injective.eq_iff]
  let permS0 : Equiv.Perm H.S0Set :=
    H.jEquiv.symm.trans ((UnorderedPair.mapEquiv permX0).trans H.jEquiv)
  have hpermS0_val (s : H.S0Set) : (permS0 s).1 = (σ0 s.1.1, 0) := by
    obtain ⟨p, hp⟩ := s.2
    obtain ⟨x, y, hxy, rfl⟩ := UnorderedPair.exists_rep p
    have hs : s = H.jEquiv (UnorderedPair.mkOfNe hxy) := Subtype.ext hp.symm
    subst hs
    simp only [permS0, Equiv.trans_apply, Equiv.symm_apply_apply, UnorderedPair.mapEquiv_mkOfNe,
      coe_jEquiv, pairSumVal_mkOfNe]
    apply Prod.ext
    · change σ0 x.1.1 + σ0 y.1.1 = σ0 (x.1.1 + y.1.1)
      exact (σ0.map_add x.1.1 y.1.1).symm
    · change (0 : F2Seq) + 0 = 0
      exact add_zero 0
  let h1 : Equiv.Perm (Quotient H.E1Setoid) :=
    H.kEquiv.symm.trans (permS0.trans H.kEquiv)
  let h1M : Equiv.Perm (Quotient H.E) := H.quotE1Equiv.symm.trans (h1.trans H.quotE1Equiv)
  obtain ⟨σ1, hσ1X, hσ1Q⟩ := TaggedAbelianGroup.liftsToAut_iff.1 (H.liftsToAut h1M)
  have hσ1_quot (z : H.X1Set) :
      Quotient.mk H.E1Setoid (H.x1Equiv.symm ⟨σ1 z.1.2, (hσ1X _).2 (H.x1Equiv z).2⟩) =
        h1 (Quotient.mk H.E1Setoid z) := by
    apply H.quotE1Equiv.injective
    simp only [quotE1Equiv_mk, Equiv.apply_symm_apply]
    exact (hσ1Q (H.x1Equiv z)).trans (by simp [h1M])
  let σAdd : EngineCarrier ≃+ EngineCarrier :=
    σ0.toAddEquiv.prodCongr σ1.toAddEquiv
  have hT_iff (w : EngineCarrier) : σAdd w ∈ H.TSet ↔ w ∈ H.TSet := by
    constructor
    · rintro ⟨s', z', hsz', hw⟩
      let s := permS0.symm s'
      let z : H.X1Set := H.x1Equiv.symm
        ⟨σ1.symm z'.1.2, (σ1.symm.map_mem_complementUnion_iff _).2 (H.x1Equiv z').2⟩
      have hσs : (σ0 s.1.1, (0 : F2Seq)) = s'.1 := by
        rw [← hpermS0_val s]
        simp [s]
      have hσz : ((0 : F2Seq), σ1 z.1.2) = z'.1 := by
        apply Prod.ext
        · exact (H.mem_X1Set_iff.1 z'.2).1.symm
        · simp [z]
      have hw' : w = s.1 + z.1 := by
        apply σAdd.injective
        rw [hw, map_add]
        have h1s : σAdd s.1 = s'.1 := by
          have hs2 : s.1.2 = 0 := by obtain ⟨p, hp⟩ := s.2; rw [← hp]; exact H.pairSumVal_snd p
          change (σ0 s.1.1, σ1 s.1.2) = s'.1
          rw [hs2, σ1.map_zero, hσs]
        have h1z : σAdd z.1 = z'.1 := by
          have hz1 : z.1.1 = 0 := (H.mem_X1Set_iff.1 z.2).1
          change (σ0 z.1.1, σ1 z.1.2) = z'.1
          rw [hz1, σ0.map_zero, hσz]
        rw [h1s, h1z]
      refine ⟨s, z, ?_, hw'⟩
      apply h1.injective
      have hzteq : H.x1Equiv.symm ⟨σ1 z.1.2, (hσ1X _).2 (H.x1Equiv z).2⟩ = z' := by
        apply H.x1Equiv.injective
        ext; simp [z]
      rw [← hσ1_quot z, hzteq, hsz']
      simp [h1, s]
    · rintro ⟨s, z, hsz, rfl⟩
      let s' := permS0 s
      let z' : H.X1Set := H.x1Equiv.symm ⟨σ1 z.1.2, (hσ1X _).2 (H.x1Equiv z).2⟩
      refine ⟨s', z', ?_, ?_⟩
      · rw [hσ1_quot z, hsz]
        simp [h1, s']
      · have hs2 : s.1.2 = 0 := by obtain ⟨p, hp⟩ := s.2; rw [← hp]; exact H.pairSumVal_snd p
        have hz1 : z.1.1 = 0 := (H.mem_X1Set_iff.1 z.2).1
        apply Prod.ext
        · change σ0 (s.1.1 + z.1.1) = s'.1.1 + z'.1.1
          rw [hz1, add_zero, congrArg Prod.fst (hpermS0_val s)]
          change σ0 s.1.1 = σ0 s.1.1 + 0
          rw [add_zero]
        · change σ1 (s.1.2 + z.1.2) = s'.1.2 + z'.1.2
          rw [hs2, zero_add, congrArg Prod.snd (hpermS0_val s), zero_add]
          rfl
  have hQ_iff (w : EngineCarrier) : σAdd w ∈ H.QSet ↔ w ∈ H.QSet := by
    constructor
    · rintro ⟨z', ⟨x', y', hxy', hE', hz'⟩, hw⟩
      have hw1 : w.1 = 0 := σ0.toAddEquiv.injective (by
        have h : z'.1.1 = σ0 w.1 := congrArg Prod.fst hw
        change σ0 w.1 = σ0 0
        rw [← h, (H.mem_X1Set_iff.1 z'.2).1, σ0.map_zero])
      have hw2 : w.2 ∈ H.M.complementUnion := by
        have h : z'.1.2 = σ1 w.2 := congrArg Prod.snd hw
        rw [← hσ1X w.2, ← h]
        exact (H.mem_X1Set_iff.1 z'.2).2
      let z : H.X1Set := ⟨w, H.mem_X1Set_iff.2 ⟨hw1, hw2⟩⟩
      let x := permX0.symm x'
      let y := permX0.symm y'
      have hxy : x ≠ y := permX0.symm.injective.ne hxy'
      have hE : H.E0Setoid x y := (hpermX0_E0 x y).1 (by simpa [x, y] using hE')
      refine ⟨z, ⟨x, y, hxy, hE, ?_⟩, rfl⟩
      apply h1.injective
      have hzteq : H.x1Equiv.symm ⟨σ1 z.1.2, (hσ1X _).2 (H.x1Equiv z).2⟩ = z' := by
        apply Subtype.ext
        apply Prod.ext
        · exact (H.mem_X1Set_iff.1 z'.2).1.symm
        · exact (congrArg Prod.snd hw).symm
      rw [← hσ1_quot z, hzteq, hz']
      simp [h1, kStarEquiv, permS0, x, y]
    · rintro ⟨z, ⟨x, y, hxy, hE, hz⟩, rfl⟩
      let z' : H.X1Set := H.x1Equiv.symm ⟨σ1 z.1.2, (hσ1X _).2 (H.x1Equiv z).2⟩
      let x' := permX0 x
      let y' := permX0 y
      have hxy' : x' ≠ y' := permX0.injective.ne hxy
      have hE' : H.E0Setoid x' y' := (hpermX0_E0 x y).2 hE
      refine ⟨z', ⟨x', y', hxy', hE', ?_⟩, ?_⟩
      · rw [hσ1_quot z, hz]
        simp [h1, kStarEquiv, permS0, x', y']
      · apply Prod.ext
        · change 0 = σ0 z.1.1
          rw [(H.mem_X1Set_iff.1 z.2).1, σ0.map_zero]
        · rfl
  have hW0_iff (w : EngineCarrier) : σAdd w ∈ H.W0Subgroup ↔ w ∈ H.W0Subgroup :=
    map_mem_closure_iff σAdd hT_iff w
  have hW1_iff (w : EngineCarrier) : σAdd w ∈ H.W1Subgroup ↔ w ∈ H.W1Subgroup :=
    map_mem_closure_iff σAdd hQ_iff w
  let σ : H.liftEngineGroup.Aut :=
    { toAddEquiv := σAdd
      map_mem_iff' := fun m w ↦ by
        rcases m with _ | _ | _ | _ | m
        · change σ1 w.2 = 0 ↔ w.2 = 0
          exact ⟨fun h0 ↦ σ1.toAddEquiv.injective (h0.trans σ1.map_zero.symm),
            fun h0 ↦ by rw [h0, σ1.map_zero]⟩
        · change σ0 w.1 = 0 ↔ w.1 = 0
          exact ⟨fun h0 ↦ σ0.toAddEquiv.injective (h0.trans σ0.map_zero.symm),
            fun h0 ↦ by rw [h0, σ0.map_zero]⟩
        · exact hW0_iff w
        · exact hW1_iff w
        · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
          · rw [H.liftEngineGroup_subgroups_even_add_four k]
            change (σ0 w.1 ∈ H.M.subgroups k ∧ σ1 w.2 = 0) ↔
              (w.1 ∈ H.M.subgroups k ∧ w.2 = 0)
            rw [σ0.map_mem_iff k w.1]
            refine and_congr_right fun _ ↦
              ⟨fun h0 ↦ σ1.toAddEquiv.injective (h0.trans σ1.map_zero.symm),
                fun h0 ↦ by rw [h0, σ1.map_zero]⟩
          · have hm : 2 * k + 1 + 4 = 2 * k + 5 := by omega
            rw [hm, H.liftEngineGroup_subgroups_odd_add_five k]
            change (σ0 w.1 = 0 ∧ σ1 w.2 ∈ H.M.subgroups k) ↔
              (w.1 = 0 ∧ w.2 ∈ H.M.subgroups k)
            rw [σ1.map_mem_iff k w.2]
            refine and_congr_left fun _ ↦
              ⟨fun h0 ↦ σ0.toAddEquiv.injective (h0.trans σ0.map_zero.symm),
                fun h0 ↦ by rw [h0, σ0.map_zero]⟩ }
  rw [TaggedAbelianGroup.liftsToAut_iff]
  have hX0 := TaggedAbelianGroup.isAutInvariantSet_iff.1 H.isAutInvariantSet_X0Set σ
  refine ⟨σ, hX0, fun x ↦ ?_⟩
  have hx : (⟨σ x.1, (hX0 x.1).2 x.2⟩ : H.X0Set) = permX0 x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change σ1 x.1.2 = 0
      rw [(H.mem_X0Set_iff.1 x.2).2, σ1.map_zero]
  rw [hx, hpermX0_quot]

/-! ### 7. Claim 2 of Proposition 3.4 (`main.tex:640-662`) -/

/-- Action of $\sigma \in \mathrm{Aut}(N)$ on $X_0$. -/
noncomputable def autOnX0 (σ : H.liftEngineGroup.Aut) : Equiv.Perm H.X0Set :=
  σ.restrictToInvariantSet H.isAutInvariantSet_X0Set

@[simp]
theorem coe_autOnX0 (σ : H.liftEngineGroup.Aut) (x : H.X0Set) :
    (H.autOnX0 σ x : EngineCarrier) = σ x.1 :=
  TaggedAbelianGroup.Aut.coe_restrictToInvariantSet H.isAutInvariantSet_X0Set σ x

/-- Action of $\sigma \in \mathrm{Aut}(N)$ on $X_1$. -/
noncomputable def autOnX1 (σ : H.liftEngineGroup.Aut) : Equiv.Perm H.X1Set :=
  σ.restrictToInvariantSet H.isAutInvariantSet_X1Set

@[simp]
theorem coe_autOnX1 (σ : H.liftEngineGroup.Aut) (z : H.X1Set) :
    (H.autOnX1 σ z : EngineCarrier) = σ z.1 :=
  TaggedAbelianGroup.Aut.coe_restrictToInvariantSet H.isAutInvariantSet_X1Set σ z

/-- **Proposition 3.4, Claim 2(i) (`main.tex:642, 648-650`)**: For any $\sigma \in \mathrm{Aut}(N)$,
$\{x, y\} \in [X_0]^2$, and $z \in X_1$ with $z / E_1 = k^*(\{x, y\})$, we have
$\sigma(z) / E_1 = k^*(\{\sigma(x), \sigma(y)\})$. -/
theorem lift_claim2_i_kStar_map (σ : H.liftEngineGroup.Aut) {x y : H.X0Set} (hxy : x ≠ y)
    {z : H.X1Set}
    (hz : Quotient.mk H.E1Setoid z = H.kStarEquiv (UnorderedPair.mkOfNe hxy)) :
    Quotient.mk H.E1Setoid (H.autOnX1 σ z) =
      H.kStarEquiv (UnorderedPair.mkOfNe ((H.autOnX0 σ).injective.ne hxy)) := by
  let s : H.S0Set := H.jEquiv (UnorderedPair.mkOfNe hxy)
  have hzs : Quotient.mk H.E1Setoid z = H.kEquiv s := hz
  have hmemT : s.1 + z.1 ∈ H.TSet := ⟨s, z, hzs, rfl⟩
  have hmemW0 : s.1 + z.1 ∈ H.W0Subgroup := AddSubgroup.subset_closure hmemT
  have hσW0 : σ (s.1 + z.1) ∈ H.W0Subgroup := (σ.map_mem_iff 2 (s.1 + z.1)).2 hmemW0
  let s' : H.S0Set := H.jEquiv (UnorderedPair.mkOfNe ((H.autOnX0 σ).injective.ne hxy))
  have hσs : σ s.1 = s'.1 := by
    simp [s, s', σ.map_add]
  have hs'2 : s'.1.2 = 0 := H.pairSumVal_snd _
  have hσ_snd : (σ (s.1 + z.1)).2 = (H.autOnX1 σ z).1.2 := by
    rw [σ.map_add, hσs, H.coe_autOnX1]
    change s'.1.2 + (σ z.1).2 = (σ z.1).2
    rw [hs'2, zero_add]
  obtain ⟨_, hT'⟩ := (H.lift_claim1_unique_proj (H.autOnX1 σ z)).2 (σ (s.1 + z.1)) hσW0 hσ_snd
  rcases hT' with ⟨s'', z'', hz'', hweq⟩
  have hσz1 : (σ z.1).1 = 0 := by
    rw [← H.coe_autOnX1]
    exact (H.mem_X1Set_iff.1 (H.autOnX1 σ z).2).1
  have hz''1 : z''.1.1 = 0 := (H.mem_X1Set_iff.1 z''.2).1
  have hs''2 : s''.1.2 = 0 := by obtain ⟨p, hp⟩ := s''.2; rw [← hp]; exact H.pairSumVal_snd p
  have hs_eq : s' = s'' := by
    apply Subtype.ext
    apply Prod.ext
    · have h1 := congrArg Prod.fst hweq
      rw [σ.map_add, hσs] at h1
      change s'.1.1 + (σ z.1).1 = s''.1.1 + z''.1.1 at h1
      rw [hσz1, hz''1, add_zero, add_zero] at h1
      exact h1
    · rw [hs'2, hs''2]
  have hz_eq : H.autOnX1 σ z = z'' := by
    apply Subtype.ext
    apply Prod.ext
    · rw [H.coe_autOnX1, hσz1, hz''1]
    · have h2 := congrArg Prod.snd hweq
      rw [hσ_snd] at h2
      change (H.autOnX1 σ z).1.2 = s''.1.2 + z''.1.2 at h2
      rw [hs''2, zero_add] at h2
      exact h2
  rw [hz_eq, hz'', ← hs_eq]
  rfl

/-- **Proposition 3.4(4) (`main.tex:552-554`)**: For all $\{x, y\} \in [X_0]^2$, $z \in X_1$, and
$\sigma \in \mathrm{Aut}(N)$, $k^*(\{x, y\}) = z / E_1 \iff k^*(\{\sigma(x), \sigma(y)\}) =
\sigma(z) / E_1$. -/
theorem lift_claim2_i_kStar_iff (σ : H.liftEngineGroup.Aut) {x y : H.X0Set} (hxy : x ≠ y)
    (z : H.X1Set) :
    H.kStarEquiv (UnorderedPair.mkOfNe hxy) = Quotient.mk H.E1Setoid z ↔
      H.kStarEquiv (UnorderedPair.mkOfNe ((H.autOnX0 σ).injective.ne hxy)) =
        Quotient.mk H.E1Setoid (H.autOnX1 σ z) := by
  refine ⟨fun h ↦ (H.lift_claim2_i_kStar_map σ hxy h.symm).symm, fun h ↦ ?_⟩
  have h' := H.lift_claim2_i_kStar_map σ.symm ((H.autOnX0 σ).injective.ne hxy) h.symm
  have hx : H.autOnX0 σ.symm (H.autOnX0 σ x) = x := Subtype.ext (by simp)
  have hy : H.autOnX0 σ.symm (H.autOnX0 σ y) = y := Subtype.ext (by simp)
  have hz : H.autOnX1 σ.symm (H.autOnX1 σ z) = z := Subtype.ext (by simp)
  have hpair : UnorderedPair.mkOfNe
      ((H.autOnX0 σ.symm).injective.ne ((H.autOnX0 σ).injective.ne hxy)) =
      UnorderedPair.mkOfNe hxy := by
    apply Subtype.ext
    change s(H.autOnX0 σ.symm (H.autOnX0 σ x), H.autOnX0 σ.symm (H.autOnX0 σ y)) = s(x, y)
    rw [hx, hy]
  rw [hz, hpair] at h'
  exact h'.symm

/-- **Proposition 3.4, Claim 2(ii) (`main.tex:643, 652-653`)**: Every $\sigma \in \mathrm{Aut}(N)$
preserves $E_1 \subseteq X_1^2$ setwise. -/
theorem lift_claim2_ii_isAutInvariantSetoid_E1 :
    H.liftEngineGroup.IsAutInvariantSetoid H.isAutInvariantSet_X1Set H.E1Setoid := by
  rw [TaggedAbelianGroup.isAutInvariantSetoid_iff]
  intro σ z z'
  obtain ⟨p, hp⟩ := H.kStarEquiv.surjective (Quotient.mk H.E1Setoid z)
  obtain ⟨x, y, hxy, rfl⟩ := UnorderedPair.exists_rep p
  rw [← Quotient.eq (r := H.E1Setoid), ← Quotient.eq (r := H.E1Setoid)]
  have hz := (H.lift_claim2_i_kStar_iff σ hxy z).1 hp
  change Quotient.mk H.E1Setoid (H.autOnX1 σ z) = Quotient.mk H.E1Setoid (H.autOnX1 σ z') ↔
    Quotient.mk H.E1Setoid z = Quotient.mk H.E1Setoid z'
  rw [← hz, ← hp]
  exact (H.lift_claim2_i_kStar_iff σ hxy z').symm

/-- **Proposition 3.4, Claim 2(iii) (`main.tex:644, 655-656`)**: $W_1^N \cap X_1 = Q$, and hence
every $\sigma \in \mathrm{Aut}(N)$ fixes $Q$ setwise. -/
theorem lift_claim2_iii_W1_inter_X1_eq_Q :
    ((H.W1Subgroup : Set EngineCarrier) ∩ H.X1Set = H.QSet) ∧
      H.liftEngineGroup.IsAutInvariantSet H.QSet := by
  have hinter : (H.W1Subgroup : Set EngineCarrier) ∩ H.X1Set = H.QSet := by
    ext w
    refine ⟨fun ⟨hwW1, hwX1⟩ ↦ ?_,
      fun hwQ ↦ ⟨AddSubgroup.subset_closure hwQ, by rcases hwQ with ⟨z, _, rfl⟩; exact z.2⟩⟩
    let z : H.X1Set := ⟨w, hwX1⟩
    let S : Set H.M.complementUnion := H.x1Equiv '' H.QSubSet
    have hproj : w.2 ∈ AddSubgroup.closure (Subtype.val '' S) := by
      refine AddSubgroup.closure_induction
        (p := fun v _ ↦ v.2 ∈ AddSubgroup.closure (Subtype.val '' S)) ?_ ?_ ?_ ?_ hwW1
      · rintro _ ⟨u, huQ, rfl⟩
        exact AddSubgroup.subset_closure ⟨H.x1Equiv u, ⟨u, huQ, rfl⟩, rfl⟩
      · exact AddSubgroup.zero_mem _
      · intro a b _ _ ha hb
        exact AddSubgroup.add_mem _ ha hb
      · intro a _ ha
        exact AddSubgroup.neg_mem _ ha
    have hzS : H.x1Equiv z ∈ S :=
      (H.closure_inter_complementUnion_eq S (H.x1Equiv z)).1 hproj
    rcases hzS with ⟨z', hz'Q, hz'eq⟩
    have hzz' : z = z' := H.x1Equiv.injective hz'eq.symm
    exact ⟨z, hzz' ▸ hz'Q, rfl⟩
  refine ⟨hinter, TaggedAbelianGroup.isAutInvariantSet_iff.2 fun σ w ↦ ?_⟩
  rw [← hinter, mem_inter_iff, mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe]
  exact and_congr (σ.map_mem_iff 3 w)
    (TaggedAbelianGroup.isAutInvariantSet_iff.1 H.isAutInvariantSet_X1Set σ w)

/-- **Proposition 3.4, Claim 2(iv) (`main.tex:645, 658-661`)**: Every $\sigma \in \mathrm{Aut}(N)$
preserves $E_0 \subseteq X_0^2$ setwise. -/
theorem lift_claim2_iv_isAutInvariantSetoid_E0 :
    H.liftEngineGroup.IsAutInvariantSetoid H.isAutInvariantSet_X0Set H.E0Setoid := by
  rw [TaggedAbelianGroup.isAutInvariantSetoid_iff]
  intro σ x y
  by_cases hxy : x = y
  · subst hxy
    exact ⟨fun _ ↦ H.E0Setoid.refl x, fun _ ↦ H.E0Setoid.refl _⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep (H.kStarEquiv (UnorderedPair.mkOfNe hxy))
    have hσz : Quotient.mk H.E1Setoid (H.autOnX1 σ z) =
        H.kStarEquiv (UnorderedPair.mkOfNe ((H.autOnX0 σ).injective.ne hxy)) :=
      H.lift_claim2_i_kStar_map σ hxy hz
    change H.E0Setoid (H.autOnX0 σ x) (H.autOnX0 σ y) ↔ H.E0Setoid x y
    rw [← H.mem_QSubSet_iff_of_kStarEquiv hxy hz,
      ← H.mem_QSubSet_iff_of_kStarEquiv ((H.autOnX0 σ).injective.ne hxy) hσz]
    have hQ := TaggedAbelianGroup.isAutInvariantSet_iff.1
      H.lift_claim2_iii_W1_inter_X1_eq_Q.2 σ z.1
    have h1 : (H.autOnX1 σ z : H.X1Set) ∈ H.QSubSet ↔ σ z.1 ∈ H.QSet :=
      ⟨fun h ↦ ⟨H.autOnX1 σ z, h, H.coe_autOnX1 σ z⟩,
        fun ⟨z', hz', hzeq⟩ ↦
          Subtype.val_injective (hzeq.trans (H.coe_autOnX1 σ z).symm) ▸ hz'⟩
    have h2 : z ∈ H.QSubSet ↔ z.1 ∈ H.QSet :=
      ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨z', hz', hzeq⟩ ↦ Subtype.val_injective hzeq ▸ hz'⟩
    rw [h1, h2]
    exact hQ

/-! ### 8. Linear independence of $X_0 \cup X_1$ and $Z_G$ span recovery (`main.tex:549, 700`) -/

/-- $X_0$ and $X_1$ are disjoint (`main.tex:549`). -/
theorem disjoint_X0Set_X1Set : Disjoint H.X0Set H.X1Set := by
  rw [Set.disjoint_left]
  intro w hw0 hw1
  have h1 : w.1 ∈ H.M.complementUnion := (H.mem_X0Set_iff.1 hw0).1
  have h0 : w.1 = 0 := (H.mem_X1Set_iff.1 hw1).1
  exact H.M.zero_notMem_complementUnion (h0 ▸ h1)

private theorem finsupp_sum_apply {α : Type*} (s : Finset α)
    (f : α → (H.M.complementUnion →₀ ZMod 2)) (u : H.M.complementUnion) :
    (∑ j ∈ s, f j) u = ∑ j ∈ s, f j u := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- **Proposition 3.4(1) (`main.tex:549`)**: $X_0 \cup X_1$ is linearly independent over
$\mathbb{F}_2$. -/
theorem linearIndependent_X0Set_union_X1Set :
    LinearIndependent (ZMod 2) (Subtype.val : ↥(H.X0Set ∪ H.X1Set) → EngineCarrier) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  rcases i.2 with hw0 | hw1
  · have hfst : (∑ j ∈ s, g j • j.1).1 = 0 := congrArg Prod.fst hsum
    have hcoord : (H.basis.repr (∑ j ∈ s, g j • j.1).1) (H.x0Equiv ⟨i.1, hw0⟩) = 0 := by
      rw [hfst, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [Prod.fst_sum, map_sum, H.finsupp_sum_apply] at hcoord
    have hterm (j : ↥(H.X0Set ∪ H.X1Set)) :
        (H.basis.repr (g j • j.1).1) (H.x0Equiv ⟨i.1, hw0⟩) =
          if j = i then g i else 0 := by
      change (H.basis.repr (g j • j.1.1)) (H.x0Equiv ⟨i.1, hw0⟩) = if j = i then g i else 0
      rw [map_smul, Finsupp.smul_apply]
      rcases j.2 with hv0 | hv1
      · have hrepr : H.basis.repr j.1.1 = Finsupp.single (H.x0Equiv ⟨j.1, hv0⟩) 1 :=
          H.basis_repr_coe (H.x0Equiv ⟨j.1, hv0⟩)
        rw [hrepr, Finsupp.single_apply]
        by_cases hji : j = i
        · subst hji
          simp
        · have hne1 : H.x0Equiv ⟨j.1, hv0⟩ ≠ H.x0Equiv ⟨i.1, hw0⟩ :=
            fun h ↦ hji (Subtype.ext
              (congrArg (Subtype.val : H.X0Set → EngineCarrier) (H.x0Equiv.injective h)))
          simp [hne1, hji]
      · have hv10 : j.1.1 = 0 := (H.mem_X1Set_iff.1 hv1).1
        have hne : j ≠ i := fun h ↦
          Set.disjoint_left.1 H.disjoint_X0Set_X1Set hw0 (h ▸ hv1)
        simp [hv10, hne]
    simp_rw [hterm] at hcoord
    simpa [hi] using hcoord
  · have hsnd : (∑ j ∈ s, g j • j.1).2 = 0 := congrArg Prod.snd hsum
    have hcoord : (H.basis.repr (∑ j ∈ s, g j • j.1).2) (H.x1Equiv ⟨i.1, hw1⟩) = 0 := by
      rw [hsnd, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [Prod.snd_sum, map_sum, H.finsupp_sum_apply] at hcoord
    have hterm (j : ↥(H.X0Set ∪ H.X1Set)) :
        (H.basis.repr (g j • j.1).2) (H.x1Equiv ⟨i.1, hw1⟩) =
          if j = i then g i else 0 := by
      change (H.basis.repr (g j • j.1.2)) (H.x1Equiv ⟨i.1, hw1⟩) = if j = i then g i else 0
      rw [map_smul, Finsupp.smul_apply]
      rcases j.2 with hv0 | hv1
      · have hv02 : j.1.2 = 0 := (H.mem_X0Set_iff.1 hv0).2
        have hne : j ≠ i := fun h ↦
          Set.disjoint_left.1 H.disjoint_X0Set_X1Set hv0 (h.symm ▸ hw1)
        simp [hv02, hne]
      · have hrepr : H.basis.repr j.1.2 = Finsupp.single (H.x1Equiv ⟨j.1, hv1⟩) 1 :=
          H.basis_repr_coe (H.x1Equiv ⟨j.1, hv1⟩)
        rw [hrepr, Finsupp.single_apply]
        by_cases hji : j = i
        · subst hji
          simp
        · have hne1 : H.x1Equiv ⟨j.1, hv1⟩ ≠ H.x1Equiv ⟨i.1, hw1⟩ :=
            fun h ↦ hji (Subtype.ext
              (congrArg (Subtype.val : H.X1Set → EngineCarrier) (H.x1Equiv.injective h)))
          simp [hne1, hji]
    simp_rw [hterm] at hcoord
    simpa [hi] using hcoord

/-- For any subset $Z \subseteq X_1$, $\langle Z \rangle \cap X_1 = Z$ by linear independence of
$X_1$ (`main.tex:655, 700`). -/
theorem closure_inter_X1Set_eq (Z : Set H.X1Set) (z : H.X1Set) :
    z.1 ∈ AddSubgroup.closure (Subtype.val '' Z) ↔ z ∈ Z := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ AddSubgroup.subset_closure ⟨z, hz, rfl⟩⟩
  let S : Set H.M.complementUnion := H.x1Equiv '' Z
  have hproj : z.1.2 ∈ AddSubgroup.closure (Subtype.val '' S) := by
    refine AddSubgroup.closure_induction
      (p := fun v _ ↦ v.2 ∈ AddSubgroup.closure (Subtype.val '' S)) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, huZ, rfl⟩
      exact AddSubgroup.subset_closure ⟨H.x1Equiv u, ⟨u, huZ, rfl⟩, rfl⟩
    · exact AddSubgroup.zero_mem _
    · intro a b _ _ ha hb
      exact AddSubgroup.add_mem _ ha hb
    · intro a _ ha
      exact AddSubgroup.neg_mem _ ha
  have hzS : H.x1Equiv z ∈ S :=
    (H.closure_inter_complementUnion_eq S (H.x1Equiv z)).1 hproj
  rcases hzS with ⟨z', hz'Z, hz'eq⟩
  exact H.x1Equiv.injective hz'eq.symm ▸ hz'Z

/-- Decidable membership characterization for $w \in \langle Z \rangle$ when $Z \subseteq X_1$:
$w = (w_1, w_2) \in \langle Z \rangle$ iff $w_1 = 0$ and every basis element in the support of
$w_2$ belongs to $Z$. -/
theorem mem_closure_X1Set_iff (Z : Set H.X1Set) (w : EngineCarrier) :
    w ∈ AddSubgroup.closure (Subtype.val '' Z) ↔
      w.1 = 0 ∧ ∀ u ∈ (H.basis.repr w.2).support, H.x1Equiv.symm u ∈ Z := by
  classical
  constructor
  · intro hw
    refine AddSubgroup.closure_induction
      (p := fun v _ ↦ v.1 = 0 ∧ ∀ u ∈ (H.basis.repr v.2).support, H.x1Equiv.symm u ∈ Z)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨z, hzZ, rfl⟩
      refine ⟨(H.mem_X1Set_iff.1 z.2).1, fun u hu ↦ ?_⟩
      have hrepr : H.basis.repr z.1.2 = Finsupp.single (H.x1Equiv z) 1 :=
        H.basis_repr_coe (H.x1Equiv z)
      rw [hrepr, Finsupp.mem_support_iff, Finsupp.single_apply] at hu
      by_cases h : H.x1Equiv z = u
      · subst h
        simpa using hzZ
      · simp [h] at hu
    · simp
    · intro a b _ _ ha hb
      refine ⟨by change a.1 + b.1 = 0; rw [ha.1, hb.1, add_zero], fun u hu ↦ ?_⟩
      change u ∈ (H.basis.repr (a.2 + b.2)).support at hu
      rw [map_add] at hu
      rcases Finset.mem_union.1 (Finsupp.support_add hu) with hua | hub
      · exact ha.2 u hua
      · exact hb.2 u hub
    · intro a _ ha
      refine ⟨by change -a.1 = 0; rw [ha.1, neg_zero], fun u hu ↦ ?_⟩
      change u ∈ (H.basis.repr (-a.2)).support at hu
      rw [map_neg, Finsupp.support_neg] at hu
      exact ha.2 u hu
  · rintro ⟨hw1, hsupp⟩
    have hw2_eq : w.2 = ∑ u ∈ (H.basis.repr w.2).support, (H.basis.repr w.2 u) • u.1 := by
      apply H.basis.repr.injective
      ext v
      rw [map_sum, H.finsupp_sum_apply]
      simp only [map_smul, H.basis_repr_coe, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply]
      by_cases hv : v ∈ (H.basis.repr w.2).support
      · rw [Finset.sum_eq_single v (fun b _ hbv ↦ by simp [hbv]) (fun h ↦ (h hv).elim)]
        simp
      · rw [Finset.sum_eq_zero (fun b hb ↦ by
          have hbv : b ≠ v := fun h ↦ hv (h ▸ hb)
          simp [hbv])]
        exact Finsupp.notMem_support_iff.1 hv
    have hw_eq : w = ∑ u ∈ (H.basis.repr w.2).support,
        ((0 : F2Seq), (H.basis.repr w.2 u) • u.1) := by
      apply Prod.ext
      · rw [hw1, Prod.fst_sum, Finset.sum_const_zero]
      · rw [Prod.snd_sum, ← hw2_eq]
    rw [hw_eq]
    refine AddSubgroup.sum_mem _ fun u hu ↦ ?_
    have huZ : H.x1Equiv.symm u ∈ Z := hsupp u hu
    have hmem : ((0 : F2Seq), u.1) ∈ AddSubgroup.closure (Subtype.val '' Z) :=
      AddSubgroup.subset_closure ⟨H.x1Equiv.symm u, huZ, rfl⟩
    have hc : (H.basis.repr w.2) u = 1 :=
      match (H.basis.repr w.2) u, Finsupp.mem_support_iff.1 hu with
      | 1, _ => rfl
      | 0, h => (h rfl).elim
    rw [hc, one_smul]
    exact hmem

/-- **Proposition 3.4 (, `main.tex:546-557`)**: From any `H : HerringDatum`, the
tagged abelian group $N = H.\mathrm{liftEngineGroup}$ on universe
$\bigoplus_\omega \mathbb{F}_2 \oplus \bigoplus_\omega \mathbb{F}_2$ and the
$\mathrm{Aut}(N)$-invariant sets $X_0, X_1 \subseteq N$ and invariant equivalence relations
$E_0, E_1$ satisfy all four conditions of Proposition 3.4. -/
theorem proposition_3_4_of_herringDatum :
    H.liftEngineGroup.IsAutInvariantSet H.X0Set ∧
    H.liftEngineGroup.IsAutInvariantSet H.X1Set ∧
    H.liftEngineGroup.IsAutInvariantSetoid H.isAutInvariantSet_X0Set H.E0Setoid ∧
    H.liftEngineGroup.IsAutInvariantSetoid H.isAutInvariantSet_X1Set H.E1Setoid ∧
    LinearIndependent (ZMod 2) (Subtype.val : ↥(H.X0Set ∪ H.X1Set) → EngineCarrier) ∧
    Infinite (Quotient H.E0Setoid) ∧
    Infinite (Quotient H.E1Setoid) ∧
    (∀ h : Equiv.Perm (Quotient H.E0Setoid), H.liftEngineGroup.LiftsToAut H.E0Setoid h) ∧
    (∀ (σ : H.liftEngineGroup.Aut) {x y : H.X0Set} (hxy : x ≠ y) (z : H.X1Set),
      H.kStarEquiv (UnorderedPair.mkOfNe hxy) = Quotient.mk H.E1Setoid z ↔
        H.kStarEquiv (UnorderedPair.mkOfNe ((H.autOnX0 σ).injective.ne hxy)) =
          Quotient.mk H.E1Setoid (H.autOnX1 σ z)) :=
  ⟨H.isAutInvariantSet_X0Set,
    H.isAutInvariantSet_X1Set,
    H.lift_claim2_iv_isAutInvariantSetoid_E0,
    H.lift_claim2_ii_isAutInvariantSetoid_E1,
    H.linearIndependent_X0Set_union_X1Set,
    H.instInfiniteQuotE0,
    H.instInfiniteQuotE1,
    H.lift_liftsToAut,
    fun σ _ _ hxy z ↦ H.lift_claim2_i_kStar_iff σ hxy z⟩

end HerringDatum

end Papers.arxiv_2202_07452
