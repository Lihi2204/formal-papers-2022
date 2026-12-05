module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.RootlessTrees
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Determinants of Incidence Matrices for Mixed Cycles (Lemmas 2.3 and 2.4)

Formalizes the cyclic bidiagonal determinant identity, edge-endpoint incidence ratio lemmas, and
Lemmas 2.3 and 2.4 of `arXiv:2207.07214` for arbitrary general incidence matrices
`IsIncidenceS`/`IsIncidenceT`.

## Main declarations

- `det_cyclicBidiagonal`, `isIncidenceS_mul_star_other`, `isIncidenceT_mul_star_other`,
  `walkProd_eq_prod_getVert`
- `cycleEdge`, `cycle_getVert_finRotate`, `cycle_getVert_injective`
- `norm_det_isIncidenceS_cycle` (Lemma 2.3), `norm_det_isIncidenceT_cycle` (Lemma 2.4)

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Lemma 2.3 (lines 241–298): `norm_det_isIncidenceS_cycle`.
  - Lemma 2.4 (lines 302–345): `norm_det_isIncidenceT_cycle`.

## Formalization Notes

None for the results in this module.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Cyclic Bidiagonal Determinants and Edge-Endpoint Incidence Ratios -/

section CyclicHelpers

/-- Value of `finRotate n i` modulo `n`. -/
lemma finRotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    by_cases hlast : i = Fin.last m
    · subst hlast
      simp
    · have hlt : i.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun heq ↦ hlast (Fin.ext heq))
      simp only [hlast, ↓reduceIte]
      change i.1 + 1 = (i.1 + 1) % (m + 1)
      exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Value of the `k`-fold iterate `(finRotate n)^[k] i` modulo `n`. -/
lemma finRotate_iterate_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((finRotate n)^[k] i).1 = (i.1 + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', finRotate_val, ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [finRotate_val] at hv
  have hi := i.2
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

/-- **Cyclic bidiagonal determinant identity**: for `n ≥ 2`, a matrix `M : Matrix (Fin n) (Fin n) ℂ`
supported on the diagonal and cyclic subdiagonal `(finRotate n j, j)` satisfies
`M.det = (∏ j, M j j) + (-1) ^ (n - 1) * (∏ j, M (finRotate n j) j)`. -/
theorem det_cyclicBidiagonal {n : ℕ} (hn : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j : Fin n, i ≠ j → i ≠ finRotate n j → M i j = 0) :
    M.det = (∏ j : Fin n, M j j) + (-1 : ℂ) ^ (n - 1) * (∏ j : Fin n, M (finRotate n j) j) := by
  have hrot_ne : finRotate n ≠ 1 := by
    intro h
    exact finRotate_ne_self hn ⟨0, by omega⟩
      (congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ ⟨0, by omega⟩) h)
  rw [Matrix.det_apply]
  have hzero : ∀ σ : Equiv.Perm (Fin n),
      σ ∉ ({1, finRotate n} : Finset (Equiv.Perm (Fin n))) →
        Equiv.Perm.sign σ • ∏ j : Fin n, M (σ j) j = 0 := by
    intro σ hnot
    suffices hprod : ∏ j : Fin n, M (σ j) j = 0 by simp [hprod]
    by_contra hnz
    change ∏ j : Fin n, M (σ j) j ≠ 0 at hnz
    rw [Finset.prod_ne_zero_iff] at hnz
    have hstep : ∀ j : Fin n, σ j = j ∨ σ j = finRotate n j := fun j ↦ by
      by_contra hneither
      push Not at hneither
      exact hnz j (Finset.mem_univ j) (hM (σ j) j hneither.1 hneither.2)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases hfix : ∃ j₀ : Fin n, σ j₀ = j₀
    · obtain ⟨j₀, hj₀⟩ := hfix
      have hback : ∀ k : ℕ, ∀ x : Fin n,
          σ ((finRotate n)^[k] x) = (finRotate n)^[k] x → σ x = x := by
        intro k
        induction k with
        | zero => intro x hx; exact hx
        | succ k ih =>
          intro x hx
          rw [Function.iterate_succ_apply] at hx
          have hfx : σ (finRotate n x) = finRotate n x := ih (finRotate n x) hx
          rcases hstep x with h1 | h2
          · exact h1
          · exfalso
            have hinj := σ.injective (h2.trans hfx.symm)
            exact finRotate_ne_self hn x hinj.symm
      apply hnot.1
      refine Equiv.ext fun x ↦ ?_
      let k : ℕ := (j₀.1 + n - x.1) % n
      have hreach : (finRotate n)^[k] x = j₀ := by
        apply Fin.ext
        rw [finRotate_iterate_val]
        have hx := x.2
        have hj := j₀.2
        dsimp only [k]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hsum : x.1 + (j₀.1 + n - x.1) = j₀.1 + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      exact hback k x (by rw [hreach]; exact hj₀)
    · push Not at hfix
      apply hnot.2
      refine Equiv.ext fun x ↦ ?_
      rcases hstep x with h1 | h2
      · exact absurd h1 (hfix x)
      · exact h2
  rw [← Finset.sum_subset (Finset.subset_univ ({1, finRotate n} : Finset (Equiv.Perm (Fin n))))
    (fun σ _ hnot ↦ hzero σ hnot), Finset.sum_pair hrot_ne.symm]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq, sign_finRotate,
    Units.smul_def, zsmul_eq_mul]
  congr 1
  have hcast : ((((-1 : ℤˣ) ^ (n - 1) : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (n - 1) := by
    push_cast; rfl
  rw [hcast]

private lemma mul_star_self_unit {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

/-- For any general incidence matrix `S` (`IsIncidenceS X S`) and adjacent vertices `u, v` joined
by edge `e = s(u, v)`, the paired entry product `S u e * star (S v e)` equals
`-hermitianAdjSecond X u v`. -/
theorem isIncidenceS_mul_star_other {V : Type*} [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {u v : V} {e : X.underlyingGraph.edgeFinset} (he : e.1 = s(u, v))
    (hadj : X.underlyingGraph.Adj u v) :
    S u e * star (S v e) = -hermitianAdjSecond X u v := by
  have hv : v ∈ e.1 := he ▸ Sym2.mem_mk_right u v
  have hu : u ∈ e.1 := he ▸ Sym2.mem_mk_left u v
  have hvv : S v e * star (S v e) = 1 := mul_star_self_unit (hS.norm_eq_one hv)
  have huu : S u e * star (S u e) = 1 := mul_star_self_unit (hS.norm_eq_one hu)
  rcases hadj with hdig | harc | harc'
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hdig,
      hS.digon_eq he hdig, neg_mul, hvv]
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 harc,
      hS.arc_eq he harc, mul_assoc, hvv, mul_one]
  · have hvu : S v e = -omega2 * S u e := hS.arc_eq (he.trans Sym2.eq_swap) harc'
    rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 harc', hvu,
      star_mul, star_neg]
    calc S u e * (star (S u e) * -star omega2)
        = (S u e * star (S u e)) * -star omega2 := by ring
      _ = -star omega2 := by rw [huu, one_mul]

/-- For any general quasi-incidence matrix `Tmat` (`IsIncidenceT X Tmat`) and adjacent vertices
`u, v` joined by edge `e = s(u, v)`, `Tmat u e * star (Tmat v e) = hermitianAdjSecond X u v`. -/
theorem isIncidenceT_mul_star_other {V : Type*} [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X Tmat)
    {u v : V} {e : X.underlyingGraph.edgeFinset} (he : e.1 = s(u, v))
    (hadj : X.underlyingGraph.Adj u v) :
    Tmat u e * star (Tmat v e) = hermitianAdjSecond X u v := by
  have hv : v ∈ e.1 := he ▸ Sym2.mem_mk_right u v
  have hu : u ∈ e.1 := he ▸ Sym2.mem_mk_left u v
  have hvv : Tmat v e * star (Tmat v e) = 1 := mul_star_self_unit (hT.norm_eq_one hv)
  have huu : Tmat u e * star (Tmat u e) = 1 := mul_star_self_unit (hT.norm_eq_one hu)
  rcases hadj with hdig | harc | harc'
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hdig,
      hT.digon_eq he hdig, hvv]
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 harc,
      hT.arc_eq he harc, mul_assoc, hvv, mul_one]
  · have hvu : Tmat v e = omega2 * Tmat u e := hT.arc_eq (he.trans Sym2.eq_swap) harc'
    rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 harc', hvu, star_mul]
    calc Tmat u e * (star (Tmat u e) * star omega2)
        = (Tmat u e * star (Tmat u e)) * star omega2 := by ring
      _ = star omega2 := by rw [huu, one_mul]

/-- The walk product `G.walkProd w p` equals the product of `w` over consecutive `getVert` pairs. -/
theorem walkProd_eq_prod_getVert {V M : Type*} [CommMonoid M] (G : SimpleGraph V)
    (w : V → V → M) {u v : V} (p : G.Walk u v) :
    G.walkProd w p = ∏ j : Fin p.length, w (p.getVert j.1) (p.getVert (j.1 + 1)) := by
  induction p with
  | nil =>
    rw [SimpleGraph.walkProd_nil]
    exact (Finset.prod_eq_one fun j _ ↦ Fin.elim0 (Fin.cast Walk.length_nil j)).symm
  | cons hadj q ih =>
    rw [SimpleGraph.walkProd_cons, Walk.length_cons, Fin.prod_univ_succ]
    simp only [Walk.getVert_zero, Walk.getVert_cons_succ, Fin.val_zero, Fin.val_succ]
    rw [ih]

end CyclicHelpers

/-! ### 2. Lemmas 2.3 and 2.4: Determinants of Mixed Cycles -/

section Lemmas23And24

variable {V : Type*}

/-- Along a closed walk `p`, indexing by `finRotate p.length j` equals `getVert (j + 1)`. -/
lemma cycle_getVert_finRotate {G : SimpleGraph V} {v₀ : V}
    (p : G.Walk v₀ v₀) (j : Fin p.length) :
    p.getVert (finRotate p.length j).1 = p.getVert (j.1 + 1) := by
  rw [finRotate_val]
  by_cases hlt : j.1 + 1 < p.length
  · rw [Nat.mod_eq_of_lt hlt]
  · have heq : j.1 + 1 = p.length := by omega
    rw [heq, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]

/-- On a cycle `p`, the vertex map `i ↦ p.getVert i.1` on `Fin p.length` is injective. -/
lemma cycle_getVert_injective {G : SimpleGraph V} {v₀ : V}
    {p : G.Walk v₀ v₀} (hp : p.IsCycle) :
    Function.Injective (fun i : Fin p.length ↦ p.getVert i.1) := by
  have hnodup : p.support.tail.Nodup := hp.support_nodup
  have hlen : p.support.tail.length = p.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hget : ∀ k : Fin p.length,
      p.support.tail[k.1]'(by omega) = p.getVert (finRotate p.length k).1 := fun k ↦ by
    rw [cycle_getVert_finRotate, List.getElem_tail, Walk.getVert_eq_support_getElem]
    omega
  have hcomp : Function.Injective (fun k : Fin p.length ↦ p.getVert (finRotate p.length k).1) := by
    intro k₁ k₂ heq
    dsimp only at heq
    rw [← hget k₁, ← hget k₂] at heq
    have hk := (List.Nodup.getElem_inj_iff hnodup).mp heq
    exact Fin.ext hk
  intro i₁ i₂ heq
  apply (finRotate p.length).symm.injective
  apply hcomp
  dsimp only
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact heq

/-- The `j`-th edge of a closed walk `p : X.underlyingGraph.Walk v₀ v₀` in
`X.underlyingGraph.edgeFinset`. -/
def cycleEdge [Fintype V] (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {v₀ : V} (p : X.underlyingGraph.Walk v₀ v₀) (j : Fin p.length) :
    X.underlyingGraph.edgeFinset :=
  ⟨s(p.getVert j.1, p.getVert (finRotate p.length j).1), SimpleGraph.mem_edgeFinset.mpr <| by
    rw [cycle_getVert_finRotate]
    exact p.adj_getVert_succ j.2⟩

/-- Underlying unordered pair of `cycleEdge X p j`. -/
@[simp] theorem cycleEdge_val [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {v₀ : V} (p : X.underlyingGraph.Walk v₀ v₀) (j : Fin p.length) :
    (cycleEdge X p j).1 = s(p.getVert j.1, p.getVert (finRotate p.length j).1) := by rfl

/-- **Lemma 2.3** (lines 241–298): for any mixed cycle `p` in `X` and any general incidence matrix
`S` satisfying `IsIncidenceS X S`, the modulus of the determinant of the cyclic submatrix `S(M_C)`
equals `1`, `√3`, `2`, or `0` according as `p` belongs to `Φ₁`, `Φ₂`, `Φ₃`, or `Φ₄`. -/
theorem norm_det_isIncidenceS_cycle [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {v₀ : V} (p : X.underlyingGraph.Walk v₀ v₀) (hp : p.IsCycle) :
    ‖(Matrix.of fun i j : Fin p.length ↦ S (p.getVert i.1) (cycleEdge X p j)).det‖ =
      phiWeight (walkPhiClass X p) := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hinj := cycle_getVert_injective hp
  let M : Matrix (Fin p.length) (Fin p.length) ℂ :=
    Matrix.of fun i j ↦ S (p.getVert i.1) (cycleEdge X p j)
  have hdet : M.det = (∏ j : Fin p.length, M j j) +
      (-1 : ℂ) ^ (p.length - 1) * (∏ j : Fin p.length, M (finRotate p.length j) j) := by
    apply det_cyclicBidiagonal (by omega) M
    intro i j hij hirot
    apply hS.eq_zero_of_notMem
    intro hmem
    change p.getVert i.1 ∈ s(p.getVert j.1, p.getVert (finRotate p.length j).1) at hmem
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact hij (hinj h1)
    · exact hirot (hinj h2)
  let u : ℂ := ∏ j : Fin p.length, M (finRotate p.length j) j
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ ↦ hS.norm_eq_one ?_
    exact Sym2.mem_mk_right _ _
  have hu_star : u * star u = 1 := mul_star_self_unit hu_norm
  have hratio : (∏ j : Fin p.length, M j j) * star u =
      X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) p := by
    rw [walkProd_eq_prod_getVert]
    simp only [u, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hadj : X.underlyingGraph.Adj (p.getVert j.1) (p.getVert (finRotate p.length j).1) := by
      rw [cycle_getVert_finRotate]; exact p.adj_getVert_succ j.2
    rw [← cycle_getVert_finRotate p j]
    exact isIncidenceS_mul_star_other X hS rfl hadj
  have hnorm_eq : ‖M.det‖ =
      ‖X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) p +
        (-1 : ℂ) ^ (p.length - 1)‖ := by
    calc ‖M.det‖ = ‖M.det * star u‖ := by rw [norm_mul, norm_star, hu_norm, mul_one]
      _ = ‖((∏ j : Fin p.length, M j j) * star u) + (-1 : ℂ) ^ (p.length - 1) * (u * star u)‖ := by
            rw [hdet]
            change ‖((∏ j : Fin p.length, M j j) + (-1 : ℂ) ^ (p.length - 1) * u) * star u‖ = _
            ring_nf
      _ = ‖X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) p +
            (-1 : ℂ) ^ (p.length - 1)‖ := by rw [hratio, hu_star, mul_one]
  rw [hnorm_eq, walkProd_neg_hermitianAdjSecond_eq]
  set a := walkForwardCount X p
  set b := walkBackwardCount X p
  set c := walkDigonCount X p
  have hlen : a + b + c = p.length := walkForwardCount_add_walkBackwardCount_add_walkDigonCount X p
  have hneg_zpow : (-omega2) ^ ((a : ℤ) - (b : ℤ)) =
      (-1 : ℂ) ^ (a + b) * omega2 ^ ((a : ℤ) - (b : ℤ)) := by
    rw [show (-omega2 : ℂ) = (-1 : ℂ) * omega2 by ring, mul_zpow]
    congr 1
    have hdiff : ((-1 : ℂ) ^ ((a : ℤ) - (b : ℤ))) = (-1 : ℂ) ^ ((a : ℤ) + (b : ℤ)) := by
      have h1 : (-1 : ℂ) ^ ((a : ℤ) + (b : ℤ)) =
          (-1 : ℂ) ^ (((a : ℤ) - (b : ℤ)) + (2 * (b : ℤ))) := by congr 1; ring
      rw [h1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    rw [hdiff, ← Nat.cast_add, zpow_natCast]
  have hfactor : (-1 : ℂ) ^ c * (-omega2) ^ ((a : ℤ) - (b : ℤ)) + (-1 : ℂ) ^ (p.length - 1) =
      (-1 : ℂ) ^ p.length * (omega2 ^ ((a : ℤ) - (b : ℤ)) - 1) := by
    rw [hneg_zpow]
    have hpow1 : (-1 : ℂ) ^ c * (-1 : ℂ) ^ (a + b) = (-1 : ℂ) ^ p.length := by
      rw [← pow_add, show c + (a + b) = p.length by omega]
    have hpow2 : (-1 : ℂ) ^ p.length = (-1 : ℂ) ^ (p.length - 1) * (-1 : ℂ) := by
      conv_lhs => rw [show p.length = (p.length - 1) + 1 by omega]
      rw [pow_succ]
    calc (-1 : ℂ) ^ c * ((-1 : ℂ) ^ (a + b) * omega2 ^ ((a : ℤ) - (b : ℤ))) +
          (-1 : ℂ) ^ (p.length - 1)
        = ((-1 : ℂ) ^ c * (-1 : ℂ) ^ (a + b)) * omega2 ^ ((a : ℤ) - (b : ℤ)) +
          (-1 : ℂ) ^ (p.length - 1) := by ring
      _ = (-1 : ℂ) ^ p.length * omega2 ^ ((a : ℤ) - (b : ℤ)) + (-1 : ℂ) ^ (p.length - 1) := by
            rw [hpow1]
      _ = (-1 : ℂ) ^ p.length * (omega2 ^ ((a : ℤ) - (b : ℤ)) - 1) := by
            rw [hpow2]; ring
  rw [hfactor, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    walkPhiClass_def, norm_omega2_zpow_sub_one]

/-- **Lemma 2.4** (lines 302–345): for any mixed cycle `p` in `X` and any general quasi-incidence
matrix `Tmat` satisfying `IsIncidenceT X Tmat`, the modulus of the determinant of `T(M_C)` equals
`1`, `√3`, `2`, or `0` according as `p` belongs to `Ψ₁`, `Ψ₂`, `Ψ₃`, or `Ψ₄`. -/
theorem norm_det_isIncidenceT_cycle [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hT : IsIncidenceT X Tmat)
    {v₀ : V} (p : X.underlyingGraph.Walk v₀ v₀) (hp : p.IsCycle) :
    ‖(Matrix.of fun i j : Fin p.length ↦ Tmat (p.getVert i.1) (cycleEdge X p j)).det‖ =
      psiWeight (walkPsiClass X p) := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hinj := cycle_getVert_injective hp
  let M : Matrix (Fin p.length) (Fin p.length) ℂ :=
    Matrix.of fun i j ↦ Tmat (p.getVert i.1) (cycleEdge X p j)
  have hdet : M.det = (∏ j : Fin p.length, M j j) +
      (-1 : ℂ) ^ (p.length - 1) * (∏ j : Fin p.length, M (finRotate p.length j) j) := by
    apply det_cyclicBidiagonal (by omega) M
    intro i j hij hirot
    apply hT.eq_zero_of_notMem
    intro hmem
    change p.getVert i.1 ∈ s(p.getVert j.1, p.getVert (finRotate p.length j).1) at hmem
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact hij (hinj h1)
    · exact hirot (hinj h2)
  let u : ℂ := ∏ j : Fin p.length, M (finRotate p.length j) j
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ ↦ hT.norm_eq_one ?_
    exact Sym2.mem_mk_right _ _
  have hu_star : u * star u = 1 := mul_star_self_unit hu_norm
  have hratio : (∏ j : Fin p.length, M j j) * star u = X.walkWeight omega2 p := by
    rw [MixedGraph.walkWeight_def, walkProd_eq_prod_getVert]
    simp only [u, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hadj : X.underlyingGraph.Adj (p.getVert j.1) (p.getVert (finRotate p.length j).1) := by
      rw [cycle_getVert_finRotate]; exact p.adj_getVert_succ j.2
    rw [← cycle_getVert_finRotate p j, ← hermitianAdjSecond_def]
    exact isIncidenceT_mul_star_other X hT rfl hadj
  have hnorm_eq : ‖M.det‖ = ‖X.walkWeight omega2 p + (-1 : ℂ) ^ (p.length - 1)‖ := by
    calc ‖M.det‖ = ‖M.det * star u‖ := by rw [norm_mul, norm_star, hu_norm, mul_one]
      _ = ‖((∏ j : Fin p.length, M j j) * star u) + (-1 : ℂ) ^ (p.length - 1) * (u * star u)‖ := by
            rw [hdet]
            change ‖((∏ j : Fin p.length, M j j) + (-1 : ℂ) ^ (p.length - 1) * u) * star u‖ = _
            ring_nf
      _ = ‖X.walkWeight omega2 p + (-1 : ℂ) ^ (p.length - 1)‖ := by rw [hratio, hu_star, mul_one]
  rw [hnorm_eq, walkWeight_omega2_eq]
  set a := walkForwardCount X p
  set b := walkBackwardCount X p
  set c := walkDigonCount X p
  have hlen : a + b + c = p.length := walkForwardCount_add_walkBackwardCount_add_walkDigonCount X p
  have hsign : (-1 : ℂ) ^ (p.length - 1) = -(-1 : ℂ) ^ (a + b + c) := by
    rw [hlen]
    conv_rhs => rw [show p.length = (p.length - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hsign, ← sub_eq_add_neg, walkPsiClass_def]
  have hpow : omega2 ^ ((a : ℤ) - (b : ℤ)) = (star omega2) ^ ((b : ℤ) - (a : ℤ)) := by
    rw [star_omega2_zpow, neg_sub]
  rw [hpow, norm_star_omega2_zpow_sub_neg_one_pow]

end Lemmas23And24

end Papers.arxiv_2207_07214
