module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SparseSoPL
public import Papers.arxiv_2205_02168.SparseSoPLClauseDecomp
public import Papers.arxiv_2205_02168.SparseSoPLPullbackBase

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Nullstellensatz and `ε`-NS Pullback (Sections 4.3 & 4.4)

Proves `nsDesign_map_eq_multilinearReduce`, `sparseSoPLCNF_fns_pullback` (over any field `F`),
`sparseSoPLCNF_eps_ns_pullback` (over `ℝ`), and the universal decision-tree pullback
`fns_pullback_of_formulation` for `F`-Nullstellensatz degree over any field `K`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## General `NSDesign` multilinear reduction and `F`-NS / `ε`-NS pullback theorems -/

/-- Any `NSDesign` over a commutative ring `R` containing all Boolean axioms `X v^2 - X v`
agrees on `p` and `toMvPoly (multilinearReduce p)` whenever `p.totalDegree < D`. -/
public theorem nsDesign_map_eq_multilinearReduce {V R : Type*} [Fintype V]
    [CommRing R] {φ : CNF V} {D : ℕ}
    (ψ : NSDesign (φ.toBoolPolys R ++ Algebraic.boolAxioms V R) D)
    (p : MvPolynomial V R) (hp : p.totalDegree < D) :
    ψ.lin p = ψ.lin (toMvPoly (multilinearReduce p)) := by
  classical
  have hbool_zero : ∀ (v : V) (m : MvPolynomial V R),
      m.totalDegree + 2 < D →
      ψ.lin (m * (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v)) = 0 := by
    intro v m hm
    have hmem : Algebraic.boolAxiom (R := R) v ∈ φ.toBoolPolys R ++ Algebraic.boolAxioms V R :=
      List.mem_append_right _ (Algebraic.boolAxiom_mem_boolAxioms v)
    have hax : MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v =
        Algebraic.boolAxiom (R := R) v := by simp [Algebraic.boolAxiom, sq]
    rw [hax]
    have hdeg_ax : (Algebraic.boolAxiom (R := R) v).totalDegree ≤ 2 := by
      unfold Algebraic.boolAxiom
      have hX : (MvPolynomial.X v : MvPolynomial V R).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (le_trans hX (by omega)))
      rw [sq]
      have := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial V R) (MvPolynomial.X v)
      omega
    exact ψ.map_mul_axiom _ hmem m (by omega)
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  have hmon_red : ∀ (m : V →₀ ℕ), m.sum (fun _ e => e) < D →
      ψ.lin (MvPolynomial.monomial m 1) =
        ψ.lin (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial V R)) := by
    intro m
    suffices ∀ (ex : ℕ) (m : V →₀ ℕ), m.sum (fun _ e => e) < D →
        (∑ v ∈ m.support, (m v - 1)) = ex →
        ψ.lin (MvPolynomial.monomial m 1) =
          ψ.lin (∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial V R)) by
      exact fun hm => this _ m hm rfl
    intro ex
    induction ex with
    | zero =>
      intro m _ hex
      have hall1 : ∀ v ∈ m.support, m v = 1 := by
        intro v hv
        have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle : m v - 1 ≤ ∑ w ∈ m.support, (m w - 1) :=
          Finset.single_le_sum (f := fun w => m w - 1) (fun _ _ => Nat.zero_le _) hv
        omega
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv => by rw [hall1 v hv, pow_one]
    | succ ex ih =>
      intro m hm hex
      have hexists : ∃ v ∈ m.support, 2 ≤ m v := by
        by_contra hall; push Not at hall
        have h0 : (∑ v ∈ m.support, (m v - 1)) = 0 :=
          Finset.sum_eq_zero fun v hv => by have := hall v hv; omega
        omega
      rcases hexists with ⟨v₀, hv₀, hv₀2⟩
      let m' : V →₀ ℕ := m - Finsupp.single v₀ 1
      let m'' : V →₀ ℕ := m - Finsupp.single v₀ 2
      have hsupp_eq : m'.support = m.support := by
        ext v; simp only [Finsupp.mem_support_iff, m', Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hv : v = v₀
        · subst hv; simp; omega
        · simp [Ne.symm hv]
      have hm_eq1 : m = m'' + Finsupp.single v₀ 2 := by
        ext v; simp only [m'', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hv : v = v₀
        · subst hv; simp; omega
        · simp [Ne.symm hv]
      have hm'_eq1 : m' = m'' + Finsupp.single v₀ 1 := by
        ext v; simp only [m', m'', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hv : v = v₀
        · subst hv; simp; omega
        · simp [Ne.symm hv]
      have hdiff : MvPolynomial.monomial m (1 : R) - MvPolynomial.monomial m' 1 =
          MvPolynomial.monomial m'' 1 * (MvPolynomial.X v₀ * MvPolynomial.X v₀ -
            MvPolynomial.X v₀) := by
        rw [mul_sub, ← mul_assoc, hm_eq1, hm'_eq1]
        have h1 : MvPolynomial.monomial m'' (1 : R) * MvPolynomial.X v₀ =
            MvPolynomial.monomial (m'' + Finsupp.single v₀ 1) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        have h2 : MvPolynomial.monomial (m'' + Finsupp.single v₀ 1) (1 : R) *
            MvPolynomial.X v₀ = MvPolynomial.monomial (m'' + Finsupp.single v₀ 2) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc,
            ← Finsupp.single_add]
        rw [h1, h2]
      have hm''_deg : (MvPolynomial.monomial m'' (1 : R)).totalDegree + 2 < D := by
        have h1 : (MvPolynomial.monomial m'' (1 : R)).totalDegree ≤ m''.sum (fun _ e => e) :=
          MvPolynomial.totalDegree_monomial_le m'' (1 : R)
        have hsum_m : m.sum (fun _ e => e) = m''.sum (fun _ e => e) + 2 := by
          conv_lhs => rw [hm_eq1]
          rw [Finsupp.sum_add_index' (by intro _; rfl) (by intro _ _ _; rfl)]
          simp
        omega
      have hstep : ψ.lin (MvPolynomial.monomial m 1) = ψ.lin (MvPolynomial.monomial m' 1) := by
        have h0 := hbool_zero v₀ (MvPolynomial.monomial m'' 1) hm''_deg
        rw [← hdiff, map_sub] at h0
        exact sub_eq_zero.mp h0
      have hm'_sum : m'.sum (fun _ e => e) < D := by
        have hsum_m : m.sum (fun _ e => e) = m'.sum (fun _ e => e) + 1 := by
          have hm_m' : m = m' + Finsupp.single v₀ 1 := by
            ext v; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hv : v = v₀
            · subst hv; simp; omega
            · simp [Ne.symm hv]
          conv_lhs => rw [hm_m']
          rw [Finsupp.sum_add_index' (by intro _; rfl) (by intro _ _ _; rfl)]
          simp
        omega
      have hex' : (∑ v ∈ m'.support, (m' v - 1)) = ex := by
        rw [hsupp_eq]
        have h1 := Finset.add_sum_erase m.support (fun v => m v - 1) hv₀
        have h2 := Finset.add_sum_erase m.support (fun v => m' v - 1) hv₀
        have heq_rest : ∑ v ∈ m.support.erase v₀, (m' v - 1) =
            ∑ v ∈ m.support.erase v₀, (m v - 1) :=
          Finset.sum_congr rfl fun v hv => by simp [m', Ne.symm (Finset.mem_erase.mp hv).1]
        have hv0_val : m' v₀ = m v₀ - 1 := by simp [m']
        omega
      rw [hstep, ih m' hm'_sum hex', hsupp_eq]
  have hrhs_eq :
      toMvPoly (multilinearReduce p) =
      ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * ∏ v ∈ m.support, MvPolynomial.X v := by
    change toMvPoly (∑ m ∈ p.support, Finsupp.single m.support (p.coeff m)) = _
    have hlin : ∀ s : Finset (V →₀ ℕ),
        toMvPoly (∑ m ∈ s, Finsupp.single m.support (p.coeff m)) =
        ∑ m ∈ s, MvPolynomial.C (p.coeff m) * ∏ v ∈ m.support, MvPolynomial.X v := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [toMvPoly_eq_sum]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        have hadd : ∀ (f g : MLPoly V R), toMvPoly (f + g) = toMvPoly f + toMvPoly g := by
          intro f g; simp only [toMvPoly_eq_sum]
          rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, add_mul])]
        rw [hadd]
        congr 1
        simp only [toMvPoly_eq_sum]
        rw [Finsupp.sum_single_index (by simp)]
    exact hlin p.support
  rw [hrhs_eq, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsc1 : MvPolynomial.monomial m (p.coeff m) =
      p.coeff m • MvPolynomial.monomial m (1 : R) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hsc2 : MvPolynomial.C (p.coeff m) * ∏ v ∈ m.support, (MvPolynomial.X v : MvPolynomial V R) =
      p.coeff m • ∏ v ∈ m.support, MvPolynomial.X v := by
    rw [MvPolynomial.C_mul']
  rw [hsc1, hsc2, map_smul, map_smul,
    hmon_red m (lt_of_le_of_lt (MvPolynomial.le_totalDegree hm) hp)]

/-- Degree bound for polynomial substitution `MvPolynomial.bind₁ f p`. -/
private theorem totalDegree_bind₁_le_mul {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R) (B : ℕ) (hB : ∀ v, (f v).totalDegree ≤ B)
    (p : MvPolynomial V R) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ B * p.totalDegree := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine le_trans (totalDegree_sum_le _ _) ?_
  rw [Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_finsuppProd]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  simp only [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_pow,
    MvPolynomial.bind₁_X_right]
  refine le_trans (totalDegree_prod_le _ _) ?_
  have hpow : ∀ v ∈ m.support, ((f v) ^ (m v)).totalDegree ≤ B * m v := fun v _ => by
    have h1 := MvPolynomial.totalDegree_pow (f v) (m v)
    have h2 := hB v
    calc ((f v) ^ (m v)).totalDegree ≤ m v * (f v).totalDegree := h1
      _ ≤ m v * B := Nat.mul_le_mul_left _ h2
      _ = B * m v := mul_comm _ _
  have hsum_le : (∑ v ∈ m.support, m v) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
  calc ∑ v ∈ m.support, ((f v) ^ (m v)).totalDegree
      ≤ ∑ v ∈ m.support, B * m v := Finset.sum_le_sum hpow
    _ = B * ∑ v ∈ m.support, m v := (Finset.mul_sum _ _ _).symm
    _ ≤ B * p.totalDegree := Nat.mul_le_mul_left B hsum_le

private theorem eval_bind₁_eq {V W R : Type*} [CommRing R]
    (f : V → MvPolynomial W R) (g : W → R) (p : MvPolynomial V R) :
    MvPolynomial.eval g (MvPolynomial.bind₁ f p) =
      MvPolynomial.eval (fun v => MvPolynomial.eval g (f v)) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.bind₁_C_right, map_mul,
      MvPolynomial.eval_C, map_mul, MvPolynomial.eval_C]
    congr 1
    rw [map_finsuppProd, map_finsuppProd, map_finsuppProd]
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X]
  | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]

/-- **`F`-NS pullback (`main.tex:798-802`)**: over ANY field `F`, a degree-`d` `F`-NS refutation
of `sparseSoPLCNF n` pulls back to a degree-`(2 * ptrBits n * d + 4 * ptrBits n)` `F`-NS refutation
of `soplCNF n`. -/
public theorem sparseSoPLCNF_fns_pullback (F : Type*) [Field F] {n d : ℕ} [NeZero n]
    (href : NS.RefutableInDegree
      ((sparseSoPLCNF n).toBoolPolys F ++ Algebraic.boolAxioms (SparseSoPLVar n) F) d) :
    NS.RefutableInDegree
      ((soplCNF n).toBoolPolys F ++ Algebraic.boolAxioms (GridVar n) F)
      (2 * ptrBits n * d + 4 * ptrBits n) := by
  classical
  by_contra hnot
  obtain ⟨ψ⟩ := exists_nsDesign_of_not_refutableInDegree hnot
  let sub : MvPolynomial (SparseSoPLVar n) F →ₐ[F] MvPolynomial (GridVar n) F :=
    MvPolynomial.bind₁ (embedSoPLPoly F n)
  have hsub_deg : ∀ p : MvPolynomial (SparseSoPLVar n) F,
      (sub p).totalDegree ≤ 2 * ptrBits n * p.totalDegree :=
    totalDegree_bind₁_le_mul (embedSoPLPoly F n) (2 * ptrBits n)
      (totalDegree_embedSoPLPoly_le F n)
  have hsub_eval : ∀ (p : MvPolynomial (SparseSoPLVar n) F) (x : GridVar n → Bool),
      MvPolynomial.eval (bitPoint x) (sub p) =
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) p := by
    intro p x
    dsimp only [sub]
    rw [eval_bind₁_eq]
    congr 2
    funext v
    exact eval_embedSoPLPoly F n v x
  let Φ : NSDesign ((sparseSoPLCNF n).toBoolPolys F ++ Algebraic.boolAxioms (SparseSoPLVar n) F)
      (d + 1) := {
    lin := ψ.lin.comp sub.toLinearMap
    map_one := by simp [sub, ψ.map_one]
    map_mul_axiom := fun f hf q hdeg => by
      change ψ.lin (sub (q * f)) = 0
      rw [map_mul]
      rcases List.mem_append.mp hf with hcl | hbool
      · rcases List.mem_map.mp hcl with ⟨c, hc, rfl⟩
        obtain ⟨S, hS⟩ := sparseSoPLCNF_clause_decomp F n hc
        let diff : MvPolynomial (GridVar n) F :=
          sub q * (sub (c.toBoolPoly F) - ∑ idx ∈ S, ((soplCNF n).get idx).toBoolPoly F)
        have hdiff_zero : ∀ x : GridVar n → Bool, MvPolynomial.eval (bitPoint x) diff = 0 := by
          intro x
          simp only [diff, map_mul, map_sub, map_sum, hsub_eval, hS x, sub_self, mul_zero]
        have hdiff_ml : multilinearReduce diff = 0 := by
          apply eq_of_evalML_eq; intro x
          rw [evalML_multilinearReduce, evalML_zero, hdiff_zero x]
        have hdiff_deg : diff.totalDegree < 2 * ptrBits n * d + 4 * ptrBits n + 1 := by
          dsimp only [diff]
          rw [mul_sub]
          refine lt_of_le_of_lt (MvPolynomial.totalDegree_sub _ _) (max_lt ?_ ?_)
          · have h1 := MvPolynomial.totalDegree_mul (sub q) (sub (c.toBoolPoly F))
            have h2 := hsub_deg q
            have h3 := hsub_deg (c.toBoolPoly F)
            have h4 : 2 * ptrBits n * q.totalDegree + 2 * ptrBits n * (c.toBoolPoly F).totalDegree =
                2 * ptrBits n * (q.totalDegree + (c.toBoolPoly F).totalDegree) := by ring
            have h5 : 2 * ptrBits n * (q.totalDegree + (c.toBoolPoly F).totalDegree) ≤
                2 * ptrBits n * d := Nat.mul_le_mul_left _ (by omega)
            omega
          · rw [Finset.mul_sum]
            refine lt_of_le_of_lt (totalDegree_sum_le _ _) ?_
            have hlt : Finset.sup S
                (fun idx => (sub q * ((soplCNF n).get idx).toBoolPoly F).totalDegree) ≤
                2 * ptrBits n * d + 4 * ptrBits n := by
              rw [Finset.sup_le_iff]
              intro idx _
              have h1 := MvPolynomial.totalDegree_mul (sub q) (((soplCNF n).get idx).toBoolPoly F)
              have h2 := hsub_deg q
              have h3 := Clause.totalDegree_toBoolPoly_le (R := F) ((soplCNF n).get idx)
              have h4 := soplCNF_width_le n (List.get_mem (soplCNF n) idx)
              have h5 : 2 * ptrBits n * q.totalDegree ≤ 2 * ptrBits n * d :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            omega
        have hlin_diff : ψ.lin diff = 0 := by
          rw [nsDesign_map_eq_multilinearReduce ψ diff hdiff_deg, hdiff_ml]
          simp [toMvPoly_eq_sum]
        have hlin_sum : ψ.lin (sub q * ∑ idx ∈ S, ((soplCNF n).get idx).toBoolPoly F) = 0 := by
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun idx _ => ?_
          have hmem : ((soplCNF n).get idx).toBoolPoly F ∈
              (soplCNF n).toBoolPolys F ++ Algebraic.boolAxioms (GridVar n) F :=
            List.mem_append_left _ (List.mem_map.mpr ⟨(soplCNF n).get idx, List.get_mem _ _, rfl⟩)
          have h2 := hsub_deg q
          have h3 := Clause.totalDegree_toBoolPoly_le (R := F) ((soplCNF n).get idx)
          have h4 := soplCNF_width_le n (List.get_mem (soplCNF n) idx)
          have h5 : 2 * ptrBits n * q.totalDegree ≤ 2 * ptrBits n * d :=
            Nat.mul_le_mul_left _ (by omega)
          exact ψ.map_mul_axiom _ hmem (sub q) (by omega)
        have hsub_eq : sub q * sub (c.toBoolPoly F) =
            diff + sub q * ∑ idx ∈ S, ((soplCNF n).get idx).toBoolPoly F := by
          dsimp only [diff]; ring
        rw [hsub_eq, map_add, hlin_diff, hlin_sum, add_zero]
      · rw [Algebraic.mem_boolAxioms] at hbool
        rcases hbool with ⟨v, rfl⟩
        have hzero : ∀ x : GridVar n → Bool,
            MvPolynomial.eval (bitPoint x) (sub q * sub (Algebraic.boolAxiom (R := F) v)) = 0 := by
          intro x
          rw [map_mul, hsub_eval, hsub_eval, Algebraic.boolAxiom, map_sub, map_pow,
            MvPolynomial.eval_X]
          cases embedSoPLToSparse n x v <;> simp [bitPoint, bitVal]
        have hml : multilinearReduce (sub q * sub (Algebraic.boolAxiom (R := F) v)) = 0 := by
          apply eq_of_evalML_eq; intro x
          rw [evalML_multilinearReduce, evalML_zero, hzero x]
        have hdeg_ax : (Algebraic.boolAxiom (R := F) v).totalDegree ≤ 2 := by
          unfold Algebraic.boolAxiom
          have hX : (MvPolynomial.X v : MvPolynomial (SparseSoPLVar n) F).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (le_trans hX (by omega)))
          rw [sq]
          have := MvPolynomial.totalDegree_mul (MvPolynomial.X v : MvPolynomial _ F)
            (MvPolynomial.X v)
          omega
        have hdeg_prod : (sub q * sub (Algebraic.boolAxiom (R := F) v)).totalDegree <
            2 * ptrBits n * d + 4 * ptrBits n + 1 := by
          have h1 := MvPolynomial.totalDegree_mul (sub q) (sub (Algebraic.boolAxiom (R := F) v))
          have h2 := hsub_deg q
          have h3 := hsub_deg (Algebraic.boolAxiom (R := F) v)
          have h4 : 2 * ptrBits n * q.totalDegree ≤ 2 * ptrBits n * d :=
            Nat.mul_le_mul_left _ (by omega)
          have h5 : 2 * ptrBits n * (Algebraic.boolAxiom (R := F) v).totalDegree ≤
              4 * ptrBits n := by
            calc 2 * ptrBits n * (Algebraic.boolAxiom (R := F) v).totalDegree
                ≤ 2 * ptrBits n * 2 := Nat.mul_le_mul_left _ hdeg_ax
              _ = 4 * ptrBits n := by ring
          omega
        rw [nsDesign_map_eq_multilinearReduce ψ _ hdeg_prod, hml]
        simp [toMvPoly_eq_sum]
  }
  exact not_refutableInDegree_of_nsDesign Φ (Nat.lt_succ_self d) href

/-- **`ε`-NS pullback (`main.tex:798-802`)**: a degree-`d` `ε`-approximate Nullstellensatz
refutation of `sparseSoPLCNF n` over `ℝ` pulls back to a degree
`2 * ptrBits n * d + 4 * ptrBits n`
`ε`-approximate Nullstellensatz refutation of `soplCNF n`. -/
public theorem sparseSoPLCNF_eps_ns_pullback {n d : ℕ} [NeZero n] {ε : ℝ}
    (π : EpsNSRefutation (sparseSoPLCNF n) ε) (hd : π.HasDegree d) :
    ∃ π' : EpsNSRefutation (soplCNF n) ε,
      π'.HasDegree (2 * ptrBits n * d + 4 * ptrBits n) := by
  classical
  let sub : MvPolynomial (SparseSoPLVar n) ℝ →ₐ[ℝ] MvPolynomial (GridVar n) ℝ :=
    MvPolynomial.bind₁ (embedSoPLPoly ℝ n)
  have hsub_deg : ∀ p : MvPolynomial (SparseSoPLVar n) ℝ,
      (sub p).totalDegree ≤ 2 * ptrBits n * p.totalDegree :=
    totalDegree_bind₁_le_mul (embedSoPLPoly ℝ n) (2 * ptrBits n)
      (totalDegree_embedSoPLPoly_le ℝ n)
  have hsub_eval : ∀ (p : MvPolynomial (SparseSoPLVar n) ℝ) (x : GridVar n → Bool),
      MvPolynomial.eval (bitPoint x) (sub p) =
        MvPolynomial.eval (bitPoint (embedSoPLToSparse n x)) p := by
    intro p x
    dsimp only [sub]
    rw [eval_bind₁_eq]
    congr 2; funext v; exact eval_embedSoPLPoly ℝ n v x
  have hdec : ∀ i : Fin (sparseSoPLCNF n).length,
      ∃ S : Finset (Fin (soplCNF n).length),
        ∀ x : GridVar n → Bool,
          MvPolynomial.eval (bitPoint (embedSoPLToSparse n x))
            (((sparseSoPLCNF n).get i).toBoolPoly ℝ) =
          ∑ idx ∈ S, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly ℝ) :=
    fun i => sparseSoPLCNF_clause_decomp ℝ n (List.get_mem (sparseSoPLCNF n) i)
  let bucket (i : Fin (sparseSoPLCNF n).length) : Finset (Fin (soplCNF n).length) :=
    Classical.choose (hdec i)
  have hbucket : ∀ (i : Fin (sparseSoPLCNF n).length) (x : GridVar n → Bool),
      MvPolynomial.eval (bitPoint (embedSoPLToSparse n x))
        (((sparseSoPLCNF n).get i).toBoolPoly ℝ) =
      ∑ idx ∈ bucket i, MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly ℝ) :=
    fun i => Classical.choose_spec (hdec i)
  let poly' (idx : Fin (soplCNF n).length) : MvPolynomial (GridVar n) ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => idx ∈ bucket i), sub (π.poly i)
  refine ⟨⟨poly', fun x => ?_⟩, fun idx _ => ?_⟩
  · have hsum_eq' :
        (∑ idx : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint x) (poly' idx * ((soplCNF n).get idx).toBoolPoly ℝ)) =
        ∑ i : Fin (sparseSoPLCNF n).length,
          MvPolynomial.eval (bitPoint (embedSoPLToSparse n x))
            (π.poly i * ((sparseSoPLCNF n).get i).toBoolPoly ℝ) := by
      have hlhs :
          (∑ idx : Fin (soplCNF n).length,
            MvPolynomial.eval (bitPoint x) (poly' idx * ((soplCNF n).get idx).toBoolPoly ℝ)) =
          ∑ idx : Fin (soplCNF n).length, ∑ i : Fin (sparseSoPLCNF n).length,
            if idx ∈ bucket i then
              MvPolynomial.eval (bitPoint x) (sub (π.poly i)) *
                MvPolynomial.eval (bitPoint x) (((soplCNF n).get idx).toBoolPoly ℝ)
            else 0 := by
        refine Finset.sum_congr rfl fun idx _ => ?_
        dsimp only [poly']
        rw [Finset.sum_mul, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [map_mul]
        · simp
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        map_mul, ← hsub_eval, hbucket i x, Finset.mul_sum]
    rw [hsum_eq']
    exact π.approx (embedSoPLToSparse n x)
  · have hdeg_p : (poly' idx).totalDegree ≤ 2 * ptrBits n * d := by
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro i _
      by_cases h0 : π.poly i = 0
      · simp [h0]
      · have h1 := hsub_deg (π.poly i)
        have h2 := hd i h0
        have h3 : (π.poly i).totalDegree ≤ d := by omega
        exact le_trans h1 (Nat.mul_le_mul_left _ h3)
    have hcl := soplCNF_width_le n (List.get_mem (soplCNF n) idx)
    dsimp only
    omega

/-! ## Universal decision-tree pullback for `F`-Nullstellensatz -/

private noncomputable def dtBoolPoly {V R : Type*} [CommRing R] :
    DecisionTree V Bool → MvPolynomial V R
  | DecisionTree.leaf false => 0
  | DecisionTree.leaf true => 1
  | DecisionTree.node v l r =>
      (1 - MvPolynomial.X v) * dtBoolPoly l + MvPolynomial.X v * dtBoolPoly r

private theorem eval_dtBoolPoly {V R : Type*} [CommRing R]
    (T : DecisionTree V Bool) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (dtBoolPoly (R := R) T) = bitVal R (T.eval x) := by
  induction T with
  | leaf b => cases b <;> simp [dtBoolPoly, bitVal]
  | node v l r ihl ihr =>
    simp only [dtBoolPoly, DecisionTree.eval_node, map_add, map_mul, map_sub, map_one,
      MvPolynomial.eval_X, ihl, ihr]
    rcases Bool.eq_false_or_eq_true (x v) with hx | hx <;> simp [bitPoint, bitVal, hx]

private theorem totalDegree_dtBoolPoly_le {V R : Type*} [CommRing R]
    (T : DecisionTree V Bool) :
    (dtBoolPoly (R := R) T).totalDegree ≤ T.depth := by
  induction T with
  | leaf b => cases b <;> simp [dtBoolPoly, DecisionTree.depth_leaf]
  | node v l r ihl ihr =>
    simp only [dtBoolPoly, DecisionTree.depth_node]
    have hX : (MvPolynomial.X v : MvPolynomial V R).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have h1X : (1 - MvPolynomial.X v : MvPolynomial V R).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) hX)
    have h1 := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v) (dtBoolPoly (R := R) l)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.X v) (dtBoolPoly (R := R) r)
    have h3 := MvPolynomial.totalDegree_add ((1 - MvPolynomial.X v) * dtBoolPoly (R := R) l)
      (MvPolynomial.X v * dtBoolPoly (R := R) r)
    omega

private noncomputable def dtIndicator {V O R : Type*} [CommRing R] [DecidableEq O]
    (T : DecisionTree V O) (o : O) : MvPolynomial V R :=
  match T with
  | DecisionTree.leaf o' => if o' = o then 1 else 0
  | DecisionTree.node v l r =>
      (1 - MvPolynomial.X v) * dtIndicator l o + MvPolynomial.X v * dtIndicator r o

private theorem eval_dtIndicator {V O R : Type*} [CommRing R] [DecidableEq O]
    (T : DecisionTree V O) (o : O) (x : V → Bool) :
    MvPolynomial.eval (bitPoint x) (dtIndicator (R := R) T o) = if T.eval x = o then 1 else 0 := by
  induction T with
  | leaf o' =>
    simp only [dtIndicator, DecisionTree.eval_leaf]
    by_cases h : o' = o <;> simp [h]
  | node v l r ihl ihr =>
    simp only [dtIndicator, DecisionTree.eval_node, map_add, map_mul, map_sub, map_one,
      MvPolynomial.eval_X, ihl, ihr]
    rcases Bool.eq_false_or_eq_true (x v) with hx | hx <;> simp [bitPoint, bitVal, hx]

private theorem totalDegree_dtIndicator_le {V O R : Type*} [CommRing R] [DecidableEq O]
    (T : DecisionTree V O) (o : O) :
    (dtIndicator (R := R) T o).totalDegree ≤ T.depth := by
  induction T with
  | leaf o' =>
    simp only [dtIndicator, DecisionTree.depth_leaf]
    split_ifs <;> simp
  | node v l r ihl ihr =>
    simp only [dtIndicator, DecisionTree.depth_node]
    have hX : (MvPolynomial.X v : MvPolynomial V R).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have h1X : (1 - MvPolynomial.X v : MvPolynomial V R).totalDegree ≤ 1 :=
      le_trans (MvPolynomial.totalDegree_sub _ _) (max_le (by simp) hX)
    have h1 := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X v) (dtIndicator (R := R) l o)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.X v) (dtIndicator (R := R) r o)
    have h3 := MvPolynomial.totalDegree_add ((1 - MvPolynomial.X v) * dtIndicator (R := R) l o)
      (MvPolynomial.X v * dtIndicator (R := R) r o)
    omega

/-- **Universal `F`-NS pullback along any decision-tree formulation**: if `S(φ)` reduces to `S(ψ)`
via a depth-`dF` formulation `F`, every clause of `φ` has width `≤ wφ`, and `ψ` admits a degree-`d`
`K`-NS refutation over a field `K`, then `φ` admits a degree-`(dF * d + 2 * dF + wφ)` `K`-NS
refutation. -/
public theorem fns_pullback_of_formulation (K : Type*) [Field K]
    {V W : Type*} [Fintype V] [Fintype W]
    {φ : CNF V} {ψ : CNF W} (hφ : ¬ φ.Satisfiable) (hψ : ¬ ψ.Satisfiable)
    {dF wφ d : ℕ} (F : Formulation (searchProblemOfCNF φ hφ) (searchProblemOfCNF ψ hψ))
    (hdF : F.HasDepth dF) (hwφ : ∀ c ∈ φ, c.length ≤ wφ)
    (href : NS.RefutableInDegree (ψ.toBoolPolys K ++ Algebraic.boolAxioms W K) d) :
    NS.RefutableInDegree (φ.toBoolPolys K ++ Algebraic.boolAxioms V K) (dF * d + 2 * dF + wφ) := by
  classical
  by_contra hnot
  obtain ⟨δ⟩ := exists_nsDesign_of_not_refutableInDegree hnot
  let fPoly : W → MvPolynomial V K := fun w => dtBoolPoly (F.f w)
  let sub : MvPolynomial W K →ₐ[K] MvPolynomial V K := MvPolynomial.bind₁ fPoly
  have hsub_deg : ∀ p : MvPolynomial W K, (sub p).totalDegree ≤ dF * p.totalDegree :=
    totalDegree_bind₁_le_mul fPoly dF fun w =>
      le_trans (totalDegree_dtBoolPoly_le (F.f w)) (hdF.1 w)
  have hsub_eval : ∀ (p : MvPolynomial W K) (x : V → Bool),
      MvPolynomial.eval (bitPoint x) (sub p) =
        MvPolynomial.eval (bitPoint (fun w => (F.f w).eval x)) p := by
    intro p x
    dsimp only [sub]
    rw [eval_bind₁_eq]
    congr 2; funext w; exact eval_dtBoolPoly (F.f w) x
  let D : ℕ := dF * d + 2 * dF + wφ
  let Φ : NSDesign (ψ.toBoolPolys K ++ Algebraic.boolAxioms W K) (d + 1) := {
    lin := δ.lin.comp sub.toLinearMap
    map_one := by simp [sub, δ.map_one]
    map_mul_axiom := fun f hf q hdeg => by
      change δ.lin (sub (q * f)) = 0
      rw [map_mul]
      rcases List.mem_append.mp hf with hcl | hbool
      · rcases List.mem_map.mp hcl with ⟨c, hc, rfl⟩
        rcases List.get_of_mem hc with ⟨idx, rfl⟩
        let T := F.g idx
        let decomp : MvPolynomial V K :=
          ∑ j : Fin φ.length,
            (sub q * sub ((ψ.get idx).toBoolPoly K) * dtIndicator (R := K) T j) *
              (φ.get j).toBoolPoly K
        let diff : MvPolynomial V K := sub q * sub ((ψ.get idx).toBoolPoly K) - decomp
        have hdiff_zero : ∀ x : V → Bool, MvPolynomial.eval (bitPoint x) diff = 0 := by
          intro x
          dsimp only [diff, decomp]
          rw [map_sub, map_sum, sub_eq_zero]
          have hsum_single :
              (∑ j : Fin φ.length,
                MvPolynomial.eval (bitPoint x)
                  ((sub q * sub ((ψ.get idx).toBoolPoly K) * dtIndicator (R := K) T j) *
                    (φ.get j).toBoolPoly K)) =
              MvPolynomial.eval (bitPoint x) (sub q * sub ((ψ.get idx).toBoolPoly K)) *
                MvPolynomial.eval (bitPoint x) ((φ.get (T.eval x)).toBoolPoly K) := by
            rw [Finset.sum_eq_single (T.eval x)]
            · rw [map_mul, map_mul, eval_dtIndicator, ite_eq_left rfl, mul_one]
            · intro j _ hne
              rw [map_mul, map_mul, eval_dtIndicator, ite_eq_right (Ne.symm hne), mul_zero,
                zero_mul]
            · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
          rw [hsum_single]
          by_cases hcf : (ψ.get idx).eval (fun w => (F.f w).eval x) = false
          · have hφf : (φ.get (T.eval x)).eval x = false := F.correct x idx hcf
            rw [Clause.eval_toBoolPoly, hφf]
            simp
          · have hct : (ψ.get idx).eval (fun w => (F.f w).eval x) = true :=
              Bool.eq_true_of_not_eq_false hcf
            have hz : MvPolynomial.eval (bitPoint x) (sub ((ψ.get idx).toBoolPoly K)) = 0 := by
              rw [hsub_eval, Clause.eval_toBoolPoly, hct]; simp
            rw [map_mul, hz, mul_zero, zero_mul]
        have hdiff_ml : multilinearReduce diff = 0 := by
          apply eq_of_evalML_eq; intro x
          rw [evalML_multilinearReduce, evalML_zero, hdiff_zero x]
        have hdeg_qc : (sub q * sub ((ψ.get idx).toBoolPoly K)).totalDegree ≤ dF * d := by
          have h1 := MvPolynomial.totalDegree_mul (sub q) (sub ((ψ.get idx).toBoolPoly K))
          have h2 := hsub_deg q
          have h3 := hsub_deg ((ψ.get idx).toBoolPoly K)
          have h4 : dF * q.totalDegree + dF * ((ψ.get idx).toBoolPoly K).totalDegree =
              dF * (q.totalDegree + ((ψ.get idx).toBoolPoly K).totalDegree) := by ring
          have h5 : dF * (q.totalDegree + ((ψ.get idx).toBoolPoly K).totalDegree) ≤ dF * d :=
            Nat.mul_le_mul_left dF (by omega)
          omega
        have hdeg_term : ∀ j : Fin φ.length,
            ((sub q * sub ((ψ.get idx).toBoolPoly K) * dtIndicator (R := K) T j) *
              (φ.get j).toBoolPoly K).totalDegree ≤ D := by
          intro j
          have h1 := MvPolynomial.totalDegree_mul
            (sub q * sub ((ψ.get idx).toBoolPoly K) * dtIndicator (R := K) T j)
            ((φ.get j).toBoolPoly K)
          have h2 := MvPolynomial.totalDegree_mul (sub q * sub ((ψ.get idx).toBoolPoly K))
            (dtIndicator (R := K) T j)
          have h3 : (dtIndicator (R := K) T j).totalDegree ≤ dF :=
            le_trans (totalDegree_dtIndicator_le T j) (hdF.2 idx)
          have h4 : ((φ.get j).toBoolPoly K).totalDegree ≤ wφ :=
            le_trans (Clause.totalDegree_toBoolPoly_le (R := K) (φ.get j))
              (hwφ _ (List.get_mem φ j))
          dsimp only [D]; omega
        have hdiff_deg : diff.totalDegree < D + 1 := by
          dsimp only [diff, decomp]
          refine lt_of_le_of_lt (MvPolynomial.totalDegree_sub _ _) (max_lt ?_ ?_)
          · dsimp only [D]; omega
          · refine lt_of_le_of_lt (totalDegree_sum_le _ _) ?_
            have : Finset.univ.sup (fun j : Fin φ.length =>
                ((sub q * sub ((ψ.get idx).toBoolPoly K) * dtIndicator (R := K) T j) *
                  (φ.get j).toBoolPoly K).totalDegree) ≤ D :=
              Finset.sup_le fun j _ => hdeg_term j
            omega
        have hlin_diff : δ.lin diff = 0 := by
          rw [nsDesign_map_eq_multilinearReduce δ diff hdiff_deg, hdiff_ml]
          simp [toMvPoly_eq_sum]
        have hlin_decomp : δ.lin decomp = 0 := by
          dsimp only [decomp]
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hmem : (φ.get j).toBoolPoly K ∈ φ.toBoolPolys K ++ Algebraic.boolAxioms V K :=
            List.mem_append_left _ (List.mem_map.mpr ⟨φ.get j, List.get_mem _ _, rfl⟩)
          have h2 := MvPolynomial.totalDegree_mul (sub q * sub ((ψ.get idx).toBoolPoly K))
            (dtIndicator (R := K) T j)
          have h3 : (dtIndicator (R := K) T j).totalDegree ≤ dF :=
            le_trans (totalDegree_dtIndicator_le T j) (hdF.2 idx)
          have h4 : ((φ.get j).toBoolPoly K).totalDegree ≤ wφ :=
            le_trans (Clause.totalDegree_toBoolPoly_le (R := K) (φ.get j))
              (hwφ _ (List.get_mem φ j))
          exact δ.map_mul_axiom _ hmem _ (by omega)
        have hEq : sub q * sub ((ψ.get idx).toBoolPoly K) = diff + decomp := by
          dsimp only [diff]; ring
        rw [hEq, map_add, hlin_diff, hlin_decomp, add_zero]
      · rw [Algebraic.mem_boolAxioms] at hbool
        rcases hbool with ⟨w, rfl⟩
        have hzero : ∀ x : V → Bool,
            MvPolynomial.eval (bitPoint x) (sub q * sub (Algebraic.boolAxiom (R := K) w)) = 0 := by
          intro x
          rw [map_mul, hsub_eval, hsub_eval, Algebraic.boolAxiom, map_sub, map_pow,
            MvPolynomial.eval_X]
          cases (F.f w).eval x <;> simp [bitPoint, bitVal]
        have hml : multilinearReduce (sub q * sub (Algebraic.boolAxiom (R := K) w)) = 0 := by
          apply eq_of_evalML_eq; intro x
          rw [evalML_multilinearReduce, evalML_zero, hzero x]
        have hdeg_ax : (Algebraic.boolAxiom (R := K) w).totalDegree ≤ 2 := by
          unfold Algebraic.boolAxiom
          have hX : (MvPolynomial.X w : MvPolynomial W K).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ (le_trans hX (by omega)))
          rw [sq]
          have := MvPolynomial.totalDegree_mul (MvPolynomial.X w : MvPolynomial W K)
            (MvPolynomial.X w)
          omega
        have hdeg_prod : (sub q * sub (Algebraic.boolAxiom (R := K) w)).totalDegree < D + 1 := by
          have h1 := MvPolynomial.totalDegree_mul (sub q) (sub (Algebraic.boolAxiom (R := K) w))
          have h2 := hsub_deg q
          have h3 := hsub_deg (Algebraic.boolAxiom (R := K) w)
          have h4 : dF * q.totalDegree ≤ dF * d := Nat.mul_le_mul_left dF (by omega)
          have h5 : dF * (Algebraic.boolAxiom (R := K) w).totalDegree ≤ 2 * dF := by
            calc dF * (Algebraic.boolAxiom (R := K) w).totalDegree
                ≤ dF * 2 := Nat.mul_le_mul_left dF hdeg_ax
              _ = 2 * dF := mul_comm _ _
          dsimp only [D]; omega
        rw [nsDesign_map_eq_multilinearReduce δ _ hdeg_prod, hml]
        simp [toMvPoly_eq_sum]
  }
  exact not_refutableInDegree_of_nsDesign Φ (Nat.lt_succ_self d) href

end

end Papers.arxiv_2205_02168
