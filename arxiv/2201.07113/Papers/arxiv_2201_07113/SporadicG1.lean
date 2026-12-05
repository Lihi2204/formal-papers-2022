module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07113.TraceFields

/-!
# Sporadic Non-Weakly Regular Ternary Bent Example over $\mathbb{F}_{3^6}$

This module formalizes Example 8 (`\label{SectionConstruction-}`, `main.tex:1094-1103`) of
Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*
(`arXiv:2201.07113v1`):

- $g_1 : \mathbb{F}_{3^6} \to \mathbb{F}_3$ defined by
  $g_1(x) = \mathrm{Tr}_6(\lambda x^{20} + \lambda^{41} x^{92})$ with primitive element
  $\lambda = \text{`sporadicPrim6`}$ (`orderOf_sporadicPrim6 : orderOf sporadicPrim6 = 728`).
- $g_1(0) = 0$ and $g_1(x) = g_1(-x)$.
- $g_1$ is non-weakly regular bent of type $(-)$, its KSW dual $g_1^*$ is bent of type $(-)$
  (so $g_1$ is dual-bent), and $B_-(g_1) = \text{`sporadicG1NegSubspace`}$ is a $4$-dimensional
  non-degenerate subspace of $\mathbb{F}_{3^6}$.
- $\mathcal{C}_{D_2(g_1)}$ is a $[36, 4, 18]_3$ three-weight ternary linear code with weight
  enumerator $1 + 4y^{18} + 72y^{24} + 4y^{36}$.

## Main declarations

- `sporadicG1`, `sporadicG1_def`: definition and unfolding of $g_1$.
- `sporadicG1NegSubspace`, `mem_sporadicG1NegSubspace_iff`: $4$-dimensional subspace $B_-(g_1)$.
- `sporadicG1_zero_and_even`: origin vanishing and evenness of $g_1$.
- `sporadicG1_bent_and_dual`: non-weakly regular dual-bentness of $g_1$ of type $(-)$.
- `sporadicG1_code_parameters`: $[36, 4, 18]_3$ three-weight linear code $\mathcal{C}_{D_2(g_1)}$.

## Source correspondence

- Section 4 (`\label{SectionConstruction-}`, `main.tex:1094-1103`): `sporadicG1`,
  `sporadicG1_zero_and_even`, `sporadicG1NegSubspace`, `sporadicG1_bent_and_dual`,
  `sporadicG1_code_parameters`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2201_07113

open Finset Polynomial BooleanFunction TauCeti InformationTheory
open scoped BigOperators Matrix

section Example8Definitions

/-- First sporadic bent function $g_1(x) = \mathrm{Tr}_6(\lambda x^{20} + \lambda^{41} x^{92})$ on
$\mathbb{F}_{3^6}$. -/
@[expose] noncomputable def sporadicG1 (x : GaloisField 3 6) : ZMod 3 :=
  Algebra.trace (ZMod 3) (GaloisField 3 6)
    (sporadicPrim6 * x ^ 20 + sporadicPrim6 ^ 41 * x ^ 92)

/-- Definitional unfolding of `sporadicG1`. -/
lemma sporadicG1_def (x : GaloisField 3 6) :
    sporadicG1 x = Algebra.trace (ZMod 3) (GaloisField 3 6)
      (sporadicPrim6 * x ^ 20 + sporadicPrim6 ^ 41 * x ^ 92) := rfl

/-- The $4$-dimensional subspace $W_1 \le \mathbb{F}_{3^6}$ realizing $B_-(g_1)$:
in power-basis coordinates $u = \text{`traceEquiv6`}\ x$,
$u_1 + 2u_2 + 2u_4 + 2u_5 = 0$ and $u_0 + 2u_2 + u_3 + 2u_4 + 2u_5 = 0$. -/
@[expose] noncomputable def sporadicG1NegSubspace : Submodule (ZMod 3) (GaloisField 3 6) where
  carrier := {x : GaloisField 3 6 |
    let u := traceEquiv6 x
    u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5 = 0 ∧
      u 0 + 2 * u 2 + u 3 + 2 * u 4 + 2 * u 5 = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, Pi.add_apply] at ha hb ⊢
    exact ⟨by linear_combination ha.1 + hb.1, by linear_combination ha.2 + hb.2⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
    exact ⟨by linear_combination c * hx.1, by linear_combination c * hx.2⟩

/-- Membership characterization for `sporadicG1NegSubspace`. -/
@[simp, grind =]
lemma mem_sporadicG1NegSubspace_iff (x : GaloisField 3 6) :
    x ∈ sporadicG1NegSubspace ↔
      let u := traceEquiv6 x
      u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5 = 0 ∧
        u 0 + 2 * u 2 + u 3 + 2 * u 4 + 2 * u 5 = 0 :=
  Iff.rfl

end Example8Definitions

section Example8Helpers

private lemma finrank_gf36 : Module.finrank (ZMod 3) (GaloisField 3 6) = 6 := by
  rw [traceEquiv6.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma vecToNat_three_six (v : Fin 6 → ZMod 3) :
    vecToNat v = (v 0).val * 243 + (v 1).val * 81 + (v 2).val * 27 +
      (v 3).val * 9 + (v 4).val * 3 + (v 5).val := by
  have h1 : ∀ (m : ℕ) (w : Fin (m + 1) → ZMod 3),
      vecToNat w = (w 0).val * 3 ^ m + vecToNat (Fin.tail w) := fun m w ↦ rfl
  have h0 : ∀ w : Fin 0 → ZMod 3, vecToNat w = 0 := fun w ↦ rfl
  rw [h1 5 v, h1 4 _, h1 3 _, h1 2 _, h1 1 _, h1 0 _, h0]
  norm_num [Fin.tail]
  ring

private def popBentRow (n : ℕ) : ℕ → List (List ℤ) → Option (List (List ℤ))
  | 0, tbl => some tbl
  | _ + 1, [] => none
  | c + 1, x :: xs =>
      if (decodeKSWEntry3 n x).isSome then popBentRow n c xs else none

private def checkBentGrid (n : ℕ) : ℕ → List (List ℤ) → Bool
  | 0, tbl => tbl.isEmpty
  | r + 1, tbl =>
      match popBentRow n 27 tbl with
      | some tbl' => checkBentGrid n r tbl'
      | none => false

private lemma popBentRow_sound (n : ℕ) :
    ∀ (k : ℕ) (tbl tbl' : List (List ℤ)),
      popBentRow n k tbl = some tbl' →
      ∀ j < k, (decodeKSWEntry3 n (tbl.getD j [])).isSome = true
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ + 1, [], _, h, _, _ => by simp [popBentRow] at h
  | k + 1, x :: xs, tbl', h, 0, _ => by
    simp only [popBentRow] at h
    split_ifs at h with hx
    exact hx
  | k + 1, x :: xs, tbl', h, j + 1, hj => by
    simp only [popBentRow] at h
    split_ifs at h with hx
    exact popBentRow_sound n k xs tbl' h j (Nat.lt_of_succ_lt_succ hj)

private lemma popBentRow_tail (n : ℕ) :
    ∀ (k : ℕ) (tbl tbl' : List (List ℤ)) (j : ℕ),
      popBentRow n k tbl = some tbl' → tbl'.getD j [] = tbl.getD (k + j) []
  | 0, tbl, tbl', j, h => by
    simp only [popBentRow, Option.some.injEq] at h
    subst h
    simp
  | _ + 1, [], _, _, h => by simp [popBentRow] at h
  | k + 1, x :: xs, tbl', j, h => by
    simp only [popBentRow] at h
    split_ifs at h with hx
    rw [popBentRow_tail n k xs tbl' j h, Nat.add_right_comm]
    rfl

private lemma checkBentGrid_sound (n : ℕ) :
    ∀ (r : ℕ) (tbl : List (List ℤ)),
      checkBentGrid n r tbl = true →
      ∀ idx < 27 * r, (decodeKSWEntry3 n (tbl.getD idx [])).isSome = true
  | 0, _, _, _, hidx => absurd hidx (by omega)
  | r + 1, tbl, h, idx, hidx => by
    simp only [checkBentGrid] at h
    cases hpop : popBentRow n 27 tbl with
    | none => simp [hpop] at h
    | some tbl' =>
      simp only [hpop] at h
      by_cases hlt : idx < 27
      · exact popBentRow_sound n 27 tbl tbl' hpop idx hlt
      · have hidx' : idx - 27 < 27 * r := by omega
        have htail := checkBentGrid_sound n r tbl' h (idx - 27) hidx'
        rw [popBentRow_tail n 27 tbl tbl' (idx - 27) hpop,
          show 27 + (idx - 27) = idx by omega] at htail
        exact htail

private lemma g1_subspace_equiv_v (u : Fin 6 → ZMod 3) :
    (u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5 = 0 ∧ u 0 + 2 * u 2 + u 3 + 2 * u 4 + 2 * u 5 = 0) ↔
      let v := traceMulEquiv6 u
      v 0 + v 1 + v 3 + 2 * v 4 = 0 ∧ 2 * v 0 + v 1 + 2 * v 2 + v 4 + v 5 = 0 := by
  obtain ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩ := traceMulEquiv6_eval_coords u
  dsimp only
  rw [hv0, hv1, hv2, hv3, hv4, hv5]
  have h3 : (3 : ZMod 3) = 0 := rfl
  have e1 : 2 * u 1 + u 2 + 2 * u 3 + u 4 + 2 * u 5 +
      (2 * u 0 + u 1 + 2 * u 2 + u 3 + 2 * u 4 + u 5) +
      (2 * u 0 + u 1 + 2 * u 2 + u 3 + u 4) +
      2 * (u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 5) =
      2 * (u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5) := by
    apply sub_eq_zero.mp
    calc _ = (3 : ZMod 3) * (2 * u 0 + 2 * u 1 + u 2 + 2 * u 3 + u 5) := by ring
      _ = 0 := by rw [h3, zero_mul]
  have e2 : 2 * (2 * u 1 + u 2 + 2 * u 3 + u 4 + 2 * u 5) +
      (2 * u 0 + u 1 + 2 * u 2 + u 3 + 2 * u 4 + u 5) +
      2 * (u 0 + 2 * u 1 + u 2 + 2 * u 3 + u 4 + u 5) +
      (u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 5) +
      (2 * u 0 + u 1 + u 2 + 2 * u 4 + 2 * u 5) =
      u 0 + 2 * u 2 + u 3 + 2 * u 4 + 2 * u 5 := by
    apply sub_eq_zero.mp
    calc _ = (3 : ZMod 3) *
        (2 * u 0 + 4 * u 1 + 2 * u 2 + 3 * u 3 + 2 * u 4 + 3 * u 5) := by ring
      _ = 0 := by rw [h3, zero_mul]
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination 2 * h1, h2⟩
  · rintro ⟨k1, k2⟩
    refine ⟨?_, k2⟩
    calc u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5
        = 2 * (2 * (u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5)) -
            (3 : ZMod 3) * (u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5) := by ring
      _ = 0 := by rw [k1, h3]; ring

private lemma sporadicG1NegSubspace_finrank_and_nondegenerate :
    Module.finrank (ZMod 3) sporadicG1NegSubspace = 4 ∧
      IsNonDegenerateSubspace (traceLinearForm 4) sporadicG1NegSubspace := by
  let b : Fin 4 → Fin 6 → ZMod 3 :=
    ![![1, 1, 1, 0, 0, 0], ![2, 0, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![1, 1, 0, 0, 0, 1]]
  have hb_mem (j : Fin 4) : traceEquiv6.symm (b j) ∈ sporadicG1NegSubspace := by
    rw [mem_sporadicG1NegSubspace_iff, LinearEquiv.apply_symm_apply]
    fin_cases j <;> decide
  let φ : (Fin 4 → ZMod 3) →ₗ[ZMod 3] sporadicG1NegSubspace :=
    { toFun := fun c ↦ ∑ j : Fin 4, c j • ⟨traceEquiv6.symm (b j), hb_mem j⟩
      map_add' := fun c d ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  have hφ_coord (c : Fin 4 → ZMod 3) :
      traceEquiv6 ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) 0 =
        c 0 + 2 * c 1 + c 2 + c 3 ∧
      traceEquiv6 ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) 1 = c 0 + c 2 + c 3 ∧
      traceEquiv6 ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) 2 = c 0 ∧
      traceEquiv6 ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) 3 = c 1 ∧
      traceEquiv6 ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) 4 = c 2 ∧
      traceEquiv6 ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) 5 = c 3 := by
    have hval : ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) =
        ∑ j : Fin 4, c j • traceEquiv6.symm (b j) := by
      simp [φ]
    rw [hval, map_sum]
    simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply, Fin.sum_univ_four]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [b]; ring
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun c d hcd ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have htr := congrArg (fun z : sporadicG1NegSubspace ↦ traceEquiv6 (z : GaloisField 3 6)) hcd
      have hc := hφ_coord c; have hd := hφ_coord d
      ext j
      fin_cases j
      · exact hc.2.2.1.symm.trans ((congrFun htr 2).trans hd.2.2.1)
      · exact hc.2.2.2.1.symm.trans ((congrFun htr 3).trans hd.2.2.2.1)
      · exact hc.2.2.2.2.1.symm.trans ((congrFun htr 4).trans hd.2.2.2.2.1)
      · exact hc.2.2.2.2.2.symm.trans ((congrFun htr 5).trans hd.2.2.2.2.2)
    · rw [mem_sporadicG1NegSubspace_iff] at hx
      let u := traceEquiv6 x
      let c : Fin 4 → ZMod 3 := ![u 2, u 3, u 4, u 5]
      refine ⟨c, Subtype.ext (traceEquiv6.injective ?_)⟩
      have hc := hφ_coord c
      have hc0 : c 0 = u 2 := rfl
      have hc1 : c 1 = u 3 := rfl
      have hc2 : c 2 = u 4 := rfl
      have hc3 : c 3 = u 5 := rfl
      ext i
      fin_cases i
      · dsimp; rw [hc.1, hc0, hc1, hc2, hc3]
        apply sub_eq_zero.mp
        calc u 2 + 2 * u 3 + u 4 + u 5 - u 0
            = (3 : ZMod 3) * (u 2 + u 3 + u 4 + u 5) -
                (u 0 + 2 * u 2 + u 3 + 2 * u 4 + 2 * u 5) := by ring
          _ = 0 := by rw [show (3 : ZMod 3) = 0 from rfl, hx.2]; ring
      · dsimp; rw [hc.2.1, hc0, hc2, hc3]
        apply sub_eq_zero.mp
        calc u 2 + u 4 + u 5 - u 1
            = (3 : ZMod 3) * (u 2 + u 4 + u 5) -
                (u 1 + 2 * u 2 + 2 * u 4 + 2 * u 5) := by ring
          _ = 0 := by rw [show (3 : ZMod 3) = 0 from rfl, hx.1]; ring
      · exact hc.2.2.1.trans hc0
      · exact hc.2.2.2.1.trans hc1
      · exact hc.2.2.2.2.1.trans hc2
      · exact hc.2.2.2.2.2.trans hc3
  let e : (Fin 4 → ZMod 3) ≃ₗ[ZMod 3] sporadicG1NegSubspace := LinearEquiv.ofBijective φ hφ_bij
  have hdim : Module.finrank (ZMod 3) sporadicG1NegSubspace = 4 := by
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hnd : IsNonDegenerateSubspace (traceLinearForm 4) sporadicG1NegSubspace := by
    rw [isNonDegenerateSubspace_iff (traceLinearForm_symm 4).isRefl]
    intro x hx hortho
    obtain ⟨c, hc⟩ := hφ_bij.2 ⟨x, hx⟩
    have hx_eq : x = (φ c : sporadicG1NegSubspace) := (congrArg Subtype.val hc).symm
    let G1 : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
      ![![0, 2, 0, 0], ![2, 0, 1, 2], ![0, 1, 2, 1], ![0, 2, 1, 1]]
    let G1inv : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
      ![![2, 2, 2, 0], ![2, 0, 0, 0], ![2, 0, 1, 2], ![0, 0, 2, 2]]
    have hmul : G1inv * G1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    have hG1_entry (i j : Fin 4) :
        traceLinearForm 4 (traceEquiv6.symm (b i)) (traceEquiv6.symm (b j)) = G1 i j := by
      rw [traceLinearForm6_transport, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        dotProductBilin_apply_apply]
      change (traceMat6.mulVec (b i)) ⬝ᵥ b j = G1 i j
      fin_cases i <;> fin_cases j <;> decide
    have hGc : G1.mulVec c = 0 := by
      ext i
      have h0 : traceLinearForm 4 (traceEquiv6.symm (b i))
          ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) = 0 :=
        (traceLinearForm_symm 4).eq _ _ ▸ hx_eq ▸ hortho (traceEquiv6.symm (b i)) (hb_mem i)
      have hval : ((φ c : sporadicG1NegSubspace) : GaloisField 3 6) =
          ∑ j : Fin 4, c j • traceEquiv6.symm (b j) := by
        simp [φ]
      rw [hval, map_sum] at h0
      simp only [map_smul, smul_eq_mul, hG1_entry] at h0
      change (G1.mulVec c) i = 0
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 4) (Fin 4) (ZMod 3)).mulVec c := (Matrix.one_mulVec c).symm
        _ = (G1inv * G1).mulVec c := by rw [hmul]
        _ = G1inv.mulVec (G1.mulVec c) := (Matrix.mulVec_mulVec c G1inv G1).symm
        _ = 0 := by rw [hGc, Matrix.mulVec_zero]
    rw [hx_eq, hc0, map_zero]; rfl
  exact ⟨hdim, hnd⟩

private def g1EvalVec6 (u : Fin 6 → ZMod 3) : ZMod 3 :=
  let v : Vec6 := ⟨u 0, u 1, u 2, u 3, u 4, u 5⟩
  let u2 := v.mul v
  let u9 := v.frob.frob
  let u18 := u9.mul u9
  let u20 := u18.mul u2
  let u81 := u9.frob.frob
  let u10 := u9.mul v
  let u92 := u81.mul (u10.mul v)
  let lam41 : Vec6 := ⟨2, 2, 0, 0, 1, 1⟩
  let t := u20.step.add (lam41.mul u92)
  2 * t.c1 + t.c2 + 2 * t.c3 + t.c4 + 2 * t.c5

private lemma g1EvalVec6_eq_sporadicG1 (u : Fin 6 → ZMod 3) :
    sporadicG1 (equivGF36 ((coordEquiv 4).symm u)) = g1EvalVec6 u := by
  let v : Vec6 := ⟨u 0, u 1, u 2, u 3, u 4, u 5⟩
  have hv : v.toFun = u := by
    ext i; fin_cases i <;> rfl
  set z := (coordEquiv 4).symm u
  have hrt : AdjoinRoot.root (trinom3 4) =
      (coordEquiv 4).symm (⟨0, 1, 0, 0, 0, 0⟩ : Vec6).toFun := by
    have hvec : (Pi.single (1 : Fin 6) (1 : ZMod 3)) =
        (⟨0, 1, 0, 0, 0, 0⟩ : Vec6).toFun := by
      ext i; fin_cases i <;> decide
    rw [← hvec, ← coordEquiv_root 4, LinearEquiv.symm_apply_apply]
  have hrt41 : AdjoinRoot.root (trinom3 4) ^ 41 =
      (coordEquiv 4).symm (⟨2, 2, 0, 0, 1, 1⟩ : Vec6).toFun := by
    have h41 : bitsVal [true, false, false, true, false, true] = 41 := by decide
    have hp : Vec6.powBits ⟨0, 1, 0, 0, 0, 0⟩ [true, false, false, true, false, true] =
        ⟨2, 2, 0, 0, 1, 1⟩ := by decide
    have hc := coordEquiv6_powBits [true, false, false, true, false, true] ⟨0, 1, 0, 0, 0, 0⟩
    rw [h41, hp, ← hrt] at hc
    rw [← hc, LinearEquiv.symm_apply_apply]
  have hmul_to (a b : Vec6) :
      (coordEquiv 4).symm a.toFun * (coordEquiv 4).symm b.toFun =
        (coordEquiv 4).symm (a.mul b).toFun := by
    rw [coordEquiv_symm_mul 4, ← mulVec6_eq_polyMulVec, ← Vec6.mul_toFun]
  have hfrob_to (a : Vec6) :
      (coordEquiv 4).symm a.toFun ^ 3 = (coordEquiv 4).symm a.frob.toFun := by
    have h1 := coordEquiv_frobStep a.toFun
    rw [← Vec6.frob_toFun] at h1
    rw [← h1, LinearEquiv.symm_apply_apply]
  have hz_v : z = (coordEquiv 4).symm v.toFun := by rw [hv]
  have hz2 : z ^ 2 = (coordEquiv 4).symm (v.mul v).toFun := by
    rw [sq, hz_v, hmul_to]
  have hz9 : z ^ 9 = (coordEquiv 4).symm v.frob.frob.toFun := by
    rw [show z ^ 9 = (z ^ 3) ^ 3 by ring, hz_v, hfrob_to, hfrob_to]
  have hz18 : z ^ 18 = (coordEquiv 4).symm (v.frob.frob.mul v.frob.frob).toFun := by
    rw [show z ^ 18 = z ^ 9 * z ^ 9 by ring, hz9, hmul_to]
  have hz20 : z ^ 20 =
      (coordEquiv 4).symm ((v.frob.frob.mul v.frob.frob).mul (v.mul v)).toFun := by
    rw [show z ^ 20 = z ^ 18 * z ^ 2 by ring, hz18, hz2, hmul_to]
  have hz81 : z ^ 81 = (coordEquiv 4).symm v.frob.frob.frob.frob.toFun := by
    rw [show z ^ 81 = ((z ^ 9) ^ 3) ^ 3 by ring, hz9, hfrob_to, hfrob_to]
  have hz10 : z ^ 10 = (coordEquiv 4).symm (v.frob.frob.mul v).toFun := by
    rw [show z ^ 10 = z ^ 9 * z by ring, hz9, hz_v, hmul_to]
  have hz92 : z ^ 92 =
      (coordEquiv 4).symm (v.frob.frob.frob.frob.mul ((v.frob.frob.mul v).mul v)).toFun := by
    rw [show z ^ 92 = z ^ 81 * (z ^ 10 * z) by ring, hz81, hz10, hz_v, hmul_to, hmul_to]
  have hstep_lam (a : Vec6) :
      (⟨0, 1, 0, 0, 0, 0⟩ : Vec6).mul a = a.step := by
    rcases a with ⟨x0, x1, x2, x3, x4, x5⟩
    change (⟨x0 * 0 + (x1 * 0 + (x2 * 0 + (x3 * 0 + (x4 * 0 + x5 * 1)))),
        x0 * 1 + (x1 * 0 + (x2 * 0 + (x3 * 0 + (x4 * 0 + x5 * 0)))),
        x0 * 0 + (x1 * 1 + (x2 * 0 + (x3 * 0 + (x4 * 0 + x5 * 0)))),
        x0 * 0 + (x1 * 0 + (x2 * 1 + (x3 * 0 + (x4 * 0 + x5 * 0)))),
        x0 * 0 + (x1 * 0 + (x2 * 0 + (x3 * 1 + (x4 * 0 + x5 * 0)))),
        x0 * 0 + (x1 * 0 + (x2 * 0 + (x3 * 0 + (x4 * 1 + x5 * 2))))⟩ : Vec6) =
      ⟨x5, x0, x1, x2, x3, x4 + 2 * x5⟩
    congr 1 <;> ring
  have hadd_to (a b : Vec6) :
      (coordEquiv 4).symm a.toFun + (coordEquiv 4).symm b.toFun =
        (coordEquiv 4).symm (a.add b).toFun := by
    rw [← map_add]
    congr 1
    ext i; fin_cases i <;> rfl
  let u2 := v.mul v
  let u9 := v.frob.frob
  let u18 := u9.mul u9
  let u20 := u18.mul u2
  let u81 := u9.frob.frob
  let u10 := u9.mul v
  let u92 := u81.mul (u10.mul v)
  let lam41 : Vec6 := ⟨2, 2, 0, 0, 1, 1⟩
  let t := u20.step.add (lam41.mul u92)
  have harg : sporadicPrim6 * (equivGF36 z) ^ 20 + sporadicPrim6 ^ 41 * (equivGF36 z) ^ 92 =
      equivGF36 ((coordEquiv 4).symm t.toFun) := by
    rw [sporadicPrim6_def, ← map_pow equivGF36, ← map_pow equivGF36, ← map_pow equivGF36,
      ← map_mul equivGF36, ← map_mul equivGF36, ← map_add equivGF36]
    congr 1
    rw [hrt41, hrt, hz20, hmul_to, hstep_lam, hz92, hmul_to, hadd_to]
  rw [sporadicG1_def, harg, Algebra.trace_eq_of_algEquiv equivGF36, trace_adjoin6_dot t.toFun]
  dsimp only [g1EvalVec6]
  rw [dotProduct, Fin.sum_univ_six]
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5⟩ := Vec6.toFun_coords t
  obtain ⟨htv0, htv1, htv2, htv3, htv4, htv5⟩ := traceVec6_coords
  rw [ht0, ht1, ht2, ht3, ht4, ht5, htv0, htv1, htv2, htv3, htv4, htv5]
  ring

private def g1ValRow : ℕ → List (ZMod 3)
  |  0 => [0, 2, 2, 0, 2, 1, 0, 1, 2, 2, 1, 2, 2, 2, 1, 0, 1, 2, 2, 2, 1, 0, 2, 1, 2, 1, 2]
  |  1 => [0, 2, 1, 2, 0, 1, 0, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 2]
  |  2 => [0, 1, 2, 0, 2, 2, 2, 1, 0, 2, 1, 0, 1, 2, 2, 2, 2, 1, 0, 2, 0, 2, 1, 2, 2, 2, 2]
  |  3 => [0, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0, 2, 1, 0, 2, 2, 2, 0, 2, 2, 2, 0, 1]
  |  4 => [1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 2, 2, 2, 1, 1, 0, 0, 1, 2, 0, 0, 0, 0]
  |  5 => [1, 2, 2, 0, 2, 1, 0, 1, 1, 2, 2, 2, 0, 0, 2, 1, 0, 1, 2, 0, 1, 0, 0, 0, 2, 1, 1]
  |  6 => [0, 2, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 2, 1, 0, 0, 2, 2, 2, 1, 2, 2, 0, 1, 1, 0, 1]
  |  7 => [1, 2, 2, 0, 1, 1, 0, 1, 2, 2, 1, 0, 2, 1, 1, 0, 0, 0, 2, 2, 2, 1, 1, 0, 0, 2, 0]
  |  8 => [1, 0, 1, 1, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 1, 2, 1, 2, 0, 2, 1]
  |  9 => [0, 1, 2, 1, 0, 1, 1, 0, 1, 1, 2, 2, 0, 0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 0, 2, 2, 2]
  | 10 => [2, 2, 1, 0, 2, 0, 1, 1, 1, 0, 1, 1, 2, 0, 1, 2, 0, 0, 1, 0, 0, 1, 1, 1, 2, 1, 0]
  | 11 => [0, 2, 0, 0, 2, 1, 2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 1, 0, 1, 0, 0]
  | 12 => [0, 2, 1, 1, 0, 1, 0, 0, 2, 2, 1, 0, 1, 2, 0, 0, 2, 2, 0, 0, 2, 0, 1, 2, 1, 0, 1]
  | 13 => [2, 1, 2, 0, 1, 1, 0, 1, 2, 1, 2, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 2, 2, 1, 2, 2, 1]
  | 14 => [2, 1, 2, 1, 1, 1, 1, 0, 1, 2, 1, 1, 0, 2, 1, 0, 1, 2, 2, 0, 0, 2, 2, 1, 1, 0, 2]
  | 15 => [2, 1, 1, 0, 1, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 0, 1, 1, 1, 0, 1, 0, 2, 0, 0, 2]
  | 16 => [0, 1, 2, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 2, 0, 1, 2, 1, 1, 0, 1, 2, 2]
  | 17 => [2, 2, 2, 0, 2, 2, 2, 0, 1, 1, 0, 2, 0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0]
  | 18 => [0, 2, 1, 1, 1, 0, 1, 1, 0, 1, 2, 0, 2, 2, 2, 1, 0, 0, 1, 2, 2, 1, 2, 0, 0, 2, 0]
  | 19 => [0, 0, 2, 2, 0, 0, 0, 1, 2, 2, 2, 2, 1, 0, 0, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 2, 2]
  | 20 => [2, 1, 2, 1, 1, 1, 0, 0, 2, 1, 0, 0, 2, 0, 1, 1, 1, 1, 0, 1, 1, 2, 0, 0, 2, 1, 0]
  | 21 => [2, 1, 1, 2, 2, 2, 0, 2, 1, 1, 0, 1, 0, 2, 0, 1, 2, 0, 2, 2, 1, 2, 1, 0, 1, 2, 2]
  | 22 => [2, 2, 2, 2, 1, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 1, 1, 0, 1, 1]
  | 23 => [0, 2, 1, 1, 0, 0, 1, 1, 1, 0, 2, 1, 1, 2, 2, 1, 0, 1, 0, 1, 1, 0, 2, 0, 1, 1, 1]
  | 24 => [0, 1, 2, 0, 2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 2, 1, 2, 0, 1, 0, 2, 2, 1, 0, 2]
  | 25 => [2, 2, 1, 1, 1, 0, 1, 1, 1, 2, 0, 0, 1, 2, 0, 2, 1, 2, 2, 1, 1, 0, 2, 1, 0, 1, 2]
  | _  => [2, 2, 1, 0, 2, 1, 0, 1, 1, 0, 0, 0, 2, 1, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 0]

private def g1ValVec (u : Fin 6 → ZMod 3) : ZMod 3 :=
  (g1ValRow ((u 0).val * 9 + (u 1).val * 3 + (u 2).val)).getD
    ((u 3).val * 9 + (u 4).val * 3 + (u 5).val) 0

private def checkG1ValRow (r : ℕ) : Bool :=
  (List.range 27).all fun c ↦
    let u : Fin 6 → ZMod 3 :=
      ![((r / 9 : ℕ) : ZMod 3), (((r / 3) % 3 : ℕ) : ZMod 3), ((r % 3 : ℕ) : ZMod 3),
        ((c / 9 : ℕ) : ZMod 3), (((c / 3) % 3 : ℕ) : ZMod 3), ((c % 3 : ℕ) : ZMod 3)]
    g1EvalVec6 u == (g1ValRow r).getD c 0

private lemma checkG1ValRows_0_8 :
    (List.range 9).all checkG1ValRow = true := by decide

private lemma checkG1ValRows_9_17 :
    (List.range 9).all (fun k ↦ checkG1ValRow (k + 9)) = true := by decide

private lemma checkG1ValRows_18_26 :
    (List.range 9).all (fun k ↦ checkG1ValRow (k + 18)) = true := by decide

private lemma g1EvalVec6_eq_g1ValVec (u : Fin 6 → ZMod 3) : g1EvalVec6 u = g1ValVec u := by
  let r := (u 0).val * 9 + (u 1).val * 3 + (u 2).val
  let c := (u 3).val * 9 + (u 4).val * 3 + (u 5).val
  have h0 := ZMod.val_lt (u 0); have h1 := ZMod.val_lt (u 1); have h2 := ZMod.val_lt (u 2)
  have h3 := ZMod.val_lt (u 3); have h4 := ZMod.val_lt (u 4); have h5 := ZMod.val_lt (u 5)
  have hr : r < 27 := by omega
  have hc : c < 27 := by omega
  have hrow : checkG1ValRow r = true := by
    by_cases h9 : r < 9
    · exact List.all_eq_true.mp checkG1ValRows_0_8 r (List.mem_range.mpr h9)
    · by_cases h18 : r < 18
      · have h := List.all_eq_true.mp checkG1ValRows_9_17 (r - 9) (List.mem_range.mpr (by omega))
        simpa [Nat.sub_add_cancel (by omega : 9 ≤ r)] using h
      · have h := List.all_eq_true.mp checkG1ValRows_18_26 (r - 18) (List.mem_range.mpr (by omega))
        simpa [Nat.sub_add_cancel (by omega : 18 ≤ r)] using h
  have hc_ok := List.all_eq_true.mp hrow c (List.mem_range.mpr hc)
  have heq_u :
      (![((r / 9 : ℕ) : ZMod 3), (((r / 3) % 3 : ℕ) : ZMod 3), ((r % 3 : ℕ) : ZMod 3),
        ((c / 9 : ℕ) : ZMod 3), (((c / 3) % 3 : ℕ) : ZMod 3), ((c % 3 : ℕ) : ZMod 3)] :
        Fin 6 → ZMod 3) = u := by
    have hr0 : r / 9 = (u 0).val := by omega
    have hr1 : (r / 3) % 3 = (u 1).val := by omega
    have hr2 : r % 3 = (u 2).val := by omega
    have hc0 : c / 9 = (u 3).val := by omega
    have hc1 : (c / 3) % 3 = (u 4).val := by omega
    have hc2 : c % 3 = (u 5).val := by omega
    ext i
    fin_cases i <;> simp [hr0, hr1, hr2, hc0, hc1, hc2]
  dsimp only [g1ValVec]
  change g1EvalVec6 u = (g1ValRow r).getD c 0
  rw [← heq_u]
  exact beq_iff_eq.mp hc_ok

private def g1DualRow : ℕ → List (ZMod 3)
  |  0 => [0, 0, 0, 2, 0, 2, 2, 2, 0, 1, 0, 0, 2, 0, 1, 2, 0, 1, 1, 0, 0, 2, 1, 0, 2, 1, 0]
  |  1 => [2, 2, 1, 2, 0, 0, 1, 2, 2, 1, 0, 1, 2, 1, 0, 0, 2, 2, 0, 2, 0, 1, 0, 0, 0, 0, 1]
  |  2 => [2, 1, 2, 1, 2, 2, 2, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 2, 0, 1]
  |  3 => [2, 1, 2, 1, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 1, 2, 1, 0, 0, 2, 2, 0, 0, 1, 2, 2]
  |  4 => [1, 1, 0, 2, 1, 1, 2, 2, 0, 1, 1, 0, 0, 0, 1, 2, 2, 2, 2, 1, 2, 2, 0, 0, 0, 1, 1]
  |  5 => [0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 0, 2, 2, 1, 2, 1]
  |  6 => [2, 2, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 2, 2, 2, 0, 0, 0, 0, 2, 1, 1, 2, 0, 1, 0]
  |  7 => [0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1, 2, 0, 2, 2, 2, 0, 2, 2, 1, 0, 2, 1, 0]
  |  8 => [1, 0, 1, 2, 0, 2, 2, 1, 1, 2, 2, 1, 0, 1, 1, 2, 0, 0, 1, 0, 1, 2, 2, 2, 0, 1, 0]
  |  9 => [2, 2, 0, 1, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 2, 1, 2, 0, 1, 1, 2, 1, 0, 1]
  | 10 => [2, 2, 0, 2, 2, 2, 2, 2, 1, 0, 1, 1, 2, 0, 0, 2, 1, 2, 2, 1, 1, 0, 0, 1, 0, 0, 2]
  | 11 => [1, 2, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0]
  | 12 => [2, 0, 0, 1, 2, 2, 0, 2, 0, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 0, 2, 1, 0, 2, 0, 0, 2]
  | 13 => [2, 2, 0, 2, 1, 1, 1, 2, 0, 2, 1, 0, 0, 2, 1, 1, 2, 1, 0, 0, 0, 1, 1, 1, 1, 2, 1]
  | 14 => [1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 1, 2, 1, 0, 2, 0, 1, 2, 1, 2, 1, 1, 2, 1, 2]
  | 15 => [2, 0, 1, 0, 1, 2, 0, 2, 2, 1, 0, 2, 2, 1, 0, 2, 1, 1, 0, 1, 0, 1, 1, 2, 0, 0, 0]
  | 16 => [2, 1, 0, 1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 2, 2, 1]
  | 17 => [0, 1, 0, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 0, 1, 2, 2, 1, 2, 0, 0, 1, 2, 2, 2, 1, 2]
  | 18 => [2, 0, 2, 1, 1, 0, 1, 1, 2, 1, 0, 2, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 2, 0, 0, 1, 1]
  | 19 => [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 0, 0, 1, 2, 0, 0, 0, 1]
  | 20 => [2, 0, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 0, 0]
  | 21 => [2, 1, 0, 0, 2, 2, 0, 2, 1, 0, 0, 1, 0, 0, 0, 1, 2, 1, 1, 2, 0, 2, 1, 1, 2, 0, 1]
  | 22 => [0, 0, 1, 2, 1, 2, 2, 1, 1, 2, 0, 0, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 1, 0]
  | 23 => [2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 1, 1, 2, 1, 2, 0, 1, 1, 0, 2, 2, 1, 1, 0, 0, 1, 0]
  | 24 => [2, 0, 0, 0, 0, 2, 1, 2, 2, 2, 2, 0, 0, 2, 0, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 2]
  | 25 => [1, 2, 2, 2, 1, 2, 1, 2, 2, 1, 1, 2, 2, 2, 1, 2, 1, 1, 2, 2, 2, 0, 0, 2, 1, 1, 2]
  | _  => [2, 0, 2, 1, 0, 2, 2, 1, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 2]

private def g1DualVec (v : Fin 6 → ZMod 3) : ZMod 3 :=
  (g1DualRow ((v 0).val * 9 + (v 1).val * 3 + (v 2).val)).getD
    ((v 3).val * 9 + (v 4).val * 3 + (v 5).val) 0

private def g1SignAtIdx (idx : ℕ) : Bool :=
  let v0 := idx / 243
  let v1 := (idx / 81) % 3
  let v2 := (idx / 27) % 3
  let v3 := (idx / 9) % 3
  let v4 := (idx / 3) % 3
  let v5 := idx % 3
  !((v0 + v1 + v3 + 2 * v4) % 3 == 0 && (2 * v0 + v1 + 2 * v2 + v4 + v5) % 3 == 0)

private def checkG1Row (idx : ℕ) : List (ZMod 3) → List (List ℤ) → Option (List (List ℤ))
  | [], tbl => some tbl
  | _ :: _, [] => none
  | d :: ds, x :: xs =>
      if decodeKSWEntry3 6 x == some (g1SignAtIdx idx, d) then
        checkG1Row (idx + 1) ds xs
      else none

private def checkG1Rows : ℕ → ℕ → List (List ℤ) → Bool
  | 0, _, tbl => tbl.isEmpty
  | k + 1, r, tbl =>
      match checkG1Row (r * 27) (g1DualRow r) tbl with
      | some tbl' => checkG1Rows k (r + 1) tbl'
      | none => false

private lemma g1_table_verified :
    checkG1Rows 27 0 (fastPAryWalshTable 3 6 g1ValVec) = true := by
  decide

private lemma g1_dual_table_verified :
    checkBentGrid 6 27 (fastPAryWalshTable 3 6 g1DualVec) = true ∧
      decodeKSWEntry3 6 ((fastPAryWalshTable 3 6 g1DualVec).getD 0 []) = some (false, 0) := by
  decide

private lemma g1DualRow_len (r : ℕ) (hr : r < 27) : (g1DualRow r).length = 27 := by
  interval_cases r <;> rfl

private lemma checkG1Row_sound (idx : ℕ) :
    ∀ (ds : List (ZMod 3)) (tbl tbl' : List (List ℤ)),
      checkG1Row idx ds tbl = some tbl' →
      ∀ j < ds.length,
        decodeKSWEntry3 6 (tbl.getD j []) = some (g1SignAtIdx (idx + j), ds.getD j 0)
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, [], _, h, _, _ => by simp [checkG1Row] at h
  | d :: ds, x :: xs, tbl', h, 0, _ => by
    simp only [checkG1Row] at h
    split_ifs at h with hx
    simpa using beq_iff_eq.mp hx
  | d :: ds, x :: xs, tbl', h, j + 1, hj => by
    simp only [checkG1Row] at h
    split_ifs at h with hx
    have ih := checkG1Row_sound (idx + 1) ds xs tbl' h j (Nat.lt_of_succ_lt_succ hj)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

private lemma checkG1Row_tail (idx : ℕ) :
    ∀ (ds : List (ZMod 3)) (tbl tbl' : List (List ℤ)) (j : ℕ),
      checkG1Row idx ds tbl = some tbl' → tbl'.getD j [] = tbl.getD (ds.length + j) []
  | [], tbl, tbl', j, h => by
    simp only [checkG1Row, Option.some.injEq] at h
    subst h
    simp
  | _ :: _, [], _, _, h => by simp [checkG1Row] at h
  | d :: ds, x :: xs, tbl', j, h => by
    simp only [checkG1Row] at h
    split_ifs at h with hx
    rw [checkG1Row_tail (idx + 1) ds xs tbl' j h, List.length_cons, Nat.add_right_comm]
    rfl

private lemma checkG1Rows_sound :
    ∀ (k r : ℕ) (tbl : List (List ℤ)),
      checkG1Rows k r tbl = true →
      ∀ (dr dc : ℕ), dr < k → dc < 27 → r + dr < 27 →
        decodeKSWEntry3 6 (tbl.getD (dr * 27 + dc) []) =
          some (g1SignAtIdx ((r + dr) * 27 + dc), (g1DualRow (r + dr)).getD dc 0)
  | 0, _, _, _, _, _, hdr, _, _ => absurd hdr (Nat.not_lt_zero _)
  | k + 1, r, tbl, h, dr, dc, hdr, hdc, hbound => by
    simp only [checkG1Rows] at h
    cases hchk : checkG1Row (r * 27) (g1DualRow r) tbl with
    | none => simp [hchk] at h
    | some tbl' =>
      simp only [hchk] at h
      have hlen : (g1DualRow r).length = 27 := g1DualRow_len r (by omega)
      cases dr with
      | zero =>
        simpa using checkG1Row_sound (r * 27) (g1DualRow r) tbl tbl' hchk dc (hlen ▸ hdc)
      | succ dr' =>
        have ih := checkG1Rows_sound k (r + 1) tbl' h dr' dc (Nat.lt_of_succ_lt_succ hdr) hdc
          (by omega)
        rw [checkG1Row_tail (r * 27) (g1DualRow r) tbl tbl' (dr' * 27 + dc) hchk, hlen] at ih
        have heq_idx : 27 + (dr' * 27 + dc) = (dr' + 1) * 27 + dc := by ring
        have heq_r : r + 1 + dr' = r + (dr' + 1) := by omega
        rwa [heq_idx, heq_r] at ih

private lemma g1_spectrum_decode (v : Fin 6 → ZMod 3) :
    decodeKSWEntry3 6 ((fastPAryWalshTable 3 6 g1ValVec).getD (vecToNat v) []) =
      some (!(decide (v 0 + v 1 + v 3 + 2 * v 4 = 0) &&
        decide (2 * v 0 + v 1 + 2 * v 2 + v 4 + v 5 = 0)), g1DualVec v) := by
  let dr := (v 0).val * 9 + (v 1).val * 3 + (v 2).val
  let dc := (v 3).val * 9 + (v 4).val * 3 + (v 5).val
  have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1); have h2 := ZMod.val_lt (v 2)
  have h3 := ZMod.val_lt (v 3); have h4 := ZMod.val_lt (v 4); have h5 := ZMod.val_lt (v 5)
  have hdr : dr < 27 := by omega
  have hdc : dc < 27 := by omega
  have hidx : vecToNat v = dr * 27 + dc := by rw [vecToNat_three_six]; ring
  have hs := checkG1Rows_sound 27 0 (fastPAryWalshTable 3 6 g1ValVec) g1_table_verified dr dc
    hdr hdc (by omega)
  simp only [Nat.zero_add] at hs
  have hsgn : g1SignAtIdx (vecToNat v) =
      !(decide (v 0 + v 1 + v 3 + 2 * v 4 = 0) &&
        decide (2 * v 0 + v 1 + 2 * v 2 + v 4 + v 5 = 0)) := by
    rw [hidx]
    dsimp only [g1SignAtIdx]
    have hv0 : (dr * 27 + dc) / 243 = (v 0).val := by omega
    have hv1 : ((dr * 27 + dc) / 81) % 3 = (v 1).val := by omega
    have hv2 : ((dr * 27 + dc) / 27) % 3 = (v 2).val := by omega
    have hv3 : ((dr * 27 + dc) / 9) % 3 = (v 3).val := by omega
    have hv4 : ((dr * 27 + dc) / 3) % 3 = (v 4).val := by omega
    have hv5 : (dr * 27 + dc) % 3 = (v 5).val := by omega
    rw [hv0, hv1, hv2, hv3, hv4, hv5]
    have hZ : ∀ a b : ZMod 3, (decide (a = b)) = (a.val == b.val) := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hE1 : ((v 0 + v 1 + v 3 + 2 * v 4 : ZMod 3).val == 0) =
        (((v 0).val + (v 1).val + (v 3).val + 2 * (v 4).val) % 3 == 0) := by
      have ha : v 0 + v 1 + v 3 + 2 * v 4 =
          (((v 0).val + (v 1).val + (v 3).val + 2 * (v 4).val : ℕ) : ZMod 3) := by
        simp
      rw [ha, ZMod.val_natCast]
    have hE2 : ((2 * v 0 + v 1 + 2 * v 2 + v 4 + v 5 : ZMod 3).val == 0) =
        ((2 * (v 0).val + (v 1).val + 2 * (v 2).val + (v 4).val + (v 5).val) % 3 == 0) := by
      have ha : 2 * v 0 + v 1 + 2 * v 2 + v 4 + v 5 =
          ((2 * (v 0).val + (v 1).val + 2 * (v 2).val + (v 4).val + (v 5).val : ℕ) : ZMod 3) := by
        simp
      rw [ha, ZMod.val_natCast]
    rw [hZ _ 0, hZ _ 0, ZMod.val_zero, hE1, hE2]
  rw [← hsgn, hidx]
  simpa [g1DualVec, dr, dc] using hs

end Example8Helpers

section Example8Theorems

/-- Origin vanishing and evenness of `sporadicG1`: $g_1(0) = 0$ and $g_1(x) = g_1(-x)$. -/
theorem sporadicG1_zero_and_even :
    sporadicG1 0 = 0 ∧ ∀ x : GaloisField 3 6, sporadicG1 x = sporadicG1 (-x) := by
  refine ⟨by simp [sporadicG1_def], fun x ↦ ?_⟩
  have h20 : (-x) ^ 20 = x ^ 20 := by
    rw [show (20 : ℕ) = 2 * 10 by norm_num, pow_mul, pow_mul, neg_sq]
  have h92 : (-x) ^ 92 = x ^ 92 := by
    rw [show (92 : ℕ) = 2 * 46 by norm_num, pow_mul, pow_mul, neg_sq]
  simp only [sporadicG1_def, h20, h92]

/-- **Example 8 (`sporadicG1` spectral properties)**: $g_1$ is non-weakly regular bent of type
$(-)$, its KSW dual $g_1^*$ is bent of type $(-)$ (so $g_1$ is dual-bent), and
$B_-(g_1) = \text{`sporadicG1NegSubspace`}$ is a $4$-dimensional non-degenerate subspace of
$\mathbb{F}_{3^6}$. -/
theorem sporadicG1_bent_and_dual :
    IsPAryBent (traceLinearForm 4) sporadicG1 ∧
      IsNonWeaklyRegularBent (traceLinearForm 4) sporadicG1 ∧
      IsBentTypeMinus (traceLinearForm 4) sporadicG1 ∧
      IsPAryBent (traceLinearForm 4) (paryBentDual (traceLinearForm 4) sporadicG1) ∧
      IsPAryDualBent (traceLinearForm 4) sporadicG1 ∧
      IsBentTypeMinus (traceLinearForm 4) (paryBentDual (traceLinearForm 4) sporadicG1) ∧
      (sporadicG1NegSubspace : Set (GaloisField 3 6)) =
        paryBentNegSet (traceLinearForm 4) sporadicG1 ∧
      Module.finrank (ZMod 3) sporadicG1NegSubspace = 4 ∧
      IsNonDegenerateSubspace (traceLinearForm 4) sporadicG1NegSubspace := by
  have hg1_eq : ∀ u : Fin 6 → ZMod 3,
      sporadicG1 (equivGF36 ((coordEquiv 4).symm u)) = g1ValVec u := fun u ↦
    (g1EvalVec6_eq_sporadicG1 u).trans (g1EvalVec6_eq_g1ValVec u)
  have hfinG : Module.finrank (ZMod 3) (GaloisField 3 6) = 6 := finrank_gf36
  have hg1_ksw (α : GaloisField 3 6) :
      let v := traceMulEquiv6 (traceEquiv6 α)
      paryWalshTransform (traceLinearForm 4) sporadicG1 α =
        (if !(decide (v 0 + v 1 + v 3 + 2 * v 4 = 0) &&
            decide (2 * v 0 + v 1 + 2 * v 2 + v 4 + v 5 = 0)) then 1 else -1) *
          kswBaseFactor 3 (Module.finrank (ZMod 3) (GaloisField 3 (4 + 2))) *
          Complex.ofReal
            ((3 : ℝ) ^ ((Module.finrank (ZMod 3) (GaloisField 3 (4 + 2)) : ℝ) / 2)) *
          pRootOfUnityZMod 3 (g1DualVec v) := by
    let v := traceMulEquiv6 (traceEquiv6 α)
    have hpoly := polyDecode_three_eq_of_decodeKSWEntry3 (g1_spectrum_decode v)
    rw [← walsh_trace6_eq_polyDecode g1ValVec sporadicG1 hg1_eq α] at hpoly
    have hfinG' : Module.finrank (ZMod 3) (GaloisField 3 (4 + 2)) = 6 := finrank_gf36
    simpa [hfinG'] using hpoly
  have hbent : IsPAryBent (traceLinearForm 4) sporadicG1 := fun α ↦ by
    rw [hg1_ksw α, norm_mul, norm_mul, norm_mul, norm_pRootOfUnityZMod, mul_one,
      norm_kswBaseFactor _ _, mul_one]
    have hsgn : ‖if !(decide (traceMulEquiv6 (traceEquiv6 α) 0 + traceMulEquiv6 (traceEquiv6 α) 1 +
          traceMulEquiv6 (traceEquiv6 α) 3 + 2 * traceMulEquiv6 (traceEquiv6 α) 4 = 0) &&
          decide (2 * traceMulEquiv6 (traceEquiv6 α) 0 + traceMulEquiv6 (traceEquiv6 α) 1 +
          2 * traceMulEquiv6 (traceEquiv6 α) 2 + traceMulEquiv6 (traceEquiv6 α) 4 +
          traceMulEquiv6 (traceEquiv6 α) 5 = 0)) then (1 : ℂ) else -1‖ = 1 := by
      split_ifs <;> simp
    rw [hsgn, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    norm_cast
  have hsd (α : GaloisField 3 6) :
      paryBentSign (traceLinearForm 4) sporadicG1 α =
        !(decide (traceMulEquiv6 (traceEquiv6 α) 0 + traceMulEquiv6 (traceEquiv6 α) 1 +
            traceMulEquiv6 (traceEquiv6 α) 3 + 2 * traceMulEquiv6 (traceEquiv6 α) 4 = 0) &&
          decide (2 * traceMulEquiv6 (traceEquiv6 α) 0 + traceMulEquiv6 (traceEquiv6 α) 1 +
            2 * traceMulEquiv6 (traceEquiv6 α) 2 + traceMulEquiv6 (traceEquiv6 α) 4 +
            traceMulEquiv6 (traceEquiv6 α) 5 = 0)) ∧
      paryBentDual (traceLinearForm 4) sporadicG1 α =
        g1DualVec (traceMulEquiv6 (traceEquiv6 α)) :=
    eq_paryBentSign_and_paryBentDual_of_eq (by decide) (hg1_ksw α)
  have hW_eq : (sporadicG1NegSubspace : Set (GaloisField 3 6)) =
      paryBentNegSet (traceLinearForm 4) sporadicG1 := by
    ext α
    rw [SetLike.mem_coe, mem_sporadicG1NegSubspace_iff, mem_paryBentNegSet_iff, (hsd α).1,
      g1_subspace_equiv_v]
    simp
  have h0_mem : (0 : GaloisField 3 6) ∈ paryBentNegSet (traceLinearForm 4) sporadicG1 :=
    hW_eq ▸ sporadicG1NegSubspace.zero_mem
  have hminus : IsBentTypeMinus (traceLinearForm 4) sporadicG1 :=
    ⟨hbent, mem_paryBentNegSet_iff.mp h0_mem⟩
  have hα_pos : traceEquiv6.symm (traceMulEquiv6.symm ![0, 0, 0, 0, 0, 1]) ∈
      paryBentPosSet (traceLinearForm 4) sporadicG1 := by
    rw [mem_paryBentPosSet_iff, (hsd _).1, traceEquiv6.apply_symm_apply,
      traceMulEquiv6.apply_symm_apply]
    decide
  have hnwr : IsNonWeaklyRegularBent (traceLinearForm 4) sporadicG1 :=
    isNonWeaklyRegularBent_iff_nonempty_pos_neg.mpr ⟨hbent, ⟨_, hα_pos⟩, ⟨0, h0_mem⟩⟩
  have hdual_eq : ∀ v : Fin 6 → ZMod 3,
      paryBentDual (traceLinearForm 4) sporadicG1
        (equivGF36 ((coordEquiv 4).symm (traceMulEquiv6.symm v))) = g1DualVec v := fun v ↦ by
    rw [(hsd _).2, ← traceEquiv6_symm_apply, traceEquiv6.apply_symm_apply,
      traceMulEquiv6.apply_symm_apply]
  have hdual_bent :
      IsPAryBent (traceLinearForm 4) (paryBentDual (traceLinearForm 4) sporadicG1) := fun α ↦ by
    let u := traceEquiv6 α
    have hu : vecToNat u < 27 * 27 := by
      have := vecToNat_lt u
      simpa [show (3 ^ 6 : ℕ) = 27 * 27 by norm_num] using this
    have hsome := checkBentGrid_sound 6 27 (fastPAryWalshTable 3 6 g1DualVec)
      g1_dual_table_verified.1 (vecToNat u) hu
    obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp hsome
    have hpoly := polyDecode_three_eq_of_decodeKSWEntry3 hsc
    rw [← walsh_trace6_eq_polyDecode_dual g1DualVec _ hdual_eq α] at hpoly
    have hfinG' : Module.finrank (ZMod 3) (GaloisField 3 (4 + 2)) = 6 := finrank_gf36
    rw [hpoly, hfinG', norm_mul, norm_mul, norm_mul, norm_pRootOfUnityZMod, mul_one,
      norm_kswBaseFactor _ _, mul_one]
    have hsgn : ‖if sc.1 then (1 : ℂ) else -1‖ = 1 := by cases sc.1 <;> simp
    rw [hsgn, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    norm_cast
  have hdual_bent_pair : IsPAryDualBent (traceLinearForm 4) sporadicG1 := ⟨hbent, hdual_bent⟩
  have hdual_minus :
      IsBentTypeMinus (traceLinearForm 4) (paryBentDual (traceLinearForm 4) sporadicG1) := by
    have h0 := polyDecode_three_eq_of_decodeKSWEntry3 g1_dual_table_verified.2
    have hw0 := walsh_trace6_eq_polyDecode_dual g1DualVec _ hdual_eq 0
    have hvec0 : vecToNat (traceEquiv6 (0 : GaloisField 3 6)) = 0 := by
      rw [map_zero, vecToNat_three_six]; simp
    rw [hvec0] at hw0
    rw [← hw0] at h0
    conv at h0 => rhs; rw [← hfinG]
    have hs0 := (eq_paryBentSign_and_paryBentDual_of_eq (by decide) h0).1
    exact ⟨hdual_bent, hs0⟩
  obtain ⟨hdim, hnd⟩ := sporadicG1NegSubspace_finrank_and_nondegenerate
  exact ⟨hbent, hnwr, hminus, hdual_bent, hdual_bent_pair, hdual_minus, hW_eq, hdim, hnd⟩

/-- **Example 8 (`sporadicG1` linear code parameters)**: $\mathcal{C}_{D_2(g_1)}$ is a
$[36, 4, 18]_3$ three-weight ternary linear code with weight enumerator
$1 + 4y^{18} + 72y^{24} + 4y^{36}$. -/
theorem sporadicG1_code_parameters :
    let B := traceLinearForm 4
    let S := bentNegPreimage B sporadicG1 2
    let C := genericEvalCode B S
    Fintype.card (nonzeroSubset S) = 36 ∧
      Module.finrank (ZMod 3) C = 4 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 18 ∧
      IsTWeightCode C 3 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 18 then 4 else if w = 24 then 72
        else if w = 36 then 4 else 0) := by
  obtain ⟨_, hnwr, _, _, hdual, _, hW_eq, hdimW, hW_nd⟩ := sporadicG1_bent_and_dual
  obtain ⟨h0, heven⟩ := sporadicG1_zero_and_even
  have hn_even : Even (Module.finrank (ZMod 3) (GaloisField 3 6)) := by
    rw [finrank_gf36]; exact ⟨3, rfl⟩
  have hr_ge : Module.finrank (ZMod 3) (GaloisField 3 6) / 2 + 1 ≤
      Module.finrank (ZMod 3) sporadicG1NegSubspace := by
    rw [finrank_gf36, hdimW]
  obtain ⟨hlen, hdimC, _, _, _, hE0, hEw1, hEw2, hEw3, hEother, htw, hmin⟩ :=
    negSubspaceCode_even_threeWeight (traceLinearForm_symm 4) (traceLinearForm_nondegenerate 4)
      hn_even hnwr hdual heven sporadicG1NegSubspace hW_eq hW_nd hr_ge
  rw [h0, zero_add] at hlen hdimC hE0 hEw1 hEw2 hEw3 hEother htw hmin
  rw [hdimW] at hlen hdimC hEw1 hEw2 hEw3 hEother hmin
  have hfinG' : Module.finrank (ZMod 3) (GaloisField 3 (4 + 2)) = 6 := finrank_gf36
  rw [hfinG'] at hlen hEw1 hEw2 hEw3 hEother
  have hlen36 : Fintype.card
      (nonzeroSubset (bentNegPreimage (traceLinearForm 4) sporadicG1 2)) = 36 :=
    hlen.trans (by norm_num)
  norm_num at hEw1 hEw2 hEw3 hEother hmin
  refine ⟨hlen36, hdimC, hmin, htw, fun w ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0; exact hE0
  · by_cases hw18 : w = 18
    · subst hw18; simpa [hw0] using hEw1
    · by_cases hw24 : w = 24
      · subst hw24; simpa [hw0, hw18] using hEw3
      · by_cases hw36 : w = 36
        · subst hw36; simpa [hw0, hw18, hw24] using hEw2
        · simpa [hw0, hw18, hw24, hw36] using hEother w hw0 hw18 hw36 hw24

end Example8Theorems

end Papers.arxiv_2201_07113
