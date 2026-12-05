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
# Sporadic Non-Weakly Regular Ternary Bent Example over $\mathbb{F}_{3^4}$

This module formalizes Example 9 (`\label{SectionConstruction-}`, `main.tex:1105-1120`) of
Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*
(`arXiv:2201.07113v1`):

- $g_2 : \mathbb{F}_{3^4} \to \mathbb{F}_3$ defined by
  $g_2(x) = \mathrm{Tr}_4(w^{10} x^{22} + x^4)$ with primitive element
  $w = \text{`sporadicPrim4`}$ (`orderOf_sporadicPrim4 : orderOf sporadicPrim4 = 80`).
- $g_2(0) = 0$ and $g_2(x) = g_2(-x)$.
- $g_2$ is non-weakly regular bent of type $(+)$, its KSW dual $g_2^*$ is **not** bent (so $g_2$ is
  not dual-bent), and $B_+(g_2) = \text{`sporadicG2PosSubspace`}$ is a $3$-dimensional
  non-degenerate subspace of $\mathbb{F}_{3^4}$.
- $\mathcal{C}_{C_0(g_2)}$ is a $[14, 3, 6]_3$ three-weight ternary linear code with weight
  enumerator $1 + 4y^6 + 18y^{10} + 4y^{12}$.

## Main declarations

- `sporadicG2`, `sporadicG2_def`: definition and unfolding of $g_2$.
- `sporadicG2PosSubspace`, `mem_sporadicG2PosSubspace_iff`: $3$-dimensional subspace $B_+(g_2)$.
- `sporadicG2_zero_and_even`: origin vanishing and evenness of $g_2$.
- `sporadicG2_bent_and_not_dualBent`: non-weakly regular bentness of $g_2$ of type $(+)$ and
  non-bentness of $g_2^*$.
- `sporadicG2_code_parameters`: $[14, 3, 6]_3$ three-weight linear code $\mathcal{C}_{C_0(g_2)}$.

## Source correspondence

- Section 4 (`\label{SectionConstruction-}`, `main.tex:1105-1120`): `sporadicG2`,
  `sporadicG2_zero_and_even`, `sporadicG2PosSubspace`, `sporadicG2_bent_and_not_dualBent`,
  `sporadicG2_code_parameters`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2201_07113

open Finset Polynomial BooleanFunction TauCeti InformationTheory
open scoped BigOperators Matrix

section Example9Definitions

/-- Second sporadic bent function $g_2(x) = \mathrm{Tr}_4(w^{10} x^{22} + x^4)$ on
$\mathbb{F}_{3^4}$. -/
@[expose] noncomputable def sporadicG2 (x : GaloisField 3 4) : ZMod 3 :=
  Algebra.trace (ZMod 3) (GaloisField 3 4)
    (sporadicPrim4 ^ 10 * x ^ 22 + x ^ 4)

/-- Definitional unfolding of `sporadicG2`. -/
lemma sporadicG2_def (x : GaloisField 3 4) :
    sporadicG2 x = Algebra.trace (ZMod 3) (GaloisField 3 4)
      (sporadicPrim4 ^ 10 * x ^ 22 + x ^ 4) := rfl

/-- The $3$-dimensional subspace $W_2 \le \mathbb{F}_{3^4}$ realizing $B_+(g_2)$:
in power-basis coordinates $u = \text{`traceEquiv4`}\ x$, $u_1 + 2u_2 + 2u_3 = 0$. -/
@[expose] noncomputable def sporadicG2PosSubspace : Submodule (ZMod 3) (GaloisField 3 4) where
  carrier := {x : GaloisField 3 4 |
    let u := traceEquiv4 x
    u 1 + 2 * u 2 + 2 * u 3 = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add, Pi.add_apply] at ha hb ⊢
    linear_combination ha + hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
    linear_combination c * hx

/-- Membership characterization for `sporadicG2PosSubspace`. -/
@[simp, grind =]
lemma mem_sporadicG2PosSubspace_iff (x : GaloisField 3 4) :
    x ∈ sporadicG2PosSubspace ↔
      let u := traceEquiv4 x
      u 1 + 2 * u 2 + 2 * u 3 = 0 :=
  Iff.rfl

end Example9Definitions

section Example9Helpers

private lemma finrank_gf34 : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 := by
  rw [traceEquiv4.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma vecToNat_three_four (v : Fin 4 → ZMod 3) :
    vecToNat v = (v 0).val * 27 + (v 1).val * 9 + (v 2).val * 3 + (v 3).val := by
  have h1 : ∀ (m : ℕ) (w : Fin (m + 1) → ZMod 3),
      vecToNat w = (w 0).val * 3 ^ m + vecToNat (Fin.tail w) := fun m w ↦ rfl
  have h0 : ∀ w : Fin 0 → ZMod 3, vecToNat w = 0 := fun w ↦ rfl
  rw [h1 3 v, h1 2 _, h1 1 _, h1 0 _, h0]
  norm_num [Fin.tail]
  ring

private lemma vecToNat_three_four_injective :
    Function.Injective (vecToNat (p := 3) (n := 4)) := by
  intro u v h
  rw [vecToNat_three_four u, vecToNat_three_four v] at h
  have hu0 := ZMod.val_lt (u 0); have hu1 := ZMod.val_lt (u 1)
  have hu2 := ZMod.val_lt (u 2); have hu3 := ZMod.val_lt (u 3)
  have hv0 := ZMod.val_lt (v 0); have hv1 := ZMod.val_lt (v 1)
  have hv2 := ZMod.val_lt (v 2); have hv3 := ZMod.val_lt (v 3)
  have h0 : (u 0).val = (v 0).val := by omega
  have h1 : (u 1).val = (v 1).val := by omega
  have h2 : (u 2).val = (v 2).val := by omega
  have h3 : (u 3).val = (v 3).val := by omega
  ext i
  fin_cases i
  · exact (ZMod.natCast_zmod_val (u 0)).symm.trans (h0 ▸ ZMod.natCast_zmod_val (v 0))
  · exact (ZMod.natCast_zmod_val (u 1)).symm.trans (h1 ▸ ZMod.natCast_zmod_val (v 1))
  · exact (ZMod.natCast_zmod_val (u 2)).symm.trans (h2 ▸ ZMod.natCast_zmod_val (v 2))
  · exact (ZMod.natCast_zmod_val (u 3)).symm.trans (h3 ▸ ZMod.natCast_zmod_val (v 3))

private lemma g2_subspace_equiv_v (u : Fin 4 → ZMod 3) :
    u 1 + 2 * u 2 + 2 * u 3 = 0 ↔
      let v := traceMulEquiv4 u
      v 0 + v 1 + v 2 + v 3 = 0 := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := traceMulEquiv4_eval_coords u
  dsimp only
  rw [hv0, hv1, hv2, hv3]
  have h3 : (3 : ZMod 3) = 0 := rfl
  have e1 : (u 0 + 2 * u 1 + u 2 + 2 * u 3) + (2 * u 0 + u 1 + 2 * u 2 + 2 * u 3) +
      (u 0 + 2 * u 1 + 2 * u 2) + (2 * u 0 + 2 * u 1 + u 3) =
      u 1 + 2 * u 2 + 2 * u 3 := by
    apply sub_eq_zero.mp
    calc _ = (3 : ZMod 3) * (2 * u 0 + 2 * u 1 + u 2 + u 3) := by ring
      _ = 0 := by rw [h3, zero_mul]
  rw [e1]

private lemma sporadicG2PosSubspace_finrank_and_nondegenerate :
    Module.finrank (ZMod 3) sporadicG2PosSubspace = 3 ∧
      IsNonDegenerateSubspace (traceLinearForm 2) sporadicG2PosSubspace := by
  let b : Fin 3 → Fin 4 → ZMod 3 :=
    ![![1, 0, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1]]
  have hb_mem (j : Fin 3) : traceEquiv4.symm (b j) ∈ sporadicG2PosSubspace := by
    rw [mem_sporadicG2PosSubspace_iff, LinearEquiv.apply_symm_apply]
    fin_cases j <;> decide
  let φ : (Fin 3 → ZMod 3) →ₗ[ZMod 3] sporadicG2PosSubspace :=
    { toFun := fun c ↦ ∑ j : Fin 3, c j • ⟨traceEquiv4.symm (b j), hb_mem j⟩
      map_add' := fun c d ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, RingHom.id_apply,
          Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  have hφ_coord (c : Fin 3 → ZMod 3) :
      traceEquiv4 ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) 0 = c 0 ∧
      traceEquiv4 ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) 1 = c 1 + c 2 ∧
      traceEquiv4 ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) 2 = c 1 ∧
      traceEquiv4 ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) 3 = c 2 := by
    have hval : ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) =
        ∑ j : Fin 3, c j • traceEquiv4.symm (b j) := by
      simp [φ]
    rw [hval, map_sum]
    simp only [Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
      LinearEquiv.apply_symm_apply, Fin.sum_univ_three]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [b]
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun c d hcd ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have htr := congrArg (fun z : sporadicG2PosSubspace ↦ traceEquiv4 (z : GaloisField 3 4)) hcd
      have hc := hφ_coord c; have hd := hφ_coord d
      ext j
      fin_cases j
      · exact hc.1.symm.trans ((congrFun htr 0).trans hd.1)
      · exact hc.2.2.1.symm.trans ((congrFun htr 2).trans hd.2.2.1)
      · exact hc.2.2.2.symm.trans ((congrFun htr 3).trans hd.2.2.2)
    · rw [mem_sporadicG2PosSubspace_iff] at hx
      let u := traceEquiv4 x
      let c : Fin 3 → ZMod 3 := ![u 0, u 2, u 3]
      refine ⟨c, Subtype.ext (traceEquiv4.injective ?_)⟩
      have hc := hφ_coord c
      have hc0 : c 0 = u 0 := rfl
      have hc1 : c 1 = u 2 := rfl
      have hc2 : c 2 = u 3 := rfl
      ext i
      fin_cases i
      · exact hc.1.trans hc0
      · dsimp; rw [hc.2.1, hc1, hc2]
        apply sub_eq_zero.mp
        calc u 2 + u 3 - u 1
            = (3 : ZMod 3) * (u 2 + u 3) - (u 1 + 2 * u 2 + 2 * u 3) := by ring
          _ = 0 := by rw [show (3 : ZMod 3) = 0 from rfl, hx]; ring
      · exact hc.2.2.1.trans hc1
      · exact hc.2.2.2.trans hc2
  let e : (Fin 3 → ZMod 3) ≃ₗ[ZMod 3] sporadicG2PosSubspace := LinearEquiv.ofBijective φ hφ_bij
  have hdim : Module.finrank (ZMod 3) sporadicG2PosSubspace = 3 := by
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hnd : IsNonDegenerateSubspace (traceLinearForm 2) sporadicG2PosSubspace := by
    rw [isNonDegenerateSubspace_iff (traceLinearForm_symm 2).isRefl]
    intro x hx hortho
    obtain ⟨c, hc⟩ := hφ_bij.2 ⟨x, hx⟩
    have hx_eq : x = (φ c : sporadicG2PosSubspace) := (congrArg Subtype.val hc).symm
    let G2 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
      ![![1, 0, 1], ![0, 1, 2], ![1, 2, 0]]
    let G2inv : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
      ![![2, 2, 2], ![2, 2, 1], ![2, 1, 1]]
    have hmul : G2inv * G2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
    have hG2_entry (i j : Fin 3) :
        traceLinearForm 2 (traceEquiv4.symm (b i)) (traceEquiv4.symm (b j)) = G2 i j := by
      rw [traceLinearForm4_transport, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        dotProductBilin_apply_apply]
      change (traceMat4.mulVec (b i)) ⬝ᵥ b j = G2 i j
      fin_cases i <;> fin_cases j <;> decide
    have hGc : G2.mulVec c = 0 := by
      ext i
      have h0 : traceLinearForm 2 (traceEquiv4.symm (b i))
          ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) = 0 :=
        (traceLinearForm_symm 2).eq _ _ ▸ hx_eq ▸ hortho (traceEquiv4.symm (b i)) (hb_mem i)
      have hval : ((φ c : sporadicG2PosSubspace) : GaloisField 3 4) =
          ∑ j : Fin 3, c j • traceEquiv4.symm (b j) := by
        simp [φ]
      rw [hval, map_sum] at h0
      simp only [map_smul, smul_eq_mul, hG2_entry] at h0
      change (G2.mulVec c) i = 0
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)).mulVec c := (Matrix.one_mulVec c).symm
        _ = (G2inv * G2).mulVec c := by rw [hmul]
        _ = G2inv.mulVec (G2.mulVec c) := (Matrix.mulVec_mulVec c G2inv G2).symm
        _ = 0 := by rw [hGc, Matrix.mulVec_zero]
    rw [hx_eq, hc0, map_zero]; rfl
  exact ⟨hdim, hnd⟩

private def g2EvalVec4 (u : Fin 4 → ZMod 3) : ZMod 3 :=
  let v : Vec4 := ⟨u 0, u 1, u 2, u 3⟩
  let u3 := v.frob
  let u4 := u3.mul v
  let u9 := u3.frob
  let u18 := u9.mul u9
  let u22 := u18.mul u4
  let w10 : Vec4 := ⟨1, 0, 2, 1⟩
  let t := (w10.mul u22).add u4
  t.c0 + 2 * t.c1 + t.c2 + 2 * t.c3

private lemma g2EvalVec4_eq_sporadicG2 (u : Fin 4 → ZMod 3) :
    sporadicG2 (equivGF34 ((coordEquiv 2).symm u)) = g2EvalVec4 u := by
  let v : Vec4 := ⟨u 0, u 1, u 2, u 3⟩
  have hv : v.toFun = u := by
    ext i; fin_cases i <;> rfl
  set z := (coordEquiv 2).symm u
  have hrt : AdjoinRoot.root (trinom3 2) =
      (coordEquiv 2).symm (⟨0, 1, 0, 0⟩ : Vec4).toFun := by
    have hvec : (Pi.single (1 : Fin 4) (1 : ZMod 3)) = (⟨0, 1, 0, 0⟩ : Vec4).toFun := by
      ext i; fin_cases i <;> decide
    rw [← hvec, ← coordEquiv_root 2, LinearEquiv.symm_apply_apply]
  have hrt10 : AdjoinRoot.root (trinom3 2) ^ 10 =
      (coordEquiv 2).symm (⟨1, 0, 2, 1⟩ : Vec4).toFun := by
    have h10 : bitsVal [false, true, false, true] = 10 := by decide
    have hp : Vec4.powBits ⟨0, 1, 0, 0⟩ [false, true, false, true] = ⟨1, 0, 2, 1⟩ := by decide
    have hc := coordEquiv4_powBits [false, true, false, true] ⟨0, 1, 0, 0⟩
    rw [h10, hp, ← hrt] at hc
    rw [← hc, LinearEquiv.symm_apply_apply]
  have hmul_to (a b : Vec4) :
      (coordEquiv 2).symm a.toFun * (coordEquiv 2).symm b.toFun =
        (coordEquiv 2).symm (a.mul b).toFun := by
    rw [coordEquiv_symm_mul 2, ← mulVec4_eq_polyMulVec, ← Vec4.mul_toFun]
  have hfrob_to (a : Vec4) :
      (coordEquiv 2).symm a.toFun ^ 3 = (coordEquiv 2).symm a.frob.toFun := by
    have h1 := coordEquiv_frobStep a.toFun
    rw [← Vec4.frob_toFun] at h1
    rw [← h1, LinearEquiv.symm_apply_apply]
  have hz_v : z = (coordEquiv 2).symm v.toFun := by rw [hv]
  have hz3 : z ^ 3 = (coordEquiv 2).symm v.frob.toFun := by rw [hz_v, hfrob_to]
  have hz4 : z ^ 4 = (coordEquiv 2).symm (v.frob.mul v).toFun := by
    rw [show z ^ 4 = z ^ 3 * z by ring, hz3, hz_v, hmul_to]
  have hz9 : z ^ 9 = (coordEquiv 2).symm v.frob.frob.toFun := by
    rw [show z ^ 9 = (z ^ 3) ^ 3 by ring, hz3, hfrob_to]
  have hz18 : z ^ 18 = (coordEquiv 2).symm (v.frob.frob.mul v.frob.frob).toFun := by
    rw [show z ^ 18 = z ^ 9 * z ^ 9 by ring, hz9, hmul_to]
  have hz22 : z ^ 22 =
      (coordEquiv 2).symm ((v.frob.frob.mul v.frob.frob).mul (v.frob.mul v)).toFun := by
    rw [show z ^ 22 = z ^ 18 * z ^ 4 by ring, hz18, hz4, hmul_to]
  have hadd_to (a b : Vec4) :
      (coordEquiv 2).symm a.toFun + (coordEquiv 2).symm b.toFun =
        (coordEquiv 2).symm (a.add b).toFun := by
    rw [← map_add]
    congr 1
    ext i; fin_cases i <;> rfl
  let u3 := v.frob
  let u4 := u3.mul v
  let u9 := u3.frob
  let u18 := u9.mul u9
  let u22 := u18.mul u4
  let w10 : Vec4 := ⟨1, 0, 2, 1⟩
  let t := (w10.mul u22).add u4
  have harg : sporadicPrim4 ^ 10 * (equivGF34 z) ^ 22 + (equivGF34 z) ^ 4 =
      equivGF34 ((coordEquiv 2).symm t.toFun) := by
    rw [sporadicPrim4_def, ← map_pow equivGF34, ← map_pow equivGF34, ← map_pow equivGF34,
      ← map_mul equivGF34, ← map_add equivGF34]
    congr 1
    rw [hrt10, hz22, hmul_to, hz4, hadd_to]
  rw [sporadicG2_def, harg, Algebra.trace_eq_of_algEquiv equivGF34, trace_adjoin4_dot t.toFun]
  dsimp only [g2EvalVec4]
  rw [dotProduct, Fin.sum_univ_four]
  obtain ⟨ht0, ht1, ht2, ht3⟩ := Vec4.toFun_coords t
  obtain ⟨htv0, htv1, htv2, htv3⟩ := traceVec4_coords
  rw [ht0, ht1, ht2, ht3, htv0, htv1, htv2, htv3]
  ring

private def g2DualList : List (ZMod 3) :=
  [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 2, 2, 1, 0, 0, 0, 2, 2, 2, 1, 0,
   2, 1, 0, 2, 1, 0, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 2, 2, 1, 0, 2, 2, 2, 1, 0, 0,
   2, 0, 1, 1, 2, 0, 2, 0, 1, 2, 0, 1, 1, 0, 0, 2, 2, 2, 0, 1, 1, 1, 2, 1, 0, 0, 2]

private def g2DualVec (v : Fin 4 → ZMod 3) : ZMod 3 :=
  g2DualList.getD (vecToNat v) 0

private def g2SignAtIdx (idx : ℕ) : Bool :=
  let v0 := idx / 27
  let v1 := (idx / 9) % 3
  let v2 := (idx / 3) % 3
  let v3 := idx % 3
  (v0 + v1 + v2 + v3) % 3 == 0

private def checkG2Rows : ℕ → List (ZMod 3) → List (List ℤ) → Bool
  | _, [], tbl => tbl.isEmpty
  | _, _ :: _, [] => false
  | idx, d :: ds, x :: xs =>
      if decodeKSWEntry3 4 x == some (g2SignAtIdx idx, d) then
        checkG2Rows (idx + 1) ds xs
      else false

private lemma g2_table_verified :
    checkG2Rows 0 g2DualList (fastPAryWalshTable 3 4 g2EvalVec4) = true := by
  decide

private lemma g2_dual_not_bent_entry :
    (fastPAryWalshTable 3 4 g2DualVec).getD 4 [] = [30, 24, 27] := by
  decide

private lemma checkG2Rows_sound :
    ∀ (idx : ℕ) (ds : List (ZMod 3)) (tbl : List (List ℤ)),
      checkG2Rows idx ds tbl = true →
      ∀ j < ds.length,
        decodeKSWEntry3 4 (tbl.getD j []) = some (g2SignAtIdx (idx + j), ds.getD j 0)
  | _, [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _ :: _, [], h, _, _ => by simp [checkG2Rows] at h
  | idx, d :: ds, x :: xs, h, 0, _ => by
    simp only [checkG2Rows] at h
    split_ifs at h with hx
    simpa using beq_iff_eq.mp hx
  | idx, d :: ds, x :: xs, h, j + 1, hj => by
    simp only [checkG2Rows] at h
    split_ifs at h with hx
    have ih := checkG2Rows_sound (idx + 1) ds xs h j (Nat.lt_of_succ_lt_succ hj)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih

private lemma g2_spectrum_decode (v : Fin 4 → ZMod 3) :
    decodeKSWEntry3 4 ((fastPAryWalshTable 3 4 g2EvalVec4).getD (vecToNat v) []) =
      some (decide (v 0 + v 1 + v 2 + v 3 = 0), g2DualVec v) := by
  have hlen : g2DualList.length = 81 := by decide
  have hlt : vecToNat v < g2DualList.length := by
    rw [hlen]
    exact vecToNat_lt v
  have hs := checkG2Rows_sound 0 g2DualList (fastPAryWalshTable 3 4 g2EvalVec4)
    g2_table_verified (vecToNat v) hlt
  simp only [Nat.zero_add] at hs
  have hsgn : g2SignAtIdx (vecToNat v) = decide (v 0 + v 1 + v 2 + v 3 = 0) := by
    have h0 := ZMod.val_lt (v 0); have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2); have h3 := ZMod.val_lt (v 3)
    have hidx : vecToNat v =
        (v 0).val * 27 + (v 1).val * 9 + (v 2).val * 3 + (v 3).val := vecToNat_three_four v
    rw [hidx]
    dsimp only [g2SignAtIdx]
    have hv0 :
        ((v 0).val * 27 + (v 1).val * 9 + (v 2).val * 3 + (v 3).val) / 27 = (v 0).val := by
      omega
    have hv1 : (((v 0).val * 27 + (v 1).val * 9 + (v 2).val * 3 + (v 3).val) / 9) % 3 =
        (v 1).val := by omega
    have hv2 : (((v 0).val * 27 + (v 1).val * 9 + (v 2).val * 3 + (v 3).val) / 3) % 3 =
        (v 2).val := by omega
    have hv3 :
        ((v 0).val * 27 + (v 1).val * 9 + (v 2).val * 3 + (v 3).val) % 3 = (v 3).val := by
      omega
    rw [hv0, hv1, hv2, hv3]
    have hZ : ∀ a b : ZMod 3, (decide (a = b)) = (a.val == b.val) := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    have hE : ((v 0 + v 1 + v 2 + v 3 : ZMod 3).val == 0) =
        (((v 0).val + (v 1).val + (v 2).val + (v 3).val) % 3 == 0) := by
      have ha : v 0 + v 1 + v 2 + v 3 =
          (((v 0).val + (v 1).val + (v 2).val + (v 3).val : ℕ) : ZMod 3) := by
        simp
      rw [ha, ZMod.val_natCast]
    rw [hZ _ 0, ZMod.val_zero, hE]
  rw [← hsgn]
  exact hs

private def g2CodeSet : List (Fin 4 → ZMod 3) :=
  [![0, 0, 1, 2], ![0, 0, 2, 1], ![0, 1, 0, 2], ![0, 1, 1, 1], ![0, 1, 2, 0],
   ![0, 2, 0, 1], ![0, 2, 1, 0], ![0, 2, 2, 2], ![1, 0, 0, 2], ![1, 1, 1, 0],
   ![1, 2, 2, 1], ![2, 0, 0, 1], ![2, 1, 1, 2], ![2, 2, 2, 0]]

private def g2WeightAtIdx (idx : ℕ) : ℕ :=
  let b : Fin 4 → ZMod 3 :=
    ![((idx / 27 : ℕ) : ZMod 3), (((idx / 9) % 3 : ℕ) : ZMod 3),
      (((idx / 3) % 3 : ℕ) : ZMod 3), ((idx % 3 : ℕ) : ZMod 3)]
  g2CodeSet.countP (fun v ↦ b ⬝ᵥ v != 0)

private lemma g2CodeSet_check :
    ((Finset.univ : Finset (Fin 4 → ZMod 3)).filter fun v ↦
        v ≠ 0 ∧ v 0 + v 1 + v 2 + v 3 = 0 ∧ g2DualVec v = 0).card = 14 ∧
      g2CodeSet.Nodup ∧
      (∀ v ∈ g2CodeSet, v ≠ 0 ∧ v 0 + v 1 + v 2 + v 3 = 0 ∧ g2DualVec v = 0) := by
  decide

private lemma g2_weight_tally :
    (List.range 81).countP (fun idx ↦ g2WeightAtIdx idx == 0) = 3 ∧
      (List.range 81).countP (fun idx ↦ g2WeightAtIdx idx == 6) = 12 ∧
      (List.range 81).countP (fun idx ↦ g2WeightAtIdx idx == 10) = 54 ∧
      (List.range 81).countP (fun idx ↦ g2WeightAtIdx idx == 12) = 12 ∧
      (List.range 81).all (fun idx ↦
        let w := g2WeightAtIdx idx
        w == 0 || w == 6 || w == 10 || w == 12) = true := by
  decide

private lemma g2_sv_eq_codeSet (v : Fin 4 → ZMod 3) :
    (v ≠ 0 ∧ v 0 + v 1 + v 2 + v 3 = 0 ∧ g2DualVec v = 0) ↔ v ∈ g2CodeSet := by
  obtain ⟨hcard, hnodup, hmem⟩ := g2CodeSet_check
  let S : Finset (Fin 4 → ZMod 3) :=
    Finset.univ.filter fun u ↦ u ≠ 0 ∧ u 0 + u 1 + u 2 + u 3 = 0 ∧ g2DualVec u = 0
  have hsub : g2CodeSet.toFinset ⊆ S := by
    intro u hu
    rw [List.mem_toFinset] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem u hu⟩
  have hcard_eq : g2CodeSet.toFinset.card = S.card := by
    rw [List.toFinset_card_of_nodup hnodup, hcard]
    rfl
  have heq : g2CodeSet.toFinset = S := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  simpa [S, List.mem_toFinset] using (Finset.ext_iff.mp heq v).symm

end Example9Helpers

section Example9Theorems

/-- Origin vanishing and evenness of `sporadicG2`: $g_2(0) = 0$ and $g_2(x) = g_2(-x)$. -/
theorem sporadicG2_zero_and_even :
    sporadicG2 0 = 0 ∧ ∀ x : GaloisField 3 4, sporadicG2 x = sporadicG2 (-x) := by
  refine ⟨by simp [sporadicG2_def], fun x ↦ ?_⟩
  have h22 : (-x) ^ 22 = x ^ 22 := by
    rw [show (22 : ℕ) = 2 * 11 by norm_num, pow_mul, pow_mul, neg_sq]
  have h4 : (-x) ^ 4 = x ^ 4 := by
    rw [show (-x) ^ 4 = ((-x) ^ 2) ^ 2 by ring, neg_sq, show (x ^ 2) ^ 2 = x ^ 4 by ring]
  simp only [sporadicG2_def, h22, h4]

/-- **Example 9 (`sporadicG2` spectral properties)**: $g_2$ is non-weakly regular bent of type
$(+)$, its KSW dual $g_2^*$ is **not** bent (so $g_2$ is not dual-bent), and
$B_+(g_2) = \text{`sporadicG2PosSubspace`}$ is a $3$-dimensional non-degenerate subspace of
$\mathbb{F}_{3^4}$. -/
theorem sporadicG2_bent_and_not_dualBent :
    IsPAryBent (traceLinearForm 2) sporadicG2 ∧
      IsNonWeaklyRegularBent (traceLinearForm 2) sporadicG2 ∧
      IsBentTypePlus (traceLinearForm 2) sporadicG2 ∧
      ¬ IsPAryBent (traceLinearForm 2) (paryBentDual (traceLinearForm 2) sporadicG2) ∧
      ¬ IsPAryDualBent (traceLinearForm 2) sporadicG2 ∧
      (sporadicG2PosSubspace : Set (GaloisField 3 4)) =
        paryBentPosSet (traceLinearForm 2) sporadicG2 ∧
      Module.finrank (ZMod 3) sporadicG2PosSubspace = 3 ∧
      IsNonDegenerateSubspace (traceLinearForm 2) sporadicG2PosSubspace := by
  have hg2_eq : ∀ u : Fin 4 → ZMod 3,
      sporadicG2 (equivGF34 ((coordEquiv 2).symm u)) = g2EvalVec4 u := g2EvalVec4_eq_sporadicG2
  have hfinG : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 := finrank_gf34
  have hg2_ksw (α : GaloisField 3 4) :
      let v := traceMulEquiv4 (traceEquiv4 α)
      paryWalshTransform (traceLinearForm 2) sporadicG2 α =
        (if decide (v 0 + v 1 + v 2 + v 3 = 0) then 1 else -1) *
          kswBaseFactor 3 (Module.finrank (ZMod 3) (GaloisField 3 (2 + 2))) *
          Complex.ofReal
            ((3 : ℝ) ^ ((Module.finrank (ZMod 3) (GaloisField 3 (2 + 2)) : ℝ) / 2)) *
          pRootOfUnityZMod 3 (g2DualVec v) := by
    let v := traceMulEquiv4 (traceEquiv4 α)
    have hpoly := polyDecode_three_eq_of_decodeKSWEntry3 (g2_spectrum_decode v)
    rw [← walsh_trace4_eq_polyDecode g2EvalVec4 sporadicG2 hg2_eq α] at hpoly
    have hfinG' : Module.finrank (ZMod 3) (GaloisField 3 (2 + 2)) = 4 := finrank_gf34
    simpa [hfinG'] using hpoly
  have hbent : IsPAryBent (traceLinearForm 2) sporadicG2 := fun α ↦ by
    rw [hg2_ksw α, norm_mul, norm_mul, norm_mul, norm_pRootOfUnityZMod, mul_one,
      norm_kswBaseFactor _ _, mul_one]
    have hsgn : ‖if decide (traceMulEquiv4 (traceEquiv4 α) 0 + traceMulEquiv4 (traceEquiv4 α) 1 +
          traceMulEquiv4 (traceEquiv4 α) 2 + traceMulEquiv4 (traceEquiv4 α) 3 = 0)
        then (1 : ℂ) else -1‖ = 1 := by
      split_ifs <;> simp
    rw [hsgn, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    norm_cast
  have hsd (α : GaloisField 3 4) :
      paryBentSign (traceLinearForm 2) sporadicG2 α =
        decide (traceMulEquiv4 (traceEquiv4 α) 0 + traceMulEquiv4 (traceEquiv4 α) 1 +
          traceMulEquiv4 (traceEquiv4 α) 2 + traceMulEquiv4 (traceEquiv4 α) 3 = 0) ∧
      paryBentDual (traceLinearForm 2) sporadicG2 α =
        g2DualVec (traceMulEquiv4 (traceEquiv4 α)) :=
    eq_paryBentSign_and_paryBentDual_of_eq (by decide) (hg2_ksw α)
  have hW_eq : (sporadicG2PosSubspace : Set (GaloisField 3 4)) =
      paryBentPosSet (traceLinearForm 2) sporadicG2 := by
    ext α
    rw [SetLike.mem_coe, mem_sporadicG2PosSubspace_iff, mem_paryBentPosSet_iff, (hsd α).1,
      g2_subspace_equiv_v]
    simp
  have h0_mem : (0 : GaloisField 3 4) ∈ paryBentPosSet (traceLinearForm 2) sporadicG2 :=
    hW_eq ▸ sporadicG2PosSubspace.zero_mem
  have hplus : IsBentTypePlus (traceLinearForm 2) sporadicG2 :=
    ⟨hbent, mem_paryBentPosSet_iff.mp h0_mem⟩
  have hα_neg : traceEquiv4.symm (traceMulEquiv4.symm ![0, 0, 0, 1]) ∈
      paryBentNegSet (traceLinearForm 2) sporadicG2 := by
    rw [mem_paryBentNegSet_iff, (hsd _).1, traceEquiv4.apply_symm_apply,
      traceMulEquiv4.apply_symm_apply]
    decide
  have hnwr : IsNonWeaklyRegularBent (traceLinearForm 2) sporadicG2 :=
    isNonWeaklyRegularBent_iff_nonempty_pos_neg.mpr ⟨hbent, ⟨0, h0_mem⟩, ⟨_, hα_neg⟩⟩
  have hdual_eq : ∀ v : Fin 4 → ZMod 3,
      paryBentDual (traceLinearForm 2) sporadicG2
        (equivGF34 ((coordEquiv 2).symm (traceMulEquiv4.symm v))) = g2DualVec v := fun v ↦ by
    rw [(hsd _).2, ← traceEquiv4_symm_apply, traceEquiv4.apply_symm_apply,
      traceMulEquiv4.apply_symm_apply]
  have hnot_dual_bent :
      ¬ IsPAryBent (traceLinearForm 2) (paryBentDual (traceLinearForm 2) sporadicG2) := by
    intro hdb
    let α₀ : GaloisField 3 4 := traceEquiv4.symm ![0, 0, 1, 1]
    have hnorm := hdb α₀
    have hw := walsh_trace4_eq_polyDecode_dual g2DualVec _ hdual_eq α₀
    have hv4 : vecToNat (traceEquiv4 α₀) = 4 := by
      simp only [α₀, traceEquiv4.apply_symm_apply, vecToNat_three_four]; decide
    rw [hv4, g2_dual_not_bent_entry] at hw
    have hnot := decodeKSWEntry3_eq_none_not_bent (n := 4) (v := [30, 24, 27]) rfl (by decide)
    rw [hw, hfinG] at hnorm
    exact hnot hnorm
  have hnot_db : ¬ IsPAryDualBent (traceLinearForm 2) sporadicG2 :=
    fun h ↦ hnot_dual_bent h.2
  obtain ⟨hdim, hnd⟩ := sporadicG2PosSubspace_finrank_and_nondegenerate
  exact ⟨hbent, hnwr, hplus, hnot_dual_bent, hnot_db, hW_eq, hdim, hnd⟩

/-- **Example 9 (`sporadicG2` linear code parameters)**: $\mathcal{C}_{C_0(g_2)}$ is a
$[14, 3, 6]_3$ three-weight ternary linear code with weight enumerator
$1 + 4y^6 + 18y^{10} + 4y^{12}$. -/
theorem sporadicG2_code_parameters :
    let B := traceLinearForm 2
    let S := bentPosPreimage B sporadicG2 0
    let C := genericEvalCode B S
    Fintype.card (nonzeroSubset S) = 14 ∧
      Module.finrank (ZMod 3) C = 3 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 6 ∧
      IsTWeightCode C 3 ∧
      (∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 6 then 4 else if w = 10 then 18
        else if w = 12 then 4 else 0) := by
  classical
  obtain ⟨_, _, _, _, _, hW_eq, hdimW, _⟩ := sporadicG2_bent_and_not_dualBent
  let B := traceLinearForm 2
  let S := bentPosPreimage B sporadicG2 0
  let C := genericEvalCode B S
  have hS_iff (x : GaloisField 3 4) :
      x ∈ S ↔ let v := traceMulEquiv4 (traceEquiv4 x); v 0 + v 1 + v 2 + v 3 = 0 ∧
        g2DualVec v = 0 := by
    have hp := mem_bentPosPreimage_iff (B := B) (f := sporadicG2) (i := 0) (α := x)
    have hs1 : x ∈ paryBentPosSet B sporadicG2 ↔
        traceMulEquiv4 (traceEquiv4 x) 0 + traceMulEquiv4 (traceEquiv4 x) 1 +
          traceMulEquiv4 (traceEquiv4 x) 2 + traceMulEquiv4 (traceEquiv4 x) 3 = 0 := by
      rw [← hW_eq, SetLike.mem_coe, mem_sporadicG2PosSubspace_iff, g2_subspace_equiv_v]
    have hg2_dual (u : GaloisField 3 4) :
        paryBentDual B sporadicG2 u = g2DualVec (traceMulEquiv4 (traceEquiv4 u)) := by
      have hpoly := polyDecode_three_eq_of_decodeKSWEntry3
        (g2_spectrum_decode (traceMulEquiv4 (traceEquiv4 u)))
      rw [← walsh_trace4_eq_polyDecode g2EvalVec4 sporadicG2 g2EvalVec4_eq_sporadicG2 u] at hpoly
      have hfin : Module.finrank (ZMod 3) (GaloisField 3 (2 + 2)) = 4 := finrank_gf34
      have hpoly' : paryWalshTransform B sporadicG2 u =
          (if decide (traceMulEquiv4 (traceEquiv4 u) 0 + traceMulEquiv4 (traceEquiv4 u) 1 +
              traceMulEquiv4 (traceEquiv4 u) 2 + traceMulEquiv4 (traceEquiv4 u) 3 = 0)
            then 1 else -1) *
            kswBaseFactor 3 (Module.finrank (ZMod 3) (GaloisField 3 (2 + 2))) *
            Complex.ofReal
              ((3 : ℝ) ^ ((Module.finrank (ZMod 3) (GaloisField 3 (2 + 2)) : ℝ) / 2)) *
            pRootOfUnityZMod 3 (g2DualVec (traceMulEquiv4 (traceEquiv4 u))) := by
        simpa [hfin] using hpoly
      exact (eq_paryBentSign_and_paryBentDual_of_eq (by decide) hpoly').2
    rw [hp, hs1, hg2_dual x]
  let eV : GaloisField 3 4 ≃ₗ[ZMod 3] (Fin 4 → ZMod 3) := traceEquiv4.trans traceMulEquiv4
  have hB_eV (u x : GaloisField 3 4) :
      B u x = traceEquiv4 u ⬝ᵥ eV x := by
    change traceLinearForm 2 u x = traceEquiv4 u ⬝ᵥ traceMulEquiv4 (traceEquiv4 x)
    rw [traceLinearForm4_transport, dotProductBilin_apply_apply]
    change (traceMat4.mulVec (traceEquiv4 u)) ⬝ᵥ traceEquiv4 x =
      traceEquiv4 u ⬝ᵥ traceMat4.mulVec (traceEquiv4 x)
    rw [← Matrix.vecMul_transpose, traceMat4_transpose, Matrix.dotProduct_mulVec]
  let eNz : nonzeroSubset S ≃ {v : Fin 4 → ZMod 3 // v ∈ g2CodeSet} :=
    { toFun := fun x ↦ ⟨eV x.1, (g2_sv_eq_codeSet (eV x.1)).mp
        ⟨fun h0 ↦ x.2.2 (eV.injective (h0.trans (map_zero eV).symm)),
          (hS_iff x.1).mp x.2.1⟩⟩
      invFun := fun v ↦ ⟨eV.symm v.1, (hS_iff (eV.symm v.1)).mpr (by
        have hv := (g2_sv_eq_codeSet v.1).mpr v.2
        simpa [eV] using hv.2),
        fun h0 ↦ ((g2_sv_eq_codeSet v.1).mpr v.2).1
          (by have h := congrArg eV h0; rwa [eV.apply_symm_apply, map_zero] at h)⟩
      left_inv := fun x ↦ Subtype.ext (eV.symm_apply_apply x.1)
      right_inv := fun v ↦ Subtype.ext (eV.apply_symm_apply v.1) }
  have hlen : Fintype.card (nonzeroSubset S) = 14 := by
    rw [Fintype.card_congr eNz,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm),
      Fintype.card_coe, List.toFinset_card_of_nodup g2CodeSet_check.2.1]
    decide
  have hSW : S ⊆ (sporadicG2PosSubspace : Set (GaloisField 3 4)) := fun x hx ↦
    hW_eq ▸ hx.1
  have hr1 : 1 ≤ Module.finrank (ZMod 3) sporadicG2PosSubspace := by rw [hdimW]; decide
  have hgt : Fintype.card (ZMod 3) ^ (Module.finrank (ZMod 3) sporadicG2PosSubspace - 1) <
      Fintype.card (nonzeroSubset S) := by
    rw [ZMod.card, hdimW, hlen]; decide
  have hker : LinearMap.ker (genericEvalMap B S) = B.orthogonal sporadicG2PosSubspace :=
    ker_genericEvalMap_eq_orthogonal_of_subset hSW hr1 (traceLinearForm_symm 2).isRefl hgt
  have hdimC : Module.finrank (ZMod 3) C = 3 :=
    (finrank_genericEvalCode_eq_of_subset hSW hr1 (traceLinearForm_symm 2).isRefl
      (traceLinearForm_nondegenerate 2) hgt).trans hdimW
  have hker_card : Fintype.card (LinearMap.ker (genericEvalMap B S)) = 3 := by
    rw [hker, card_eq_pow_finrank (p := 3),
      LinearMap.BilinForm.finrank_orthogonal (traceLinearForm_nondegenerate 2),
      finrank_gf34, hdimW]
    norm_num
  have hnorm_eq (u : GaloisField 3 4) :
      hammingNorm (genericEvalMap B S u) =
        g2CodeSet.countP (fun v ↦ traceEquiv4 u ⬝ᵥ v != 0) := by
    change (Finset.univ.filter fun x : nonzeroSubset S ↦ genericEvalMap B S u x ≠ 0).card = _
    have hbij :
        (Finset.univ.filter fun x : nonzeroSubset S ↦ genericEvalMap B S u x ≠ 0).card =
          (g2CodeSet.filter fun v ↦ traceEquiv4 u ⬝ᵥ v != 0).toFinset.card := by
      refine Finset.card_bij (fun x _ ↦ eV x.1) (fun x hx ↦ ?_)
        (fun x _ y _ h ↦ Subtype.ext (eV.injective h)) (fun v hv ↦ ?_)
      · have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        rw [genericEvalMap_apply] at hx'
        rw [List.mem_toFinset, List.mem_filter, bne_iff_ne]
        refine ⟨(g2_sv_eq_codeSet (eV x.1)).mp
          ⟨fun h0 ↦ x.2.2 (eV.injective (h0.trans (map_zero eV).symm)),
            (hS_iff x.1).mp x.2.1⟩, ?_⟩
        rwa [← hB_eV u x.1]
      · rw [List.mem_toFinset, List.mem_filter, bne_iff_ne] at hv
        have hv' := (g2_sv_eq_codeSet v).mpr hv.1
        have hmemS : eV.symm v ∈ S := (hS_iff (eV.symm v)).mpr (by simpa [eV] using hv'.2)
        have hne0 : eV.symm v ≠ 0 := fun h0 ↦ hv'.1
          (by have h := congrArg eV h0; rwa [eV.apply_symm_apply, map_zero] at h)
        refine ⟨⟨eV.symm v, hmemS, hne0⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩), eV.apply_symm_apply v⟩
        rw [genericEvalMap_apply, hB_eV, eV.apply_symm_apply]
        exact hv.2
    rw [hbij, List.toFinset_card_of_nodup (g2CodeSet_check.2.1.filter _),
      ← List.countP_eq_length_filter]
  have hwt_idx (u : GaloisField 3 4) :
      hammingNorm (genericEvalMap B S u) = g2WeightAtIdx (vecToNat (traceEquiv4 u)) := by
    rw [hnorm_eq u]
    dsimp only [g2WeightAtIdx]
    have h0 := ZMod.val_lt (traceEquiv4 u 0); have h1 := ZMod.val_lt (traceEquiv4 u 1)
    have h2 := ZMod.val_lt (traceEquiv4 u 2); have h3 := ZMod.val_lt (traceEquiv4 u 3)
    have hidx := vecToNat_three_four (traceEquiv4 u)
    have hb :
        (![((vecToNat (traceEquiv4 u) / 27 : ℕ) : ZMod 3),
          (((vecToNat (traceEquiv4 u) / 9) % 3 : ℕ) : ZMod 3),
          (((vecToNat (traceEquiv4 u) / 3) % 3 : ℕ) : ZMod 3),
          ((vecToNat (traceEquiv4 u) % 3 : ℕ) : ZMod 3)] : Fin 4 → ZMod 3) = traceEquiv4 u := by
      rw [hidx]
      have hv0 : ((traceEquiv4 u 0).val * 27 + (traceEquiv4 u 1).val * 9 +
          (traceEquiv4 u 2).val * 3 + (traceEquiv4 u 3).val) / 27 = (traceEquiv4 u 0).val := by
        omega
      have hv1 : (((traceEquiv4 u 0).val * 27 + (traceEquiv4 u 1).val * 9 +
          (traceEquiv4 u 2).val * 3 + (traceEquiv4 u 3).val) / 9) % 3 = (traceEquiv4 u 1).val := by
        omega
      have hv2 : (((traceEquiv4 u 0).val * 27 + (traceEquiv4 u 1).val * 9 +
          (traceEquiv4 u 2).val * 3 + (traceEquiv4 u 3).val) / 3) % 3 = (traceEquiv4 u 2).val := by
        omega
      have hv3 : ((traceEquiv4 u 0).val * 27 + (traceEquiv4 u 1).val * 9 +
          (traceEquiv4 u 2).val * 3 + (traceEquiv4 u 3).val) % 3 = (traceEquiv4 u 3).val := by
        omega
      ext i
      fin_cases i <;> simp [hv0, hv1, hv2, hv3]
    rw [hb]
  have hw_dist (w : ℕ) :
      Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 6 then 4 else if w = 10 then 18
        else if w = 12 then 4 else 0 := by
    rw [weightDistribution_genericEvalCode_eq_div B S w, hker_card]
    have hcard_u :
        Fintype.card {u : GaloisField 3 4 // hammingNorm (genericEvalMap B S u) = w} =
          (List.range 81).countP (fun idx ↦ g2WeightAtIdx idx == w) := by
      have heq_sub :
          Fintype.card {u : GaloisField 3 4 // hammingNorm (genericEvalMap B S u) = w} =
            ((Finset.range 81).filter fun idx ↦ g2WeightAtIdx idx = w).card := by
        rw [Fintype.card_subtype]
        refine Finset.card_bij (fun u _ ↦ vecToNat (traceEquiv4 u)) ?_ ?_ ?_
        · intro u hu
          have hv := (Finset.mem_filter.mp hu).2
          rw [hwt_idx u] at hv
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (vecToNat_lt _), hv⟩
        · intro u _ v _ h
          exact traceEquiv4.injective (vecToNat_three_four_injective h)
        · intro idx hidx
          obtain ⟨hlt, hw⟩ := Finset.mem_filter.mp hidx
          rw [Finset.mem_range] at hlt
          let v : Fin 4 → ZMod 3 :=
            ![((idx / 27 : ℕ) : ZMod 3), (((idx / 9) % 3 : ℕ) : ZMod 3),
              (((idx / 3) % 3 : ℕ) : ZMod 3), ((idx % 3 : ℕ) : ZMod 3)]
          have hv_nat : vecToNat v = idx := by
            rw [vecToNat_three_four]
            have hz : ∀ a : ℕ, a < 3 → ((a : ZMod 3).val) = a := fun a ha ↦
              ZMod.val_natCast_of_lt ha
            simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [hz _ (by omega), hz _ (by omega), hz _ (by omega), hz _ (by omega)]
            omega
          refine ⟨traceEquiv4.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [hwt_idx, traceEquiv4.apply_symm_apply, hv_nat]; exact hw
          · rw [traceEquiv4.apply_symm_apply, hv_nat]
      rw [heq_sub, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
        (List.nodup_range.filter _)]
      congr 1
      ext idx
      simp [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    rw [hcard_u]
    obtain ⟨hc0, hc6, hc10, hc12, hall⟩ := g2_weight_tally
    by_cases hw0 : w = 0
    · subst hw0; rw [hc0]; decide
    · by_cases hw6 : w = 6
      · subst hw6; simp only [hw0, ↓reduceIte, hc6]
      · by_cases hw10 : w = 10
        · subst hw10; simp only [hw0, hw6, ↓reduceIte, hc10]
        · by_cases hw12 : w = 12
          · subst hw12; simp only [hw0, hw6, hw10, ↓reduceIte, hc12]
          · simp only [hw0, hw6, hw10, hw12, ↓reduceIte]
            have h0c : (List.range 81).countP (fun idx ↦ g2WeightAtIdx idx == w) = 0 := by
              rw [List.countP_eq_zero]
              intro idx hidx
              have hi := List.all_eq_true.mp hall idx hidx
              simp only [Bool.or_eq_true, beq_iff_eq] at hi
              rcases hi with ((h | h) | h) | h <;> rw [h] <;>
                simp [Ne.symm hw0, Ne.symm hw6, Ne.symm hw10, Ne.symm hw12]
            rw [h0c, Nat.zero_div]
  obtain ⟨htwt, hmindist⟩ := isTWeightCode_three_and_minDist_of_weightDistribution C
    (w₁ := 6) (w₂ := 10) (w₃ := 12) (by decide) (by decide) (by decide)
    (by rw [hw_dist 6]; decide) (by rw [hw_dist 10]; decide) (by rw [hw_dist 12]; decide)
    (fun w hw0 h6 h10 h12 ↦ by rw [hw_dist w]; simp [hw0, h6, h10, h12])
  exact ⟨hlen, hdimC, hmindist, htwt, hw_dist⟩

end Example9Theorems

end Papers.arxiv_2201_07113
