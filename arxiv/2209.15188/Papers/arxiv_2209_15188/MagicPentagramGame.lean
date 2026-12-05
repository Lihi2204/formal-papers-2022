module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haesol Han, Jeonghyeon Shin, Minjin Choi,
   Byung Chan Kim, Soojoon Lee, "Quantum advantage through the magic pentagram problem",
   arXiv:2209.15188, https://arxiv.org/abs/2209.15188, DOI:
   https://doi.org/10.1007/s11128-022-03684-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Magic Pentagram Game and Classical Bounds

Formalization of Sections 1.1 and 2 (and Appendix A) of
Haesol Han, Jeonghyeon Shin, Minjin Choi, Byung Chan Kim, and Soojoon Lee,
"Quantum advantage through the magic pentagram problem" (`arXiv:2209.15188`).

## Scope and main results

We represent signs `{+1, -1}` via `Bool` (`false ↦ +1`, `true ↦ -1`) using
`Cslib.BitString.signVal`, so multiplication of signs corresponds to Boolean XOR (`^^`).
Hyperedges of the pentagram are indexed by `Fin 5` (`0, 1, 2, 3, 4` corresponding to 3-bit
strings `000, 001, 010, 011, 100`), with parity constraint `edgeSign s` (`+1` for `s ≠ 4`,
`-1` for `s = 4`), vertex ordering `orderFun s t : Fin 4` (with `orderFun 0 j = j - 1` for
`j ∈ {1, 2, 3, 4}`), and generalized intersection-sign function `paramSign s t α β` matching
`ℒ_{0, 4}(α, β) = β₁ α₂ α₃`.

Using `Cslib.PCP.TwoProverGame`, we formalize:
- `magicPentagramGame` and `generalizedMagicPentagramGame` (Sections 1.1 and 2, distinct
  hyperedges `x ≠ y`).
- `magicPentagramGame_value_eq_one` and `symmetric_magicPentagramGame_winProb_le`: refutation
  of the literal `19/20` classical value claimed in Proposition 1 (`\label{MPGclassical}`,
  `main.tex:252-254`) for the distinct-hyperedge game — unconstrained deterministic classical
  strategies achieve probability `1`, while symmetric strategies (`ha = hb`) achieve at most
  `18/20 = 9/10`.
- `vertexEdgeMagicPentagramGame` and `vertexEdgeMagicPentagramGame_value_eq`: the standard
  hyperedge-vertex magic pentagram game (20 pairs) achieves classical value exactly `19/20`.
- `fullMagicPentagramGame` and `fullMagicPentagramGame_value_eq` (plus the generalized version
  `fullGeneralizedMagicPentagramGame`): the full `5 × 5` hyperedge-hyperedge game including
  diagonal pairs `x = y` (as realized on the instance slices `S_{k,l}` in Section 4) has
  classical value exactly `23/25 < 19/20`.
-/

public section

namespace Papers.arxiv_2209_15188

open Cslib.PCP Cslib.BitString

private theorem bool_eq_of_signVal_eq {a b : Bool} (h : signVal a = signVal b) : a = b := by
  cases a <;> cases b <;> simp only [signVal_false, signVal_true] at h
  · rfl
  · norm_num at h
  · norm_num at h
  · rfl

private theorem xor_eq_false_iff (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ### Pentagram hypergraph combinatorics -/

/-- Parity target `e(s) = (-1)^{δ_{s, 4}}` encoded as a `Bool` (`false ↦ +1`, `true ↦ -1`). -/
@[expose] def edgeSign (s : Fin 5) : Bool :=
  decide (s = 4)

@[simp]
theorem signVal_edgeSign (s : Fin 5) :
    signVal (edgeSign s) = if s = 4 then -1 else 1 := by
  fin_cases s <;> simp [edgeSign]

/-- Four-bit XOR, encoding the product `∏_{i=1}^4 z^i` of signs in `{+1, -1}`. -/
@[expose] def xor4 (z : Fin 4 → Bool) : Bool :=
  ((z 0 ^^ z 1) ^^ z 2) ^^ z 3

theorem xor4_eq_fold (z : Fin 4 → Bool) : xor4 z = (((z 0 ^^ z 1) ^^ z 2) ^^ z 3) := rfl

theorem signVal_xor4 (z : Fin 4 → Bool) :
    signVal (xor4 z) = ∏ i : Fin 4, signVal (z i) := by
  simp only [xor4, Fin.prod_univ_four, signVal_xor]

private theorem xor4_xor (f g : Fin 4 → Bool) :
    xor4 (fun j => f j ^^ g j) = (xor4 f ^^ xor4 g) := by
  apply bool_eq_of_signVal_eq
  simp only [signVal_xor4, signVal_xor, Fin.prod_univ_four]
  ring

/-- Complete a 3-bit output `(z^1, z^2, z^3)` on hyperedge `s` to a 4-bit valid assignment by
setting `z^4 = z^1 z^2 z^3 e(s)`. -/
@[expose] def complete4 (s : Fin 5) (z : Fin 3 → Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => z 0
  | ⟨1, _⟩ => z 1
  | ⟨2, _⟩ => z 2
  | ⟨3, _⟩ => ((z 0 ^^ z 1) ^^ z 2) ^^ edgeSign s

@[simp]
theorem complete4_zero (s : Fin 5) (z : Fin 3 → Bool) : complete4 s z 0 = z 0 := by rfl

@[simp]
theorem complete4_one (s : Fin 5) (z : Fin 3 → Bool) : complete4 s z 1 = z 1 := by rfl

@[simp]
theorem complete4_two (s : Fin 5) (z : Fin 3 → Bool) : complete4 s z 2 = z 2 := by rfl

@[simp]
theorem complete4_three (s : Fin 5) (z : Fin 3 → Bool) :
    complete4 s z 3 = (((z 0 ^^ z 1) ^^ z 2) ^^ edgeSign s) := by rfl

@[simp]
theorem xor4_complete4 (s : Fin 5) (z : Fin 3 → Bool) :
    xor4 (complete4 s z) = edgeSign s := by
  simp only [xor4, complete4_zero, complete4_one, complete4_two, complete4_three]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases edgeSign s <;> rfl

/-- The `j`-th intersecting hyperedge along hyperedge `s` (inverse of `o_s`).
For `s = 0`, the intersecting hyperedges in order `0, 1, 2, 3` are `1, 2, 3, 4`, matching
`o_0(j) = j` in `main.tex:207, 219`. -/
@[expose] def otherEdge (s : Fin 5) (j : Fin 4) : Fin 5 :=
  match s, j with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 3
  | 0, 3 => 4
  | 1, 0 => 0
  | 1, 1 => 3
  | 1, 2 => 2
  | 1, 3 => 4
  | 2, 0 => 3
  | 2, 1 => 0
  | 2, 2 => 1
  | 2, 3 => 4
  | 3, 0 => 2
  | 3, 1 => 1
  | 3, 2 => 0
  | 3, 3 => 4
  | 4, 0 => 0
  | 4, 1 => 3
  | 4, 2 => 2
  | 4, 3 => 1

/-- Position `o_s(t) ∈ Fin 4` (0-indexed for `{1, 2, 3, 4}`) of the intersection vertex `s ∩ t`
on hyperedge `s`, for distinct `s, t ∈ Fin 5` (defaulting to `0` if `s = t`). -/
@[expose] def orderFun (s t : Fin 5) : Fin 4 :=
  match s, t with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 0, 4 => 3
  | 1, 0 => 0
  | 1, 3 => 1
  | 1, 2 => 2
  | 1, 4 => 3
  | 2, 3 => 0
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 4 => 3
  | 3, 2 => 0
  | 3, 1 => 1
  | 3, 0 => 2
  | 3, 4 => 3
  | 4, 0 => 0
  | 4, 3 => 1
  | 4, 2 => 2
  | 4, 1 => 3
  | _, _ => 0

theorem otherEdge_ne (s : Fin 5) (j : Fin 4) : otherEdge s j ≠ s := by
  fin_cases s <;> fin_cases j <;> decide

theorem orderFun_otherEdge (s : Fin 5) (j : Fin 4) : orderFun s (otherEdge s j) = j := by
  fin_cases s <;> fin_cases j <;> decide

theorem otherEdge_orderFun {s t : Fin 5} (hst : s ≠ t) : otherEdge s (orderFun s t) = t := by
  fin_cases s <;> fin_cases t <;> simp_all [otherEdge, orderFun]

theorem otherEdge_injective (s : Fin 5) : Function.Injective (otherEdge s) := by
  intro j₁ j₂ h
  have := congrArg (orderFun s) h
  simpa only [orderFun_otherEdge] using this

/-- On hyperedge `0`, `orderFun 0` maps `1, 2, 3, 4` to `0, 1, 2, 3` (`o_0(j) = j`). -/
theorem orderFun_zero_spec :
    orderFun 0 1 = 0 ∧ orderFun 0 2 = 1 ∧ orderFun 0 3 = 2 ∧ orderFun 0 4 = 3 := by
  decide

/-- Which `X_i` factors appear in the observable at vertex `s ∩ t` (`α_i` mask for `ℒ_{s,t}`). -/
@[expose] def paramAlphaMask (s t : Fin 5) : Fin 3 → Bool :=
  match s, t with
  | 0, 2 | 2, 0 => ![false, true, false]
  | 0, 3 | 3, 0 => ![false, false, true]
  | 0, 4 | 4, 0 => ![false, true, true]
  | 2, 3 | 3, 2 => ![true, false, false]
  | 2, 4 | 4, 2 => ![true, true, false]
  | 3, 4 | 4, 3 => ![true, false, true]
  | _, _ => ![false, false, false]

/-- Which `Z_i` factors appear in the observable at vertex `s ∩ t` (`β_i` mask for `ℒ_{s,t}`). -/
@[expose] def paramBetaMask (s t : Fin 5) : Fin 3 → Bool :=
  match s, t with
  | 0, 1 | 1, 0 => ![true, false, false]
  | 0, 4 | 4, 0 => ![true, false, false]
  | 1, 2 | 2, 1 => ![false, false, true]
  | 1, 3 | 3, 1 => ![false, true, false]
  | 1, 4 | 4, 1 => ![true, true, true]
  | 2, 4 | 4, 2 => ![false, false, true]
  | 3, 4 | 4, 3 => ![false, true, false]
  | _, _ => ![false, false, false]

/-- Generalized intersection-sign function `ℒ_{s, t}(α₁, β₁, α₂, β₂, α₃, β₃)` encoded as a `Bool`
(`false ↦ +1`, `true ↦ -1`). Each `α_i` corresponds to `X_i` and each `β_i` corresponds to `Z_i`
in the 3-qubit Pauli observable at vertex `s ∩ t`. -/
@[expose] def paramSign (s t : Fin 5) (α β : Fin 3 → Bool) : Bool :=
  let a := paramAlphaMask s t
  let b := paramBetaMask s t
  ((((a 0 && α 0) ^^ (b 0 && β 0)) ^^ ((a 1 && α 1) ^^ (b 1 && β 1))) ^^
    ((a 2 && α 2) ^^ (b 2 && β 2)))

theorem paramSign_eq_fold (s t : Fin 5) (α β : Fin 3 → Bool) :
    paramSign s t α β =
      ((((paramAlphaMask s t 0 && α 0) ^^ (paramBetaMask s t 0 && β 0)) ^^
        ((paramAlphaMask s t 1 && α 1) ^^ (paramBetaMask s t 1 && β 1))) ^^
       ((paramAlphaMask s t 2 && α 2) ^^ (paramBetaMask s t 2 && β 2))) := rfl

theorem paramSign_comm (s t : Fin 5) (α β : Fin 3 → Bool) :
    paramSign s t α β = paramSign t s α β := by
  have ha : paramAlphaMask s t = paramAlphaMask t s := by
    fin_cases s <;> fin_cases t <;> decide
  have hb : paramBetaMask s t = paramBetaMask t s := by
    fin_cases s <;> fin_cases t <;> decide
  simp only [paramSign, ha, hb]

/-- Matches the explicit example `ℒ_{0,4}(α₁, β₁, α₂, β₂, α₃, β₃) = β₁ α₂ α₃` in
`main.tex:283-285, 322-324`. -/
theorem paramSign_zero_four (α β : Fin 3 → Bool) :
    signVal (paramSign 0 4 α β) = signVal (β 0) * signVal (α 1) * signVal (α 2) := by
  have h : paramSign 0 4 α β = ((β 0 ^^ α 1) ^^ α 2) := by
    simp [paramSign, paramAlphaMask, paramBetaMask]
  rw [h]
  simp only [signVal_xor]

@[simp]
theorem paramSign_false (s t : Fin 5) :
    paramSign s t (fun _ => false) (fun _ => false) = false := by
  simp [paramSign]

/-- `paramSign s t` is a group homomorphism in `(α, β)` with respect to bitwise XOR. -/
theorem paramSign_xor (s t : Fin 5) (α₁ β₁ α₂ β₂ : Fin 3 → Bool) :
    paramSign s t (fun i => α₁ i ^^ α₂ i) (fun i => β₁ i ^^ β₂ i) =
      (paramSign s t α₁ β₁ ^^ paramSign s t α₂ β₂) := by
  have hbit (m x y : Bool) : (m && (x ^^ y)) = ((m && x) ^^ (m && y)) := by
    cases m <;> cases x <;> cases y <;> rfl
  apply bool_eq_of_signVal_eq
  simp only [paramSign, hbit, signVal_xor]
  ring

/-- Along every hyperedge `s`, the product of `ℒ_{s, t}(α, β)` over the 4 vertices on `s`
is `+1`. -/
theorem xor4_paramSign_hyperedge (s : Fin 5) (α β : Fin 3 → Bool) :
    xor4 (fun j => paramSign s (otherEdge s j) α β) = false := by
  have hmaskA : ∀ i : Fin 3, xor4 (fun j => paramAlphaMask s (otherEdge s j) i) = false := by
    intro i; revert s i; decide
  have hmaskB : ∀ i : Fin 3, xor4 (fun j => paramBetaMask s (otherEdge s j) i) = false := by
    intro i; revert s i; decide
  have hband (m0 m1 m2 m3 x : Bool) (hm : (((m0 ^^ m1) ^^ m2) ^^ m3) = false) :
      ((((m0 && x) ^^ (m1 && x)) ^^ (m2 && x)) ^^ (m3 && x)) = false := by
    cases x
    · simp
    · simpa using hm
  have hA (i : Fin 3) :
      signVal (paramAlphaMask s (otherEdge s 0) i && α i) *
      signVal (paramAlphaMask s (otherEdge s 1) i && α i) *
      signVal (paramAlphaMask s (otherEdge s 2) i && α i) *
      signVal (paramAlphaMask s (otherEdge s 3) i && α i) = 1 := by
    rw [← signVal_xor, ← signVal_xor, ← signVal_xor, hband _ _ _ _ _ (hmaskA i), signVal_false]
  have hB (i : Fin 3) :
      signVal (paramBetaMask s (otherEdge s 0) i && β i) *
      signVal (paramBetaMask s (otherEdge s 1) i && β i) *
      signVal (paramBetaMask s (otherEdge s 2) i && β i) *
      signVal (paramBetaMask s (otherEdge s 3) i && β i) = 1 := by
    rw [← signVal_xor, ← signVal_xor, ← signVal_xor, hband _ _ _ _ _ (hmaskB i), signVal_false]
  apply bool_eq_of_signVal_eq
  rw [signVal_xor4, signVal_false, Fin.prod_univ_four]
  simp only [paramSign, signVal_xor]
  calc _ =
      (signVal (paramAlphaMask s (otherEdge s 0) 0 && α 0) *
       signVal (paramAlphaMask s (otherEdge s 1) 0 && α 0) *
       signVal (paramAlphaMask s (otherEdge s 2) 0 && α 0) *
       signVal (paramAlphaMask s (otherEdge s 3) 0 && α 0)) *
      (signVal (paramBetaMask s (otherEdge s 0) 0 && β 0) *
       signVal (paramBetaMask s (otherEdge s 1) 0 && β 0) *
       signVal (paramBetaMask s (otherEdge s 2) 0 && β 0) *
       signVal (paramBetaMask s (otherEdge s 3) 0 && β 0)) *
      (signVal (paramAlphaMask s (otherEdge s 0) 1 && α 1) *
       signVal (paramAlphaMask s (otherEdge s 1) 1 && α 1) *
       signVal (paramAlphaMask s (otherEdge s 2) 1 && α 1) *
       signVal (paramAlphaMask s (otherEdge s 3) 1 && α 1)) *
      (signVal (paramBetaMask s (otherEdge s 0) 1 && β 1) *
       signVal (paramBetaMask s (otherEdge s 1) 1 && β 1) *
       signVal (paramBetaMask s (otherEdge s 2) 1 && β 1) *
       signVal (paramBetaMask s (otherEdge s 3) 1 && β 1)) *
      (signVal (paramAlphaMask s (otherEdge s 0) 2 && α 2) *
       signVal (paramAlphaMask s (otherEdge s 1) 2 && α 2) *
       signVal (paramAlphaMask s (otherEdge s 2) 2 && α 2) *
       signVal (paramAlphaMask s (otherEdge s 3) 2 && α 2)) *
      (signVal (paramBetaMask s (otherEdge s 0) 2 && β 2) *
       signVal (paramBetaMask s (otherEdge s 1) 2 && β 2) *
       signVal (paramBetaMask s (otherEdge s 2) 2 && β 2) *
       signVal (paramBetaMask s (otherEdge s 3) 2 && β 2)) := by ring
    _ = 1 := by rw [hA 0, hB 0, hA 1, hB 1, hA 2, hB 2]; norm_num

/-! ### Distinct-hyperedge magic pentagram games (Sections 1.1 and 2) -/

/-- The 20 ordered pairs of distinct hyperedges `{(x, y) ∈ Fin 5 × Fin 5 | x ≠ y}`. -/
@[expose] def distinctHyperedges : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

theorem card_distinctHyperedges : distinctHyperedges.card = 20 := by
  decide

theorem distinctHyperedges_nonempty : distinctHyperedges.Nonempty :=
  Finset.card_pos.mp (by rw [card_distinctHyperedges]; omega)

/-- The **generalized magic pentagram game** of Section 2 (`main.tex:326-338`) on distinct
hyperedges `x ≠ y` with 6 sign parameters `(α, β)`. -/
noncomputable def generalizedMagicPentagramGame (α β : Fin 3 → Bool) :
    TwoProverGame (Fin 5) (Fin 5) (Fin 4 → Bool) (Fin 4 → Bool) where
  questions := Cslib.Probability.PMF.uniformOfFinset distinctHyperedges distinctHyperedges_nonempty
  accepts x y z w :=
    xor4 z = edgeSign x ∧ xor4 w = edgeSign y ∧
      (z (orderFun x y) ^^ w (orderFun y x)) = paramSign x y α β

@[simp]
theorem generalizedMagicPentagramGame_questions (α β : Fin 3 → Bool) :
    (generalizedMagicPentagramGame α β).questions =
      Cslib.Probability.PMF.uniformOfFinset distinctHyperedges distinctHyperedges_nonempty := by rfl

theorem generalizedMagicPentagramGame_accepts (α β : Fin 3 → Bool) (x y : Fin 5)
    (z w : Fin 4 → Bool) :
    (generalizedMagicPentagramGame α β).accepts x y z w ↔
      xor4 z = edgeSign x ∧ xor4 w = edgeSign y ∧
        (z (orderFun x y) ^^ w (orderFun y x)) = paramSign x y α β := by rfl

/-- The **magic pentagram game** of Section 1.1 (`main.tex:212-241`), obtained from
`generalizedMagicPentagramGame` at `α_i = β_i = +1` (`false`) (Remark 1). -/
@[expose] noncomputable def magicPentagramGame :
    TwoProverGame (Fin 5) (Fin 5) (Fin 4 → Bool) (Fin 4 → Bool) :=
  generalizedMagicPentagramGame (fun _ => false) (fun _ => false)

theorem magicPentagramGame_accepts_iff (x y : Fin 5) (z w : Fin 4 → Bool) :
    magicPentagramGame.accepts x y z w ↔
      xor4 z = edgeSign x ∧ xor4 w = edgeSign y ∧ z (orderFun x y) = w (orderFun y x) := by
  simp only [magicPentagramGame, generalizedMagicPentagramGame, paramSign_false, xor_eq_false_iff]

/-! ### Refutation of literal Proposition 1 on distinct hyperedges -/

/-- Asymmetric off-diagonal sign table `M(x, y)` with `-1` (`true`) at `(0, 1)`, `(0, 4)`, and
`(4, 1)` and `+1` (`false`) elsewhere. Every row `x` and column `y` has XOR equal to `edgeSign`. -/
private def perfectTable (x y : Fin 5) : Bool :=
  (x = 0 && y = 1) || (x = 0 && y = 4) || (x = 4 && y = 1)

/-- Alice's deterministic strategy winning all 20 distinct hyperedge pairs of
`magicPentagramGame`. -/
def alicePerfectDistinctStrategy (x : Fin 5) (j : Fin 4) : Bool :=
  perfectTable x (otherEdge x j)

/-- Bob's deterministic strategy winning all 20 distinct hyperedge pairs of
`generalizedMagicPentagramGame α β` when paired with `alicePerfectDistinctStrategy`. -/
def bobPerfectDistinctStrategy (α β : Fin 3 → Bool) (y : Fin 5) (j : Fin 4) : Bool :=
  perfectTable (otherEdge y j) y ^^ paramSign (otherEdge y j) y α β

theorem generalizedMagicPentagramGame_accepts_perfect (α β : Fin 3 → Bool)
    {x y : Fin 5} (hxy : x ≠ y) :
    (generalizedMagicPentagramGame α β).accepts x y
      (alicePerfectDistinctStrategy x) (bobPerfectDistinctStrategy α β y) := by
  refine ⟨?_, ?_, ?_⟩
  · fin_cases x <;> decide
  · have hxor : xor4 (fun j => perfectTable (otherEdge y j) y) = edgeSign y := by
      fin_cases y <;> decide
    have hp := xor4_paramSign_hyperedge y α β
    have hcomm : (fun j => paramSign (otherEdge y j) y α β) =
        (fun j => paramSign y (otherEdge y j) α β) := funext fun j => paramSign_comm _ _ _ _
    change xor4 (fun j => perfectTable (otherEdge y j) y ^^ paramSign (otherEdge y j) y α β) =
      edgeSign y
    rw [xor4_xor, hcomm, hxor, hp, Bool.xor_false]
  · simp only [alicePerfectDistinctStrategy, bobPerfectDistinctStrategy,
      otherEdge_orderFun hxy, otherEdge_orderFun hxy.symm]
    cases perfectTable x y <;> cases paramSign x y α β <;> rfl

/-- The distinct-hyperedge generalized magic pentagram game has classical value `1` (`20/20`)
for every parameter tuple `(α, β)`. -/
theorem generalizedMagicPentagramGame_value_eq_one (α β : Fin 3 → Bool) :
    (generalizedMagicPentagramGame α β).value = 1 := by
  refine le_antisymm (generalizedMagicPentagramGame α β).value_le_one ?_
  have hw : (generalizedMagicPentagramGame α β).winProb
      alicePerfectDistinctStrategy (bobPerfectDistinctStrategy α β) = 1 := by
    rw [TwoProverGame.winProb]
    have hsub : (generalizedMagicPentagramGame α β).questions.support ⊆
        {q : Fin 5 × Fin 5 | (generalizedMagicPentagramGame α β).accepts q.1 q.2
          (alicePerfectDistinctStrategy q.1) (bobPerfectDistinctStrategy α β q.2)} := by
      intro ⟨x, y⟩ hq
      rw [generalizedMagicPentagramGame,
        Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hq
      have hxy : x ≠ y := (Finset.mem_filter.mp hq).2
      exact generalizedMagicPentagramGame_accepts_perfect α β hxy
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr hsub, ENNReal.toReal_one]
  exact hw ▸ (generalizedMagicPentagramGame α β).winProb_le_value _ _

/-- **Disproof of literal Proposition 1 (`\label{MPGclassical}`, `main.tex:252-254`)**:
for the distinct-hyperedge magic pentagram game of Section 1.1, classical two-player strategies
achieve winning probability `1` (strictly greater than `19/20`). -/
theorem magicPentagramGame_value_eq_one : magicPentagramGame.value = 1 :=
  generalizedMagicPentagramGame_value_eq_one (fun _ => false) (fun _ => false)

theorem not_magicPentagramGame_value_eq_nineteen_div_twenty :
    magicPentagramGame.value ≠ 19 / 20 := by
  rw [magicPentagramGame_value_eq_one]
  norm_num

/-! ### Symmetric classical strategies on distinct hyperedges achieve at most `18/20 = 9/10` -/

private theorem xor_all_distinct_table (a : Fin 5 → Fin 5 → Bool)
    (hrow : ∀ x : Fin 5, xor4 (fun j => a x (otherEdge x j)) = edgeSign x) :
    ∃ x y : Fin 5, x ≠ y ∧ a x y ≠ a y x := by
  by_contra hsym
  push Not at hsym
  have hprod_eq : (∏ x : Fin 5, ∏ j : Fin 4, signVal (a x (otherEdge x j))) = -1 := by
    have hrow_s (x : Fin 5) : (∏ j : Fin 4, signVal (a x (otherEdge x j))) =
        signVal (edgeSign x) := by
      rw [← signVal_xor4, hrow x]
    simp_rw [hrow_s]
    simp [signVal_edgeSign]
  have hprod_one : (∏ x : Fin 5, ∏ j : Fin 4, signVal (a x (otherEdge x j))) = 1 := by
    simp only [Fin.prod_univ_five, Fin.prod_univ_four]
    dsimp only [otherEdge]
    rw [hsym 1 0 (by decide), hsym 2 0 (by decide), hsym 3 0 (by decide), hsym 4 0 (by decide),
      hsym 2 1 (by decide), hsym 3 1 (by decide), hsym 4 1 (by decide),
      hsym 3 2 (by decide), hsym 4 2 (by decide), hsym 4 3 (by decide)]
    calc _ = (signVal (a 0 1) * signVal (a 0 1)) * (signVal (a 0 2) * signVal (a 0 2)) *
             (signVal (a 0 3) * signVal (a 0 3)) * (signVal (a 0 4) * signVal (a 0 4)) *
             (signVal (a 1 2) * signVal (a 1 2)) * (signVal (a 1 3) * signVal (a 1 3)) *
             (signVal (a 1 4) * signVal (a 1 4)) * (signVal (a 2 3) * signVal (a 2 3)) *
             (signVal (a 2 4) * signVal (a 2 4)) * (signVal (a 3 4) * signVal (a 3 4)) := by ring
      _ = 1 := by simp [signVal_mul_self]
  linarith

/-- Even restricting to symmetric strategies (`ha = hb`), a strategy fails on at least two
ordered pairs `(x, y)` and `(y, x)` of `distinctHyperedges`, so its winning probability is at
most `18/20 = 9/10` (strictly less than `19/20`). -/
theorem symmetric_magicPentagramGame_winProb_le (h : Fin 5 → Fin 4 → Bool) :
    magicPentagramGame.winProb h h ≤ 18 / 20 := by
  have hex : ∃ x y : Fin 5, x ≠ y ∧
      ¬ magicPentagramGame.accepts x y (h x) (h y) ∧
      ¬ magicPentagramGame.accepts y x (h y) (h x) := by
    by_cases hpar : ∀ x : Fin 5, xor4 (h x) = edgeSign x
    · let a : Fin 5 → Fin 5 → Bool := fun x y => h x (orderFun x y)
      have hrow : ∀ x : Fin 5, xor4 (fun j => a x (otherEdge x j)) = edgeSign x := by
        intro x
        have heq : (fun j => a x (otherEdge x j)) = h x := by
          funext j; simp only [a, orderFun_otherEdge]
        rw [heq]; exact hpar x
      obtain ⟨x, y, hxy, hne⟩ := xor_all_distinct_table a hrow
      refine ⟨x, y, hxy, ?_, ?_⟩
      · intro hacc
        rw [magicPentagramGame_accepts_iff] at hacc
        exact hne hacc.2.2
      · intro hacc
        rw [magicPentagramGame_accepts_iff] at hacc
        exact hne hacc.2.2.symm
    · push Not at hpar
      obtain ⟨x, hx⟩ := hpar
      let y := otherEdge x 0
      have hxy : x ≠ y := (otherEdge_ne x 0).symm
      refine ⟨x, y, hxy, ?_, ?_⟩
      · intro hacc
        rw [magicPentagramGame_accepts_iff] at hacc
        exact hx hacc.1
      · intro hacc
        rw [magicPentagramGame_accepts_iff] at hacc
        exact hx hacc.2.1
  obtain ⟨x, y, hxy, h1, h2⟩ := hex
  classical
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmem1 : (x, y) ∈ distinctHyperedges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  have hmem2 : (y, x) ∈ distinctHyperedges.erase (x, y) := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩⟩
    intro heq
    exact hxy (congrArg Prod.fst heq).symm
  have hsum_eq :
      ∑ q : Fin 5 × Fin 5,
        (if q ∈ {q | magicPentagramGame.accepts q.1 q.2 (h q.1) (h q.2)}
         then (magicPentagramGame.questions q).toReal else 0) =
      ∑ q ∈ distinctHyperedges,
        if magicPentagramGame.accepts q.1 q.2 (h q.1) (h q.2) then (1 / 20 : ℝ) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ distinctHyperedges)]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqval : (magicPentagramGame.questions q).toReal = 1 / 20 := by
        simp only [magicPentagramGame, generalizedMagicPentagramGame,
          Cslib.Probability.PMF.uniformOfFinset_apply, hq, ↓reduceIte, card_distinctHyperedges]
        norm_num
      simp only [Set.mem_ofPred_eq, hqval]
    · intro q _ hq
      have hqval : (magicPentagramGame.questions q).toReal = 0 := by
        simp only [magicPentagramGame, generalizedMagicPentagramGame,
          Cslib.Probability.PMF.uniformOfFinset_apply, hq, ↓reduceIte, ENNReal.toReal_zero]
      simp only [hqval, ite_self]
  rw [hsum_eq, ← Finset.add_sum_erase _ _ hmem1, ite_eq_right h1, zero_add,
    ← Finset.add_sum_erase _ _ hmem2, ite_eq_right h2, zero_add]
  calc
    _ ≤ ∑ _q ∈ (distinctHyperedges.erase (x, y)).erase (y, x), (1 / 20 : ℝ) :=
      Finset.sum_le_sum fun q _ => by split_ifs <;> norm_num
    _ = 18 / 20 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
        card_distinctHyperedges]
      norm_num

/-- A symmetric strategy achieving `18/20 = 9/10` on `magicPentagramGame`: all `+1` on hyperedges
`0, 1, 2, 3`, and `(-1, +1, +1, +1)` on hyperedge `4`. -/
@[expose] def symmetricStrategyWitness (s : Fin 5) (j : Fin 4) : Bool :=
  s = 4 && j = 0

theorem symmetric_magicPentagramGame_winProb_eq :
    magicPentagramGame.winProb symmetricStrategyWitness symmetricStrategyWitness = 18 / 20 := by
  classical
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum :
      ∑ q : Fin 5 × Fin 5,
        (if q ∈ {q | magicPentagramGame.accepts q.1 q.2
            (symmetricStrategyWitness q.1) (symmetricStrategyWitness q.2)}
         then (magicPentagramGame.questions q).toReal else 0) =
      ((distinctHyperedges.filter fun q =>
        xor4 (symmetricStrategyWitness q.1) = edgeSign q.1 ∧
          xor4 (symmetricStrategyWitness q.2) = edgeSign q.2 ∧
          symmetricStrategyWitness q.1 (orderFun q.1 q.2) =
            symmetricStrategyWitness q.2 (orderFun q.2 q.1)).card : ℝ) * (1 / 20) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.subset_univ distinctHyperedges)]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqval : (magicPentagramGame.questions q).toReal = 1 / 20 := by
        simp only [magicPentagramGame, generalizedMagicPentagramGame,
          Cslib.Probability.PMF.uniformOfFinset_apply, hq, ↓reduceIte, card_distinctHyperedges]
        norm_num
      simp only [Set.mem_ofPred_eq, magicPentagramGame_accepts_iff, hqval]
      split_ifs <;> norm_num
    · intro q _ hq
      have hqval : (magicPentagramGame.questions q).toReal = 0 := by
        simp only [magicPentagramGame, generalizedMagicPentagramGame,
          Cslib.Probability.PMF.uniformOfFinset_apply, hq, ↓reduceIte, ENNReal.toReal_zero]
      simp only [hqval, ite_self]
  rw [hsum]
  have hcard :
      (distinctHyperedges.filter fun q =>
        xor4 (symmetricStrategyWitness q.1) = edgeSign q.1 ∧
          xor4 (symmetricStrategyWitness q.2) = edgeSign q.2 ∧
          symmetricStrategyWitness q.1 (orderFun q.1 q.2) =
            symmetricStrategyWitness q.2 (orderFun q.2 q.1)).card = 18 := by
    decide
  rw [hcard]
  norm_num

/-! ### Sharp Repair 1: The Hyperedge-Vertex Magic Pentagram Game (`value = 19/20`) -/

/-- Canonical unordered vertex `v = {s, t}` of the pentagram (`Sym2 (Fin 5)`). -/
@[expose] def pentagramVertex (s t : Fin 5) : Sym2 (Fin 5) :=
  s(s, t)

/-- The 20 incident `(hyperedge, vertex)` pairs of the magic pentagram (Kalev–Miller 2017):
Alice receives a hyperedge `s : Fin 5` and Bob receives a vertex `v = s(s, t)` on `s`. -/
def incidentPairs : Finset (Fin 5 × Sym2 (Fin 5)) :=
  (Finset.univ : Finset (Fin 5 × Fin 4)).image fun p =>
    (p.1, pentagramVertex p.1 (otherEdge p.1 p.2))

private theorem incidentPairs_inj :
    Function.Injective (fun p : Fin 5 × Fin 4 =>
      (p.1, pentagramVertex p.1 (otherEdge p.1 p.2))) := by
  intro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h
  simp only [Prod.mk.injEq, pentagramVertex] at h
  obtain ⟨rfl, hsym⟩ := h
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, ht⟩ | ⟨hbad, _⟩
  · exact Prod.ext rfl (otherEdge_injective s₁ ht)
  · exact absurd hbad.symm (otherEdge_ne s₁ j₂)

theorem card_incidentPairs : incidentPairs.card = 20 := by
  rw [incidentPairs, Finset.card_image_of_injective _ incidentPairs_inj]
  decide

theorem incidentPairs_nonempty : incidentPairs.Nonempty :=
  Finset.card_pos.mp (by rw [card_incidentPairs]; omega)

/-- The **hyperedge-vertex magic pentagram game** (Kalev–Miller 2017): Alice receives a hyperedge
`s : Fin 5` and outputs 4 bits with parity `edgeSign s`; Bob receives a vertex `v` on `s` and
outputs 1 bit matching Alice's assignment at `v`. -/
noncomputable def vertexEdgeMagicPentagramGame :
    TwoProverGame (Fin 5) (Sym2 (Fin 5)) (Fin 4 → Bool) Bool where
  questions := Cslib.Probability.PMF.uniformOfFinset incidentPairs incidentPairs_nonempty
  accepts s v z b :=
    xor4 z = edgeSign s ∧ ∀ j : Fin 4, pentagramVertex s (otherEdge s j) = v → z j = b

theorem vertexEdgeMagicPentagramGame_winProb_le (ha : Fin 5 → Fin 4 → Bool)
    (hb : Sym2 (Fin 5) → Bool) :
    vertexEdgeMagicPentagramGame.winProb ha hb ≤ 19 / 20 := by
  have hex : ∃ s : Fin 5, ∃ j : Fin 4,
      ¬ vertexEdgeMagicPentagramGame.accepts s (pentagramVertex s (otherEdge s j))
        (ha s) (hb (pentagramVertex s (otherEdge s j))) := by
    by_contra hall
    push Not at hall
    let a : Fin 5 → Fin 5 → Bool := fun s t => hb (pentagramVertex s t)
    have hrow : ∀ s : Fin 5, xor4 (fun j => a s (otherEdge s j)) = edgeSign s := by
      intro s
      have heq : (fun j => a s (otherEdge s j)) = ha s := by
        funext j
        exact ((hall s j).2 j rfl).symm
      rw [heq]
      exact (hall s 0).1
    obtain ⟨x, y, _, hne⟩ := xor_all_distinct_table a hrow
    exact hne (by simp [a, pentagramVertex, Sym2.eq_swap])
  obtain ⟨s, j, hsj⟩ := hex
  classical
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmem : (s, pentagramVertex s (otherEdge s j)) ∈ incidentPairs :=
    Finset.mem_image.mpr ⟨(s, j), Finset.mem_univ _, rfl⟩
  have hsum :
      ∑ q : Fin 5 × Sym2 (Fin 5),
        (if q ∈ {q | vertexEdgeMagicPentagramGame.accepts q.1 q.2 (ha q.1) (hb q.2)}
         then (vertexEdgeMagicPentagramGame.questions q).toReal else 0) =
      ∑ q ∈ incidentPairs,
        if vertexEdgeMagicPentagramGame.accepts q.1 q.2 (ha q.1) (hb q.2)
        then (1 / 20 : ℝ) else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ incidentPairs)]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqval : (vertexEdgeMagicPentagramGame.questions q).toReal = 1 / 20 := by
        simp only [vertexEdgeMagicPentagramGame, Cslib.Probability.PMF.uniformOfFinset_apply,
          hq, ↓reduceIte, card_incidentPairs]
        norm_num
      simp only [Set.mem_ofPred_eq, hqval]
    · intro q _ hq
      have hqval : (vertexEdgeMagicPentagramGame.questions q).toReal = 0 := by
        simp only [vertexEdgeMagicPentagramGame, Cslib.Probability.PMF.uniformOfFinset_apply,
          hq, ↓reduceIte, ENNReal.toReal_zero]
      simp only [hqval, ite_self]
  rw [hsum, ← Finset.add_sum_erase _ _ hmem, ite_eq_right hsj, zero_add]
  calc
    _ ≤ ∑ _q ∈ incidentPairs.erase (s, pentagramVertex s (otherEdge s j)), (1 / 20 : ℝ) :=
      Finset.sum_le_sum fun q _ => by split_ifs <;> norm_num
    _ = 19 / 20 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hmem, card_incidentPairs]
      norm_num

/-- Sharp repair of Proposition 1: the hyperedge-vertex magic pentagram
game of Kalev–Miller has classical value exactly `19/20` (and hence every classical strategy with
shared randomness wins with probability at most `19/20`). -/
theorem vertexEdgeMagicPentagramGame_value_eq :
    vertexEdgeMagicPentagramGame.value = 19 / 20 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb =>
    vertexEdgeMagicPentagramGame_winProb_le ha hb) ?_
  let ha : Fin 5 → Fin 4 → Bool := symmetricStrategyWitness
  let hb : Sym2 (Fin 5) → Bool := fun _ => false
  have hha_par (s : Fin 5) : xor4 (ha s) = edgeSign s := by
    fin_cases s <;> decide
  have hw : vertexEdgeMagicPentagramGame.winProb ha hb = 19 / 20 := by
    classical
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum :
        ∑ q : Fin 5 × Sym2 (Fin 5),
          (if q ∈ {q | vertexEdgeMagicPentagramGame.accepts q.1 q.2 (ha q.1) (hb q.2)}
           then (vertexEdgeMagicPentagramGame.questions q).toReal else 0) =
        ∑ p : Fin 5 × Fin 4,
          if vertexEdgeMagicPentagramGame.accepts p.1 (pentagramVertex p.1 (otherEdge p.1 p.2))
            (ha p.1) (hb (pentagramVertex p.1 (otherEdge p.1 p.2)))
          then (1 / 20 : ℝ) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ incidentPairs)]
      · rw [incidentPairs, Finset.sum_image (fun a _ b _ h => incidentPairs_inj h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hmem : (p.1, pentagramVertex p.1 (otherEdge p.1 p.2)) ∈ incidentPairs :=
          Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
        have hqval : (vertexEdgeMagicPentagramGame.questions
            (p.1, pentagramVertex p.1 (otherEdge p.1 p.2))).toReal = 1 / 20 := by
          simp only [vertexEdgeMagicPentagramGame, Cslib.Probability.PMF.uniformOfFinset_apply,
            hmem, ↓reduceIte, card_incidentPairs]
          norm_num
        simp only [Set.mem_ofPred_eq, hqval]
      · intro q _ hq
        have hqval : (vertexEdgeMagicPentagramGame.questions q).toReal = 0 := by
          simp only [vertexEdgeMagicPentagramGame, Cslib.Probability.PMF.uniformOfFinset_apply,
            hq, ↓reduceIte, ENNReal.toReal_zero]
        simp only [hqval, ite_self]
    rw [hsum]
    have hacc : ∀ p : Fin 5 × Fin 4,
        vertexEdgeMagicPentagramGame.accepts p.1 (pentagramVertex p.1 (otherEdge p.1 p.2))
          (ha p.1) (hb (pentagramVertex p.1 (otherEdge p.1 p.2))) ↔ p ≠ (4, 0) := by
      intro ⟨s, j⟩
      constructor
      · intro h heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have := h.2 0 rfl
        simp [ha, hb, symmetricStrategyWitness] at this
      · intro hne
        refine ⟨hha_par s, fun j' hj' => ?_⟩
        have hjeq : j' = j := by
          have hpair : ((s, j') : Fin 5 × Fin 4) = (s, j) :=
            incidentPairs_inj (Prod.ext rfl hj')
          exact congrArg Prod.snd hpair
        subst hjeq
        fin_cases s <;> fin_cases j' <;> simp_all [ha, hb, symmetricStrategyWitness]
    simp_rw [hacc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((4 : Fin 5), (0 : Fin 4))),
      ite_eq_right (not_not.mpr rfl), zero_add]
    have hall : ∀ p ∈ (Finset.univ : Finset (Fin 5 × Fin 4)).erase (4, 0),
        (if p ≠ (4, 0) then (1 / 20 : ℝ) else 0) = 1 / 20 := fun p hp =>
      ite_eq_left (Finset.mem_erase.mp hp).1
    rw [Finset.sum_congr rfl hall, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    norm_num
  exact hw ▸ vertexEdgeMagicPentagramGame.winProb_le_value ha hb

/-! ### Sharp Repair 2: Full `5 × 5` Hyperedge-Hyperedge Game Including `x = y` (`value = 23/25`) -/

/-- Acceptance predicate of the full `5 × 5` generalized hyperedge-hyperedge game (including
diagonal pairs `x = y`), which matches the exact support condition of the quantum circuit
`𝒞^{MPP}` on each instance slice `S_{k, l}` in Section 4. -/
@[expose] def fullGeneralizedAccepts (α β : Fin 3 → Bool) (x y : Fin 5) (z w : Fin 4 → Bool) :
    Prop :=
  xor4 z = edgeSign x ∧ xor4 w = edgeSign y ∧
    if x = y then ∀ j : Fin 4, (z j ^^ w j) = paramSign x (otherEdge x j) α β
    else (z (orderFun x y) ^^ w (orderFun y x)) = paramSign x y α β

theorem fullGeneralizedAccepts_of_ne {α β : Fin 3 → Bool} {x y : Fin 5} (hxy : x ≠ y)
    {z w : Fin 4 → Bool} (h : fullGeneralizedAccepts α β x y z w) :
    xor4 z = edgeSign x ∧ xor4 w = edgeSign y ∧
      (z (orderFun x y) ^^ w (orderFun y x)) = paramSign x y α β := by
  simpa only [fullGeneralizedAccepts, hxy, ↓reduceIte] using h

instance (α β : Fin 3 → Bool) (x y : Fin 5) (z w : Fin 4 → Bool) :
    Decidable (fullGeneralizedAccepts α β x y z w) := by
  unfold fullGeneralizedAccepts; infer_instance

/-- The full `5 × 5` generalized magic pentagram game (uniform over all `25` pairs `(x, y)`). -/
noncomputable def fullGeneralizedMagicPentagramGame (α β : Fin 3 → Bool) :
    TwoProverGame (Fin 5) (Fin 5) (Fin 4 → Bool) (Fin 4 → Bool) where
  questions := Cslib.Probability.PMF.uniformOfFintype (Fin 5 × Fin 5)
  accepts := fullGeneralizedAccepts α β

@[simp]
theorem fullGeneralizedMagicPentagramGame_questions (α β : Fin 3 → Bool) :
    (fullGeneralizedMagicPentagramGame α β).questions =
      Cslib.Probability.PMF.uniformOfFintype (Fin 5 × Fin 5) := by rfl

@[simp]
theorem fullGeneralizedMagicPentagramGame_accepts (α β : Fin 3 → Bool) (x y : Fin 5)
    (z w : Fin 4 → Bool) :
    (fullGeneralizedMagicPentagramGame α β).accepts x y z w =
      fullGeneralizedAccepts α β x y z w := by rfl

/-- The full `5 × 5` magic pentagram game (`α = β = +1`), uniform over all `25` pairs `(x, y)`:
on `x = y`, both players must agree on all 4 vertices of hyperedge `x`; on `x ≠ y`, they must
agree on the unique intersection vertex `x ∩ y`. -/
@[expose] noncomputable def fullMagicPentagramGame :
    TwoProverGame (Fin 5) (Fin 5) (Fin 4 → Bool) (Fin 4 → Bool) :=
  fullGeneralizedMagicPentagramGame (fun _ => false) (fun _ => false)

theorem fullMagicPentagramGame_accepts_iff (x y : Fin 5) (z w : Fin 4 → Bool) :
    fullMagicPentagramGame.accepts x y z w ↔
      xor4 z = edgeSign x ∧ xor4 w = edgeSign y ∧
        if x = y then z = w else z (orderFun x y) = w (orderFun y x) := by
  simp only [fullMagicPentagramGame, fullGeneralizedMagicPentagramGame, fullGeneralizedAccepts,
    paramSign_false, xor_eq_false_iff, funext_iff]

/-- Key combinatorial lemma: for any (possibly asymmetric) deterministic strategies `ha`, `hb` on
the 25 pairs `Fin 5 × Fin 5`, at least 2 pairs fail `fullMagicPentagramGame.accepts`. -/
theorem card_fullMagicPentagramGame_accepts_le (ha hb : Fin 5 → Fin 4 → Bool) :
    (Finset.univ.filter fun q : Fin 5 × Fin 5 =>
      fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2 (ha q.1) (hb q.2)).card ≤
      23 := by
  let P (q : Fin 5 × Fin 5) : Prop :=
    fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2 (ha q.1) (hb q.2)
  let fails : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun q => ¬ P q
  have hcompl : (Finset.univ.filter P).card + fails.card = 25 := by
    have hdisj : Disjoint (Finset.univ.filter P) fails :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Finset.univ.filter P ∪ fails = (Finset.univ : Finset (Fin 5 × Fin 5)) := by
      ext q; simp [fails, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  suffices h2 : 2 ≤ fails.card by
    change (Finset.univ.filter P).card ≤ 23
    omega
  by_contra hlt
  have hle1 : fails.card ≤ 1 := by omega
  have hP_iff (x y : Fin 5) : P (x, y) ↔
      xor4 (ha x) = edgeSign x ∧ xor4 (hb y) = edgeSign y ∧
        if x = y then ha x = hb y else ha x (orderFun x y) = hb y (orderFun y x) :=
    fullMagicPentagramGame_accepts_iff x y (ha x) (hb y)
  by_cases hdiag : ∀ x : Fin 5, (x, x) ∉ fails
  · -- All 5 diagonal pairs succeed, so `ha = hb` and all parities match `edgeSign`.
    have heq : ∀ x : Fin 5, ha x = hb x ∧ xor4 (ha x) = edgeSign x := by
      intro x
      have hx := hdiag x
      simp only [fails, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hP_iff,
        ↓reduceIte] at hx
      exact ⟨hx.2.2, hx.1⟩
    let a : Fin 5 → Fin 5 → Bool := fun x y => ha x (orderFun x y)
    have hrow : ∀ x : Fin 5, xor4 (fun j => a x (otherEdge x j)) = edgeSign x := by
      intro x
      have hfun : (fun j => a x (otherEdge x j)) = ha x := by
        funext j; simp only [a, orderFun_otherEdge]
      rw [hfun]; exact (heq x).2
    obtain ⟨x, y, hxy, hne⟩ := xor_all_distinct_table a hrow
    have h1 : (x, y) ∈ fails := by
      simp only [fails, Finset.mem_filter, Finset.mem_univ, true_and, hP_iff, hxy, ↓reduceIte]
      intro hacc
      rw [← (heq y).1] at hacc
      exact hne hacc.2.2
    have h2 : (y, x) ∈ fails := by
      simp only [fails, Finset.mem_filter, Finset.mem_univ, true_and, hP_iff, hxy.symm, ↓reduceIte]
      intro hacc
      rw [← (heq x).1] at hacc
      exact hne hacc.2.2.symm
    have hcard : ({(x, y), (y, x)} : Finset (Fin 5 × Fin 5)).card ≤ fails.card := by
      refine Finset.card_le_card ?_
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    have hpair : ({(x, y), (y, x)} : Finset (Fin 5 × Fin 5)).card = 2 := by
      rw [Finset.card_pair]
      intro heqp
      exact hxy (congrArg Prod.fst heqp)
    omega
  · -- At least one diagonal pair `(x₀, x₀)` fails; since `fails.card ≤ 1`, it is the ONLY failure.
    push Not at hdiag
    obtain ⟨x₀, hx₀⟩ := hdiag
    have honly : ∀ q : Fin 5 × Fin 5, q ≠ (x₀, x₀) → q ∉ fails := by
      intro q hne hq
      have hcard : ({q, (x₀, x₀)} : Finset (Fin 5 × Fin 5)).card ≤ fails.card := by
        refine Finset.card_le_card ?_
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [Finset.card_pair hne] at hcard
      omega
    have hoff : ∀ x y : Fin 5, x ≠ y →
        xor4 (ha x) = edgeSign x ∧ xor4 (hb y) = edgeSign y ∧
          ha x (orderFun x y) = hb y (orderFun y x) := by
      intro x y hxy
      have hmem := honly (x, y) (fun h => hxy (by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact h1.trans h2.symm))
      simp only [fails, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hP_iff, hxy,
        ↓reduceIte] at hmem
      exact hmem
    have hsym_ne : ∀ x : Fin 5, x ≠ x₀ → ha x = hb x := by
      intro x hx
      have hmem := honly (x, x) (fun h => hx (congrArg Prod.fst h))
      simp only [fails, Finset.mem_filter, Finset.mem_univ, true_and, not_not, hP_iff,
        ↓reduceIte] at hmem
      exact hmem.2.2
    let M : Fin 5 → Fin 5 → Bool := fun x y => ha x (orderFun x y)
    have hM_row : ∀ x : Fin 5, xor4 (fun j => M x (otherEdge x j)) = edgeSign x := by
      intro x
      have hfun : (fun j => M x (otherEdge x j)) = ha x := by
        funext j; simp only [M, orderFun_otherEdge]
      rw [hfun]
      exact (hoff x (otherEdge x 0) (otherEdge_ne x 0).symm).1
    have hM_col : xor4 (fun j => M (otherEdge x₀ j) x₀) = edgeSign x₀ := by
      have hfun : (fun j => M (otherEdge x₀ j) x₀) = hb x₀ := by
        funext j
        have hne : otherEdge x₀ j ≠ x₀ := otherEdge_ne x₀ j
        have := (hoff (otherEdge x₀ j) x₀ hne).2.2
        simpa only [M, orderFun_otherEdge] using this
      rw [hfun]
      exact (hoff (otherEdge x₀ 0) x₀ (otherEdge_ne x₀ 0)).2.1
    have hM_sym : ∀ x y : Fin 5, x ≠ x₀ → y ≠ x₀ → x ≠ y → M x y = M y x := by
      intro x y hx hy hxy
      calc
        M x y = hb y (orderFun y x) := (hoff x y hxy).2.2
        _ = ha y (orderFun y x) := by rw [hsym_ne y hy]
        _ = M y x := rfl
    let M' : Fin 5 → Fin 5 → Bool := fun x y => if x = x₀ then M y x₀ else M x y
    have hM'_row : ∀ x : Fin 5, xor4 (fun j => M' x (otherEdge x j)) = edgeSign x := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        simpa only [M', ↓reduceIte] using hM_col
      · simpa only [M', ite_eq_right hx] using hM_row x
    obtain ⟨x, y, hxy, hne⟩ := xor_all_distinct_table M' hM'_row
    by_cases hx : x = x₀
    · subst hx
      have hy : y ≠ x := hxy.symm
      exact hne (by simp [M', hy])
    · by_cases hy : y = x₀
      · subst hy
        exact hne (by simp [M', hx])
      · exact hne (by simp [M', hx, hy, hM_sym x y hx hy hxy])

/-- Every deterministic strategy wins the full `5 × 5` magic pentagram game with probability
at most `23/25`. -/
theorem fullMagicPentagramGame_winProb_le (ha hb : Fin 5 → Fin 4 → Bool) :
    fullMagicPentagramGame.winProb ha hb ≤ 23 / 25 := by
  classical
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum :
      ∑ q : Fin 5 × Fin 5,
        (if q ∈ {q | fullMagicPentagramGame.accepts q.1 q.2 (ha q.1) (hb q.2)}
         then (fullMagicPentagramGame.questions q).toReal else 0) =
      ((Finset.univ.filter fun q : Fin 5 × Fin 5 =>
        fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2 (ha q.1) (hb q.2)).card :
          ℝ) * (1 / 25) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hqval : (fullMagicPentagramGame.questions q).toReal = 1 / 25 := by
      simp only [fullMagicPentagramGame, fullGeneralizedMagicPentagramGame,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
      norm_num
    have hiff : (q ∈ {q | fullMagicPentagramGame.accepts q.1 q.2 (ha q.1) (hb q.2)}) ↔
        fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2 (ha q.1) (hb q.2) :=
      Iff.rfl
    rw [if_congr hiff hqval rfl]
    split_ifs <;> norm_num
  rw [hsum]
  have hle : ((Finset.univ.filter fun q : Fin 5 × Fin 5 =>
      fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2 (ha q.1) (hb q.2)).card :
        ℝ) ≤ 23 := by
    exact_mod_cast card_fullMagicPentagramGame_accepts_le ha hb
  linarith

/-- The full `5 × 5` magic pentagram game has classical value exactly `23/25` (strictly less
than `19/20`). -/
theorem fullMagicPentagramGame_value_eq : fullMagicPentagramGame.value = 23 / 25 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb =>
    fullMagicPentagramGame_winProb_le ha hb) ?_
  have hw : fullMagicPentagramGame.winProb symmetricStrategyWitness symmetricStrategyWitness =
      23 / 25 := by
    classical
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hsum :
        ∑ q : Fin 5 × Fin 5,
          (if q ∈ {q | fullMagicPentagramGame.accepts q.1 q.2
              (symmetricStrategyWitness q.1) (symmetricStrategyWitness q.2)}
           then (fullMagicPentagramGame.questions q).toReal else 0) =
        ((Finset.univ.filter fun q : Fin 5 × Fin 5 =>
          fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2
            (symmetricStrategyWitness q.1) (symmetricStrategyWitness q.2)).card : ℝ) *
          (1 / 25) := by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hqval : (fullMagicPentagramGame.questions q).toReal = 1 / 25 := by
        simp only [fullMagicPentagramGame, fullGeneralizedMagicPentagramGame,
          Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin]
        norm_num
      have hiff : (q ∈ {q | fullMagicPentagramGame.accepts q.1 q.2
            (symmetricStrategyWitness q.1) (symmetricStrategyWitness q.2)}) ↔
          fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2
            (symmetricStrategyWitness q.1) (symmetricStrategyWitness q.2) := Iff.rfl
      rw [if_congr hiff hqval rfl]
      split_ifs <;> norm_num
    rw [hsum]
    have hcard :
        (Finset.univ.filter fun q : Fin 5 × Fin 5 =>
          fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2
            (symmetricStrategyWitness q.1) (symmetricStrategyWitness q.2)).card = 23 := by
      decide
    rw [hcard]
    norm_num
  exact hw ▸ fullMagicPentagramGame.winProb_le_value _ _

/-- Factorized-parameter reduction: if `α, β` split into Alice and Bob factors `α_A ⊕ α_B`,
`β_A ⊕ β_B`, then any pair `(ha, hb)` satisfies `fullGeneralizedAccepts` on at most `23` of the
`25` pairs in `Fin 5 × Fin 5`. This is the exact combinatorial core of Lemma 1. -/
theorem card_fullGeneralizedAccepts_factorized_le
    (ha hb : Fin 5 → Fin 4 → Bool)
    (αA βA αB βB : Fin 5 → Fin 3 → Bool) :
    (Finset.univ.filter fun q : Fin 5 × Fin 5 =>
      fullGeneralizedAccepts
        (fun s => αA q.1 s ^^ αB q.2 s) (fun s => βA q.1 s ^^ βB q.2 s)
        q.1 q.2 (ha q.1) (hb q.2)).card ≤ 23 := by
  let ha' : Fin 5 → Fin 4 → Bool := fun x j =>
    ha x j ^^ paramSign x (otherEdge x j) (αA x) (βA x)
  let hb' : Fin 5 → Fin 4 → Bool := fun y j =>
    hb y j ^^ paramSign y (otherEdge y j) (αB y) (βB y)
  have hsub :
      (Finset.univ.filter fun q : Fin 5 × Fin 5 =>
        fullGeneralizedAccepts
          (fun s => αA q.1 s ^^ αB q.2 s) (fun s => βA q.1 s ^^ βB q.2 s)
          q.1 q.2 (ha q.1) (hb q.2)) ⊆
      (Finset.univ.filter fun q : Fin 5 × Fin 5 =>
        fullGeneralizedAccepts (fun _ => false) (fun _ => false) q.1 q.2 (ha' q.1) (hb' q.2)) := by
    intro ⟨x, y⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    change fullMagicPentagramGame.accepts x y (ha' x) (hb' y)
    rw [fullMagicPentagramGame_accepts_iff]
    obtain ⟨hpa, hpb, hcond⟩ := hq
    have hxor_shift (u : Fin 5) (f : Fin 4 → Bool) (α β : Fin 3 → Bool) :
        xor4 (fun j => f j ^^ paramSign u (otherEdge u j) α β) = xor4 f := by
      rw [xor4_xor, xor4_paramSign_hyperedge, Bool.xor_false]
    refine ⟨(hxor_shift x (ha x) (αA x) (βA x)).trans hpa,
      (hxor_shift y (hb y) (αB y) (βB y)).trans hpb, ?_⟩
    have hxor_rearr : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by
      decide
    split_ifs with hxy
    · subst hxy
      simp only [↓reduceIte] at hcond
      funext j
      have hj := hcond j
      rw [paramSign_xor] at hj
      exact hxor_rearr _ _ _ _ hj
    · simp only [hxy, ↓reduceIte] at hcond
      rw [paramSign_xor] at hcond
      simp only [ha', hb', otherEdge_orderFun hxy, otherEdge_orderFun (Ne.symm hxy)]
      rw [paramSign_comm y x (αB y) (βB y)]
      exact hxor_rearr _ _ _ _ hcond
  exact (Finset.card_le_card hsub).trans (card_fullMagicPentagramGame_accepts_le ha' hb')

end Papers.arxiv_2209_15188
