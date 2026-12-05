module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.UpperHalf
public import PaperLib.InformationTheory.Coding.ProjectiveHamming

import TauCeti.InformationTheory.Coding.MinimumDistance.Operations
import TauCeti.InformationTheory.Coding.ParityExtension

/-!
# Upper-Half Realizations, Plotkin Comparison, and Section 3.1 Boundary Notes

This module formalizes the binary simplex code and punctured binary simplex code realizations of
the upper-half Delsarte LP optimum, the comparison between the Delsarte LP objective value and
the binary Plotkin bounds (`\label{remark:plotkin}`), and explicit counterexamples witnessing the
three boundary statement discrepancies in Section 3.1 of Rupert Li, *Unique Optima of the
Delsarte Linear Program*, `arXiv:2204.06090`
(`unique_optimum_LP.tex`, lines 295–375).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2204.06090».simplexCode_isPrimalOptimal`,
  `Papers.«arxiv-2204.06090».simplexCode_realizes_upperHalf`: binary simplex code
  `TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2)` (`2 ≤ r`) as the Euclidean dual of the
  projective Hamming code realizing the even upper-half optimum at
  `(2 ^ r - 1, 2 ^ (r - 1))` with support `{2 ^ (r - 1)}`, and its single-coordinate puncture
  realizing the odd upper-half optimum at `(2 ^ r - 2, 2 ^ (r - 1) - 1)`.
- `Papers.«arxiv-2204.06090».plotkin_lp_comparison`,
  `Papers.«arxiv-2204.06090».plotkin_optimalValue_comparison`: comparison of `optimalValue n d`
  and binary code cardinalities against the even and odd binary Plotkin bounds for `n < 2 * d`,
  including exact characterization `optimalValue n d < 2d / (2d - n) ↔ d < n` for odd `d`.
- `Papers.«arxiv-2204.06090».erratum_remark_3_3_strict_ineq`,
  `Papers.«arxiv-2204.06090».erratum_theorem_3_1_even_dual_piecewise`,
  `Papers.«arxiv-2204.06090».erratum_theorem_3_1_odd_dual_piecewise`: explicit counterexamples to
  strict inequality at `d = n` in `\label{remark:plotkin}` and to the non-overlapping piecewise
  dual formulas at `(n, d) = (2, 2)` and `(n, d) = (1, 1)`.

## Formalization notes

1. **Boundary-index overlap in the piecewise dual certificates** (Section 3.1, lines 295 and 333
   of `unique_optimum_LP.tex`, `arXiv:2204.06090v2`): the literal piecewise cases separate `j = 1`
   and `j = n - 1` (even `d`) and `j ∈ {1, n}` (odd `d`), omitting the summed multiplicity when
   `1 = n - 1` at `(2, 2)` and when `1 = n` at `(1, 1)`. Witnessed by
   `erratum_theorem_3_1_even_dual_piecewise` and `erratum_theorem_3_1_odd_dual_piecewise`.
2. **Strict inequality in the odd Plotkin LP comparison at `d = n`** (Section 3.1,
   `\label{remark:plotkin}`, line 374 of `unique_optimum_LP.tex`, `arXiv:2204.06090v2`):
   `(2d + 2)/(2d - n + 1)` equals `2d/(2d - n) = 2` when `d = n`, with strict inequality `<`
   holding iff `d < n`. Witnessed at `(3, 3)` by `erratum_remark_3_3_strict_ineq` and repaired in
   `plotkin_lp_comparison` and `plotkin_optimalValue_comparison`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Binary Simplex Code and Punctured Simplex Code Realizations -/

section SimplexExample

private lemma geom_sum_two (r : ℕ) : ∑ i ∈ Finset.range r, 2 ^ i = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    omega

private lemma lt_two_pow_sub_one_of_two_le {r : ℕ} (hr2 : 2 ≤ r) : r < 2 ^ r - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr2
  induction m with
  | zero => norm_num
  | succ k ih =>
    have ih' := ih (Nat.le_add_right 2 k)
    rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ']
    omega

private lemma isPrimalOptimal_cast_codeDistDist {ι : Type*} [Fintype ι]
    {B : Finset (ι → ZMod 2)} {C : Set (ι → ZMod 2)} (hBC : (B : Set (ι → ZMod 2)) = C)
    {n d : ℕ} (hn : Fintype.card ι = n) (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hup : n - d < 2 * ((d + 1) / 2)) (hdist : C.hammingMinDist = d)
    (hobj : (B.card : ℝ) = optimalValue n d) :
    IsPrimalOptimal n d
        (fun i : Fin (n + 1) ↦ codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) ∧
      ∀ i : Fin (n + 1),
        codeDistDist B (i.cast (congrArg (· + 1) hn.symm)) = upperHalfPrimalOpt n d i := by
  have hB_nt : (B : Set (ι → ZMod 2)).Nontrivial := by
    rw [hBC, ← Set.hammingMinDist_pos_iff, hdist]
    omega
  have hB_q : IsQuasicode (Fintype.card ι) d (codeDistDist B) :=
    codeDistDist_isQuasicode_of_hammingMinDist (ZMod.card 2) hB_nt (by rw [hBC, hdist])
  have hA_q : IsQuasicode n d
      (fun i : Fin (n + 1) ↦ codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) := by
    subst hn; simpa using hB_q
  have hB_ne : B.Nonempty := let ⟨x, hx, _⟩ := hB_nt; ⟨x, hx⟩
  have hA_obj : primalObj
      (fun i : Fin (n + 1) ↦ codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) =
      optimalValue n d := by
    have hcast : primalObj
        (fun i : Fin (n + 1) ↦ codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) =
        primalObj (codeDistDist B) := by subst hn; simp
    rw [hcast, primalObj_codeDistDist hB_ne, hobj]
  have huniq := unique_optimum_upper_half hd1 hdn hup
  have hopt : IsPrimalOptimal n d
      (fun i : Fin (n + 1) ↦ codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) := by
    rw [isPrimalOptimal_iff]
    refine ⟨hA_q, fun A' hA' ↦ ?_⟩
    rw [hA_obj, optimalValue_upper_half hd1 hdn hup, ← primalObj_upperHalfPrimalOpt hd1 hdn hup]
    exact huniq.1.le_primalObj hA'
  exact ⟨hopt, fun i ↦ congrFun (huniq.2.2.1 _ hopt) i⟩

/-- Binary simplex codes `simplexCode (ZMod 2) (Fin r → ZMod 2)` (`2 ≤ r`) attain the even
upper-half Delsarte optimum at `(n, d) = (2 ^ r - 1, 2 ^ (r - 1))`, and puncturing at any
projective point `p₀` yields a code attaining the odd upper-half Delsarte optimum at
`(n', d') = (2 ^ r - 2, 2 ^ (r - 1) - 1)`. -/
theorem simplexCode_isPrimalOptimal {r : ℕ} (hr2 : 2 ≤ r)
    [Fintype (Projectivization (ZMod 2) (Fin r → ZMod 2))]
    [DecidableEq (Projectivization (ZMod 2) (Fin r → ZMod 2))]
    [Fintype (TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2) :
      Set (Projectivization (ZMod 2) (Fin r → ZMod 2) → ZMod 2))]
    (p₀ : Projectivization (ZMod 2) (Fin r → ZMod 2))
    [Fintype (TauCeti.punctureAt (TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2)) p₀ :
      Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) (Fin r → ZMod 2))) → ZMod 2))] :
    let V := Fin r → ZMod 2
    let C := TauCeti.simplexCode (ZMod 2) V
    let B := (C : Set (Projectivization (ZMod 2) V → ZMod 2)).toFinset
    let C' := TauCeti.punctureAt C p₀
    let B' := (C' : Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) → ZMod 2)).toFinset
    Fintype.card (Projectivization (ZMod 2) V) = 2 ^ r - 1 ∧
      B.card = 2 ^ r ∧
      (C : Set (Projectivization (ZMod 2) V → ZMod 2)).hammingMinDist = 2 ^ (r - 1) ∧
      (∀ hn : Fintype.card (Projectivization (ZMod 2) V) = 2 ^ r - 1,
        IsPrimalOptimal (2 ^ r - 1) (2 ^ (r - 1))
          (fun i : Fin ((2 ^ r - 1) + 1) ↦ codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) ∧
          ∀ i : Fin ((2 ^ r - 1) + 1),
            codeDistDist B (i.cast (congrArg (· + 1) hn.symm)) =
              upperHalfPrimalOpt (2 ^ r - 1) (2 ^ (r - 1)) i) ∧
      Fintype.card ({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) = 2 ^ r - 2 ∧
      B'.card = 2 ^ r ∧
      (C' : Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) → ZMod 2)).hammingMinDist =
        2 ^ (r - 1) - 1 ∧
      (∀ hn' : Fintype.card ({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) = 2 ^ r - 2,
        IsPrimalOptimal (2 ^ r - 2) (2 ^ (r - 1) - 1)
          (fun i : Fin ((2 ^ r - 2) + 1) ↦
            codeDistDist B' (i.cast (congrArg (· + 1) hn'.symm))) ∧
          ∀ i : Fin ((2 ^ r - 2) + 1),
            codeDistDist B' (i.cast (congrArg (· + 1) hn'.symm)) =
              upperHalfPrimalOpt (2 ^ r - 2) (2 ^ (r - 1) - 1) i) := by
  intro V C B C' B'
  have : Nontrivial V := by
    refine ⟨⟨0, Pi.single ⟨0, by omega⟩ 1, fun h ↦ zero_ne_one (α := ZMod 2) ?_⟩⟩
    exact by simpa [V] using congrFun h ⟨0, by omega⟩
  have hfr : Module.finrank (ZMod 2) V = r := Module.finrank_fin_fun (ZMod 2)
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hP_card : Fintype.card (Projectivization (ZMod 2) V) = 2 ^ r - 1 := by
    obtain ⟨hdim, -, -, -⟩ := TauCeti.parameters_projectiveHammingCode_fin (F := ZMod 2) hr2
    have hdim' := TauCeti.finrank_projectiveHammingCode (F := ZMod 2) (V := V)
    rw [hcard2, geom_sum_two] at hdim
    rw [hfr] at hdim'
    have heq : Fintype.card (Projectivization (ZMod 2) V) - r = (2 ^ r - 1) - r :=
      hdim'.symm.trans hdim
    have hlt := lt_two_pow_sub_one_of_two_le hr2
    omega
  have hB_card : B.card = 2 ^ r := by
    dsimp only [B, C]
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, SetLike.coe_sort_coe,
      TauCeti.natCard_simplexCode, hcard2, hfr]
  have hC_dist : (C : Set (Projectivization (ZMod 2) V → ZMod 2)).hammingMinDist =
      2 ^ (r - 1) := by
    dsimp only [C]
    rw [TauCeti.hammingMinDist_simplexCode, hcard2, hfr]
  have hr_pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
  have hpow_ge2 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP'_card : Fintype.card ({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) = 2 ^ r - 2 := by
    have hs : Fintype.card ({p₀} : Set (Projectivization (ZMod 2) V)) = 1 := by simp
    rw [Fintype.card_compl_set, hP_card, hs]
    omega
  have hB'_card : B'.card = 2 ^ r := by
    have hdimC' : Module.finrank (ZMod 2) C' = Module.finrank (ZMod 2) C :=
      TauCeti.finrank_punctureAt_eq C p₀ (by rw [hC_dist]; exact hpow_ge2)
    have hdimC : Module.finrank (ZMod 2) C = r := by
      dsimp only [C]; rw [TauCeti.finrank_simplexCode, hfr]
    dsimp only [B']
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, SetLike.coe_sort_coe,
      Module.natCard_eq_pow_finrank (K := ZMod 2), hdimC', hdimC, Nat.card_eq_fintype_card, hcard2]
  have hC'_dist :
      (C' : Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) → ZMod 2)).hammingMinDist =
        2 ^ (r - 1) - 1 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp p₀.rep_ne_zero
    let φ : Module.Dual (ZMod 2) V := LinearMap.proj k
    let w : Projectivization (ZMod 2) V → ZMod 2 := TauCeti.projectiveEvalLinearMap (ZMod 2) V φ
    have hwC : w ∈ C := (TauCeti.mem_simplexCode (ZMod 2) V).mpr ⟨φ, rfl⟩
    have hwp : w p₀ ≠ 0 := fun h ↦ hk (by simpa [w, φ, V] using h)
    have hw0 : w ≠ 0 := fun h ↦ hwp (by simp [h])
    have hwnorm : hammingNorm w =
        (C : Set (Projectivization (ZMod 2) V → ZMod 2)).hammingMinDist := by
      rw [hC_dist, TauCeti.hammingNorm_eq_of_mem_simplexCode hwC hw0, hcard2, hfr]
    have hadd := TauCeti.hammingMinDist_punctureAt_add_one_eq C p₀
      (by rw [hC_dist]; exact hpow_ge2) hwC hwnorm hwp
    dsimp only [C'] at ⊢
    rw [hC_dist] at hadd
    omega
  have hev : Even (2 ^ (r - 1)) := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ r - 1), pow_succ']
    exact even_two_mul _
  refine ⟨hP_card, hB_card, hC_dist, fun hn ↦ ?_, hP'_card, hB'_card, hC'_dist, fun hn' ↦ ?_⟩
  · have hdn : 2 ^ (r - 1) ≤ 2 ^ r - 1 := by omega
    have hup : (2 ^ r - 1) - 2 ^ (r - 1) < 2 * ((2 ^ (r - 1) + 1) / 2) := by
      rw [upper_half_cond_iff hdn]; simp [hev]; omega
    have hval : (B.card : ℝ) = optimalValue (2 ^ r - 1) (2 ^ (r - 1)) := by
      rw [hB_card, optimalValue_upper_half (by omega) hdn hup]
      simp only [hev, ↓reduceIte]
      have hsub : ((2 ^ r - 1 : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ r), Nat.cast_one]
      have hrp : ((2 ^ r : ℕ) : ℝ) = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast hr_pow
      rw [hsub, hrp]
      ring
    exact isPrimalOptimal_cast_codeDistDist (Set.coe_toFinset _) hn (by omega) hdn hup hC_dist hval
  · have hdn : 2 ^ (r - 1) - 1 ≤ 2 ^ r - 2 := by omega
    have hodd : ¬ Even (2 ^ (r - 1) - 1) := by
      rcases hev with ⟨m, hm⟩
      rw [Nat.not_even_iff_odd]
      exact ⟨m - 1, by omega⟩
    have hup : (2 ^ r - 2) - (2 ^ (r - 1) - 1) < 2 * (((2 ^ (r - 1) - 1) + 1) / 2) := by
      rw [upper_half_cond_iff hdn]; simp [hodd]; omega
    have hval : (B'.card : ℝ) = optimalValue (2 ^ r - 2) (2 ^ (r - 1) - 1) := by
      rw [hB'_card, optimalValue_upper_half (by omega) hdn hup]
      simp only [hodd, ↓reduceIte]
      have hsub1 : ((2 ^ r - 2 : ℕ) : ℝ) = ((2 ^ r : ℕ) : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ r), Nat.cast_ofNat]
      have hsub2 : ((2 ^ (r - 1) - 1 : ℕ) : ℝ) = ((2 ^ (r - 1) : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (r - 1)), Nat.cast_one]
      have hrp : ((2 ^ r : ℕ) : ℝ) = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast hr_pow
      rw [hsub1, hsub2, hrp]
      ring
    exact isPrimalOptimal_cast_codeDistDist (Set.coe_toFinset _) hn' (by omega) hdn hup hC'_dist
      hval

/-- Unconditional existence of finite instances and a base projective point witnessing that
`TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2)` (`2 ≤ r`) is the Euclidean dual of
`TauCeti.projectiveHammingCode (ZMod 2) (Fin r → ZMod 2)`, realizes the even upper-half optimum
with support `{2 ^ (r - 1)}`, and yields an odd upper-half realization upon puncturing. -/
theorem simplexCode_realizes_upperHalf {r : ℕ} (hr2 : 2 ≤ r) :
    ∃ (instF : Fintype (Projectivization (ZMod 2) (Fin r → ZMod 2)))
      (instD : DecidableEq (Projectivization (ZMod 2) (Fin r → ZMod 2)))
      (instS : Fintype (TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2) :
        Set (Projectivization (ZMod 2) (Fin r → ZMod 2) → ZMod 2)))
      (p₀ : Projectivization (ZMod 2) (Fin r → ZMod 2))
      (instP : Fintype (TauCeti.punctureAt (TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2)) p₀ :
        Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) (Fin r → ZMod 2))) → ZMod 2))),
      let V := Fin r → ZMod 2
      let C := TauCeti.simplexCode (ZMod 2) V
      let B := @Set.toFinset (Projectivization (ZMod 2) V → ZMod 2) C instS
      let C' := TauCeti.punctureAt C p₀
      let B' := @Set.toFinset (({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) → ZMod 2) C' instP
      Submodule.euclideanDual (TauCeti.projectiveHammingCode (ZMod 2) V) = C ∧
        @Fintype.card (Projectivization (ZMod 2) V) instF = 2 ^ r - 1 ∧
        B.card = 2 ^ r ∧
        (C : Set (Projectivization (ZMod 2) V → ZMod 2)).hammingMinDist = 2 ^ (r - 1) ∧
        (∀ hn : @Fintype.card (Projectivization (ZMod 2) V) instF = 2 ^ r - 1,
          IsPrimalOptimal (2 ^ r - 1) (2 ^ (r - 1))
            (fun i : Fin ((2 ^ r - 1) + 1) ↦
              codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) ∧
          quasicodeSupport
            (fun i : Fin ((2 ^ r - 1) + 1) ↦
              codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) = {2 ^ (r - 1)}) ∧
        @Fintype.card ({p₀}ᶜ : Set (Projectivization (ZMod 2) V))
          (@Subtype.fintype _ _ (fun x ↦ @Set.decidableCompl _ {p₀} x (instD x p₀)) instF) =
          2 ^ r - 2 ∧
        B'.card = 2 ^ r ∧
        (C' : Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) V)) → ZMod 2)).hammingMinDist =
          2 ^ (r - 1) - 1 ∧
        (∀ hn' : @Fintype.card ({p₀}ᶜ : Set (Projectivization (ZMod 2) V))
            (@Subtype.fintype _ _ (fun x ↦ @Set.decidableCompl _ {p₀} x (instD x p₀)) instF) =
            2 ^ r - 2,
          IsPrimalOptimal (2 ^ r - 2) (2 ^ (r - 1) - 1)
            (fun i : Fin ((2 ^ r - 2) + 1) ↦
              codeDistDist B' (i.cast (congrArg (· + 1) hn'.symm))) ∧
          ∀ i : Fin ((2 ^ r - 2) + 1),
            codeDistDist B' (i.cast (congrArg (· + 1) hn'.symm)) =
              upperHalfPrimalOpt (2 ^ r - 2) (2 ^ (r - 1) - 1) i) := by
  have : Finite (Projectivization (ZMod 2) (Fin r → ZMod 2)) :=
    @Finite.of_surjective { v : Fin r → ZMod 2 // v ≠ 0 }
      (Projectivization (ZMod 2) (Fin r → ZMod 2)) Subtype.finite
      (fun x ↦ Projectivization.mk (ZMod 2) x.1 x.2)
      (fun p ↦ ⟨⟨p.rep, p.rep_ne_zero⟩, p.mk_rep⟩)
  let instF : Fintype (Projectivization (ZMod 2) (Fin r → ZMod 2)) := Fintype.ofFinite _
  let instD : DecidableEq (Projectivization (ZMod 2) (Fin r → ZMod 2)) := Classical.decEq _
  let instS : Fintype (TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2) :
      Set (Projectivization (ZMod 2) (Fin r → ZMod 2) → ZMod 2)) :=
    Fintype.ofFinite _
  let v₀ : Fin r → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have hv₀ : v₀ ≠ 0 := fun h ↦
    zero_ne_one (α := ZMod 2) (by simpa [v₀] using congrFun h ⟨0, by omega⟩)
  let p₀ : Projectivization (ZMod 2) (Fin r → ZMod 2) :=
    Projectivization.mk (ZMod 2) v₀ hv₀
  let instP : Fintype
      (TauCeti.punctureAt (TauCeti.simplexCode (ZMod 2) (Fin r → ZMod 2)) p₀ :
        Set (({p₀}ᶜ : Set (Projectivization (ZMod 2) (Fin r → ZMod 2))) → ZMod 2)) :=
    Fintype.ofFinite _
  refine ⟨instF, instD, instS, p₀, instP, ?_⟩
  intro V C B C' B'
  have hopt := @simplexCode_isPrimalOptimal r hr2 instF instD instS p₀ instP
  rcases hopt with ⟨hP_card, hB_card, hC_dist, hB_opt, hP'_card, hB'_card, hC'_dist, hB'_opt⟩
  have hr_pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ']
  have hpow_ge2 : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hev : Even (2 ^ (r - 1)) := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ r - 1), pow_succ']
    exact even_two_mul _
  refine ⟨@TauCeti.euclideanDual_projectiveHammingCode (ZMod 2) V _ _ _ instF,
    hP_card, hB_card, hC_dist, fun hn ↦ ?_, hP'_card, hB'_card, hC'_dist, fun hn' ↦ ?_⟩
  · refine ⟨(hB_opt hn).1, ?_⟩
    have hfun : (fun i : Fin ((2 ^ r - 1) + 1) ↦
        codeDistDist B (i.cast (congrArg (· + 1) hn.symm))) =
        upperHalfPrimalOpt (2 ^ r - 1) (2 ^ (r - 1)) :=
      funext (hB_opt hn).2
    rw [hfun]
    have hdn : 2 ^ (r - 1) ≤ 2 ^ r - 1 := by omega
    have hup : (2 ^ r - 1) - 2 ^ (r - 1) < 2 * ((2 ^ (r - 1) + 1) / 2) := by
      rw [upper_half_cond_iff hdn]; simp [hev]; omega
    rw [upperHalfPrimalOpt_support_eq (by omega) hdn hup]
    simp [hev]
  · exact hB'_opt hn'

end SimplexExample

/-! ### Plotkin Bound Comparison and Boundary Discrepancy Witnesses -/

section PlotkinAndErrata

private lemma div_two_mul_sub_antitone {m a b : ℕ} (hma : m < 2 * a) (hab : a ≤ b) :
    b / (2 * b - m) ≤ a / (2 * a - m) := by
  have hbpos : 0 < 2 * b - m := by omega
  have hba : b * (2 * a - m) ≤ a * (2 * b - m) := by
    zify [hma.le, show m ≤ 2 * b by omega]
    nlinarith
  have hmul : (b / (2 * b - m)) * (2 * a - m) * (2 * b - m) ≤ a * (2 * b - m) := by
    have hq : (b / (2 * b - m)) * (2 * b - m) ≤ b := Nat.div_mul_le_self b (2 * b - m)
    calc
      (b / (2 * b - m)) * (2 * a - m) * (2 * b - m)
        = (b / (2 * b - m)) * (2 * b - m) * (2 * a - m) := by ring
      _ ≤ b * (2 * a - m) := Nat.mul_le_mul_right _ hq
      _ ≤ a * (2 * b - m) := hba
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_of_mul_le_mul_right hmul hbpos)

private lemma div_mul_sub_le_optimalValue_cast {a den : ℕ} (hden : 0 < den) :
    ((2 * (a / den) : ℕ) : ℝ) ≤ (2 * (a : ℝ)) / (den : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hden)]
  exact_mod_cast (by have := Nat.div_mul_le_self a den; linarith : (2 * (a / den)) * den ≤ 2 * a)

private lemma odd_plotkin_natCard_le {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {C : Set (ι → α)} (hodd : Odd C.hammingMinDist)
    (hplotkin : Fintype.card ι < 2 * C.hammingMinDist) :
    Nat.card C ≤ 2 * ((C.hammingMinDist + 1) / (2 * C.hammingMinDist - Fintype.card ι + 1)) := by
  set n := Fintype.card ι
  set d := C.hammingMinDist
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  let e : α ≃ ZMod 2 := Fintype.equivOfCardEq (hα.trans hcard2.symm)
  let extWord : (ι → α) → (Option ι → ZMod 2) := fun x ↦ TauCeti.parityExtend (F := ZMod 2) (e ∘ x)
  have hext_inj : Function.Injective extWord := fun x y hxy ↦ funext fun i ↦
    e.injective (congrFun (TauCeti.parityExtend_injective hxy) i)
  have hext_nt : (extWord '' C).Nontrivial :=
    (Set.hammingMinDist_pos_iff.mp (by omega : 0 < d)).image hext_inj
  have hdiff_zmod (a b : ZMod 2) : (if a ≠ b then (1 : ZMod 2) else 0) = a - b := by
    fin_cases a <;> fin_cases b <;> decide
  have hpar_dist (x y : ι → α) :
      (hammingDist x y : ZMod 2) = (∑ i : ι, e (x i)) - (∑ i : ι, e (y i)) := by
    have hhd : hammingDist x y = ∑ i : ι, if e (x i) ≠ e (y i) then 1 else 0 := by
      rw [hammingDist, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e.injective.ne_iff]
    rw [hhd, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hdiff_zmod, Finset.sum_sub_distrib]
  have hdist_split (x y : ι → α) :
      hammingDist (extWord x) (extWord y) =
        (if (∑ i : ι, e (x i)) ≠ (∑ i : ι, e (y i)) then 1 else 0) + hammingDist x y := by
    rw [hammingDist, Finset.card_filter, Fintype.sum_option]
    have hnone : (if extWord x none ≠ extWord y none then 1 else 0) =
        if (∑ i : ι, e (x i)) ≠ (∑ i : ι, e (y i)) then 1 else 0 := by
      simp [extWord, TauCeti.parityExtend_none]
    have htail : ∑ i : ι, (if extWord x (some i) ≠ extWord y (some i) then 1 else 0) =
        hammingDist x y := by
      rw [hammingDist, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [extWord, TauCeti.parityExtend_some, e.injective.ne_iff]
    rw [hnone, htail]
  have hd_ext : d + 1 ≤ (extWord '' C).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff hext_nt]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hdx : d ≤ hammingDist x y := Set.hammingMinDist_le hx hy (fun h ↦ hxy (congrArg extWord h))
    rw [hdist_split x y]
    by_cases hev_dist : Even (hammingDist x y)
    · have hneq : d ≠ hammingDist x y := fun heq ↦
        (Nat.not_even_iff_odd.mpr hodd) (heq ▸ hev_dist)
      omega
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev_dist
      have hne0 : (hammingDist x y : ZMod 2) ≠ 0 := by
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [hk, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
        exact one_ne_zero
      have hne_sum : (∑ i : ι, e (x i)) ≠ (∑ i : ι, e (y i)) := fun heq ↦
        hne0 (by rw [hpar_dist, heq, sub_self])
      split_ifs
      omega
  have hplot := TauCeti.plotkin_binary_natCard_le (C := extWord '' C) hcard2
    (by rw [Fintype.card_option]; omega)
  rw [Nat.card_image_of_injective hext_inj C, Fintype.card_option] at hplot
  have hmono := div_two_mul_sub_antitone (m := n + 1) (a := d + 1)
    (b := (extWord '' C).hammingMinDist) (by omega) hd_ext
  rw [show 2 * (d + 1) - (n + 1) = 2 * d - n + 1 by omega] at hmono
  exact hplot.trans (Nat.mul_le_mul_left 2 hmono)

/-- Delsarte LP optimal value in the Plotkin range `1 ≤ d ≤ n < 2 * d`: `optimalValue n d` equals
`2d / (2d - n)` for even `d`, and `(2d + 2) / (2d - n + 1) ≤ 2d / (2d - n)` for odd `d`, with
strict inequality `<` holding if and only if `d < n`. -/
theorem plotkin_lp_comparison {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hplotkin : n < 2 * d) :
    (Even d → optimalValue n d = (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ))) ∧
      (Odd d →
        optimalValue n d = (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) ∧
          (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) ≤
            (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) ∧
          (optimalValue n d < (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) ↔ d < n)) := by
  have hup_even : Even d → n - d < 2 * ((d + 1) / 2) := fun hev ↦ by
    rw [upper_half_cond_iff hdn]
    simpa [hev] using hplotkin
  have hup_odd : Odd d → n - d < 2 * ((d + 1) / 2) := fun hodd ↦ by
    rw [upper_half_cond_iff hdn]
    simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
    omega
  constructor
  · intro hev
    rw [optimalValue_upper_half hd1 hdn (hup_even hev)]
    simp [hev]
  · intro hodd
    have hnot : ¬ Even d := Nat.not_even_iff_odd.mpr hodd
    have hval : optimalValue n d = (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) := by
      rw [optimalValue_upper_half hd1 hdn (hup_odd hodd)]
      simp [hnot]
    have hden1 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) := by
      have h : (n : ℝ) < 2 * (d : ℝ) := by exact_mod_cast hplotkin
      linarith
    have hden2 : (0 : ℝ) < 2 * (d : ℝ) - (n : ℝ) + 1 := by linarith
    have hcmp :
        (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) ≤
          (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) := by
      rw [div_le_div_iff₀ hden2 hden1]
      have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
      nlinarith
    have hlt_iff : optimalValue n d < (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) ↔ d < n := by
      rw [hval, div_lt_div_iff₀ hden2 hden1]
      constructor
      · intro hlt
        exact_mod_cast (by linarith : (d : ℝ) < (n : ℝ))
      · intro hdlt
        have hdltR : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdlt
        linarith
    exact ⟨hval, hcmp, hlt_iff⟩

/-- Binary Plotkin integer and Delsarte LP bounds in the range `Fintype.card ι < 2 * d`. When `d`
is even, `optimalValue n d = 2d / (2d - n)`. When `d` is odd,
`Nat.card C ≤ 2 ⌊(d + 1) / (2d - n + 1)⌋` and
`optimalValue n d = (2d + 2) / (2d - n + 1) ≤ 2d / (2d - n)`, with strict inequality `<` holding
if and only if `d < n`. -/
theorem plotkin_optimalValue_comparison {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 2) {C : Set (ι → α)}
    (hplotkin : Fintype.card ι < 2 * C.hammingMinDist) :
    let n := Fintype.card ι
    let d := C.hammingMinDist
    (Even d →
      (Nat.card C : ℝ) ≤ ((2 * (d / (2 * d - n)) : ℕ) : ℝ) ∧
        ((2 * (d / (2 * d - n)) : ℕ) : ℝ) ≤ optimalValue n d ∧
        optimalValue n d = (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ))) ∧
      (Odd d →
        (Nat.card C : ℝ) ≤ ((2 * ((d + 1) / (2 * d - n + 1)) : ℕ) : ℝ) ∧
          ((2 * ((d + 1) / (2 * d - n + 1)) : ℕ) : ℝ) ≤ optimalValue n d ∧
          optimalValue n d = (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) ∧
          (2 * (d : ℝ) + 2) / (2 * (d : ℝ) - (n : ℝ) + 1) ≤
            (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) ∧
          (optimalValue n d < (2 * (d : ℝ)) / (2 * (d : ℝ) - (n : ℝ)) ↔ d < n)) := by
  intro n d
  have hd1 : 1 ≤ d := by omega
  have hdn : d ≤ n := Set.hammingMinDist_le_card
  obtain ⟨hlp_even, hlp_odd⟩ := plotkin_lp_comparison hd1 hdn hplotkin
  constructor
  · intro hev
    have hval := hlp_even hev
    have hle1 : (Nat.card C : ℝ) ≤ ((2 * (d / (2 * d - n)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (TauCeti.plotkin_binary_natCard_le hα hplotkin)
    have hle2 : ((2 * (d / (2 * d - n)) : ℕ) : ℝ) ≤ optimalValue n d := by
      rw [hval]
      have hcast := div_mul_sub_le_optimalValue_cast (a := d) (den := 2 * d - n) (by omega)
      have hsub : ((2 * d - n : ℕ) : ℝ) = 2 * (d : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub hplotkin.le, Nat.cast_mul, Nat.cast_ofNat]
      rwa [hsub] at hcast
    exact ⟨hle1, hle2, hval⟩
  · intro hodd
    obtain ⟨hval, hcmp, hlt_iff⟩ := hlp_odd hodd
    have hle1 : (Nat.card C : ℝ) ≤ ((2 * ((d + 1) / (2 * d - n + 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (odd_plotkin_natCard_le hα hodd hplotkin)
    have hle2 : ((2 * ((d + 1) / (2 * d - n + 1)) : ℕ) : ℝ) ≤ optimalValue n d := by
      rw [hval]
      have hcast := div_mul_sub_le_optimalValue_cast (a := d + 1)
        (den := 2 * d - n + 1) (by omega)
      have hsub : ((2 * d - n + 1 : ℕ) : ℝ) = 2 * (d : ℝ) - (n : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hplotkin.le, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hnum : 2 * ((d + 1 : ℕ) : ℝ) = 2 * (d : ℝ) + 2 := by push_cast; ring
      rwa [hsub, hnum] at hcast
    exact ⟨hle1, hle2, hval, hcmp, hlt_iff⟩

/-- At `(n, d) = (3, 3)` (realized by the binary repetition code), `d = n` is odd and the odd
Plotkin LP value equals `2`, so `(2d + 2)/(2d - n + 1) < 2d/(2d - n)` fails. -/
theorem erratum_remark_3_3_strict_ineq :
    let C : Set (Fin 3 → ZMod 2) := (TauCeti.repetitionCode (ZMod 2) (Fin 3) : Set _)
    Fintype.card (ZMod 2) = 2 ∧
      Fintype.card (Fin 3) = 3 ∧
      C.hammingMinDist = 3 ∧
      Odd 3 ∧
      Fintype.card (Fin 3) < 2 * C.hammingMinDist ∧
      optimalValue 3 3 = (2 * (3 : ℝ) + 2) / (2 * (3 : ℝ) - 3 + 1) ∧
      ¬ ((2 * (3 : ℝ) + 2) / (2 * (3 : ℝ) - 3 + 1) < (2 * (3 : ℝ)) / (2 * (3 : ℝ) - 3)) := by
  intro C
  have hdist : C.hammingMinDist = 3 := by
    refine le_antisymm (Set.hammingMinDist_le_card.trans_eq (Fintype.card_fin 3)) ?_
    have hnt : C.Nontrivial := ⟨fun _ ↦ 0, (TauCeti.mem_repetitionCode _ _).mpr ⟨0, rfl⟩,
      fun _ ↦ 1, (TauCeti.mem_repetitionCode _ _).mpr ⟨1, rfl⟩,
      fun h ↦ zero_ne_one (congrFun h 0)⟩
    refine (Set.le_hammingMinDist_iff hnt).mpr fun x hx y hy hxy ↦ ?_
    obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hx
    obtain ⟨b, rfl⟩ := (TauCeti.mem_repetitionCode _ _).mp hy
    have hab : a ≠ b := fun h ↦ hxy (by rw [h])
    simp [hammingDist, hab]
  have hval : optimalValue 3 3 = (2 * (3 : ℝ) + 2) / (2 * (3 : ℝ) - 3 + 1) := by
    rw [optimalValue_upper_half (n := 3) (d := 3) (by decide) (by decide) (by decide)]
    have hnot : ¬ Even 3 := by decide
    simp [hnot]
  refine ⟨ZMod.card 2, Fintype.card_fin 3, hdist, by decide, ?_, hval, by norm_num⟩
  rw [hdist, Fintype.card_fin]
  decide

/-- At `(n, d) = (2, 2)`, the piecewise dual formula with non-overlapping `j = 1` and `j = n - 1`
branches loses the `j = n - 1` contribution at `j = 1`, violating dual feasibility. -/
theorem erratum_theorem_3_1_even_dual_piecewise :
    let cLit : Fin 3 → ℝ := fun j ↦
      if (j : ℕ) = 0 then 1
      else if (j : ℕ) = 1 then
        (2 * (2 : ℝ) - 2 + 1) / ((2 * (2 : ℝ) - 2) * (2 * (2 : ℝ) - 2 + 2))
      else if (j : ℕ) = 2 - 1 then
        1 / ((2 * (2 : ℝ) - 2) * (2 * (2 : ℝ) - 2 + 2))
      else 0
    1 ≤ 2 ∧ 2 ≤ 2 ∧ Even 2 ∧ 2 - 2 < 2 * ((2 + 1) / 2) ∧
      ¬ IsDelsarteDualFeasible 2 2 cLit ∧ dualObj 2 cLit ≠ optimalValue 2 2 := by
  intro cLit
  have hval : optimalValue 2 2 = 2 := by
    rw [optimalValue_upper_half (n := 2) (d := 2) (by decide) (by decide) (by decide)]
    have hev : Even 2 := by decide
    simp only [hev, ↓reduceIte]
    norm_num
  have hobj : dualObj 2 cLit = 7 / 4 := by
    rw [dualObj_def, Fin.sum_univ_three]
    norm_num [cLit]
  refine ⟨by decide, by decide, by decide, by decide, ?_, by linarith⟩
  intro hc
  have h2 := hc.krawtchouk_sum_nonpos (i := 2) (by decide)
  rw [Fin.sum_univ_three] at h2
  norm_num [cLit, Krawtchouk.tauCeti_two_eval_self] at h2

/-- At `(n, d) = (1, 1)`, the piecewise dual formula assigning `1 / (2d - n + 1)` on `j ∈ {1, n}`
without adding coinciding indicators loses one summand at `j = 1`, violating dual feasibility. -/
theorem erratum_theorem_3_1_odd_dual_piecewise :
    let cLit : Fin 2 → ℝ := fun j ↦
      if (j : ℕ) = 0 then 1
      else if (j : ℕ) = 1 ∨ (j : ℕ) = 1 then 1 / (2 * (1 : ℝ) - 1 + 1)
      else 0
    1 ≤ 1 ∧ 1 ≤ 1 ∧ ¬ Even 1 ∧ 1 - 1 < 2 * ((1 + 1) / 2) ∧
      ¬ IsDelsarteDualFeasible 1 1 cLit ∧ dualObj 1 cLit ≠ optimalValue 1 1 := by
  intro cLit
  have hval : optimalValue 1 1 = 2 := by
    rw [optimalValue_upper_half (n := 1) (d := 1) (by decide) (by decide) (by decide)]
    have hnot : ¬ Even 1 := by decide
    simp only [hnot, ↓reduceIte]
    norm_num
  have hobj : dualObj 1 cLit = 3 / 2 := by
    rw [dualObj_def, Fin.sum_univ_two]
    norm_num [cLit]
  refine ⟨by decide, by decide, by decide, by decide, ?_, by linarith⟩
  intro hc
  have h1 := hc.krawtchouk_sum_nonpos (i := 1) (by decide)
  rw [Fin.sum_univ_two] at h1
  norm_num [cLit, Krawtchouk.tauCeti_two_eval_self] at h1

end PlotkinAndErrata

end Papers.arxiv_2204_06090
