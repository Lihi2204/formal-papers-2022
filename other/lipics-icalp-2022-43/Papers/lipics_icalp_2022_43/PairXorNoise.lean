module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Cohen, Dor Minzer, Shir Peleg, Aaron
   Potechin, and Amnon Ta-Shma, "Expander Random Walks: The General Case and Limitations",
   lipics-icalp-2022-43, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.43. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2022_43.CayleyExpander
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.Tribes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Preliminaries: Noise Operator, Pairwise-XOR Reduction, Tribes Claims, and `AC d`

This module formalizes the reduction and circuit-class infrastructure of Section 6:
- **Definitions 14–15 and Lemma 16** (`lemma16_fourierCoeff_noiseOp`): bridged directly to
  `Cslib.BitString.noiseOp` and `Cslib.BitString.fourierCoeff_noiseOp`.
- **Claim 17** (`claim17_walkExpect_pairXor_eq_noiseOp`, `claim17_walkExpect_pairXor_eq_bernoulli`,
  `claim17_walkError_pairXor`): applying `f : (Fin t → Bool) → ℝ` to the pairwise XORs
  `x_{2i} ⊕ x_{2i+1}` of a length-`2t` random walk on a regular graph with balanced $\pm 1$
  $\lambda$-eigenvector yields expectation `noiseOp lam f 0 = bernoulliAverage ((1 - lam) / 2) f`.
- **Claims 18–19** (`claim18_tribes_almost_balanced`, `claim18_cnfTribes_almost_balanced`,
  `bernoulliAverage_bitVal_tribes`, `bernoulliAverage_bitVal_cnfTribes`,
  `claim19_tribes_biased_decay`, `claim19_cnfTribes_biased_decay`) for DNF `Cslib.BitString.tribes`
  and its De Morgan dual CNF `cnfTribes`.
- Constant-depth unbounded fan-in circuit class `AC d` (`AC_subset_AC0 : AC d ⊆ AC0`) and prefix
  invariance lemmas (`bernoulliAverage_prefix`, `walkExpect_prefix`, `walkError_prefix`).
-/

public section

namespace Papers.lipics_icalp_2022_43

open Finset Cslib Cslib.BitString Cslib.RotationMap Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### Definitions 14–15, Lemma 16, and Claim 17 -/

section PairXorReduction

/-- **Lemma 16** (bridged to `Cslib.BitString.fourierCoeff_noiseOp`): for every real `ρ`,
function `f : (ι → Bool) → ℝ`, and `S ⊆ ι`,
$$\widehat{T_\rho f}(S) = \rho^{|S|} \widehat{f}(S).$$ -/
theorem lemma16_fourierCoeff_noiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (noiseOp ρ f) S = ρ ^ #S * fourierCoeff f S :=
  fourierCoeff_noiseOp ρ f S

/-- Composing `f : (Fin t → Bool) → ℝ` with pairwise XORs of adjacent coordinates on `Fin (2 * t)`.
Under the `Cslib.BitString` convention (`false ↦ 1`, `true ↦ -1`), `signVal (a ^^ b) = signVal a *
signVal b`, so `pairXor` corresponds to pairwise multiplication in `{±1}`. -/
@[expose] def pairXor {t : ℕ} (f : (Fin t → Bool) → ℝ) (x : Fin (2 * t) → Bool) : ℝ :=
  f (fun i => xor (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩))

theorem pairXor_apply {t : ℕ} (f : (Fin t → Bool) → ℝ) (x : Fin (2 * t) → Bool) :
    pairXor f x = f (fun i => xor (x ⟨2 * i.1, by omega⟩) (x ⟨2 * i.1 + 1, by omega⟩)) := rfl

private def evenEmb (t : ℕ) : Fin t ↪ Fin (2 * t) :=
  ⟨fun i => ⟨2 * i.1, by omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def oddEmb (t : ℕ) : Fin t ↪ Fin (2 * t) :=
  ⟨fun i => ⟨2 * i.1 + 1, by omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- The doubled coordinate set $\bigcup_{i \in S} \{2i, 2i+1\} \subseteq \mathrm{Fin}(2t)$. -/
private def doubleSet {t : ℕ} (S : Finset (Fin t)) : Finset (Fin (2 * t)) :=
  S.map (evenEmb t) ∪ S.map (oddEmb t)

private lemma disjoint_even_odd {t : ℕ} (S : Finset (Fin t)) :
    Disjoint (S.map (evenEmb t)) (S.map (oddEmb t)) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  obtain ⟨a, _, ha⟩ := mem_map.mp h1
  obtain ⟨b, _, hb⟩ := mem_map.mp h2
  have hva : 2 * a.1 = k.1 := congrArg Fin.val ha
  have hvb : 2 * b.1 + 1 = k.1 := congrArg Fin.val hb
  omega

private lemma mem_doubleSet {t : ℕ} (S : Finset (Fin t)) (k : Fin (2 * t)) :
    k ∈ doubleSet S ↔ (⟨k.1 / 2, by omega⟩ : Fin t) ∈ S := by
  unfold doubleSet
  simp only [mem_union, mem_map]
  constructor
  · rintro (⟨i, hi, heq⟩ | ⟨i, hi, heq⟩)
    · have hv : 2 * i.1 = k.1 := congrArg Fin.val heq
      have : (⟨k.1 / 2, by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      rw [this]; exact hi
    · have hv : 2 * i.1 + 1 = k.1 := congrArg Fin.val heq
      have : (⟨k.1 / 2, by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      rw [this]; exact hi
  · intro hmem
    by_cases hev : k.1 % 2 = 0
    · left
      refine ⟨⟨k.1 / 2, by omega⟩, hmem, Fin.ext ?_⟩
      change 2 * (k.1 / 2) = k.1
      omega
    · right
      refine ⟨⟨k.1 / 2, by omega⟩, hmem, Fin.ext ?_⟩
      change 2 * (k.1 / 2) + 1 = k.1
      omega

private lemma card_doubleSet {t : ℕ} (S : Finset (Fin t)) :
    #(doubleSet S) = 2 * #S := by
  unfold doubleSet
  rw [Finset.card_union_of_disjoint (disjoint_even_odd S), Finset.card_map, Finset.card_map]
  omega

private lemma chi_pairXor {t : ℕ} (S : Finset (Fin t)) (x : Fin (2 * t) → Bool) :
    pairXor (chi ℝ S) x = chi ℝ (doubleSet S) x := by
  unfold pairXor doubleSet
  rw [chi_eq_prod_signVal, chi_eq_prod_signVal,
    Finset.prod_union (disjoint_even_odd S), Finset.prod_map, Finset.prod_map,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [evenEmb, oddEmb, Function.Embedding.coeFn_mk]
  cases x ⟨2 * i.1, by omega⟩ <;> cases x ⟨2 * i.1 + 1, by omega⟩ <;> norm_num

private lemma sumEvenPos_eq_sum {l : List ℕ} :
    sumEvenPos l = ∑ j : Fin ((l.length + 1) / 2), l[2 * j.1]'(by omega) := by
  induction l using List.twoStepInduction with
  | nil => simp [sumEvenPos_nil]
  | singleton a =>
    rw [← Equiv.sum_comp (finCongr (by simp : 1 = ([a].length + 1) / 2)), Fin.sum_univ_one]
    simp [sumEvenPos_singleton]
  | cons_cons a b rest ih =>
    simp only [sumEvenPos_cons_cons, List.length_cons]
    rw [ih]
    have hlen : ((rest.length + 1 + 1) + 1) / 2 = ((rest.length + 1) / 2) + 1 := by omega
    let e : Fin (((rest.length + 1 + 1) + 1) / 2) ≃ Fin (((rest.length + 1) / 2) + 1) :=
      finCongr hlen
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hv0 : (e.symm 0).1 = 0 := by simp [e, finCongr]
      simp [hv0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hv : (e.symm j.succ).1 = j.1 + 1 := by simp [e, finCongr]
      simp only [hv]
      have hidx : 2 * (j.1 + 1) = (2 * j.1) + 2 := by omega
      simp [hidx]

private lemma deltaOdd_doubleSet {t : ℕ} (S : Finset (Fin t)) :
    deltaOdd (doubleSet S) = #S := by
  by_cases hS : S = ∅
  · subst hS
    have hd : doubleSet (∅ : Finset (Fin t)) = ∅ := by simp [doubleSet]
    rw [hd, deltaOdd_empty, card_empty]
  · have hpos : 0 < #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hcard : #(doubleSet S) = 2 * #S := card_doubleSet S
    let f : Fin (2 * #S) → Fin (2 * t) := fun r =>
      if r.1 % 2 = 0 then ⟨2 * (S.orderEmbOfFin rfl ⟨r.1 / 2, by omega⟩).1, by omega⟩
      else ⟨2 * (S.orderEmbOfFin rfl ⟨r.1 / 2, by omega⟩).1 + 1, by omega⟩
    have hf_mem : ∀ r, f r ∈ doubleSet S := by
      intro r
      rw [mem_doubleSet]
      unfold f
      split_ifs
      · have heq : (⟨(2 * (S.orderEmbOfFin rfl ⟨r.1 / 2, by omega⟩).1) / 2, by omega⟩ : Fin t) =
            S.orderEmbOfFin rfl ⟨r.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact Finset.orderEmbOfFin_mem _ _ _
      · have heq :
            (⟨(2 * (S.orderEmbOfFin rfl ⟨r.1 / 2, by omega⟩).1 + 1) / 2, by omega⟩ : Fin t) =
            S.orderEmbOfFin rfl ⟨r.1 / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact Finset.orderEmbOfFin_mem _ _ _
    have hf_mono : StrictMono f := by
      intro a b hab
      have hab' : a.1 < b.1 := hab
      unfold f
      by_cases hdiv : a.1 / 2 = b.1 / 2
      · have ha0 : a.1 % 2 = 0 := by omega
        have hb1 : b.1 % 2 ≠ 0 := by omega
        rw [ite_eq_left ha0, ite_eq_right hb1]
        refine Fin.lt_def.mpr ?_
        dsimp only
        have heq : (⟨a.1 / 2, by omega⟩ : Fin #S) = ⟨b.1 / 2, by omega⟩ := Fin.ext hdiv
        rw [heq]
        omega
      · have hlt : (⟨a.1 / 2, by omega⟩ : Fin #S) < ⟨b.1 / 2, by omega⟩ :=
          Fin.lt_def.mpr (by dsimp; omega)
        have hord : (S.orderEmbOfFin rfl ⟨a.1 / 2, by omega⟩).1 <
            (S.orderEmbOfFin rfl ⟨b.1 / 2, by omega⟩).1 := (S.orderEmbOfFin rfl).strictMono hlt
        split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
    have hf_eq : f = (doubleSet S).orderEmbOfFin hcard :=
      Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
    have hord_eq : ∀ r : Fin #(doubleSet S),
        (doubleSet S).orderEmbOfFin rfl r = f (r.cast hcard) := by
      intro r
      have h1 := congrFun hf_eq (r.cast hcard)
      rw [h1]
      have h2 := Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := doubleSet S) (h := rfl)
        (h' := hcard) (i := r) (j := r.cast hcard)
      exact h2.mpr rfl
    rw [deltaOdd_eq_sumEvenPos, sumEvenPos_eq_sum]
    have hlen : ((gapList (doubleSet S)).length + 1) / 2 = #S := by
      rw [gapList_length, hcard]; omega
    let e : Fin (((gapList (doubleSet S)).length + 1) / 2) ≃ Fin #S := finCongr hlen
    rw [← Equiv.sum_comp e.symm]
    have hones : ∀ j : Fin #S,
        (gapList (doubleSet S))[2 * (e.symm j).1]'(by
          have := (e.symm j).2; omega) = 1 := by
      intro j
      rw [gapList_getElem, gapAt_apply]
      have hjv : (e.symm j).1 = j.1 := by simp [e, finCongr]
      have h1 := hord_eq ⟨2 * (e.symm j).1 + 1, by omega⟩
      have h0 := hord_eq ⟨2 * (e.symm j).1, by omega⟩
      change ((doubleSet S).orderEmbOfFin rfl ⟨2 * (e.symm j).1 + 1, by omega⟩).1 -
          ((doubleSet S).orderEmbOfFin rfl ⟨2 * (e.symm j).1, by omega⟩).1 = 1
      rw [h1, h0]
      unfold f
      have hev : (2 * (e.symm j).1) % 2 = 0 := by omega
      have hodd : ¬ ((2 * (e.symm j).1 + 1) % 2 = 0) := by omega
      simp only [Fin.val_cast, hev, ite_true, hodd, ite_false]
      have hdiv_eq : (⟨(2 * (e.symm j).1 + 1) / 2, by omega⟩ : Fin #S) =
          ⟨(2 * (e.symm j).1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hdiv_eq]
      omega
    simp_rw [hones]
    simp

/-- **Claim 17 (expectation identity)**: on any regular graph `G` with balanced $\pm 1$
$\lambda$-eigenvector `signVal ∘ val`, the expectation of `pairXor f` on a length-`2t` random walk
equals `noiseOp lam f 0 = bernoulliAverage ((1 - lam) / 2) f`. -/
theorem claim17_walkExpect_pairXor_eq_noiseOp {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam : ℝ}
    (hmean : labelMean val = 0)
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    {t : ℕ} (f : (Fin t → Bool) → ℝ) :
    walkExpect G val (2 * t) (pairXor f) = noiseOp lam f (fun _ => false) := by
  have hfun : pairXor f = fun x =>
      ∑ S : Finset (Fin t), fourierCoeff f S * chi ℝ (doubleSet S) x := by
    funext x
    unfold pairXor
    rw [← sum_fourierCoeff_mul_chi f]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← chi_pairXor S x]
    rfl
  rw [hfun, walkExpect_sum, noiseOp_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [walkExpect_const_mul, corollary10_walkExpect_chi_eq G val hmean heig (doubleSet S),
    card_doubleSet, ite_eq_left (even_two_mul #S), deltaOdd_doubleSet]
  have hchi0 : chi ℝ S (fun _ => false) = 1 := by simp [chi_eq_prod_signVal]
  rw [hchi0, mul_one, mul_comm]

theorem claim17_walkExpect_pairXor_eq_bernoulli {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam : ℝ}
    (hmean : labelMean val = 0)
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    {t : ℕ} (f : (Fin t → Bool) → ℝ) :
    walkExpect G val (2 * t) (pairXor f) = bernoulliAverage ((1 - lam) / 2) f := by
  rw [claim17_walkExpect_pairXor_eq_noiseOp G val hmean heig f]
  unfold noiseOp
  have hzero : ∀ P : Fin t → Bool, (fun _ : Fin t => false) + P = P := fun P => zero_add P
  simp_rw [hzero]

theorem biasedExpect_pairXor {t : ℕ} (f : (Fin t → Bool) → ℝ) :
    biasedExpect 0 (pairXor f) = bernoulliAverage (1 / 2) f := by
  have hfun : pairXor f = fun x =>
      ∑ S : Finset (Fin t), fourierCoeff f S * chi ℝ (doubleSet S) x := by
    funext x
    unfold pairXor
    rw [← sum_fourierCoeff_mul_chi f]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← chi_pairXor S x]
    rfl
  rw [hfun, biasedExpect_sum]
  have hterm : ∀ S : Finset (Fin t),
      biasedExpect 0 (fun x => fourierCoeff f S * chi ℝ (doubleSet S) x) =
        if S = ∅ then fourierCoeff f ∅ else 0 := by
    intro S
    rw [biasedExpect_const_mul]
    have hchi : chi ℝ (doubleSet S) = biasedChi 0 (doubleSet S) :=
      funext fun x => (biasedChi_zero (doubleSet S) x).symm
    rw [hchi, biasedExpect_biasedChi (by norm_num)]
    by_cases hS : S = ∅
    · subst hS
      have hd : doubleSet (∅ : Finset (Fin t)) = ∅ := by simp [doubleSet]
      simp [hd]
    · have hd : doubleSet S ≠ ∅ := by
        intro hem
        have hc := card_doubleSet S
        rw [hem, card_empty] at hc
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        omega
      simp [hS, hd]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' univ (∅ : Finset (Fin t)), ite_eq_left (mem_univ _),
    ← biasedFourierCoeff_zero, biasedFourierCoeff_empty, biasedExpect_zero,
    bernoulliAverage_one_half]

theorem claim17_walkError_pairXor {V D : Type*} [Fintype V] [Fintype D]
    [Nonempty V] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {lam : ℝ}
    (hmean : labelMean val = 0)
    (heig : G.walk (fun v => signVal (val v)) = fun v => lam * signVal (val v))
    {t : ℕ} (f : (Fin t → Bool) → ℝ) :
    walkError G val (2 * t) (pairXor f) =
      |bernoulliAverage ((1 - lam) / 2) f - bernoulliAverage (1 / 2) f| := by
  rw [walkError_eq_abs_sub, hmean, claim17_walkExpect_pairXor_eq_bernoulli G val hmean heig f,
    biasedExpect_pairXor]

end PairXorReduction

/-! ### Claims 18 and 19 (Tribes under uniform and biased Bernoulli distributions) -/

section TribesClaims

/-- **Claim 18**: for $s = \mathrm{tribesSize}\, w$, `Tribes_{w, s}` is balanced up to $2^{-w}$:
$$|\mathbf{E}_U[\mathrm{bitVal}(\mathrm{tribes}\, w\, s)] - 1 / 2| \le 2^{-w}.$$ -/
theorem claim18_tribes_almost_balanced (w : ℕ) :
    |bernoulliAverage (1 / 2) (fun x => bitVal ℝ (tribes w (tribesSize w) x)) - 1 / 2| ≤
      2⁻¹ ^ w := by
  rw [bernoulliAverage_one_half]
  exact abs_expect_bitVal_tribes_sub_half_le (one_div_two_le_pow_tribesSize w)
    (pow_tribesSize_add_one_lt_one_div_two w)

/-- Exact Bernoulli probability of `Cslib.BitString.tribes w s` at coordinate rate `p`:
$$\Pr_{z \sim \mathrm{Ber}(p)^{\otimes sw}}[\mathrm{tribes}\, w\, s\, z = \mathrm{true}] =
  1 - (1 - p^w)^s.$$ -/
theorem bernoulliAverage_bitVal_tribes (w s : ℕ) (p : ℝ) :
    bernoulliAverage p (fun x => bitVal ℝ (tribes w s x)) = 1 - (1 - p ^ w) ^ s := by
  let e : (Fin s × Fin w) ≃ Fin (s * w) := finProdFinEquiv
  have hreindex : bernoulliAverage p (fun x => bitVal ℝ (tribes w s x)) =
      bernoulliAverage p (fun y : Fin s × Fin w → Bool =>
        1 - ∏ j : Fin s, (1 - ∏ i : Fin w, bitVal ℝ (y (j, i)))) := by
    rw [← bernoulliAverage_reindex e p]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    have hprod_ite : ∀ j : Fin s, ∏ i : Fin w, bitVal ℝ (y (j, i)) =
        if ∀ i : Fin w, y (j, i) = true then 1 else 0 := fun j => by
      simp [bitVal, Fintype.prod_boole]
    simp_rw [hprod_ite]
    unfold tribes
    have hiff : (∃ j : Fin s, ∀ i : Fin w, y (e.symm (finProdFinEquiv (j, i))) = true) ↔
        (∃ j : Fin s, ∀ i : Fin w, y (j, i) = true) := by
      simp [e]
    by_cases h : ∃ j : Fin s, ∀ i : Fin w, y (j, i) = true
    · obtain ⟨j, hj⟩ := h
      rw [decide_eq_true (hiff.mpr ⟨j, hj⟩), bitVal_true,
        Finset.prod_eq_zero (mem_univ j) (by rw [ite_eq_left hj, sub_self]), sub_zero]
    · rw [decide_eq_false (fun h' => h (hiff.mp h')), bitVal_false,
        Finset.prod_eq_one (fun j _ => by rw [ite_eq_right (fun hj => h ⟨j, hj⟩), sub_zero]),
        sub_self]
  rw [hreindex, bernoulliAverage_sub, bernoulliAverage_const]
  congr 1
  have hind : ∀ (m : ℕ), bernoulliAverage p (fun y : Fin m × Fin w → Bool =>
      ∏ j : Fin m, (1 - ∏ i : Fin w, bitVal ℝ (y (j, i)))) = (1 - p ^ w) ^ m := by
    intro m
    induction m with
    | zero =>
      simp [bernoulliAverage_const]
    | succ m ih =>
      let splitE : (Fin w ⊕ (Fin m × Fin w)) ≃ (Fin (m + 1) × Fin w) :=
        { toFun := Sum.elim (fun i => (0, i)) (fun q => (q.1.succ, q.2))
          invFun := fun q => Fin.cases (Sum.inl q.2) (fun j => Sum.inr (j, q.2)) q.1
          left_inv := by rintro (i | ⟨j, i⟩) <;> simp
          right_inv := by
            rintro ⟨j, i⟩
            refine Fin.cases ?_ (fun k => ?_) j <;> simp }
      rw [← bernoulliAverage_reindex splitE p, bernoulliAverage_sumElim]
      have hfactor : ∀ (P₁ : Fin w → Bool) (P₂ : Fin m × Fin w → Bool),
          (∏ j : Fin (m + 1),
            (1 - ∏ i : Fin w, bitVal ℝ ((Sum.elim P₁ P₂) (splitE.symm (j, i))))) =
          (1 - ∏ i : Fin w, bitVal ℝ (P₁ i)) *
            (∏ j : Fin m, (1 - ∏ i : Fin w, bitVal ℝ (P₂ (j, i)))) := by
        intro P₁ P₂
        rw [Fin.prod_univ_succ]
        rfl
      simp_rw [hfactor, bernoulliAverage_const_mul, ih]
      rw [show (fun P₁ : Fin w → Bool => (1 - ∏ i : Fin w, bitVal ℝ (P₁ i)) * (1 - p ^ w) ^ m) =
          fun P₁ => (1 - p ^ w) ^ m * (1 - ∏ i : Fin w, bitVal ℝ (P₁ i)) from
          funext fun _ => mul_comm _ _,
        bernoulliAverage_const_mul, bernoulliAverage_sub, bernoulliAverage_const,
        bernoulliAverage_prod]
      simp only [bitVal_false, bitVal_true, mul_zero, mul_one, zero_add,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [pow_succ, mul_comm]
  exact hind s

/-- **Claim 19**: under i.i.d. `Bernoulli((1 - lam) / 2)` inputs (`0 ≤ lam ≤ 1`),
$$\Pr[\mathrm{tribes}\, w\, (\mathrm{tribesSize}\, w) = \mathrm{true}] \le e^{-w \lambda}.$$ -/
theorem claim19_tribes_biased_decay (w : ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    bernoulliAverage ((1 - lam) / 2) (fun x => bitVal ℝ (tribes w (tribesSize w) x)) ≤
      Real.exp (-(w : ℝ) * lam) := by
  rw [bernoulliAverage_bitVal_tribes]
  set p := (1 - lam) / 2
  have hp0 : 0 ≤ p := by unfold p; linarith
  have hp1 : p ≤ 1 := by unfold p; linarith
  have hpw0 : 0 ≤ p ^ w := pow_nonneg hp0 w
  have hpw1 : p ^ w ≤ 1 := pow_le_one₀ hp0 hp1
  have hbern : 1 - (tribesSize w : ℝ) * p ^ w ≤ (1 - p ^ w) ^ tribesSize w := by
    have h := one_add_mul_le_pow (a := -(p ^ w)) (by linarith) (tribesSize w)
    simpa [sub_eq_add_neg, mul_neg] using h
  have hs_le : (tribesSize w : ℝ) ≤ (2 : ℝ) ^ w := by
    exact_mod_cast (tribesSize_lt_two_pow w).le
  calc 1 - (1 - p ^ w) ^ tribesSize w
      ≤ (tribesSize w : ℝ) * p ^ w := by linarith
    _ ≤ (2 : ℝ) ^ w * p ^ w := mul_le_mul_of_nonneg_right hs_le hpw0
    _ = (1 - lam) ^ w := by
        rw [← mul_pow]; congr 1; unfold p; ring
    _ ≤ (Real.exp (-lam)) ^ w :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg lam) w
    _ = Real.exp (-(w : ℝ) * lam) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- The dual CNF-Tribes function $g(z) = \bigwedge_{j \in \mathrm{Fin}\, s} \bigvee_{i \in
\mathrm{Fin}\, w} z_{j, i}$ (Section 6.1 of the paper), De Morgan dual of `Cslib.BitString.tribes`.
-/
@[expose] def cnfTribes (w s : ℕ) (x : BitString (s * w)) : Bool :=
  decide (∀ j : Fin s, ∃ i : Fin w, x (finProdFinEquiv (j, i)) = true)

theorem cnfTribes_eq_true_iff {w s : ℕ} {x : BitString (s * w)} :
    cnfTribes w s x = true ↔ ∀ j : Fin s, ∃ i : Fin w, x (finProdFinEquiv (j, i)) = true :=
  decide_eq_true_iff

theorem cnfTribes_eq_not_tribes_not (w s : ℕ) (x : BitString (s * w)) :
    cnfTribes w s x = !tribes w s (fun k => !x k) := by
  apply Bool.eq_iff_iff.mpr
  simp [cnfTribes, tribes]

/-- Exact Bernoulli probability of `cnfTribes w s` at coordinate rate `p`:
$$\Pr_{z \sim \mathrm{Ber}(p)^{\otimes sw}}[\mathrm{cnfTribes}\, w\, s\, z = \mathrm{true}] =
  (1 - (1 - p)^w)^s.$$ -/
theorem bernoulliAverage_bitVal_cnfTribes (w s : ℕ) (p : ℝ) :
    bernoulliAverage p (fun x => bitVal ℝ (cnfTribes w s x)) = (1 - (1 - p) ^ w) ^ s := by
  have hbit : ∀ b : Bool, bitVal ℝ (!b) = 1 - bitVal ℝ b := by
    intro b; cases b <;> simp
  have hfn : (fun x : BitString (s * w) => bitVal ℝ (cnfTribes w s x)) =
      fun x => 1 - bitVal ℝ (tribes w s (fun k => !x k)) := by
    ext x
    rw [cnfTribes_eq_not_tribes_not, hbit]
  rw [hfn, bernoulliAverage_sub, bernoulliAverage_const, ← bernoulliAverage_one_sub p
    (fun x => bitVal ℝ (tribes w s x)), bernoulliAverage_bitVal_tribes]
  ring

/-- **Claim 18 (dual CNF-Tribes)**: for $s = \mathrm{tribesSize}\, w$, `cnfTribes w s` is balanced
up to $2^{-w}$:
$$|\mathbf{E}_U[\mathrm{bitVal}(\mathrm{cnfTribes}\, w\, s)] - 1 / 2| \le 2^{-w}.$$ -/
theorem claim18_cnfTribes_almost_balanced (w : ℕ) :
    |bernoulliAverage (1 / 2) (fun x => bitVal ℝ (cnfTribes w (tribesSize w) x)) - 1 / 2| ≤
      2⁻¹ ^ w := by
  rw [bernoulliAverage_bitVal_cnfTribes]
  have htri := claim18_tribes_almost_balanced w
  rw [bernoulliAverage_bitVal_tribes] at htri
  have hnorm : (1 - (1 - (1 / 2 : ℝ)) ^ w) ^ tribesSize w - 1 / 2 =
      -(1 - (1 - (1 / 2 : ℝ) ^ w) ^ tribesSize w - 1 / 2) := by
    norm_num; ring
  rw [hnorm, abs_neg]
  exact htri

/-- **Claim 19 (dual CNF-Tribes)**: under i.i.d. `Bernoulli((1 - lam) / 2)` inputs
(`0 ≤ lam ≤ 1`),
$$\Pr[\mathrm{cnfTribes}\, w\, (\mathrm{tribesSize}\, w) = \mathrm{true}] \le e^{-w \lambda}.$$ -/
theorem claim19_cnfTribes_biased_decay (w : ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    bernoulliAverage ((1 - lam) / 2) (fun x => bitVal ℝ (cnfTribes w (tribesSize w) x)) ≤
      Real.exp (-(w : ℝ) * lam) := by
  rw [bernoulliAverage_bitVal_cnfTribes]
  set q := (1 + lam) / 2
  have h1p : 1 - (1 - lam) / 2 = q := by unfold q; ring
  rw [h1p]
  have hq0 : 0 ≤ q := by unfold q; linarith
  have hq1 : q ≤ 1 := by unfold q; linarith
  have hqw0 : 0 ≤ q ^ w := pow_nonneg hq0 w
  have hqw1 : q ^ w ≤ 1 := pow_le_one₀ hq0 hq1
  by_cases hw0 : w = 0
  · subst hw0
    have hs0 : tribesSize 0 = 0 := by
      have hlt := tribesSize_lt_two_pow 0
      omega
    simp [hs0]
  · have hw1 : 1 ≤ w := Nat.one_le_iff_ne_zero.mpr hw0
    have hs_ge : (2 : ℝ) ^ (w - 1) ≤ (tribesSize w : ℝ) := by
      exact_mod_cast two_pow_sub_one_le_tribesSize hw1
    by_cases hw_one : w = 1
    · subst hw_one
      have hs_lt : tribesSize 1 < 2 := by simpa using tribesSize_lt_two_pow 1
      have hs_ge1 : 1 ≤ tribesSize 1 := two_pow_sub_one_le_tribesSize le_rfl
      have hs1 : tribesSize 1 = 1 := by omega
      rw [hs1, pow_one, pow_one]
      have hsub : 1 - q ≤ 1 - lam := by unfold q; linarith
      exact hsub.trans (by simpa using Real.one_sub_le_exp_neg lam)
    · have hw2 : 2 ≤ w := by omega
      have hpow_ge : 2 * (w : ℝ) * lam ≤ (1 + lam) ^ w := by
        have hbin : (1 + lam) ^ w =
            ∑ k ∈ Finset.range (w + 1), (Nat.choose w k : ℝ) * lam ^ k * 1 ^ (w - k) := by
          rw [add_comm, add_pow]
          exact Finset.sum_congr rfl fun k _ => by ring
        have hsub : {0, 1, 2} ⊆ Finset.range (w + 1) := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp only [Finset.mem_range]
          rcases hk with rfl | rfl | rfl <;> omega
        have hsum_ge : ∑ k ∈ ({0, 1, 2} : Finset ℕ),
              (Nat.choose w k : ℝ) * lam ^ k * 1 ^ (w - k) ≤
            ∑ k ∈ Finset.range (w + 1),
              (Nat.choose w k : ℝ) * lam ^ k * 1 ^ (w - k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
        have h012 : ∑ k ∈ ({0, 1, 2} : Finset ℕ),
              (Nat.choose w k : ℝ) * lam ^ k * 1 ^ (w - k) =
            1 + (w : ℝ) * lam + (Nat.choose w 2 : ℝ) * lam ^ 2 := by
          simp [Finset.sum_insert, Finset.sum_singleton]
          ring
        have hch : (w : ℝ) ^ 2 / 4 ≤ (Nat.choose w 2 : ℝ) := by
          have h2 : Nat.choose w 2 * 2 = w * (w - 1) := by
            simpa using Nat.choose_two_right w |> fun h => by
              have := congrArg (· * 2) h
              simpa [Nat.div_mul_cancel (Nat.even_mul_pred_self w).two_dvd] using this
          have hnat : w * w ≤ 4 * Nat.choose w 2 := by
            have : w ≤ 2 * (w - 1) := by omega
            calc w * w ≤ w * (2 * (w - 1)) := Nat.mul_le_mul_left w this
              _ = 2 * (w * (w - 1)) := by ring
              _ = 2 * (Nat.choose w 2 * 2) := by rw [h2]
              _ = 4 * Nat.choose w 2 := by ring
          have hreal : (w : ℝ) ^ 2 ≤ 4 * (Nat.choose w 2 : ℝ) := by
            exact_mod_cast (by simpa [sq] using hnat : w ^ 2 ≤ 4 * Nat.choose w 2)
          linarith
        have hquad : 2 * (w : ℝ) * lam ≤ 1 + (w : ℝ) * lam + ((w : ℝ) ^ 2 / 4) * lam ^ 2 := by
          have hsq : 0 ≤ (1 - (w : ℝ) * lam / 2) ^ 2 := sq_nonneg _
          linarith [hsq]
        have hmul_sq : ((w : ℝ) ^ 2 / 4) * lam ^ 2 ≤ (Nat.choose w 2 : ℝ) * lam ^ 2 :=
          mul_le_mul_of_nonneg_right hch (sq_nonneg lam)
        linarith [hbin, hsum_ge, h012, hquad, hmul_sq]
      have hprod_ge : (w : ℝ) * lam ≤ (tribesSize w : ℝ) * q ^ w := by
        have hq_pow : q ^ w = (2⁻¹ : ℝ) ^ w * (1 + lam) ^ w := by
          rw [← mul_pow]; congr 1; unfold q; ring
        have hs_half : (1 / 2 : ℝ) ≤ (tribesSize w : ℝ) * (2⁻¹ : ℝ) ^ w := by
          have h2w : (2 : ℝ) ^ (w - 1) * (2⁻¹ : ℝ) ^ w = 1 / 2 := by
            rw [show (2⁻¹ : ℝ) ^ w = (2⁻¹ : ℝ) ^ (w - 1) * 2⁻¹ by
              rw [← pow_succ, Nat.sub_add_cancel hw1]]
            rw [← mul_assoc, ← mul_pow]
            norm_num
          calc (1 / 2 : ℝ) = (2 : ℝ) ^ (w - 1) * (2⁻¹ : ℝ) ^ w := h2w.symm
            _ ≤ (tribesSize w : ℝ) * (2⁻¹ : ℝ) ^ w :=
                mul_le_mul_of_nonneg_right hs_ge (by positivity)
        calc (w : ℝ) * lam = (1 / 2 : ℝ) * (2 * (w : ℝ) * lam) := by ring
          _ ≤ ((tribesSize w : ℝ) * (2⁻¹ : ℝ) ^ w) * (1 + lam) ^ w :=
              mul_le_mul hs_half hpow_ge (by positivity) (by positivity)
          _ = (tribesSize w : ℝ) * q ^ w := by rw [hq_pow]; ring
      calc (1 - q ^ w) ^ tribesSize w
          ≤ (Real.exp (-(q ^ w))) ^ tribesSize w :=
            pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg (q ^ w)) _
        _ = Real.exp (-((tribesSize w : ℝ) * q ^ w)) := by
            rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(w : ℝ) * lam) := by
            apply Real.exp_le_exp.mpr
            linarith

end TribesClaims

/-! ### Constant-depth circuit class `AC d` and prefix invariance -/

section ACClass

/-- Constant-depth unbounded fan-in Boolean circuits of AND/OR depth at most `d` (with negations
only at the inputs, so total gate depth is at most `d + 1`) and polynomially bounded size. -/
@[expose] def AC (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (L.slice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ d ∧
      C.depth ≤ d + 1 ∧
      C.size ≤ s n}

/-- Every depth-`d` circuit class `AC d` is contained in `Cslib.Circuits.Boolean.AC0`. -/
theorem AC_subset_AC0 (d : ℕ) : AC d ⊆ AC0 := by
  rintro L ⟨s, hs, hC⟩
  refine ConstDepth.mem_iff.mpr ⟨d + 1, s, hs, fun n => ?_⟩
  obtain ⟨C, hcomp, _, hdepth, hsize⟩ := hC n
  exact ⟨C, hcomp, hdepth, hsize⟩

/-- Embedding a function on `k` bits into `t ≥ k` bits by ignoring coordinates `≥ k` preserves
`bernoulliAverage`. -/
theorem bernoulliAverage_prefix {k t : ℕ} (hkt : k ≤ t) (p : ℝ)
    (g : (Fin k → Bool) → ℝ) :
    bernoulliAverage p (fun z : Fin t → Bool => g (fun i => z (i.castLE hkt))) =
      bernoulliAverage p g := by
  let splitE : (Fin k ⊕ Fin (t - k)) ≃ Fin t :=
    { toFun := Sum.elim (Fin.castLE hkt) (fun j => ⟨k + j.1, by omega⟩)
      invFun := fun idx =>
        if h : idx.1 < k then Sum.inl ⟨idx.1, h⟩ else Sum.inr ⟨idx.1 - k, by omega⟩
      left_inv := by
        rintro (i | j)
        · simp [Fin.castLE, i.2]
        · have hnot : ¬ (k + j.1 < k) := by omega
          simp [hnot]
      right_inv := by
        intro idx
        by_cases h : idx.1 < k
        · simp [h, Fin.castLE]
        · simp only [h, dite_false, Sum.elim_inr]
          ext; dsimp; omega }
  rw [← bernoulliAverage_reindex splitE p, bernoulliAverage_sumElim]
  have hconst : ∀ P₁ : Fin k → Bool,
      bernoulliAverage p (fun P₂ : Fin (t - k) → Bool =>
        g (fun i => (Sum.elim P₁ P₂) (splitE.symm (i.castLE hkt)))) = g P₁ := by
    intro P₁
    have hfun : (fun P₂ : Fin (t - k) → Bool =>
        g (fun i => (Sum.elim P₁ P₂) (splitE.symm (i.castLE hkt)))) = fun _ => g P₁ := by
      funext P₂; congr 1; funext i; simp [splitE, i.2]
    rw [hfun, bernoulliAverage_const]
  simp_rw [hconst]

/-- Evaluating a function on the first `m` steps of a length-`n` walk (`1 ≤ m ≤ n`) agrees with
evaluating on a length-`m` walk. -/
theorem walkExpect_prefix {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) {m n : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m)
    (f : (Fin m → Bool) → ℝ) :
    walkExpect G val n (fun x => f (fun i => x (i.castLE hmn))) = walkExpect G val m f := by
  rw [walkExpect_eq_expect, walkExpect_eq_expect]
  have h1 : m - 1 ≤ n - 1 := by omega
  let e : (Fin (m - 1) → D) × (Fin ((n - 1) - (m - 1)) → D) ≃ (Fin (n - 1) → D) :=
    (Equiv.sumArrowEquivProdArrow (Fin (m - 1)) (Fin ((n - 1) - (m - 1))) D).symm.trans
      (Equiv.arrowCongr
        { toFun := Sum.elim (Fin.castLE h1) (fun j => ⟨m - 1 + j.1, by omega⟩)
          invFun := fun idx =>
            if h : idx.1 < m - 1 then Sum.inl ⟨idx.1, h⟩
            else Sum.inr ⟨idx.1 - (m - 1), by omega⟩
          left_inv := by
            rintro (i | j)
            · simp [Fin.castLE, i.2]
            · have hnot : ¬ (m - 1 + j.1 < m - 1) := by omega
              simp [hnot]
          right_inv := by
            intro idx
            by_cases h : idx.1 < m - 1
            · simp [h, Fin.castLE]
            · simp only [h, dite_false, Sum.elim_inr]
              ext; dsimp; omega }
        (Equiv.refl D))
  let E : (V × (Fin (m - 1) → D)) × (Fin ((n - 1) - (m - 1)) → D) ≃ V × (Fin (n - 1) → D) :=
    (Equiv.prodAssoc V _ _).trans (Equiv.prodCongr (Equiv.refl V) e)
  rw [← Fintype.expect_equiv E _ _ (fun _ => rfl)]
  dsimp only
  have hexp_prod :
      (𝔼 q : (V × (Fin (m - 1) → D)) × (Fin ((n - 1) - (m - 1)) → D),
        f (fun i => val (G.walkAt (E q) (i.castLE hmn)))) =
      𝔼 p : V × (Fin (m - 1) → D), 𝔼 tail : Fin ((n - 1) - (m - 1)) → D,
        f (fun i => val (G.walkAt (E (p, tail)) (i.castLE hmn))) := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]
  rw [hexp_prod]
  have hind : ∀ p : V × (Fin (m - 1) → D),
      𝔼 tail : Fin ((n - 1) - (m - 1)) → D,
        f (fun i => val (G.walkAt (E (p, tail)) (i.castLE hmn))) =
      f (fun i => val (G.walkAt p i)) := by
    intro p
    have hconst : ∀ tail : Fin ((n - 1) - (m - 1)) → D,
        f (fun i => val (G.walkAt (E (p, tail)) (i.castLE hmn))) =
        f (fun i => val (G.walkAt p i)) := by
      intro tail
      congr 1; funext i; congr 1
      have hwalk : ∀ (k : ℕ), k < m →
          G.walkAt (E (p, tail)) k = G.walkAt p k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          rw [G.walkAt_succ_of_lt (E (p, tail)) (by omega : k < n - 1),
            G.walkAt_succ_of_lt p (by omega : k < m - 1), ihk (by omega)]
          congr 1
          simp [E, e, Equiv.sumArrowEquivProdArrow, show k < m - 1 by omega]
      exact hwalk i.1 i.2
    simp_rw [hconst, Fintype.expect_const]
  simp_rw [hind]

/-- Walk distinguishing error is invariant under padding with ignored coordinates when `val` is
balanced (`labelMean val = 0`). -/
theorem walkError_prefix {V D : Type*} [Fintype V] [Fintype D] [Nonempty D]
    (G : RotationMap V D) (val : V → Bool) (hmean : labelMean val = 0)
    {m n : ℕ} (hmn : m ≤ n) (hm : 1 ≤ m) (f : (Fin m → Bool) → ℝ) :
    walkError G val n (fun x => f (fun i => x (i.castLE hmn))) = walkError G val m f := by
  rw [walkError_eq_abs_sub, walkError_eq_abs_sub, hmean, walkExpect_prefix G val hmn hm f,
    biasedExpect_zero, biasedExpect_zero, ← bernoulliAverage_one_half,
    ← bernoulliAverage_one_half, bernoulliAverage_prefix hmn]

end ACClass

end Papers.lipics_icalp_2022_43
