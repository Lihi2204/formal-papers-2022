module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_13126.CombinatorialR

/-!
# Periodic Box-Ball System Dynamics, Commuting Transfers, and Generalized Currents

This module formalizes the periodic box-ball system (BBS) on a finite ring of length $L$,
including periodic carrier existence and uniqueness, commuting transfer propagators $T_l$,
conserved energies $E_l$, generalized microscopic currents $\hat{\eta}^{(l)}_i(x)$, discrete
continuity equations, density/soliton/energy specializations, and the Figure 3 benchmark.

## Main declarations

- `BoxBallSystem.PeriodicConfig`, `BoxBallSystem.ballCount`, `BoxBallSystem.prefixBallCount`,
  `BoxBallSystem.configToCrystalChain`: periodic Boolean configurations on `Fin L`, total and
  prefix ball counts, and the $B_1^{\otimes L}$ crystal chain correspondence.
- `BoxBallSystem.affWord`, `BoxBallSystem.affChainStep`, `BoxBallSystem.chainCarrier`,
  `BoxBallSystem.chainOutput`, `BoxBallSystem.chainEnergy`, `BoxBallSystem.carrierPass`,
  `BoxBallSystem.affChainStep_eq_carrierPass`: affine crystal chain evolution via `affCombR`,
  vertex transfer pass via `carrierStep`, and their exact identification.
- `BoxBallSystem.IsPeriodicCarrier`, `BoxBallSystem.exists_isPeriodicCarrier`,
  `BoxBallSystem.unique_isPeriodicCarrier_of_two_mul_balls_ne`,
  `BoxBallSystem.unique_isPeriodicCarrier_one`, `BoxBallSystem.periodicCarrier`,
  `BoxBallSystem.bbsStep`, `BoxBallSystem.bbsEnergy`, `BoxBallSystem.prefixEnergy`,
  `BoxBallSystem.carrierAt`, `BoxBallSystem.bbsCarrierLoad`: existence and uniqueness of
  periodic carriers, canonical periodic dynamics $T_l(s)$, energies $E_l(s)$, and bond loads.
- `BoxBallSystem.bbsStep_one_eq_shift`, `BoxBallSystem.ballCount_bbsStep`,
  `BoxBallSystem.bbsStep_comm`, `BoxBallSystem.bbsEnergy_bbsStep`,
  `BoxBallSystem.bbsEnergy_bbsStep_one`: cyclic right shift for $T_1$, ball conservation, and
  Yang--Baxter commutativity and energy conservation.
- `BoxBallSystem.genCurrent`, `BoxBallSystem.genCurrent_comm`,
  `BoxBallSystem.prefixEnergy_continuity_left`, `BoxBallSystem.prefixEnergy_continuity_right`,
  `BoxBallSystem.bbsStep_ball_continuity`, `BoxBallSystem.genCurrent_large_right`,
  `BoxBallSystem.sum_genCurrent_one_left`, `BoxBallSystem.genCurrent_large_one`,
  `BoxBallSystem.genCurrent_soliton_add_le_one`,
  `BoxBallSystem.sum_genCurrent_one_left_iterate_mul`: generalized microscopic currents
  $\hat{\eta}^{(l)}_i(x)$, index symmetry, $[0, x]$-integrated and local continuity equations,
  ball/energy/soliton specializations, kinematic bound, and $T_n$-invariance of $E_k$-correlations.
- `BoxBallSystem.fig3Config`: exact verification of the Figure 3 benchmark ($L = 11$, $T_2$, $T_3$,
  and $\hat{\eta}^{(3)}_2 = \hat{\eta}^{(2)}_3$).

## Source correspondence

Formalized from `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Section 2.4: generalized currents
  $\hat{\eta}^{(l)}_i(x) = \min(u'_0, u_1)$, symmetry, $E_k$ sum, ball current limit, soliton
  current vs. ball density, $T_n$-invariance, and Figure 3 benchmark.
- Section 2.5: translation property of $T_1$.
- Appendix B: periodic carrier existence and
  uniqueness off density $1/2$ and single-site charge conservation.
- Appendix D:
  periodic carrier evolution via `affCombR`, commutativity $T_l T_i = T_i T_l$, energy
  conservation $E_i(T_l(s)) = E_i(s)$, index symmetry $\hat{\eta}^{(l)}_i(x) =
  \hat{\eta}^{(i)}_l(x)$, and space-$[0, x]$-integrated continuity equations.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

/-! ### 1. Periodic Configurations and Word/Chain Carrier Evolution -/

/-- Periodic box-ball configuration on a ring of length $L$, assigning a Boolean occupancy
($\mathrm{false}$ for empty, $\mathrm{true}$ for one ball) to each site $x \in \mathrm{Fin}\,L$. -/
abbrev PeriodicConfig (L : ℕ) : Type := Fin L → Bool

/-- Total number of balls in a periodic configuration $s$. -/
def ballCount {L : ℕ} (s : PeriodicConfig L) : ℕ := ∑ x : Fin L, (s x).toNat

/-- Definitional equality for `BoxBallSystem.ballCount`. -/
lemma ballCount_def {L : ℕ} (s : PeriodicConfig L) : ballCount s = ∑ x : Fin L, (s x).toNat := rfl

/-- Upper bound `ballCount s ≤ L` on the total ball count of a length-$L$ configuration. -/
theorem ballCount_le {L : ℕ} (s : PeriodicConfig L) : ballCount s ≤ L := by
  rw [ballCount_def]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (s 0).toNat ≤ 1 := by cases s 0 <;> decide
    have hrest := ih (fun i ↦ s i.succ); omega

/-- Crystal chain representation of $s$ in $B_1^{\otimes L}$. -/
def configToCrystalChain {L : ℕ} (s : PeriodicConfig L) : Fin L → CrystalElem 1 :=
  fun x ↦ CrystalElem.boolEquiv.symm (s x)

/-- Definitional equality for `BoxBallSystem.configToCrystalChain`. -/
lemma configToCrystalChain_def {L : ℕ} (s : PeriodicConfig L) :
    configToCrystalChain s = fun x ↦ CrystalElem.boolEquiv.symm (s x) := rfl

@[simp, grind =] lemma configToCrystalChain_apply {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    configToCrystalChain s x = CrystalElem.boolEquiv.symm (s x) := rfl

/-- Number of balls in a Boolean word `w : List Bool`. -/
def wordBallCount (w : List Bool) : ℕ := w.count true

/-- Definitional equality for `BoxBallSystem.wordBallCount`. -/
lemma wordBallCount_def (w : List Bool) : wordBallCount w = w.count true := rfl

@[simp, grind =] lemma wordBallCount_nil : wordBallCount [] = 0 := rfl
@[simp, grind =] lemma wordBallCount_cons (b : Bool) (w : List Bool) :
    wordBallCount (b :: w) = b.toNat + wordBallCount w := by
  cases b <;> simp [wordBallCount_def, Nat.add_comm]
@[simp, grind =] lemma wordBallCount_append (w₁ w₂ : List Bool) :
    wordBallCount (w₁ ++ w₂) = wordBallCount w₁ + wordBallCount w₂ := by
  simp [wordBallCount_def, List.count_append]

/-- Upper bound `wordBallCount w ≤ w.length`. -/
theorem wordBallCount_le_length (w : List Bool) : wordBallCount w ≤ w.length := List.count_le_length

/-- Total ball count of `s` equals the word ball count of `List.ofFn s`. -/
theorem ballCount_eq_wordBallCount {L : ℕ} (s : PeriodicConfig L) :
    ballCount s = wordBallCount (List.ofFn s) := by
  rw [ballCount_def, wordBallCount_def]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.count_cons]
    have hih := ih (fun i : Fin L ↦ s i.succ)
    cases s 0 <;> simp [← hih, Nat.add_comm]

/-- Prefix subword $s_{<x}$ of length $x.\mathrm{val}$ for a bond $x \in \mathrm{Fin}\,(L + 1)$. -/
def prefixWord {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) : List Bool :=
  (List.ofFn s).take x.val

/-- Definitional equality for `BoxBallSystem.prefixWord`. -/
lemma prefixWord_def {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    prefixWord s x = (List.ofFn s).take x.val := rfl

@[simp, grind =] lemma prefixWord_zero {L : ℕ} (s : PeriodicConfig L) :
    prefixWord s 0 = [] := by simp [prefixWord_def]
@[simp, grind =] lemma prefixWord_last {L : ℕ} (s : PeriodicConfig L) :
    prefixWord s (Fin.last L) = List.ofFn s := by simp [prefixWord_def]
@[simp, grind =] lemma prefixWord_length {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    (prefixWord s x).length = x.val := by
  simp [prefixWord_def, Nat.min_eq_left (Nat.le_of_lt_succ x.isLt)]

/-- Prefix append identity `prefixWord s x.succ = prefixWord s x.castSucc ++ [s x]`. -/
theorem prefixWord_succ {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    prefixWord s x.succ = prefixWord s x.castSucc ++ [s x] := by
  simp only [prefixWord_def, Fin.val_succ, Fin.val_castSucc]
  rw [List.take_add_one]
  have hx : x.val < (List.ofFn s).length := by simp
  simp

/-- Number of balls in the prefix $s_{<x}$ strictly before bond $x \in \mathrm{Fin}\,(L + 1)$. -/
def prefixBallCount {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) : ℕ :=
  wordBallCount (prefixWord s x)

/-- Definitional equality for `BoxBallSystem.prefixBallCount`. -/
lemma prefixBallCount_def {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    prefixBallCount s x = wordBallCount (prefixWord s x) := rfl

@[simp, grind =] lemma prefixBallCount_zero {L : ℕ} (s : PeriodicConfig L) :
    prefixBallCount s 0 = 0 := by simp [prefixBallCount_def]
@[simp, grind =] lemma prefixBallCount_last {L : ℕ} (s : PeriodicConfig L) :
    prefixBallCount s (Fin.last L) = ballCount s := by
  rw [prefixBallCount_def, prefixWord_last, ballCount_eq_wordBallCount]
@[simp, grind =] lemma prefixBallCount_succ {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    prefixBallCount s x.succ = prefixBallCount s x.castSucc + (s x).toNat := by
  simp [prefixBallCount_def, prefixWord_succ, Nat.add_comm]

/-- Sum expression for `BoxBallSystem.prefixBallCount`. -/
theorem prefixBallCount_eq_sum {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    prefixBallCount s x =
      ∑ k : Fin x.val, (s ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ x.isLt)⟩).toNat := by
  rcases x with ⟨n, hn⟩
  induction n with
  | zero => simp
  | succ n ih =>
    let xf : Fin L := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
    rw [show (⟨n + 1, hn⟩ : Fin (L + 1)) = xf.succ from rfl, prefixBallCount_succ,
      show xf.castSucc = ⟨n, Nat.lt_of_succ_lt hn⟩ from rfl, ih (Nat.lt_of_succ_lt hn)]
    conv_rhs => simp only [Fin.val_succ]; rw [Fin.sum_univ_castSucc]
    rfl

/-- Lift a Boolean word to an affine crystal chain `List (AffCrystal 1)` with zero exponents. -/
def affWord (w : List Bool) : List (AffCrystal 1) :=
  w.map fun b ↦ ⟨CrystalElem.boolEquiv.symm b, 0⟩

/-- Definitional equality for `BoxBallSystem.affWord`. -/
lemma affWord_def (w : List Bool) :
    affWord w = w.map (fun b ↦ ⟨CrystalElem.boolEquiv.symm b, 0⟩) := rfl

@[simp, grind =] lemma affWord_nil : affWord [] = [] := rfl
@[simp, grind =] lemma affWord_cons (b : Bool) (w : List Bool) :
    affWord (b :: w) = ⟨CrystalElem.boolEquiv.symm b, 0⟩ :: affWord w := rfl
@[simp, grind =] lemma affWord_append (w₁ w₂ : List Bool) :
    affWord (w₁ ++ w₂) = affWord w₁ ++ affWord w₂ := List.map_append
@[simp, grind =] lemma affWord_length (w : List Bool) : (affWord w).length = w.length :=
  List.length_map _
@[simp, grind =] lemma affWord_take (k : ℕ) (w : List Bool) :
    (affWord w).take k = affWord (w.take k) := List.map_take.symm

/-- Recursive pass of an affine crystal carrier `c : AffCrystal l` along an affine crystal chain
`w : List (AffCrystal 1)` via `affCombR`, returning the final carrier (whose exponent tracks
$-E_l$) and the transformed output chain. -/
def affChainStep {l : ℕ} (c : AffCrystal l) :
    List (AffCrystal 1) → AffCrystal l × List (AffCrystal 1)
  | [] => (c, [])
  | z :: zs => let r := affCombR (c, z); let rest := affChainStep r.2 zs; (rest.1, r.1 :: rest.2)

/-- Definitional equality for `BoxBallSystem.affChainStep`. -/
lemma affChainStep_def {l : ℕ} (c : AffCrystal l) (w : List (AffCrystal 1)) :
    affChainStep c w = match w with
      | [] => (c, [])
      | z :: zs =>
        let r := affCombR (c, z); let rest := affChainStep r.2 zs; (rest.1, r.1 :: rest.2) := by
  cases w <;> rfl

@[simp, grind =] lemma affChainStep_nil {l : ℕ} (c : AffCrystal l) :
    affChainStep c [] = (c, []) := rfl
@[simp, grind =] lemma affChainStep_cons {l : ℕ} (c : AffCrystal l) (z : AffCrystal 1)
    (zs : List (AffCrystal 1)) :
    affChainStep c (z :: zs) =
      ((affChainStep (affCombR (c, z)).2 zs).1,
        (affCombR (c, z)).1 :: (affChainStep (affCombR (c, z)).2 zs).2) := rfl
@[simp, grind =] theorem affChainStep_snd_length {l : ℕ} (c : AffCrystal l)
    (w : List (AffCrystal 1)) : (affChainStep c w).2.length = w.length := by
  induction w generalizing c <;> simp [*]

/-- Concatenation law for `BoxBallSystem.affChainStep`. -/
theorem affChainStep_append {l : ℕ} (c : AffCrystal l) (w₁ w₂ : List (AffCrystal 1)) :
    affChainStep c (w₁ ++ w₂) =
      let r₁ := affChainStep c w₁; let r₂ := affChainStep r₁.1 w₂; (r₂.1, r₁.2 ++ r₂.2) := by
  induction w₁ generalizing c <;> simp [*]

/-- Prefix invariance of `BoxBallSystem.affChainStep`. -/
theorem affChainStep_take {l : ℕ} (c : AffCrystal l) (k : ℕ) (w : List (AffCrystal 1)) :
    (affChainStep c w).2.take k = (affChainStep c (w.take k)).2 := by
  induction k generalizing c w with
  | zero => simp
  | succ k ih => cases w <;> simp [ih]

/-- Yang--Baxter commutation of two affine carriers through an affine crystal chain. -/
theorem affChainStep_yangBaxter {i l : ℕ} (c' : AffCrystal i) (c : AffCrystal l)
    (w : List (AffCrystal 1)) :
    let r₁ := affChainStep c w; let r₂ := affChainStep c' r₁.2
    let cross := affCombR (r₂.1, r₁.1); let cross₀ := affCombR (c', c)
    let l₁ := affChainStep cross₀.2 w; let l₂ := affChainStep cross₀.1 l₁.2
    (cross.1, cross.2, r₂.2) = (l₂.1, l₁.1, l₂.2) := by
  induction w generalizing c' c with
  | nil => simp
  | cons z zs ih =>
    have hyb := affCombR_yangBaxter_apply c' c z
    simp only [Prod.map_apply, id_eq, map12_def] at hyb
    have hhd := congr_arg Prod.fst hyb
    have hmid := congr_arg (fun t ↦ t.2.1) hyb
    have hbot := congr_arg (fun t ↦ t.2.2) hyb
    have hih := ih (affCombR (c', (affCombR (c, z)).1)).2 (affCombR (c, z)).2
    dsimp only at hih ⊢
    rw [affChainStep_cons, affChainStep_cons, affChainStep_cons, affChainStep_cons]
    dsimp only at hhd hmid hbot ⊢
    rw [hmid, hbot] at hih
    have h1 := congr_arg Prod.fst hih
    have h2 := congr_arg (fun t ↦ t.2.1) hih
    have h3 := congr_arg (fun t ↦ t.2.2) hih
    refine Prod.ext h1 (Prod.ext h2 ?_)
    rw [hhd, h3]

private lemma affChainStep_fst_exp_le {l : ℕ} (c : AffCrystal l) (w : List (AffCrystal 1)) :
    (affChainStep c w).1.exp ≤ c.exp := by
  induction w generalizing c with
  | nil => simp
  | cons z zs ih =>
    simp only [affChainStep_cons]
    exact le_trans (ih _) (by rw [affCombR_snd_exp]; omega)

private lemma affChainStep_shift {l : ℕ} (u : CrystalElem l) (a : ℤ) (w : List (AffCrystal 1)) :
    (affChainStep ⟨u, a⟩ w).1 =
        ⟨(affChainStep ⟨u, 0⟩ w).1.elem, a + (affChainStep ⟨u, 0⟩ w).1.exp⟩ ∧
      (affChainStep ⟨u, a⟩ w).2 = (affChainStep ⟨u, 0⟩ w).2 := by
  induction w generalizing u a with
  | nil => simp
  | cons z zs ih =>
    simp only [affChainStep_cons]
    have hcomb : (affCombR (⟨u, a⟩, z)).2 =
        ⟨(affCombR (⟨u, 0⟩, z)).2.elem, a + (affCombR (⟨u, 0⟩, z)).2.exp⟩ := by
      ext
      · simp
      · simp
      · rw [affCombR_snd_exp, affCombR_snd_exp]; dsimp only; omega
    have hfst : (affCombR (⟨u, a⟩, z)).1 = (affCombR (⟨u, 0⟩, z)).1 := by ext <;> simp
    rw [hcomb, hfst]
    have ih₁ := ih (affCombR (⟨u, 0⟩, z)).2.elem (a + (affCombR (⟨u, 0⟩, z)).2.exp)
    have ih₀ := ih (affCombR (⟨u, 0⟩, z)).2.elem (affCombR (⟨u, 0⟩, z)).2.exp
    change (affChainStep (affCombR (⟨u, 0⟩, z)).2 zs).1 = _ ∧
      (affChainStep (affCombR (⟨u, 0⟩, z)).2 zs).2 = _ at ih₀
    refine ⟨AffCrystal.ext (by rw [ih₁.1, ih₀.1]) ?_, by rw [ih₁.2, ih₀.2]⟩
    dsimp only; rw [ih₁.1, ih₀.1]; dsimp only; omega

private lemma affChainStep_indep_exp {l : ℕ} (c : AffCrystal l)
    {w₁ w₂ : List (AffCrystal 1)} (hw : w₁.map AffCrystal.elem = w₂.map AffCrystal.elem) :
    (affChainStep c w₁).1 = (affChainStep c w₂).1 ∧
      (affChainStep c w₁).2.map AffCrystal.elem = (affChainStep c w₂).2.map AffCrystal.elem := by
  induction w₁ generalizing c w₂ with
  | nil => cases w₂ <;> simp_all
  | cons z₁ zs₁ ih =>
    cases w₂ with
    | nil => simp at hw
    | cons z₂ zs₂ =>
      simp only [List.map_cons, List.cons.injEq] at hw
      have hfst : (affCombR (c, z₁)).1.elem = (affCombR (c, z₂)).1.elem := by simp [hw.1]
      have hsnd : (affCombR (c, z₁)).2 = (affCombR (c, z₂)).2 := by ext <;> simp [hw.1]
      have hih := ih (affCombR (c, z₁)).2 hw.2
      simp only [affChainStep_cons, List.map_cons]
      exact ⟨by rw [← hsnd]; exact hih.1, congrArg₂ List.cons hfst (by rw [← hsnd]; exact hih.2)⟩

private lemma affCombR_zero_snd {l : ℕ} (u : CrystalElem l) (b : Bool) :
    (affCombR (⟨u, 0⟩, ⟨CrystalElem.boolEquiv.symm b, 0⟩)).2 =
      ⟨(combR (u, CrystalElem.boolEquiv.symm b)).2,
        -(energyH u (CrystalElem.boolEquiv.symm b) : ℤ)⟩ := by ext <;> simp

/-- Final crystal state $u(x) \in B_l$ of a capacity-$l$ carrier after passing along word `w`. -/
def chainCarrier {l : ℕ} (u : CrystalElem l) (w : List Bool) : CrystalElem l :=
  (affChainStep ⟨u, 0⟩ (affWord w)).1.elem

/-- Definitional equality for `BoxBallSystem.chainCarrier`. -/
lemma chainCarrier_def {l : ℕ} (u : CrystalElem l) (w : List Bool) :
    chainCarrier u w = (affChainStep ⟨u, 0⟩ (affWord w)).1.elem := rfl

/-- Output Boolean word $s'$ produced by passing a capacity-$l$ carrier `u` along `w`. -/
def chainOutput {l : ℕ} (u : CrystalElem l) (w : List Bool) : List Bool :=
  (affChainStep ⟨u, 0⟩ (affWord w)).2.map fun z ↦ CrystalElem.boolEquiv z.elem

/-- Definitional equality for `BoxBallSystem.chainOutput`. -/
lemma chainOutput_def {l : ℕ} (u : CrystalElem l) (w : List Bool) :
    chainOutput u w =
      (affChainStep ⟨u, 0⟩ (affWord w)).2.map (fun z ↦ CrystalElem.boolEquiv z.elem) := rfl

/-- Accumulated energy $E_l(w)$ of passing a capacity-$l$ carrier `u` along `w`. -/
def chainEnergy {l : ℕ} (u : CrystalElem l) (w : List Bool) : ℕ :=
  (-(affChainStep ⟨u, 0⟩ (affWord w)).1.exp).toNat

/-- Definitional equality for `BoxBallSystem.chainEnergy`. -/
lemma chainEnergy_def {l : ℕ} (u : CrystalElem l) (w : List Bool) :
    chainEnergy u w = (-(affChainStep ⟨u, 0⟩ (affWord w)).1.exp).toNat := rfl

private lemma affChainStep_fst_exp_affWord {l : ℕ} (u : CrystalElem l) (a : ℤ) (w : List Bool) :
    (affChainStep ⟨u, a⟩ (affWord w)).1.exp = a - (chainEnergy u w : ℤ) := by
  have hle := affChainStep_fst_exp_le ⟨u, 0⟩ (affWord w)
  dsimp only at hle
  rw [(affChainStep_shift u a (affWord w)).1]; dsimp only; rw [chainEnergy_def]; omega

@[simp, grind =] theorem chainCarrier_nil {l : ℕ} (u : CrystalElem l) :
    chainCarrier u [] = u := rfl
@[simp, grind =] theorem chainCarrier_cons {l : ℕ} (u : CrystalElem l) (b : Bool) (w : List Bool) :
    chainCarrier u (b :: w) = chainCarrier (combR (u, CrystalElem.boolEquiv.symm b)).2 w := by
  rw [chainCarrier_def, affWord_cons, affChainStep_cons, affCombR_zero_snd,
    (affChainStep_shift _ _ _).1]; rfl
@[simp, grind =] theorem chainCarrier_append {l : ℕ} (u : CrystalElem l) (w₁ w₂ : List Bool) :
    chainCarrier u (w₁ ++ w₂) = chainCarrier (chainCarrier u w₁) w₂ := by
  induction w₁ generalizing u <;> simp [*]

@[simp, grind =] theorem chainOutput_nil {l : ℕ} (u : CrystalElem l) :
    chainOutput u [] = [] := rfl
@[simp, grind =] theorem chainOutput_cons {l : ℕ} (u : CrystalElem l) (b : Bool) (w : List Bool) :
    chainOutput u (b :: w) = CrystalElem.boolEquiv (combR (u, CrystalElem.boolEquiv.symm b)).1 ::
      chainOutput (combR (u, CrystalElem.boolEquiv.symm b)).2 w := by
  rw [chainOutput_def, affWord_cons, affChainStep_cons, affCombR_zero_snd,
    (affChainStep_shift _ _ _).2, List.map_cons]; rfl
@[simp, grind =] theorem chainOutput_append {l : ℕ} (u : CrystalElem l) (w₁ w₂ : List Bool) :
    chainOutput u (w₁ ++ w₂) = chainOutput u w₁ ++ chainOutput (chainCarrier u w₁) w₂ := by
  induction w₁ generalizing u <;> simp [*]
@[simp, grind =] theorem chainOutput_length {l : ℕ} (u : CrystalElem l) (w : List Bool) :
    (chainOutput u w).length = w.length := by simp [chainOutput_def]

/-- Prefix property for `BoxBallSystem.chainOutput`. -/
theorem chainOutput_take {l : ℕ} (u : CrystalElem l) (k : ℕ) (w : List Bool) :
    (chainOutput u w).take k = chainOutput u (w.take k) := by
  rw [chainOutput_def, ← List.map_take, affChainStep_take, affWord_take, chainOutput_def]

@[simp, grind =] theorem chainEnergy_nil {l : ℕ} (u : CrystalElem l) : chainEnergy u [] = 0 := rfl
@[simp, grind =] theorem chainEnergy_cons {l : ℕ} (u : CrystalElem l) (b : Bool) (w : List Bool) :
    chainEnergy u (b :: w) =
      energyH u (CrystalElem.boolEquiv.symm b) +
        chainEnergy (combR (u, CrystalElem.boolEquiv.symm b)).2 w := by
  have h : (affChainStep ⟨u, 0⟩ (affWord (b :: w))).1.exp =
      -(energyH u (CrystalElem.boolEquiv.symm b) : ℤ) -
        (chainEnergy (combR (u, CrystalElem.boolEquiv.symm b)).2 w : ℤ) := by
    rw [affWord_cons, affChainStep_cons, affCombR_zero_snd, affChainStep_fst_exp_affWord]
  rw [chainEnergy_def, h]; omega
@[simp, grind =] theorem chainEnergy_append {l : ℕ} (u : CrystalElem l) (w₁ w₂ : List Bool) :
    chainEnergy u (w₁ ++ w₂) = chainEnergy u w₁ + chainEnergy (chainCarrier u w₁) w₂ := by
  induction w₁ generalizing u <;> simp [*, Nat.add_assoc]

/-- Recursive pass of a vertex carrier load `c : Fin (l + 1)` along a Boolean word `w` via
`BoxBallSystem.carrierStep`. -/
def carrierPass (l : ℕ) (c : Fin (l + 1)) : List Bool → Fin (l + 1) × List Bool
  | [] => (c, [])
  | b :: bs => let r := carrierStep l c b; let rest := carrierPass l r.1 bs; (rest.1, r.2 :: rest.2)

/-- Definitional equality for `BoxBallSystem.carrierPass`. -/
lemma carrierPass_def (l : ℕ) (c : Fin (l + 1)) (w : List Bool) :
    carrierPass l c w = match w with
      | [] => (c, [])
      | b :: bs =>
        let r := carrierStep l c b; let rest := carrierPass l r.1 bs; (rest.1, r.2 :: rest.2) := by
  cases w <;> rfl

@[simp, grind =] lemma carrierPass_nil (l : ℕ) (c : Fin (l + 1)) :
    carrierPass l c [] = (c, []) := rfl
@[simp, grind =] lemma carrierPass_cons (l : ℕ) (c : Fin (l + 1)) (b : Bool) (bs : List Bool) :
    carrierPass l c (b :: bs) = ((carrierPass l (carrierStep l c b).1 bs).1,
      (carrierStep l c b).2 :: (carrierPass l (carrierStep l c b).1 bs).2) := rfl
@[simp, grind =] theorem carrierPass_snd_length (l : ℕ) (c : Fin (l + 1)) (w : List Bool) :
    (carrierPass l c w).2.length = w.length := by induction w generalizing c <;> simp [*]

/-- Concatenation law for `BoxBallSystem.carrierPass`. -/
theorem carrierPass_append (l : ℕ) (c : Fin (l + 1)) (w₁ w₂ : List Bool) :
    carrierPass l c (w₁ ++ w₂) =
      let r₁ := carrierPass l c w₁; let r₂ := carrierPass l r₁.1 w₂; (r₂.1, r₁.2 ++ r₂.2) := by
  induction w₁ generalizing c <;> simp [*]

/-- Exact equivalence between `BoxBallSystem.affChainStep` and `BoxBallSystem.carrierPass`
lifted from `BoxBallSystem.combR_one_eq_carrierStep`. -/
theorem affChainStep_eq_carrierPass {l : ℕ} (u : CrystalElem l) (a : ℤ) (w : List Bool) :
    (CrystalElem.equivFin l (affChainStep ⟨u, a⟩ (affWord w)).1.elem,
      (affChainStep ⟨u, a⟩ (affWord w)).2.map (fun z ↦ CrystalElem.boolEquiv z.elem)) =
      carrierPass l (CrystalElem.equivFin l u) w := by
  induction w generalizing u a with
  | nil => simp
  | cons b bs ih =>
    have hstep := combR_one_eq_carrierStep u (CrystalElem.boolEquiv.symm b)
    rw [Equiv.apply_symm_apply] at hstep
    rw [affWord_cons, affChainStep_cons, carrierPass_cons]
    have hr : (affCombR (⟨u, a⟩, ⟨CrystalElem.boolEquiv.symm b, 0⟩)).2 =
        ⟨(combR (u, CrystalElem.boolEquiv.symm b)).2,
          a - (energyH u (CrystalElem.boolEquiv.symm b) : ℤ)⟩ := by ext <;> simp
    dsimp only; rw [hr, List.map_cons, affCombR_fst_elem]
    have hih := ih (combR (u, CrystalElem.boolEquiv.symm b)).2
      (a - (energyH u (CrystalElem.boolEquiv.symm b) : ℤ))
    have hfst := congr_arg Prod.fst hih; have hsnd := congr_arg Prod.snd hih
    have hs1 := congr_arg Prod.fst hstep; have hs2 := congr_arg Prod.snd hstep
    dsimp only at hfst hsnd hs1 hs2
    rw [hs1] at hfst hsnd
    exact Prod.ext hfst (congrArg₂ List.cons hs2 hsnd)

/-- Identification of `BoxBallSystem.chainCarrier` and `BoxBallSystem.chainOutput` with
`BoxBallSystem.carrierPass`. -/
theorem chainCarrier_chainOutput_eq_carrierPass {l : ℕ} (u : CrystalElem l) (w : List Bool) :
    (CrystalElem.equivFin l (chainCarrier u w), chainOutput u w) =
      carrierPass l (CrystalElem.equivFin l u) w := affChainStep_eq_carrierPass u 0 w

/-- Charge conservation along a word pass: final carrier load plus output ball count equals initial
carrier load plus input ball count. -/
theorem carrierPass_charge_conservation (l : ℕ) (c : Fin (l + 1)) (w : List Bool) :
    (carrierPass l c w).1.val + wordBallCount (carrierPass l c w).2 = c.val + wordBallCount w := by
  induction w generalizing c with
  | nil => simp
  | cons b bs ih =>
    simp only [carrierPass_cons, wordBallCount_cons]
    have hstep := carrierStep_charge_conservation l c b
    have hih := ih (carrierStep l c b).1; omega

/-- Monotonicity of `BoxBallSystem.carrierPass` final load in the initial carrier load. -/
theorem carrierPass_monotone_in_load (l : ℕ) (w : List Bool) :
    Monotone (fun c : Fin (l + 1) ↦ (carrierPass l c w).1) := by
  intro c₁ c₂ hc
  induction w generalizing c₁ c₂ with
  | nil => exact hc
  | cons b bs ih => exact ih (carrierStep_monotone_in_load b hc)

/-! ### 2. Existence and Uniqueness of Periodic Carriers -/

/-- Predicate asserting that `u : CrystalElem l` is a periodic carrier for configuration `s` of
length `L`, i.e. `u` returns to itself after passing through all sites $0, \dots, L - 1$. -/
def IsPeriodicCarrier (l L : ℕ) (s : PeriodicConfig L) (u : CrystalElem l) : Prop :=
  chainCarrier u (List.ofFn s) = u

/-- Definitional equality for `BoxBallSystem.IsPeriodicCarrier`. -/
lemma isPeriodicCarrier_def (l L : ℕ) (s : PeriodicConfig L) (u : CrystalElem l) :
    IsPeriodicCarrier l L s u = (chainCarrier u (List.ofFn s) = u) := rfl

@[simp, grind =] lemma isPeriodicCarrier_iff (l L : ℕ) (s : PeriodicConfig L)
    (u : CrystalElem l) : IsPeriodicCarrier l L s u ↔ chainCarrier u (List.ofFn s) = u := Iff.rfl

/-- Vertex-transfer characterization of `BoxBallSystem.IsPeriodicCarrier` via
`BoxBallSystem.carrierPass`. -/
theorem isPeriodicCarrier_iff_carrierPass (l L : ℕ) (s : PeriodicConfig L) (u : CrystalElem l) :
    IsPeriodicCarrier l L s u ↔
      (carrierPass l (CrystalElem.equivFin l u) (List.ofFn s)).1 = CrystalElem.equivFin l u := by
  have h := congr_arg Prod.fst (chainCarrier_chainOutput_eq_carrierPass u (List.ofFn s))
  dsimp only at h; rw [isPeriodicCarrier_iff, ← h]
  exact (CrystalElem.equivFin l).injective.eq_iff.symm

private lemma iterate_succ_mono_zero {l : ℕ} (f : Fin (l + 1) → Fin (l + 1)) (hf : Monotone f)
    (k : ℕ) : f^[k] 0 ≤ f^[k + 1] 0 := by
  induction k with
  | zero => exact Fin.zero_le (f 0)
  | succ k ih => simpa only [Function.iterate_succ_apply'] using hf ih

private lemma iterate_mono_le_fixed {l : ℕ} (f : Fin (l + 1) → Fin (l + 1)) (hf : Monotone f)
    {p : Fin (l + 1)} (hp : f p = p) (k : ℕ) : f^[k] 0 ≤ p := by
  induction k with
  | zero => exact Fin.zero_le p
  | succ k ih => rw [Function.iterate_succ_apply', ← hp]; exact hf ih

private lemma iterate_eq_of_eq_succ {α : Type*} (f : α → α) {k : ℕ} {x : α}
    (h : f^[k + 1] x = f^[k] x) (m : ℕ) : f^[k + m] x = f^[k] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih,
      (Function.iterate_succ_apply' f k x).symm, h]

private lemma iterate_last_fixed {l : ℕ} (f : Fin (l + 1) → Fin (l + 1)) (hf : Monotone f) :
    f (f^[l] 0) = f^[l] 0 := by
  by_cases h : ∃ k < l, f^[k + 1] 0 = f^[k] 0
  · obtain ⟨k, hk, hfk⟩ := h
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hk)
    have h1 := iterate_eq_of_eq_succ f hfk (m + 1)
    have h2 := iterate_eq_of_eq_succ f hfk m
    rw [← Nat.add_assoc, ← hm_eq] at h1
    rw [← hm_eq] at h2
    change f (f^[l] 0) = f^[l] 0
    have hsucc : f (f^[l] 0) = f^[l + 1] 0 := (Function.iterate_succ_apply' f l 0).symm
    rw [hsucc, h1, h2]
  · push Not at h
    have hstrict : ∀ k ≤ l, k ≤ (f^[k] 0).val := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt : (f^[k] 0).val < (f^[k + 1] 0).val :=
          lt_of_le_of_ne (iterate_succ_mono_zero f hf k) (Fin.val_ne_iff.mpr (Ne.symm (h k hk)))
        have := ih (Nat.le_of_lt hk); omega
    have hlast : f^[l] 0 = Fin.last l := Fin.ext (by
      have := hstrict l le_rfl; have := Nat.le_of_lt_succ (f^[l] 0).isLt
      simp only [Fin.val_last]; omega)
    have hm : l ≤ (f (Fin.last l)).val := by
      have hm' := iterate_succ_mono_zero f hf l
      nth_rw 1 [hlast] at hm'
      rw [Function.iterate_succ_apply'] at hm'
      change l ≤ (f (f^[l] 0)).val at hm'
      rw [hlast] at hm'
      exact hm'
    rw [hlast]
    exact Fin.ext (le_antisymm (Nat.le_of_lt_succ (f (Fin.last l)).isLt) hm)

private lemma leastFixedPoint_comp_comm {l : ℕ} (A B : Fin (l + 1) → Fin (l + 1))
    (hA : Monotone A) (hB : Monotone B) : B ((A ∘ B)^[l] 0) = (B ∘ A)^[l] 0 := by
  set p₀ := (A ∘ B)^[l] 0; set q₀ := (B ∘ A)^[l] 0
  have hp₀ : A (B p₀) = p₀ := iterate_last_fixed (A ∘ B) (hA.comp hB)
  have hq₀ : B (A q₀) = q₀ := iterate_last_fixed (B ∘ A) (hB.comp hA)
  have hle₁ := iterate_mono_le_fixed (B ∘ A) (hB.comp hA) (congr_arg B hp₀) l
  have hle₂ := iterate_mono_le_fixed (A ∘ B) (hA.comp hB) (congr_arg A hq₀) l
  have hle₃ := hB hle₂; rw [hq₀] at hle₃; exact le_antisymm hle₃ hle₁

/-- Canonical periodic carrier for capacity `l` and configuration `s`, constructed computably as
the minimal fixed point of the monotone round-trip carrier map on `Fin (l + 1)`. -/
def periodicCarrier (l : ℕ) {L : ℕ} (s : PeriodicConfig L) : CrystalElem l :=
  (CrystalElem.equivFin l).symm ((fun c ↦ (carrierPass l c (List.ofFn s)).1)^[l] 0)

/-- Definitional equality for `BoxBallSystem.periodicCarrier`. -/
lemma periodicCarrier_def (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    periodicCarrier l s = (CrystalElem.equivFin l).symm
      ((fun c ↦ (carrierPass l c (List.ofFn s)).1)^[l] 0) := rfl

/-- `BoxBallSystem.periodicCarrier l s` is always a periodic carrier for `s`. -/
theorem isPeriodicCarrier_periodicCarrier (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    IsPeriodicCarrier l L s (periodicCarrier l s) := by
  rw [isPeriodicCarrier_iff_carrierPass, periodicCarrier_def, Equiv.apply_symm_apply]
  exact iterate_last_fixed _ (carrierPass_monotone_in_load l (List.ofFn s))

/-- Existence of a periodic carrier for every capacity `l`, ring length `L`, and configuration
`s : PeriodicConfig L`. -/
theorem exists_isPeriodicCarrier (l L : ℕ) (s : PeriodicConfig L) :
    ∃ u : CrystalElem l, IsPeriodicCarrier l L s u :=
  ⟨periodicCarrier l s, isPeriodicCarrier_periodicCarrier l s⟩

/-- Minimality of `BoxBallSystem.periodicCarrier`: every periodic carrier `u` has at least as
many balls as `periodicCarrier l s`. -/
theorem periodicCarrier_le_of_isPeriodicCarrier {l L : ℕ} {s : PeriodicConfig L}
    {u : CrystalElem l} (hu : IsPeriodicCarrier l L s u) : (periodicCarrier l s).val₁ ≤ u.val₁ := by
  rw [isPeriodicCarrier_iff_carrierPass] at hu
  change (CrystalElem.equivFin l (periodicCarrier l s)) ≤ CrystalElem.equivFin l u
  rw [periodicCarrier_def, Equiv.apply_symm_apply]
  exact iterate_mono_le_fixed _ (carrierPass_monotone_in_load l (List.ofFn s)) hu l

private lemma carrierStep_gap_le {l : ℕ} {c₁ c₂ : Fin (l + 1)} (b : Bool) (hc : c₁ ≤ c₂) :
    (carrierStep l c₂ b).1.val - (carrierStep l c₁ b).1.val ≤ c₂.val - c₁.val := by
  have hv : c₁.val ≤ c₂.val := hc
  cases b
  · rw [carrierStep_false_fst_val, carrierStep_false_fst_val]; omega
  · rw [carrierStep_true_fst_val, carrierStep_true_fst_val]
    have := c₁.isLt; have := c₂.isLt; omega

private lemma carrierPass_gap_le (l : ℕ) (w : List Bool) {c₁ c₂ : Fin (l + 1)} (hc : c₁ ≤ c₂) :
    (carrierPass l c₂ w).1.val - (carrierPass l c₁ w).1.val ≤ c₂.val - c₁.val := by
  induction w generalizing c₁ c₂ with
  | nil => simp
  | cons b bs ih =>
    exact le_trans (ih (carrierStep_monotone_in_load b hc)) (carrierStep_gap_le b hc)

private lemma carrierPass_eq_gap_imp (l : ℕ) (w : List Bool) {c₁ c₂ : Fin (l + 1)}
    (hlt : c₁ < c₂)
    (hgap : (carrierPass l c₂ w).1.val - (carrierPass l c₁ w).1.val = c₂.val - c₁.val) :
    ((carrierPass l c₁ w).1.val : ℤ) - (c₁.val : ℤ) =
      (wordBallCount w : ℤ) - ((w.length - wordBallCount w : ℕ) : ℤ) := by
  induction w generalizing c₁ c₂ with
  | nil => simp
  | cons b bs ih =>
    simp only [carrierPass_cons] at hgap ⊢
    have hle : c₁ ≤ c₂ := le_of_lt hlt
    have hgap1 := carrierPass_gap_le l bs (carrierStep_monotone_in_load b hle)
    have hgap2 := carrierStep_gap_le b hle
    have hstep_gap :
        (carrierStep l c₂ b).1.val - (carrierStep l c₁ b).1.val = c₂.val - c₁.val := by omega
    have hnext_gap :
        (carrierPass l (carrierStep l c₂ b).1 bs).1.val -
          (carrierPass l (carrierStep l c₁ b).1 bs).1.val =
          (carrierStep l c₂ b).1.val - (carrierStep l c₁ b).1.val := by omega
    have hlt' : (carrierStep l c₁ b).1 < (carrierStep l c₂ b).1 := by
      change (carrierStep l c₁ b).1.val < (carrierStep l c₂ b).1.val
      have : c₁.val < c₂.val := hlt; omega
    have hih := ih hlt' hnext_gap; have hwle := wordBallCount_le_length bs
    cases b
    · simp only [carrierStep_false_fst_val] at hstep_gap hih
      have hc1_pos : 0 < c₁.val := by have : c₁.val < c₂.val := hlt; omega
      simp only [wordBallCount_cons, Bool.toNat_false, Nat.zero_add, List.length_cons]; omega
    · simp only [carrierStep_true_fst_val] at hstep_gap hih
      have hc2_lt : c₂.val < l := by have : c₁.val < c₂.val := hlt; have := c₂.isLt; omega
      have hc1_lt : c₁.val < l := lt_trans hlt hc2_lt
      simp only [wordBallCount_cons, Bool.toNat_true, List.length_cons]; omega

/-- Uniqueness of the periodic carrier whenever the configuration is not half-filled
(`2 * ballCount s ≠ L`). -/
theorem unique_isPeriodicCarrier_of_two_mul_balls_ne {l L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) {u₁ u₂ : CrystalElem l}
    (h₁ : IsPeriodicCarrier l L s u₁) (h₂ : IsPeriodicCarrier l L s u₂) : u₁ = u₂ := by
  rw [isPeriodicCarrier_iff_carrierPass] at h₁ h₂
  by_contra hne
  have hne' : CrystalElem.equivFin l u₁ ≠ CrystalElem.equivFin l u₂ :=
    fun he ↦ hne ((CrystalElem.equivFin l).injective he)
  have htwo : ∀ {a b : CrystalElem l},
      (carrierPass l (CrystalElem.equivFin l a) (List.ofFn s)).1 = CrystalElem.equivFin l a →
      (carrierPass l (CrystalElem.equivFin l b) (List.ofFn s)).1 = CrystalElem.equivFin l b →
      CrystalElem.equivFin l a < CrystalElem.equivFin l b → False := by
    intro a b ha hb hlt
    have hgap : (carrierPass l (CrystalElem.equivFin l b) (List.ofFn s)).1.val -
        (carrierPass l (CrystalElem.equivFin l a) (List.ofFn s)).1.val =
        (CrystalElem.equivFin l b).val - (CrystalElem.equivFin l a).val := by rw [ha, hb]
    have heq := carrierPass_eq_gap_imp l (List.ofFn s) hlt hgap
    rw [ha, ← ballCount_eq_wordBallCount, List.length_ofFn] at heq
    have := ballCount_le s; omega
  rcases lt_trichotomy (CrystalElem.equivFin l u₁) (CrystalElem.equivFin l u₂) with h | h | h
  · exact htwo h₁ h₂ h
  · exact hne' h
  · exact htwo h₂ h₁ h

/-- Existence and uniqueness (`∃!`) of the periodic carrier off half-filling. -/
theorem existsUnique_isPeriodicCarrier_of_two_mul_balls_ne {l L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) : ∃! u : CrystalElem l, IsPeriodicCarrier l L s u :=
  ⟨periodicCarrier l s, isPeriodicCarrier_periodicCarrier l s,
    fun _ hu ↦ unique_isPeriodicCarrier_of_two_mul_balls_ne hs hu
      (isPeriodicCarrier_periodicCarrier l s)⟩

/-- Off half-filling, any periodic carrier coincides with `BoxBallSystem.periodicCarrier l s`. -/
theorem periodicCarrier_eq_of_isPeriodicCarrier {l L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) {u : CrystalElem l} (hu : IsPeriodicCarrier l L s u) :
    u = periodicCarrier l s :=
  unique_isPeriodicCarrier_of_two_mul_balls_ne hs hu (isPeriodicCarrier_periodicCarrier l s)

private lemma carrierStep_one (c : Fin 2) (b : Bool) :
    carrierStep 1 c b = (if b then 1 else 0, decide (c.val = 1)) := by
  rcases c with ⟨c, hc⟩
  have h01 : c = 0 ∨ c = 1 := by omega
  rcases h01 with rfl | rfl <;> cases b <;> simp [carrierStep_def]

private lemma carrierPass_one_fst (c : Fin 2) :
    ∀ {w : List Bool} (hw : w ≠ []), (carrierPass 1 c w).1 = if w.getLast hw then 1 else 0
  | [], hw => absurd rfl hw
  | [b], _ => by cases b <;> simp [carrierPass_cons, carrierStep_one]
  | b :: b' :: bs, _ => by
    rw [carrierPass_cons, carrierPass_one_fst (carrierStep 1 c b).1 (List.cons_ne_nil b' bs)]
    simp

/-- For capacity `l = 1` on any nonempty ring (`1 ≤ L`), every periodic carrier equals the
crystal element of the last site `s ⟨L - 1, _⟩`, even at half-filling `2 * ballCount s = L`. -/
theorem unique_isPeriodicCarrier_one {L : ℕ} (hL : 1 ≤ L) {s : PeriodicConfig L}
    {u : CrystalElem 1} (hu : IsPeriodicCarrier 1 L s u) :
    u = CrystalElem.boolEquiv.symm (s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) := by
  rw [isPeriodicCarrier_iff_carrierPass] at hu
  have hne : List.ofFn s ≠ [] := fun h ↦ by
    have hlen := congr_arg List.length h
    simp only [List.length_ofFn, List.length_nil] at hlen; omega
  have hlast : (List.ofFn s).getLast hne = s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
    rw [List.getLast_eq_getElem]; simp
  rw [carrierPass_one_fst _ hne, hlast] at hu
  apply (CrystalElem.equivFin 1).injective; rw [← hu]
  cases s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ <;> simp

/-- Existence and uniqueness (`∃!`) of the capacity-`1` periodic carrier on any nonempty ring. -/
theorem existsUnique_isPeriodicCarrier_one {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) :
    ∃! u : CrystalElem 1, IsPeriodicCarrier 1 L s u :=
  ⟨periodicCarrier 1 s, isPeriodicCarrier_periodicCarrier 1 s, fun _ hu ↦
    (unique_isPeriodicCarrier_one hL hu).trans
      (unique_isPeriodicCarrier_one hL (isPeriodicCarrier_periodicCarrier 1 s)).symm⟩

/-- Explicit formula for `BoxBallSystem.periodicCarrier 1 s` when `1 ≤ L`. -/
theorem periodicCarrier_one {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) :
    periodicCarrier 1 s = CrystalElem.boolEquiv.symm (s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) :=
  unique_isPeriodicCarrier_one hL (isPeriodicCarrier_periodicCarrier 1 s)

/-- Periodic box-ball time evolution $T_l(s)$ of configuration `s` under capacity-`l` carrier. -/
def bbsStep (l : ℕ) {L : ℕ} (s : PeriodicConfig L) : PeriodicConfig L :=
  fun x ↦ ((carrierPass l (CrystalElem.equivFin l (periodicCarrier l s))
    (List.ofFn s)).2)[x.val]'(by rw [carrierPass_snd_length, List.length_ofFn]; exact x.isLt)

/-- Definitional equality for `BoxBallSystem.bbsStep`. -/
lemma bbsStep_def (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    bbsStep l s x = ((carrierPass l (CrystalElem.equivFin l (periodicCarrier l s))
      (List.ofFn s)).2)[x.val]'(by
        rw [carrierPass_snd_length, List.length_ofFn]; exact x.isLt) := rfl

/-- Word-level output characterization `List.ofFn (bbsStep l s) = chainOutput (periodicCarrier l s)
(List.ofFn s)`. -/
@[simp, grind =] theorem list_ofFn_bbsStep (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    List.ofFn (bbsStep l s) = chainOutput (periodicCarrier l s) (List.ofFn s) := by
  have hcc := congr_arg Prod.snd
    (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier l s) (List.ofFn s))
  dsimp only at hcc
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn, bbsStep_def]; exact List.getElem_of_eq hcc.symm _

/-- Prefix characterization `prefixWord (bbsStep l s) x = chainOutput (periodicCarrier l s)
(prefixWord s x)`. -/
theorem prefixWord_bbsStep (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    prefixWord (bbsStep l s) x = chainOutput (periodicCarrier l s) (prefixWord s x) := by
  rw [prefixWord_def, list_ofFn_bbsStep, chainOutput_take, prefixWord_def]

/-- Total $l$-th conserved energy $E_l(s)$ of a periodic configuration `s`. -/
def bbsEnergy (l : ℕ) {L : ℕ} (s : PeriodicConfig L) : ℕ :=
  chainEnergy (periodicCarrier l s) (List.ofFn s)

/-- Definitional equality for `BoxBallSystem.bbsEnergy`. -/
lemma bbsEnergy_def (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    bbsEnergy l s = chainEnergy (periodicCarrier l s) (List.ofFn s) := rfl

/-- Accumulated prefix energy $E_l(s_{<x})$ along the prefix $s_{<x}$ evolved from the periodic
boundary carrier `periodicCarrier l s`. -/
def prefixEnergy (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) : ℕ :=
  chainEnergy (periodicCarrier l s) (prefixWord s x)

/-- Definitional equality for `BoxBallSystem.prefixEnergy`. -/
lemma prefixEnergy_def (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    prefixEnergy l s x = chainEnergy (periodicCarrier l s) (prefixWord s x) := rfl

@[simp, grind =] theorem prefixEnergy_zero (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    prefixEnergy l s 0 = 0 := by simp [prefixEnergy_def]
@[simp, grind =] theorem prefixEnergy_last (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    prefixEnergy l s (Fin.last L) = bbsEnergy l s := by simp [prefixEnergy_def, bbsEnergy_def]

/-- Crystal carrier state $u(x) \in B_l$ at bond $x \in \mathrm{Fin}\,(L + 1)$ during the periodic
evolution $T_l(s)$. -/
def carrierAt (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) : CrystalElem l :=
  chainCarrier (periodicCarrier l s) (prefixWord s x)

/-- Definitional equality for `BoxBallSystem.carrierAt`. -/
lemma carrierAt_def (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    carrierAt l s x = chainCarrier (periodicCarrier l s) (prefixWord s x) := rfl

@[simp, grind =] theorem carrierAt_zero (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    carrierAt l s 0 = periodicCarrier l s := by simp [carrierAt_def]
@[simp, grind =] theorem carrierAt_last (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    carrierAt l s (Fin.last L) = periodicCarrier l s := by
  rw [carrierAt_def, prefixWord_last]; exact isPeriodicCarrier_periodicCarrier l s

/-- Single-site recurrence for `BoxBallSystem.carrierAt`. -/
theorem carrierAt_succ (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    carrierAt l s x.succ =
      (combR (carrierAt l s x.castSucc, CrystalElem.boolEquiv.symm (s x))).2 := by
  simp [carrierAt_def, prefixWord_succ]

/-- Single-site recurrence for `BoxBallSystem.prefixEnergy`. -/
theorem prefixEnergy_succ (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    prefixEnergy l s x.succ = prefixEnergy l s x.castSucc +
      energyH (carrierAt l s x.castSucc) (CrystalElem.boolEquiv.symm (s x)) := by
  simp [prefixEnergy_def, carrierAt_def, prefixWord_succ]

/-- Single-site vertex identification for `(carrierAt l s x.succ, bbsStep l s x)`. -/
theorem carrierAt_succ_step (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    (CrystalElem.equivFin l (carrierAt l s x.succ), bbsStep l s x) =
      carrierStep l (CrystalElem.equivFin l (carrierAt l s x.castSucc)) (s x) := by
  have hpw := prefixWord_bbsStep l s x.succ
  rw [prefixWord_succ, prefixWord_succ, prefixWord_bbsStep, chainOutput_append,
    ← carrierAt_def] at hpw
  simp only [chainOutput_cons, chainOutput_nil, List.append_cancel_left_eq,
    List.cons.injEq, and_true] at hpw
  have hcomb :=
    combR_one_eq_carrierStep (carrierAt l s x.castSucc) (CrystalElem.boolEquiv.symm (s x))
  rw [Equiv.apply_symm_apply] at hcomb
  rw [carrierAt_succ, hpw]; exact hcomb

/-- Number of balls $j^{(l)}(x) = (u(x))_1$ carried at bond $x \in \mathrm{Fin}\,(L + 1)$ during
the periodic evolution $T_l(s)$. -/
def bbsCarrierLoad (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) : ℕ :=
  (carrierAt l s x).val₁

/-- Definitional equality for `BoxBallSystem.bbsCarrierLoad`. -/
lemma bbsCarrierLoad_def (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    bbsCarrierLoad l s x = (carrierAt l s x).val₁ := rfl

@[simp, grind =] theorem bbsCarrierLoad_last (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    bbsCarrierLoad l s (Fin.last L) = bbsCarrierLoad l s 0 := by simp [bbsCarrierLoad_def]

/-- Upper bound `bbsCarrierLoad l s x ≤ l`. -/
theorem bbsCarrierLoad_le (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    bbsCarrierLoad l s x ≤ l := (carrierAt l s x).val₁_le

/-! ### 3. Translation for $T_1$, Conservation Laws, and Yang--Baxter Commutativity -/

private lemma combR_one_fst_snd (u : CrystalElem 1) (b : Bool) :
    (combR (u, CrystalElem.boolEquiv.symm b)).2 = CrystalElem.boolEquiv.symm b ∧
      CrystalElem.boolEquiv (combR (u, CrystalElem.boolEquiv.symm b)).1 =
        CrystalElem.boolEquiv u := by
  have h := combR_one_eq_carrierStep u (CrystalElem.boolEquiv.symm b)
  rw [Equiv.apply_symm_apply, carrierStep_one] at h
  have hfst := congr_arg Prod.fst h; have hsnd := congr_arg Prod.snd h
  dsimp only at hfst hsnd
  refine ⟨(CrystalElem.equivFin 1).injective (by rw [hfst]; cases b <;> simp), ?_⟩
  rw [hsnd]
  cases hu : CrystalElem.boolEquiv u
  · rw [CrystalElem.boolEquiv_eq_false_iff] at hu; simp [hu]
  · rw [CrystalElem.boolEquiv_eq_true_iff] at hu; simp [hu]

/-- Explicit cyclic expression for `BoxBallSystem.carrierAt 1 s x` on any nonempty ring. -/
theorem carrierAt_one {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) (x : Fin (L + 1)) :
    carrierAt 1 s x =
      CrystalElem.boolEquiv.symm (s ⟨(x.val + L - 1) % L, Nat.mod_lt _ hL⟩) := by
  rcases x with ⟨n, hn⟩
  cases n with
  | zero =>
    rw [show (⟨0, hn⟩ : Fin (L + 1)) = 0 from rfl, carrierAt_zero, periodicCarrier_one hL]
    congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt (Nat.sub_lt hL Nat.one_pos)]
  | succ k =>
    have hlt : k < L := Nat.lt_of_succ_lt_succ hn
    let kf : Fin L := ⟨k, hlt⟩
    rw [show (⟨k + 1, hn⟩ : Fin (L + 1)) = kf.succ from rfl, carrierAt_succ,
      (combR_one_fst_snd _ (s kf)).1]
    congr 2; apply Fin.ext; dsimp only [kf]; simp only [Fin.val_succ]
    rw [show k + 1 + L - 1 = k + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- For capacity $l = 1$ on any nonempty ring ($1 \le L$), `BoxBallSystem.bbsStep 1` is the
cyclic right shift by one lattice site. -/
theorem bbsStep_one_eq_shift {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) (i : Fin L) :
    bbsStep 1 s i = s ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩ := by
  have hsnd := congr_arg Prod.snd (carrierAt_succ_step 1 s i)
  dsimp only at hsnd; rw [carrierStep_one, carrierAt_one hL s i.castSucc] at hsnd
  have hval : (CrystalElem.equivFin 1
      (CrystalElem.boolEquiv.symm
        (s ⟨(i.castSucc.val + L - 1) % L, Nat.mod_lt _ hL⟩))).val =
      (s ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩).toNat := by
    simp only [CrystalElem.equivFin_apply_val, Fin.val_castSucc]
    cases s ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩ <;> simp
  rw [hsnd, hval]; cases s ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩ <;> simp

private lemma carrierAt_one_castSucc {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) (x : Fin L) :
    carrierAt 1 s x.castSucc = CrystalElem.boolEquiv.symm (bbsStep 1 s x) := by
  rw [carrierAt_one hL, bbsStep_one_eq_shift hL, Fin.val_castSucc]

private lemma carrierAt_one_succ {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) (x : Fin L) :
    carrierAt 1 s x.succ = CrystalElem.boolEquiv.symm (s x) := by
  rw [carrierAt_one hL]; congr 2; apply Fin.ext; dsimp only
  simp only [Fin.val_succ]
  rw [show x.val + 1 + L - 1 = x.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

/-- Conservation of the total number of balls under `BoxBallSystem.bbsStep l`. -/
theorem ballCount_bbsStep (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    ballCount (bbsStep l s) = ballCount s := by
  rw [ballCount_eq_wordBallCount, ballCount_eq_wordBallCount, list_ofFn_bbsStep]
  have hcons := carrierPass_charge_conservation l (CrystalElem.equivFin l (periodicCarrier l s))
    (List.ofFn s)
  have hsnd := (congr_arg Prod.snd
    (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier l s) (List.ofFn s))).symm
  dsimp only at hsnd
  have hfst : (carrierPass l (CrystalElem.equivFin l (periodicCarrier l s)) (List.ofFn s)).1 =
      CrystalElem.equivFin l (periodicCarrier l s) :=
    (isPeriodicCarrier_iff_carrierPass l L s (periodicCarrier l s)).mp
      (isPeriodicCarrier_periodicCarrier l s)
  rw [hfst, hsnd] at hcons; omega

/-- Unconditional invariance of `BoxBallSystem.bbsEnergy k` under the translation `bbsStep 1`
for all $k, L \in \mathbb{N}$ and all configurations `s` (including half-filling). -/
theorem bbsEnergy_bbsStep_one (k : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    bbsEnergy k (bbsStep 1 s) = bbsEnergy k s := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [show bbsStep 1 s = s from funext fun i ↦ Fin.elim0 i]
  · set lastIdx : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    have hsplit_s : List.ofFn s = (List.ofFn s).take (L - 1) ++ [s lastIdx] := by
      have hdrop : (List.ofFn s).drop (L - 1) = [s lastIdx] := by
        refine List.ext_getElem (by simp; omega) fun i _ hi₂ ↦ ?_
        have hi0 : i = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hi₂; exact hi₂
        subst hi0; simp [lastIdx]
      rw [← hdrop, List.take_append_drop]
    have hsplit_shift : List.ofFn (bbsStep 1 s) =
        [s lastIdx] ++ (List.ofFn s).take (L - 1) := by
      refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
      simp only [List.length_ofFn] at hi₁; rw [List.getElem_ofFn, bbsStep_one_eq_shift hL]
      cases i with
      | zero =>
        simp only [Nat.zero_add, List.singleton_append, List.getElem_cons_zero]
        congr 1; apply Fin.ext; simp [lastIdx, Nat.mod_eq_of_lt (Nat.sub_lt hL Nat.one_pos)]
      | succ m =>
        simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_take,
          List.getElem_ofFn]
        congr 1; apply Fin.ext; change (m + 1 + L - 1) % L = m
        rw [show m + 1 + L - 1 = m + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    let A : Fin (k + 1) → Fin (k + 1) := fun c ↦ (carrierPass k c [s lastIdx]).1
    let B : Fin (k + 1) → Fin (k + 1) :=
      fun c ↦ (carrierPass k c ((List.ofFn s).take (L - 1))).1
    have hcomp₁ : (fun c ↦ (carrierPass k c (List.ofFn s)).1) = A ∘ B := by
      funext c; dsimp only [Function.comp_apply]
      change (carrierPass k c (List.ofFn s)).1 =
        (carrierPass k (carrierPass k c ((List.ofFn s).take (L - 1))).1 [s lastIdx]).1
      nth_rw 1 [hsplit_s]; rw [carrierPass_append]
    have hcomp₂ : (fun c ↦ (carrierPass k c (List.ofFn (bbsStep 1 s))).1) = B ∘ A := by
      funext c; dsimp only [Function.comp_apply]
      change (carrierPass k c (List.ofFn (bbsStep 1 s))).1 =
        (carrierPass k (carrierPass k c [s lastIdx]).1 ((List.ofFn s).take (L - 1))).1
      rw [hsplit_shift, carrierPass_append]
    have hpc : periodicCarrier k (bbsStep 1 s) =
        chainCarrier (periodicCarrier k s) ((List.ofFn s).take (L - 1)) := by
      apply (CrystalElem.equivFin k).injective
      rw [periodicCarrier_def, Equiv.apply_symm_apply, hcomp₂,
        ← leastFixedPoint_comp_comm A B (carrierPass_monotone_in_load k [s lastIdx])
          (carrierPass_monotone_in_load k ((List.ofFn s).take (L - 1))), ← hcomp₁]
      have hcc := congr_arg Prod.fst
        (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier k s) ((List.ofFn s).take (L - 1)))
      dsimp only at hcc; rw [hcc, periodicCarrier_def, Equiv.apply_symm_apply]
    have hper : chainCarrier (chainCarrier (periodicCarrier k s) ((List.ofFn s).take (L - 1)))
        [s lastIdx] = periodicCarrier k s := by
      rw [← chainCarrier_append, ← hsplit_s]; exact isPeriodicCarrier_periodicCarrier k s
    have hrhs : chainEnergy (periodicCarrier k s) (List.ofFn s) =
        chainEnergy (periodicCarrier k s) ((List.ofFn s).take (L - 1)) +
          chainEnergy (chainCarrier (periodicCarrier k s) ((List.ofFn s).take (L - 1)))
            [s lastIdx] := by
      nth_rw 1 [hsplit_s]; rw [chainEnergy_append]
    rw [bbsEnergy_def, hsplit_shift, chainEnergy_append, hpc, hper, bbsEnergy_def, hrhs,
      Nat.add_comm]

private lemma map_elem_affWord_map (ws : List (AffCrystal 1)) :
    (affWord (ws.map fun z ↦ CrystalElem.boolEquiv z.elem)).map AffCrystal.elem =
      ws.map AffCrystal.elem := by
  induction ws with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, affWord_cons, List.map_cons]
    dsimp only
    rw [Equiv.symm_apply_apply, ih]
    rfl

private lemma chain_yangBaxter_word {i l : ℕ} (uPrime : CrystalElem i) (u : CrystalElem l)
    (w : List Bool) :
    let uTilde := (combR (uPrime, u)).1; let uTildePrime := (combR (uPrime, u)).2
    chainOutput uPrime (chainOutput u w) = chainOutput uTilde (chainOutput uTildePrime w) ∧
      combR (chainCarrier uPrime (chainOutput u w), chainCarrier u w) =
        (chainCarrier uTilde (chainOutput uTildePrime w), chainCarrier uTildePrime w) ∧
      (chainEnergy uTilde (chainOutput uTildePrime w) : ℤ) - (chainEnergy u w : ℤ) +
        (energyH (chainCarrier uPrime (chainOutput u w)) (chainCarrier u w) : ℤ) =
        (energyH uPrime u : ℤ) ∧
      (chainEnergy uPrime (chainOutput u w) : ℤ) - (chainEnergy uTildePrime w : ℤ) +
        (energyH (chainCarrier uPrime (chainOutput u w)) (chainCarrier u w) : ℤ) =
        (energyH uPrime u : ℤ) := by
  let uTilde := (combR (uPrime, u)).1; let uTildePrime := (combR (uPrime, u)).2
  have hyb := affChainStep_yangBaxter ⟨uPrime, 0⟩ ⟨u, 0⟩ (affWord w)
  dsimp only at hyb
  have hr1_fst : (affChainStep ⟨u, 0⟩ (affWord w)).1 =
      ⟨chainCarrier u w, -(chainEnergy u w : ℤ)⟩ :=
    AffCrystal.ext rfl (by dsimp only; rw [affChainStep_fst_exp_affWord]; ring)
  have hr1_map : (affChainStep ⟨u, 0⟩ (affWord w)).2.map AffCrystal.elem =
      (affWord (chainOutput u w)).map AffCrystal.elem :=
    (map_elem_affWord_map (affChainStep ⟨u, 0⟩ (affWord w)).2).symm
  have hr2 := affChainStep_indep_exp ⟨uPrime, 0⟩ hr1_map
  have hr2_fst : (affChainStep ⟨uPrime, 0⟩ (affChainStep ⟨u, 0⟩ (affWord w)).2).1 =
      ⟨chainCarrier uPrime (chainOutput u w), -(chainEnergy uPrime (chainOutput u w) : ℤ)⟩ :=
    AffCrystal.ext (by rw [hr2.1]; rfl)
      (by dsimp only; rw [hr2.1, affChainStep_fst_exp_affWord]; ring)
  have hcross0 : affCombR (⟨uPrime, 0⟩, ⟨u, 0⟩) =
      (⟨uTilde, (energyH uPrime u : ℤ)⟩, ⟨uTildePrime, -(energyH uPrime u : ℤ)⟩) :=
    Prod.ext (AffCrystal.ext rfl (by rw [affCombR_fst_exp]; dsimp only; ring))
      (AffCrystal.ext rfl (by rw [affCombR_snd_exp]; dsimp only; ring))
  have hl1_shift :=
    affChainStep_shift uTildePrime (-(energyH uPrime u : ℤ)) (affWord w)
  have hl1_map : (affChainStep ⟨uTildePrime, -(energyH uPrime u : ℤ)⟩ (affWord w)).2.map
      AffCrystal.elem = (affWord (chainOutput uTildePrime w)).map AffCrystal.elem := by
    rw [hl1_shift.2]
    exact (map_elem_affWord_map (affChainStep ⟨uTildePrime, 0⟩ (affWord w)).2).symm
  have hl2_ind := affChainStep_indep_exp ⟨uTilde, (energyH uPrime u : ℤ)⟩ hl1_map
  have hl2_shift :=
    affChainStep_shift uTilde (energyH uPrime u : ℤ) (affWord (chainOutput uTildePrime w))
  rw [hr1_fst, hr2_fst, hcross0, hl1_shift.1, hl2_ind.1, hl2_shift.1] at hyb
  have h1 := congr_arg Prod.fst hyb; have h2 := congr_arg (fun t ↦ t.2.1) hyb
  have h3 := congr_arg (fun t ↦ t.2.2) hyb
  have helem1 := congr_arg AffCrystal.elem h1; have helem2 := congr_arg AffCrystal.elem h2
  have hexp1 := congr_arg AffCrystal.exp h1; have hexp2 := congr_arg AffCrystal.exp h2
  simp only [affCombR_fst_elem, affCombR_snd_elem, affCombR_fst_exp, affCombR_snd_exp]
    at helem1 helem2 hexp1 hexp2
  rw [affChainStep_fst_exp_affWord] at hexp1 hexp2
  have hout : chainOutput uPrime (chainOutput u w) =
      chainOutput uTilde (chainOutput uTildePrime w) := by
    have hm := congr_arg (List.map fun z : AffCrystal 1 ↦ CrystalElem.boolEquiv z.elem) h3
    have hmL : List.map (fun z : AffCrystal 1 ↦ CrystalElem.boolEquiv z.elem)
        (affChainStep ⟨uPrime, 0⟩ (affChainStep ⟨u, 0⟩ (affWord w)).2).2 =
        chainOutput uPrime (chainOutput u w) := by
      have hm2 := congr_arg (List.map CrystalElem.boolEquiv) hr2.2
      rw [List.map_map, List.map_map] at hm2
      exact hm2
    have hmR : List.map (fun z : AffCrystal 1 ↦ CrystalElem.boolEquiv z.elem)
        (affChainStep ⟨uTilde, (energyH uPrime u : ℤ)⟩
          (affChainStep ⟨uTildePrime, -(energyH uPrime u : ℤ)⟩ (affWord w)).2).2 =
        chainOutput uTilde (chainOutput uTildePrime w) := by
      have hm2 := congr_arg (List.map CrystalElem.boolEquiv) hl2_ind.2
      rw [hl2_shift.2, List.map_map, List.map_map] at hm2
      exact hm2
    rw [← hmL, ← hmR]; exact hm
  dsimp only [uTilde, uTildePrime] at hout helem1 helem2 hexp1 hexp2 ⊢
  exact ⟨hout, Prod.ext helem1 helem2, by omega, by omega⟩

private lemma combR_carrierAt_master {l i : ℕ} {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) :
    (periodicCarrier l (bbsStep i s), periodicCarrier i s) =
        combR (periodicCarrier i (bbsStep l s), periodicCarrier l s) ∧
      bbsStep i (bbsStep l s) = bbsStep l (bbsStep i s) ∧
      bbsEnergy i (bbsStep l s) = bbsEnergy i s := by
  let u := periodicCarrier l s; let uPrime := periodicCarrier i (bbsStep l s)
  obtain ⟨hout, hcar, _, he2⟩ := chain_yangBaxter_word uPrime u (List.ofFn s)
  have hu_per : chainCarrier u (List.ofFn s) = u := isPeriodicCarrier_periodicCarrier l s
  have hu'_per : chainCarrier uPrime (chainOutput u (List.ofFn s)) = uPrime := by
    rw [← list_ofFn_bbsStep]; exact isPeriodicCarrier_periodicCarrier i (bbsStep l s)
  rw [hu_per, hu'_per] at hcar he2
  have huTP_eq : (combR (uPrime, u)).2 = periodicCarrier i s :=
    periodicCarrier_eq_of_isPeriodicCarrier hs (congr_arg Prod.snd hcar).symm
  have hs_i : 2 * ballCount (bbsStep i s) ≠ L := by rwa [ballCount_bbsStep]
  have huT_eq : (combR (uPrime, u)).1 = periodicCarrier l (bbsStep i s) :=
    periodicCarrier_eq_of_isPeriodicCarrier hs_i (by
      have h1 := (congr_arg Prod.fst hcar).symm
      rwa [huTP_eq, ← list_ofFn_bbsStep] at h1)
  refine ⟨Prod.ext huT_eq.symm huTP_eq.symm, ?_, ?_⟩
  · dsimp only [u, uPrime] at hout huTP_eq huT_eq
    rw [← list_ofFn_bbsStep, ← list_ofFn_bbsStep, huTP_eq, ← list_ofFn_bbsStep, huT_eq,
      ← list_ofFn_bbsStep] at hout
    funext x
    have hget := congr_arg (fun ls : List Bool ↦ ls[x.val]?) hout
    simp only [List.getElem?_ofFn, x.isLt, dite_true, Option.some.injEq] at hget
    exact hget
  · rw [huTP_eq, ← bbsEnergy_def, ← list_ofFn_bbsStep, ← bbsEnergy_def] at he2; omega

/-- Yang--Baxter commutativity of periodic time evolutions $T_l(T_i(s)) = T_i(T_l(s))$ off
half-filling (`2 * ballCount s ≠ L`). -/
theorem bbsStep_comm (l i : ℕ) {L : ℕ} {s : PeriodicConfig L} (hs : 2 * ballCount s ≠ L) :
    bbsStep l (bbsStep i s) = bbsStep i (bbsStep l s) :=
  (combR_carrierAt_master hs).2.1.symm

/-- Conservation of the $i$-th energy $E_i(T_l(s)) = E_i(s)$ under the time evolution $T_l$ off
half-filling (`2 * ballCount s ≠ L`). -/
theorem bbsEnergy_bbsStep (l i : ℕ) {L : ℕ} {s : PeriodicConfig L} (hs : 2 * ballCount s ≠ L) :
    bbsEnergy i (bbsStep l s) = bbsEnergy i s :=
  (combR_carrierAt_master hs).2.2

private lemma bbsEnergy_bbsStep_iterate (n k t : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) :
    bbsEnergy k ((bbsStep n)^[t] s) = bbsEnergy k s ∧ 2 * ballCount ((bbsStep n)^[t] s) ≠ L := by
  induction t with
  | zero => exact ⟨rfl, hs⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(bbsEnergy_bbsStep n k ih.2).trans ih.1, by rw [ballCount_bbsStep]; exact ih.2⟩

/-! ### 4. Generalized Microscopic Currents and Continuity Equations -/

/-- Generalized microscopic current $\hat{\eta}^{(l)}_i(x) = H(u'(x) \otimes u(x))$ at bond
$x \in \mathrm{Fin}\,(L + 1)$, where $u(x)$ is the capacity-$l$ carrier on $s$ and $u'(x)$ is
the capacity-$i$ carrier on $T_l(s)$. -/
def genCurrent (l i : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) : ℕ :=
  energyH (carrierAt i (bbsStep l s) x) (carrierAt l s x)

/-- Definitional equality for `BoxBallSystem.genCurrent`. -/
lemma genCurrent_def (l i : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin (L + 1)) :
    genCurrent l i s x = energyH (carrierAt i (bbsStep l s) x) (carrierAt l s x) := rfl

@[simp, grind =] theorem genCurrent_last (l i : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    genCurrent l i s (Fin.last L) = genCurrent l i s 0 := by simp [genCurrent_def]

private lemma carrierAt_yangBaxter_prefix {l i : ℕ} {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) (x : Fin (L + 1)) :
    combR (carrierAt i (bbsStep l s) x, carrierAt l s x) =
        (carrierAt l (bbsStep i s) x, carrierAt i s x) ∧
      (prefixEnergy i (bbsStep l s) x : ℤ) - (prefixEnergy i s x : ℤ) +
        (genCurrent l i s x : ℤ) = (genCurrent l i s 0 : ℤ) ∧
      (prefixEnergy l (bbsStep i s) x : ℤ) - (prefixEnergy l s x : ℤ) +
        (genCurrent l i s x : ℤ) = (genCurrent l i s 0 : ℤ) := by
  obtain ⟨hpair, _, _⟩ := combR_carrierAt_master (l := l) (i := i) hs
  obtain ⟨_, hcar, he1, he2⟩ :=
    chain_yangBaxter_word (periodicCarrier i (bbsStep l s)) (periodicCarrier l s) (prefixWord s x)
  have h1 : (combR (periodicCarrier i (bbsStep l s), periodicCarrier l s)).1 =
      periodicCarrier l (bbsStep i s) := (congr_arg Prod.fst hpair).symm
  have h2 : (combR (periodicCarrier i (bbsStep l s), periodicCarrier l s)).2 =
      periodicCarrier i s := (congr_arg Prod.snd hpair).symm
  rw [h1] at hcar he1
  rw [h2] at hcar he1 he2
  simp only [← prefixWord_bbsStep] at hcar he1 he2
  change combR (carrierAt i (bbsStep l s) x, carrierAt l s x) =
      (carrierAt l (bbsStep i s) x, carrierAt i s x) at hcar
  change (prefixEnergy l (bbsStep i s) x : ℤ) - (prefixEnergy l s x : ℤ) +
      (genCurrent l i s x : ℤ) = (genCurrent l i s 0 : ℤ) at he1
  change (prefixEnergy i (bbsStep l s) x : ℤ) - (prefixEnergy i s x : ℤ) +
      (genCurrent l i s x : ℤ) = (genCurrent l i s 0 : ℤ) at he2
  exact ⟨hcar, he2, he1⟩

/-- Index symmetry $\hat{\eta}^{(l)}_i(x) = \hat{\eta}^{(i)}_l(x)$ of generalized currents off
half-filling (`2 * ballCount s ≠ L`). -/
theorem genCurrent_comm (l i : ℕ) {L : ℕ} {s : PeriodicConfig L} (hs : 2 * ballCount s ≠ L)
    (x : Fin (L + 1)) : genCurrent l i s x = genCurrent i l s x := by
  have h := (carrierAt_yangBaxter_prefix (l := l) (i := i) hs x).1
  rw [genCurrent_def, genCurrent_def,
    ← energyH_combR (carrierAt i (bbsStep l s) x) (carrierAt l s x), h]

/-- Space-$[0, x]$-integrated discrete continuity equation for $E_i$ under time evolution $T_l$:
$E_i(T_l(s_{<x})) - E_i(s_{<x}) + \hat{\eta}^{(l)}_i(x) = \hat{\eta}^{(l)}_i(0)$. -/
theorem prefixEnergy_continuity_right (l i : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) (x : Fin (L + 1)) :
    (prefixEnergy i (bbsStep l s) x : ℤ) - (prefixEnergy i s x : ℤ) +
      (genCurrent l i s x : ℤ) = (genCurrent l i s 0 : ℤ) :=
  (carrierAt_yangBaxter_prefix (l := l) (i := i) hs x).2.1

/-- Space-$[0, x]$-integrated discrete continuity equation for $E_l$ under time evolution $T_i$:
$E_l(T_i(s_{<x})) - E_l(s_{<x}) + \hat{\eta}^{(i)}_l(x) = \hat{\eta}^{(i)}_l(0)$. -/
theorem prefixEnergy_continuity_left (l i : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) (x : Fin (L + 1)) :
    (prefixEnergy l (bbsStep i s) x : ℤ) - (prefixEnergy l s x : ℤ) +
      (genCurrent i l s x : ℤ) = (genCurrent i l s 0 : ℤ) := by
  have h := (carrierAt_yangBaxter_prefix (l := l) (i := i) hs x).2.2
  rwa [genCurrent_comm l i hs x, genCurrent_comm l i hs 0] at h

/-- Local discrete ball continuity equation at site `x : Fin L`:
$(T_l(s))_x - s_x = j^{(l)}(x) - j^{(l)}(x + 1)$. -/
theorem bbsStep_ball_continuity (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    ((bbsStep l s x).toNat : ℤ) - (s x).toNat =
      (bbsCarrierLoad l s x.castSucc : ℤ) - (bbsCarrierLoad l s x.succ : ℤ) := by
  have hcons := carrierStep_charge_conservation l
    (CrystalElem.equivFin l (carrierAt l s x.castSucc)) (s x)
  rw [← carrierAt_succ_step l s x] at hcons
  simp only [CrystalElem.equivFin_apply_val] at hcons
  rw [bbsCarrierLoad_def, bbsCarrierLoad_def]; omega

private lemma sum_fin_le_sum {n : ℕ} {f g : Fin n → ℤ} (hfg : ∀ k, f k ≤ g k) :
    ∑ k : Fin n, f k ≤ ∑ k : Fin n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; exact add_le_add (hfg 0) (ih fun k ↦ hfg k.succ)

private lemma sum_fin_telescope {n : ℕ} (f : Fin (n + 1) → ℤ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (∑ k : Fin n, (f k.castSucc.succ - f k.castSucc.castSucc)) =
        ∑ k : Fin n, (f k.succ.castSucc - f k.castSucc.castSucc) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Fin.succ_castSucc]
    rw [Fin.sum_univ_castSucc, h1, ih (fun j ↦ f j.castSucc)]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have hcast : (Fin.last n).castSucc = Fin.castSucc (Fin.last n) := rfl
    rw [Fin.castSucc_zero, hlast, hcast]; ring

private lemma carrierPass_fst_val_le_add (l : ℕ) (c : Fin (l + 1)) (w : List Bool) :
    (carrierPass l c w).1.val ≤ c.val + wordBallCount w := by
  induction w generalizing c with
  | nil => simp
  | cons b bs ih =>
    simp only [carrierPass_cons, wordBallCount_cons]
    have hih := ih (carrierStep l c b).1
    have hc_le : c.val ≤ l := Nat.le_of_lt_succ c.isLt
    cases b
    · rw [carrierStep_false_fst_val] at hih; simp only [Bool.toNat_false]; omega
    · rw [carrierStep_true_fst_val] at hih; simp only [Bool.toNat_true]
      have hmin : min l (c.val + 1) ≤ c.val + 1 := min_le_right _ _; omega

private lemma wordBallCount_take_le (w : List Bool) (k : ℕ) :
    wordBallCount (w.take k) ≤ wordBallCount w := by
  have h := congr_arg wordBallCount (List.take_append_drop k w)
  rw [wordBallCount_append] at h; omega

private lemma wordBallCount_drop_le (w : List Bool) (k : ℕ) :
    wordBallCount (w.drop k) ≤ wordBallCount w := by
  have h := congr_arg wordBallCount (List.take_append_drop k w)
  rw [wordBallCount_append] at h; omega

private lemma bbsCarrierLoad_slice_le (l : ℕ) {L : ℕ} (s : PeriodicConfig L)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ L) :
    bbsCarrierLoad l s ⟨k, Nat.lt_succ_of_le hk⟩ ≤
      bbsCarrierLoad l s ⟨j, Nat.lt_succ_of_le (le_trans hjk hk)⟩ +
        wordBallCount (((List.ofFn s).drop j).take (k - j)) := by
  have htake : prefixWord s ⟨k, Nat.lt_succ_of_le hk⟩ =
      prefixWord s ⟨j, Nat.lt_succ_of_le (le_trans hjk hk)⟩ ++
        (((List.ofFn s).drop j).take (k - j)) := by
    rw [prefixWord_def, prefixWord_def]
    have hlen : ((List.ofFn s).take j).length = j := by
      simp [Nat.min_eq_left (le_trans hjk hk)]
    nth_rw 1 [← List.take_append_drop j (List.ofFn s), List.take_append]
    simp [hlen, hjk]
  have hcc := congr_arg (fun p ↦ p.1.val) (chainCarrier_chainOutput_eq_carrierPass
    (carrierAt l s ⟨j, Nat.lt_succ_of_le (le_trans hjk hk)⟩)
    (((List.ofFn s).drop j).take (k - j)))
  simp only [CrystalElem.equivFin_apply_val] at hcc
  have hle := carrierPass_fst_val_le_add l
    (CrystalElem.equivFin l (carrierAt l s ⟨j, Nat.lt_succ_of_le (le_trans hjk hk)⟩))
    (((List.ofFn s).drop j).take (k - j))
  dsimp only [CrystalElem.equivFin_apply_val] at hle
  rw [← hcc] at hle
  simpa only [bbsCarrierLoad_def, carrierAt_def, htake, chainCarrier_append] using hle

private lemma exists_bbsCarrierLoad_zero_of_two_mul_lt (l : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s < L) : ∃ y : Fin (L + 1), bbsCarrierLoad l s y = 0 := by
  by_contra h; push Not at h
  have hsum_step : ∀ k : Fin L,
      (bbsCarrierLoad l s k.succ : ℤ) - (bbsCarrierLoad l s k.castSucc : ℤ) ≤
        2 * ((s k).toNat : ℤ) - 1 := fun k ↦ by
    have hk : 0 < (carrierAt l s k.castSucc).val₁ := Nat.pos_of_ne_zero (h k.castSucc)
    have hstep := congr_arg (fun p ↦ p.1.val) (carrierAt_succ_step l s k)
    rw [CrystalElem.equivFin_apply_val] at hstep
    rw [bbsCarrierLoad_def, bbsCarrierLoad_def]
    cases hb : s k
    · rw [hb, carrierStep_false_fst_val, CrystalElem.equivFin_apply_val] at hstep
      simp only [Bool.toNat_false]; omega
    · rw [hb, carrierStep_true_fst_val, CrystalElem.equivFin_apply_val] at hstep
      simp only [Bool.toNat_true]; omega
  have htele : ∑ k : Fin L,
      ((bbsCarrierLoad l s k.succ : ℤ) - (bbsCarrierLoad l s k.castSucc : ℤ)) = 0 := by
    rw [sum_fin_telescope (fun y ↦ (bbsCarrierLoad l s y : ℤ)), bbsCarrierLoad_last]; ring
  have hbound := sum_fin_le_sum hsum_step
  have hrhs : ∑ k : Fin L, (2 * ((s k).toNat : ℤ) - 1) = 2 * (ballCount s : ℤ) - (L : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one, ballCount_def]; push_cast; rfl
  omega

/-- In the low-density regime `2 * ballCount s < L`, every bond carrier load is bounded above
by `ballCount s`. -/
theorem bbsCarrierLoad_le_ballCount (l : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s < L) (x : Fin (L + 1)) : bbsCarrierLoad l s x ≤ ballCount s := by
  obtain ⟨y, hy⟩ := exists_bbsCarrierLoad_zero_of_two_mul_lt l hs
  rcases le_total y.val x.val with hyx | hxy
  · have hle := bbsCarrierLoad_slice_le l s hyx (Nat.le_of_lt_succ x.isLt)
    have hx_eq : (⟨x.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ x.isLt)⟩ : Fin (L + 1)) = x := rfl
    have hy_eq : (⟨y.val, _⟩ : Fin (L + 1)) = y := rfl
    rw [hx_eq, hy_eq, hy, Nat.zero_add] at hle
    exact le_trans hle (le_trans (wordBallCount_take_le _ _)
      (le_trans (wordBallCount_drop_le _ _) (by rw [← ballCount_eq_wordBallCount])))
  · have hle1 := bbsCarrierLoad_slice_le l s (Nat.le_of_lt_succ y.isLt) le_rfl
    have hl_eq : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
    have hy_eq : (⟨y.val, _⟩ : Fin (L + 1)) = y := rfl
    rw [hl_eq, hy_eq, bbsCarrierLoad_last, hy, Nat.zero_add] at hle1
    have hle1' := le_trans hle1 (wordBallCount_take_le _ _)
    have hle2 := bbsCarrierLoad_slice_le l s (Nat.zero_le x.val) (Nat.le_of_lt_succ x.isLt)
    have h0_eq : (⟨0, Nat.lt_succ_of_le (le_trans (Nat.zero_le x.val)
      (Nat.le_of_lt_succ x.isLt))⟩ : Fin (L + 1)) = 0 := rfl
    have hx_eq : (⟨x.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ x.isLt)⟩ : Fin (L + 1)) = x := rfl
    rw [h0_eq, hx_eq, List.drop_zero, Nat.sub_zero] at hle2
    have htake : wordBallCount ((List.ofFn s).take x.val) ≤
        wordBallCount ((List.ofFn s).take y.val) := by
      rw [show (List.ofFn s).take x.val = ((List.ofFn s).take y.val).take x.val
        from by rw [List.take_take, Nat.min_eq_left hxy]]
      exact wordBallCount_take_le _ _
    have htot := congr_arg wordBallCount (List.take_append_drop y.val (List.ofFn s))
    rw [wordBallCount_append, ← ballCount_eq_wordBallCount] at htot; omega

/-- Large-capacity ball-current specialization: when `L ≤ i` and `2 * ballCount s < L`,
$\hat{\eta}^{(l)}_i(x) = j^{(l)}(x)$. -/
theorem genCurrent_large_right (l i : ℕ) {L : ℕ} {s : PeriodicConfig L} (hi : L ≤ i)
    (hs : 2 * ballCount s < L) (x : Fin (L + 1)) :
    genCurrent l i s x = bbsCarrierLoad l s x := by
  have hs' : 2 * ballCount (bbsStep l s) < L := by rwa [ballCount_bbsStep]
  have h1 := bbsCarrierLoad_le_ballCount l hs x
  have h2 := bbsCarrierLoad_le_ballCount i hs' x
  rw [ballCount_bbsStep] at h2; rw [genCurrent_def, energyH_def]
  have hsum := (carrierAt i (bbsStep l s) x).sum_eq
  change _ + bbsCarrierLoad i (bbsStep l s) x = i at hsum
  change min _ (bbsCarrierLoad l s x) = _; omega

/-- Energy-density specialization ($l = 1$): summing $\hat{\eta}^{(1)}_k(x)$ over all sites
$x \in \mathrm{Fin}\,L$ recovers the conserved energy $E_k(s)$. -/
theorem sum_genCurrent_one_left (k : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    ∑ x : Fin L, genCurrent 1 k s x.castSucc = bbsEnergy k s := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [bbsEnergy_def]
  · have hterm : ∀ x : Fin L,
        (genCurrent 1 k s x.castSucc : ℤ) =
          (prefixEnergy k (bbsStep 1 s) x.succ : ℤ) -
            (prefixEnergy k (bbsStep 1 s) x.castSucc : ℤ) := fun x ↦ by
      rw [genCurrent_def, carrierAt_one_castSucc hL s x, prefixEnergy_succ]; omega
    have hsum : (∑ x : Fin L, (genCurrent 1 k s x.castSucc : ℤ)) =
        ∑ x : Fin L, ((prefixEnergy k (bbsStep 1 s) x.succ : ℤ) -
          (prefixEnergy k (bbsStep 1 s) x.castSucc : ℤ)) :=
      Finset.sum_congr rfl fun x _ ↦ hterm x
    rw [sum_fin_telescope (fun y ↦ (prefixEnergy k (bbsStep 1 s) y : ℤ)), prefixEnergy_last,
      prefixEnergy_zero, Nat.cast_zero, sub_zero, bbsEnergy_bbsStep_one] at hsum
    exact_mod_cast hsum

/-- Exact microscopic expression for the soliton current $\hat{\eta}^{(l)}_1(x + 1)$ at site
$x \in \mathrm{Fin}\,L$: $\hat{\eta}^{(l)}_1(x + 1) = 1$ iff site $x$ holds a ball that is
picked up by $T_l$. -/
theorem genCurrent_one_right_succ (l : ℕ) {L : ℕ} (s : PeriodicConfig L) (x : Fin L) :
    genCurrent l 1 s x.succ = (s x && !(bbsStep l s x)).toNat := by
  have hL : 1 ≤ L := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  rw [genCurrent_def, energyH_def, carrierAt_one_succ hL (bbsStep l s) x]
  have hstep := carrierAt_succ_step l s x
  have hfst := congr_arg Prod.fst hstep; have hsnd := congr_arg Prod.snd hstep
  dsimp only at hfst hsnd
  have hval₀ : (CrystalElem.boolEquiv.symm (bbsStep l s x)).val₀ = (!(bbsStep l s x)).toNat := by
    cases bbsStep l s x <;> rfl
  rw [hval₀]
  have hc1 : (carrierAt l s x.succ).val₁ =
      (carrierStep l (CrystalElem.equivFin l (carrierAt l s x.castSucc)) (s x)).1.val := by
    rw [← hfst]; rfl
  cases hsx : s x
  · rw [hsx] at hsnd hc1
    by_cases hpos : 0 < (carrierAt l s x.castSucc).val₁
    · rw [carrierStep_false_of_pos (c := CrystalElem.equivFin l (carrierAt l s x.castSucc)) hpos]
        at hsnd
      dsimp only at hsnd; rw [hsnd]; simp
    · have hc0 : CrystalElem.equivFin l (carrierAt l s x.castSucc) = 0 :=
        Fin.ext (by simp only [CrystalElem.equivFin_apply_val, Fin.val_zero]; omega)
      rw [hc0, carrierStep_false_zero] at hc1; simp [hc1]
  · rw [hsx] at hsnd hc1
    by_cases hlt : (carrierAt l s x.castSucc).val₁ < l
    · rw [carrierStep_true_of_lt (c := CrystalElem.equivFin l (carrierAt l s x.castSucc)) hlt]
        at hsnd hc1
      dsimp only at hsnd hc1; rw [hsnd]; simp only [Bool.not_false, Bool.true_and, Bool.toNat_true]
      exact min_eq_left (by omega)
    · have hlast : CrystalElem.equivFin l (carrierAt l s x.castSucc) = Fin.last l :=
        Fin.ext (by have := (carrierAt l s x.castSucc).val₁_le; simp; omega)
      rw [hlast, carrierStep_true_last] at hsnd; dsimp only at hsnd; rw [hsnd]; simp

/-- Soliton current equals ball density up to a half-lattice shift when $l \ge L$ and
$2 \cdot \mathrm{ballCount}\,s < L$: $\hat{\eta}^{(l)}_1(x + 1) = s_x$. -/
theorem genCurrent_large_one (l : ℕ) {L : ℕ} {s : PeriodicConfig L} (hl : L ≤ l)
    (hs : 2 * ballCount s < L) (x : Fin L) :
    genCurrent l 1 s x.succ = (s x).toNat := by
  rw [genCurrent_one_right_succ]
  cases hsx : s x
  · rfl
  · have hload := bbsCarrierLoad_le_ballCount l hs x.castSucc
    have hlt : (CrystalElem.equivFin l (carrierAt l s x.castSucc)).val < l := by
      rw [CrystalElem.equivFin_apply_val, ← bbsCarrierLoad_def]; omega
    have hsnd := congr_arg Prod.snd (carrierAt_succ_step l s x)
    dsimp only at hsnd; rw [hsx, carrierStep_true_of_lt hlt] at hsnd
    dsimp only at hsnd; rw [hsnd]; rfl

/-- Deterministic kinematic bound for the soliton current: at every bond $x$ and configuration $s$,
$\hat{\eta}^{(l)}_1(x)(s) + \hat{\eta}^{(l)}_1(x)(T_l(s)) \le 1$. -/
theorem genCurrent_soliton_add_le_one (l : ℕ) {L : ℕ} (s : PeriodicConfig L)
    (x : Fin (L + 1)) : genCurrent l 1 s x + genCurrent l 1 (bbsStep l s) x ≤ 1 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hx0 : x = 0 := Fin.ext (by omega)
    subst hx0
    have hpc : ∀ cfg : PeriodicConfig 0, (carrierAt l cfg 0).val₁ = 0 := fun cfg ↦ by
      rw [carrierAt_zero, periodicCarrier_def]
      have hnil : List.ofFn cfg = [] := by simp
      rw [hnil]; change ((id^[l] 0 : Fin (l + 1))).val = 0
      rw [Function.iterate_id]; rfl
    rw [genCurrent_def, genCurrent_def, energyH_def, energyH_def, hpc s, hpc (bbsStep l s)]
    simp
  · have hy : ∃ y : Fin L,
        genCurrent l 1 s x = genCurrent l 1 s y.succ ∧
        genCurrent l 1 (bbsStep l s) x = genCurrent l 1 (bbsStep l s) y.succ := by
      rcases x with ⟨n, hn⟩
      cases n with
      | zero =>
        refine ⟨⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩, ?_, ?_⟩ <;>
        · have hl : (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).succ = Fin.last L :=
            Fin.ext (by simp; omega)
          rw [show (⟨0, hn⟩ : Fin (L + 1)) = 0 from rfl, hl, genCurrent_last]
      | succ k => exact ⟨⟨k, Nat.lt_of_succ_lt_succ hn⟩, rfl, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := hy
    rw [hy1, hy2, genCurrent_one_right_succ, genCurrent_one_right_succ]
    cases s y <;> cases bbsStep l s y <;> cases bbsStep l (bbsStep l s) y <;> decide

/-- Exact $T_n$-invariance of spatially summed $E_k$-correlations off half-filling: for any
observable $F : \mathrm{PeriodicConfig}\,L \to \mathbb{R}$,
$\sum_x \hat{\eta}^{(1)}_k(x)(T_n^t(s)) F(s) = E_k(s) F(s)$, independent of $n$ and $t$. -/
theorem sum_genCurrent_one_left_iterate_mul (k n t : ℕ) {L : ℕ} {s : PeriodicConfig L}
    (hs : 2 * ballCount s ≠ L) (F : PeriodicConfig L → ℝ) :
    ∑ x : Fin L, (genCurrent 1 k ((bbsStep n)^[t] s) x.castSucc : ℝ) * F s =
      (bbsEnergy k s : ℝ) * F s := by
  rw [← Finset.sum_mul]
  have hsum : ∑ x : Fin L, (genCurrent 1 k ((bbsStep n)^[t] s) x.castSucc : ℝ) =
      (bbsEnergy k ((bbsStep n)^[t] s) : ℝ) := by
    exact_mod_cast sum_genCurrent_one_left k ((bbsStep n)^[t] s)
  rw [hsum, (bbsEnergy_bbsStep_iterate n k t hs).1]

/-! ### 5. Exact Figure 3 Benchmark Example -/

private lemma genCurrent_eq_carrierPass (l i : ℕ) {L : ℕ} (s : PeriodicConfig L)
    (x : Fin (L + 1)) :
    genCurrent l i s x =
      min (i - (carrierPass i (CrystalElem.equivFin i (periodicCarrier i (bbsStep l s)))
        (prefixWord (bbsStep l s) x)).1.val)
        (carrierPass l (CrystalElem.equivFin l (periodicCarrier l s))
          (prefixWord s x)).1.val := by
  have h1 := congr_arg (fun p ↦ p.1.val)
    (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier l s) (prefixWord s x))
  have h2 := congr_arg (fun p ↦ p.1.val)
    (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier i (bbsStep l s))
      (prefixWord (bbsStep l s) x))
  dsimp only at h1 h2
  rw [genCurrent_def, energyH_def, (carrierAt i (bbsStep l s) x).val₀_eq]
  change min (i - (carrierAt i (bbsStep l s) x).val₁) (carrierAt l s x).val₁ = _
  rw [← CrystalElem.equivFin_apply_val, ← CrystalElem.equivFin_apply_val, carrierAt_def,
    carrierAt_def, h1, h2]

/-- The length-11 benchmark configuration $s = (0,0,0,1,1,1,0,0,1,1,0)$. -/
def fig3Config : PeriodicConfig 11 :=
  fun i ↦ [false, false, false, true, true, true, false, false, true, true, false][i.val]'i.isLt

/-- Definitional equality for `BoxBallSystem.fig3Config`. -/
lemma fig3Config_def (i : Fin 11) :
    fig3Config i =
      [false, false, false, true, true, true, false, false, true, true, false][i.val]'i.isLt :=
  rfl

private def fig3AfterThree : PeriodicConfig 11 :=
  fun i ↦ [true, true, false, false, false, false, true, true, false, false, true][i.val]'i.isLt

/-- Exact verification of $T_3(s)$ on the length-11 benchmark configuration. -/
theorem fig3_bbsStep_three (i : Fin 11) :
    bbsStep 3 fig3Config i =
      [true, true, false, false, false, false, true, true, false, false, true][i.val]'i.isLt := by
  revert i; decide

/-- Exact verification of $T_2(T_3(s))$ on the length-11 benchmark configuration. -/
theorem fig3_bbsStep_two_three (i : Fin 11) :
    bbsStep 2 (bbsStep 3 fig3Config) i =
      [false, true, true, true, false, false, false, false, true, true, false][i.val]'i.isLt := by
  rw [show bbsStep 3 fig3Config = fig3AfterThree from funext fig3_bbsStep_three]
  revert i; decide

/-- Exact verification of $\hat{\eta}^{(3)}_2(x) = \hat{\eta}^{(2)}_3(x)$ on the length-11
benchmark configuration. -/
theorem fig3_genCurrent_three_two (x : Fin 12) :
    genCurrent 3 2 fig3Config x =
      [1, 0, 0, 0, 1, 2, 2, 1, 0, 1, 2, 1][x.val]'x.isLt ∧
      genCurrent 2 3 fig3Config x = genCurrent 3 2 fig3Config x := by
  refine ⟨?_, genCurrent_comm 2 3 (by decide) x⟩
  have h3 : bbsStep 3 fig3Config = fig3AfterThree := funext fig3_bbsStep_three
  have hpc3 : CrystalElem.equivFin 3 (periodicCarrier 3 fig3Config) = 2 := by decide
  have hpc2 : CrystalElem.equivFin 2 (periodicCarrier 2 fig3AfterThree) = 1 := by decide
  have hl0 : List.ofFn fig3Config =
      [false, false, false, true, true, true, false, false, true, true, false] := by decide
  have hl1 : List.ofFn fig3AfterThree =
      [true, true, false, false, false, false, true, true, false, false, true] := by decide
  rw [genCurrent_eq_carrierPass, h3, hpc3, hpc2, prefixWord_def, prefixWord_def, hl0, hl1]
  revert x; decide

end BoxBallSystem

end Papers.arxiv_2201_13126
