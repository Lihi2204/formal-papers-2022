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

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2201_13126.PeriodicDynamics

/-!
# Infinite-Line Domain-Wall Dynamics, Multi-Step Carriers, and Non-Blocking

Formalizes the multi-step carrier transfer, empty-block synchronization, Figure 1 benchmark,
and causal domain-wall invariance of transferred balls $N_t$ in `arXiv:2201.13126`:

- `BoxBallSystem.fig1Word`, `BoxBallSystem.fig1AfterWord`, `BoxBallSystem.fig1Config`,
  `BoxBallSystem.fig1_carrierPass`, `BoxBallSystem.fig1_bbsStep`: Figure 1 benchmark ($l \ge 3$).
- `BoxBallSystem.multiStepCarrier`, `BoxBallSystem.multiStepCarrier_bijective`,
  `BoxBallSystem.multiPass`, `BoxBallSystem.multiPass_emptyBlock_sync`: $t$-step carrier
  composability, bijectivity, charge conservation, and $lt$-empty-block reset.
- `BoxBallSystem.windowCarrierLoads`, `BoxBallSystem.windowTransferred`,
  `BoxBallSystem.windowTransferred_eq_sub`, `BoxBallSystem.domainWallConfig`,
  `BoxBallSystem.map_windowTransferred_bernoulliHom_eq_domainWall`: left-window charge
  conservation $N_t = Q^L_0 - Q^L_t$ and domain-wall ($p_{\mathrm{right}} = 0$) law invariance
  of $N_t$.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Section 1 (, lines 75--111): Figure 1 benchmark and causal non-blocking.
- Section 3.1 (lines 1208--1212): $N_t = Q^L_0 - Q^L_t$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open MeasureTheory ProbabilityTheory unitInterval
open scoped MeasureTheory ProbabilityTheory unitInterval ENNReal

/-! ### 1. Figure 1 Benchmark, Multi-Step Carrier, Empty-Block Reset & Causal Non-Blocking -/

/-- Figure 1 initial length-13 Boolean word `[0,1,0,1,1,0,1,1,0,0,0,0,0]`. -/
def fig1Word : List Bool :=
  [false, true, false, true, true, false, true, true, false, false, false, false, false]

/-- Definitional equality for `BoxBallSystem.fig1Word`. -/
lemma fig1Word_def : fig1Word =
    [false, true, false, true, true, false, true, true, false, false, false, false, false] := by
  rfl

/-- Figure 1 post-step length-13 Boolean word `[0,0,1,0,0,1,0,0,1,1,1,0,0]`. -/
def fig1AfterWord : List Bool :=
  [false, false, true, false, false, true, false, false, true, true, true, false, false]

/-- Definitional equality for `BoxBallSystem.fig1AfterWord`. -/
lemma fig1AfterWord_def : fig1AfterWord =
    [false, false, true, false, false, true, false, false, true, true, true, false, false] := by
  rfl

/-- Figure 1 length-13 periodic configuration. -/
def fig1Config : PeriodicConfig 13 :=
  fun i ↦ fig1Word[i.val]'(by rw [fig1Word_def]; exact i.isLt)

/-- Definitional equality for `BoxBallSystem.fig1Config`. -/
lemma fig1Config_def (i : Fin 13) :
    fig1Config i = fig1Word[i.val]'(by rw [fig1Word_def]; exact i.isLt) := by rfl

/-- Exact verification of the Figure 1 pass for every carrier capacity `l ≥ 3`. -/
theorem fig1_carrierPass (l : ℕ) (hl : 3 ≤ l) :
    carrierPass l 0 fig1Word = (0, fig1AfterWord) := by
  have h0f : carrierStep l ⟨0, by omega⟩ false = (⟨0, by omega⟩, false) :=
    carrierStep_false_zero l
  have h0t : carrierStep l ⟨0, by omega⟩ true = (⟨1, by omega⟩, false) :=
    carrierStep_true_of_lt (c := (⟨0, by omega⟩ : Fin (l + 1))) (by simp; omega)
  have h1f : carrierStep l ⟨1, by omega⟩ false = (⟨0, by omega⟩, true) :=
    Prod.ext (Fin.ext rfl) (congr_arg Prod.snd
      (carrierStep_false_of_pos (c := (⟨1, by omega⟩ : Fin (l + 1))) (by simp)))
  have h1t : carrierStep l ⟨1, by omega⟩ true = (⟨2, by omega⟩, false) :=
    carrierStep_true_of_lt (c := (⟨1, by omega⟩ : Fin (l + 1))) (by simp; omega)
  have h2f : carrierStep l ⟨2, by omega⟩ false = (⟨1, by omega⟩, true) :=
    Prod.ext (Fin.ext rfl) (congr_arg Prod.snd
      (carrierStep_false_of_pos (c := (⟨2, by omega⟩ : Fin (l + 1))) (by simp)))
  have h2t : carrierStep l ⟨2, by omega⟩ true = (⟨3, by omega⟩, false) :=
    carrierStep_true_of_lt (c := (⟨2, by omega⟩ : Fin (l + 1))) (by simp; omega)
  have h3f : carrierStep l ⟨3, by omega⟩ false = (⟨2, by omega⟩, true) :=
    Prod.ext (Fin.ext rfl) (congr_arg Prod.snd
      (carrierStep_false_of_pos (c := (⟨3, by omega⟩ : Fin (l + 1))) (by simp)))
  rw [fig1Word_def, fig1AfterWord_def]
  change carrierPass l ⟨0, by omega⟩ _ = (⟨0, by omega⟩, _)
  simp only [carrierPass_cons, carrierPass_nil, h0f, h0t, h1f, h1t, h2f, h2t, h3f]

/-- Exact verification of periodic dynamics `bbsStep l fig1Config` for all `l ≥ 3`. -/
theorem fig1_bbsStep (l : ℕ) (hl : 3 ≤ l) (i : Fin 13) :
    bbsStep l fig1Config i =
      fig1AfterWord[i.val]'(by rw [fig1AfterWord_def]; exact i.isLt) := by
  have hof : List.ofFn fig1Config = fig1Word := by
    rw [fig1Word_def]
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [List.getElem_ofFn, fig1Config_def, fig1Word_def]
  have hcp := fig1_carrierPass l hl; rw [← hof] at hcp
  have h0 : CrystalElem.equivFin l (default : CrystalElem l) = 0 := Fin.ext rfl
  have hpc := periodicCarrier_eq_of_isPeriodicCarrier (by
    rw [ballCount_eq_wordBallCount, hof, fig1Word_def]; decide)
    ((isPeriodicCarrier_iff_carrierPass l 13 fig1Config default).mpr (by rw [h0, hcp]))
  have hlist : List.ofFn (bbsStep l fig1Config) = fig1AfterWord := by
    rw [list_ofFn_bbsStep, ← hpc]
    have hcc := congr_arg Prod.snd (chainCarrier_chainOutput_eq_carrierPass
      (default : CrystalElem l) (List.ofFn fig1Config))
    dsimp only at hcc; rw [hcc, h0, hcp]
  have hg := congr_arg (fun ls : List Bool ↦ ls[i.val]?) hlist
  have hlen : i.val < fig1AfterWord.length := by rw [fig1AfterWord_def]; exact i.isLt
  simp only [List.getElem?_ofFn, i.isLt, dite_true, List.getElem?_eq_getElem hlen] at hg
  exact Option.some.inj hg

/-- Multi-step single-site carrier map through `t` time steps. -/
def multiStepCarrier (l : ℕ) :
    (t : ℕ) → (Fin t → Fin (l + 1)) → Bool → (Fin t → Fin (l + 1)) × Bool
  | 0, cs, b => (cs, b)
  | t + 1, cs, b =>
    let r := carrierStep l (cs 0) b
    let rest := multiStepCarrier l t (fun s ↦ cs s.succ) r.2
    (Fin.cons r.1 rest.1, rest.2)

/-- Definitional equality for `BoxBallSystem.multiStepCarrier` at `t = 0`. -/
lemma multiStepCarrier_zero_def (l : ℕ) (cs : Fin 0 → Fin (l + 1)) (b : Bool) :
    multiStepCarrier l 0 cs b = (cs, b) := by rfl

/-- Definitional equality for `BoxBallSystem.multiStepCarrier` at `t + 1`. -/
lemma multiStepCarrier_succ_def (l t : ℕ) (cs : Fin (t + 1) → Fin (l + 1)) (b : Bool) :
    multiStepCarrier l (t + 1) cs b =
      (Fin.cons (carrierStep l (cs 0) b).1
        (multiStepCarrier l t (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2).1,
        (multiStepCarrier l t (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2).2) := by rfl

@[simp, grind =] lemma multiStepCarrier_zero (l : ℕ) (cs : Fin 0 → Fin (l + 1)) (b : Bool) :
    multiStepCarrier l 0 cs b = (cs, b) := by rfl

@[simp, grind =] lemma multiStepCarrier_succ (l t : ℕ) (cs : Fin (t + 1) → Fin (l + 1))
    (b : Bool) :
    multiStepCarrier l (t + 1) cs b =
      (Fin.cons (carrierStep l (cs 0) b).1
        (multiStepCarrier l t (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2).1,
        (multiStepCarrier l t (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2).2) := by rfl

/-- Inverse of `BoxBallSystem.multiStepCarrier` applying `carrierStep l` in reverse time. -/
def multiStepCarrierInv (l : ℕ) :
    (t : ℕ) → (Fin t → Fin (l + 1)) → Bool → (Fin t → Fin (l + 1)) × Bool
  | 0, cs, b => (cs, b)
  | t + 1, cs, b =>
    let prev := multiStepCarrierInv l t (fun s ↦ cs s.succ) b
    let orig := carrierStep l (cs 0) prev.2
    (Fin.cons orig.1 prev.1, orig.2)

/-- Definitional equality for `BoxBallSystem.multiStepCarrierInv` at `t = 0`. -/
lemma multiStepCarrierInv_zero_def (l : ℕ) (cs : Fin 0 → Fin (l + 1)) (b : Bool) :
    multiStepCarrierInv l 0 cs b = (cs, b) := by rfl

@[simp, grind =] lemma multiStepCarrierInv_zero (l : ℕ) (cs : Fin 0 → Fin (l + 1)) (b : Bool) :
    multiStepCarrierInv l 0 cs b = (cs, b) := by rfl

@[simp, grind =] lemma multiStepCarrierInv_succ (l t : ℕ) (cs : Fin (t + 1) → Fin (l + 1))
    (b : Bool) :
    multiStepCarrierInv l (t + 1) cs b =
      (Fin.cons (carrierStep l (cs 0) (multiStepCarrierInv l t (fun s ↦ cs s.succ) b).2).1
        (multiStepCarrierInv l t (fun s ↦ cs s.succ) b).1,
        (carrierStep l (cs 0) (multiStepCarrierInv l t (fun s ↦ cs s.succ) b).2).2) := by rfl

/-- Left inverse property for `multiStepCarrier` and `multiStepCarrierInv`. -/
theorem multiStepCarrierInv_left_inv (l t : ℕ) (p : (Fin t → Fin (l + 1)) × Bool) :
    multiStepCarrierInv l t (multiStepCarrier l t p.1 p.2).1
      (multiStepCarrier l t p.1 p.2).2 = p := by
  rcases p with ⟨cs, b⟩
  induction t generalizing b with
  | zero => exact Prod.ext (funext fun s ↦ Fin.elim0 s) rfl
  | succ t ih =>
    simp only [multiStepCarrier_succ, multiStepCarrierInv_succ, Fin.cons_zero, Fin.cons_succ]
    have hih := ih (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2
    dsimp only at hih; rw [hih]
    have hinv := carrierStep_involution l (cs 0, b); dsimp only at hinv; rw [hinv]
    exact Prod.ext (funext (Fin.cases rfl fun _ ↦ rfl)) rfl

/-- Right inverse property for `multiStepCarrier` and `multiStepCarrierInv`. -/
theorem multiStepCarrier_right_inv (l t : ℕ) (p : (Fin t → Fin (l + 1)) × Bool) :
    multiStepCarrier l t (multiStepCarrierInv l t p.1 p.2).1
      (multiStepCarrierInv l t p.1 p.2).2 = p := by
  rcases p with ⟨cs, b⟩
  induction t generalizing b with
  | zero => exact Prod.ext (funext fun s ↦ Fin.elim0 s) rfl
  | succ t ih =>
    simp only [multiStepCarrierInv_succ, multiStepCarrier_succ, Fin.cons_zero, Fin.cons_succ]
    have hinv := carrierStep_involution l
      (cs 0, (multiStepCarrierInv l t (fun s ↦ cs s.succ) b).2)
    dsimp only at hinv; rw [hinv]
    have hih := ih (fun s ↦ cs s.succ) b; dsimp only at hih; rw [hih]
    exact Prod.ext (funext (Fin.cases rfl fun _ ↦ rfl)) rfl

/-- `multiStepCarrier l t` is a bijection on `(Fin t → Fin (l + 1)) × Bool`. -/
theorem multiStepCarrier_bijective (l t : ℕ) :
    Function.Bijective (fun p : (Fin t → Fin (l + 1)) × Bool ↦ multiStepCarrier l t p.1 p.2) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ multiStepCarrierInv l t p.1 p.2,
      multiStepCarrierInv_left_inv l t, multiStepCarrier_right_inv l t⟩

/-- Charge conservation for `multiStepCarrier l t`. -/
theorem multiStepCarrier_charge_conservation (l t : ℕ) (cs : Fin t → Fin (l + 1)) (b : Bool) :
    ∑ s : Fin t, ((multiStepCarrier l t cs b).1 s).val +
        (multiStepCarrier l t cs b).2.toNat =
      ∑ s : Fin t, (cs s).val + b.toNat := by
  induction t generalizing b with
  | zero => simp
  | succ t ih =>
    simp only [multiStepCarrier_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hih := ih (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2
    have hc := carrierStep_charge_conservation l (cs 0) b; omega

/-- Multi-time spatial pass of `cs : Fin t → Fin (l + 1)` along `w : List Bool`. -/
def multiPass (l t : ℕ) (cs : Fin t → Fin (l + 1)) :
    List Bool → (Fin t → Fin (l + 1)) × List Bool
  | [] => (cs, [])
  | b :: bs =>
    let r := multiStepCarrier l t cs b
    let rest := multiPass l t r.1 bs
    (rest.1, r.2 :: rest.2)

/-- Definitional equality for `BoxBallSystem.multiPass`. -/
lemma multiPass_def (l t : ℕ) (cs : Fin t → Fin (l + 1)) (w : List Bool) :
    multiPass l t cs w = match w with
      | [] => (cs, [])
      | b :: bs =>
        let r := multiStepCarrier l t cs b
        let rest := multiPass l t r.1 bs
        (rest.1, r.2 :: rest.2) := by cases w <;> rfl

@[simp, grind =] lemma multiPass_nil (l t : ℕ) (cs : Fin t → Fin (l + 1)) :
    multiPass l t cs [] = (cs, []) := by rfl

@[simp, grind =] lemma multiPass_cons (l t : ℕ) (cs : Fin t → Fin (l + 1)) (b : Bool)
    (bs : List Bool) :
    multiPass l t cs (b :: bs) =
      ((multiPass l t (multiStepCarrier l t cs b).1 bs).1,
        (multiStepCarrier l t cs b).2 :: (multiPass l t (multiStepCarrier l t cs b).1 bs).2) := by
  rfl

@[simp, grind =] theorem multiPass_snd_length (l t : ℕ) (cs : Fin t → Fin (l + 1))
    (w : List Bool) : (multiPass l t cs w).2.length = w.length := by
  induction w generalizing cs <;> simp [*]

/-- Concatenation law for `BoxBallSystem.multiPass`. -/
theorem multiPass_append (l t : ℕ) (cs : Fin t → Fin (l + 1)) (w₁ w₂ : List Bool) :
    multiPass l t cs (w₁ ++ w₂) =
      let r₁ := multiPass l t cs w₁; let r₂ := multiPass l t r₁.1 w₂; (r₂.1, r₁.2 ++ r₂.2) := by
  induction w₁ generalizing cs <;> simp [*]

/-- Total ball conservation along a multi-time spatial pass `multiPass`. -/
theorem multiPass_charge_conservation (l t : ℕ) (cs : Fin t → Fin (l + 1)) (w : List Bool) :
    ∑ s : Fin t, ((multiPass l t cs w).1 s).val + wordBallCount (multiPass l t cs w).2 =
      ∑ s : Fin t, (cs s).val + wordBallCount w := by
  induction w generalizing cs with
  | nil => simp
  | cons b bs ih =>
    simp only [multiPass_cons, wordBallCount_cons]
    have hc := multiStepCarrier_charge_conservation l t cs b
    have hih := ih (multiStepCarrier l t cs b).1; omega

/-- Splitting the first time layer `s = 0` out of `multiPass l (t + 1)`. -/
theorem multiPass_succ (l t : ℕ) (cs : Fin (t + 1) → Fin (l + 1)) (w : List Bool) :
    ((multiPass l (t + 1) cs w).1 0 = (carrierPass l (cs 0) w).1) ∧
      (fun s : Fin t ↦ (multiPass l (t + 1) cs w).1 s.succ) =
        (multiPass l t (fun s ↦ cs s.succ) (carrierPass l (cs 0) w).2).1 ∧
      (multiPass l (t + 1) cs w).2 =
        (multiPass l t (fun s ↦ cs s.succ) (carrierPass l (cs 0) w).2).2 := by
  induction w generalizing cs with
  | nil => simp
  | cons b bs ih =>
    simp only [multiPass_cons, multiStepCarrier_succ, carrierPass_cons]
    have hih := ih (Fin.cons (carrierStep l (cs 0) b).1
      (multiStepCarrier l t (fun s ↦ cs s.succ) (carrierStep l (cs 0) b).2).1)
    simp only [Fin.cons_zero, Fin.cons_succ] at hih
    exact ⟨hih.1, hih.2.1, congrArg (List.cons _) hih.2.2⟩

private lemma carrierPass_replicate_false_fst_val (l : ℕ) (c : Fin (l + 1)) (k : ℕ) :
    (carrierPass l c (List.replicate k false)).1.val = c.val - k := by
  induction k generalizing c with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, carrierPass_cons, ih, carrierStep_false_fst_val]; omega

/-- Single-carrier empty-block reset on `m ≥ l + k` consecutive empty boxes. -/
theorem carrierPass_replicate_false (l m k : ℕ) (c : Fin (l + 1)) (hm : l + k ≤ m) :
    (carrierPass l c (List.replicate m false)).1 = 0 ∧
      ∃ u : List Bool, u.length = m - k ∧
        (carrierPass l c (List.replicate m false)).2 = u ++ List.replicate k false := by
  have hfst : ∀ r, l ≤ r → (carrierPass l c (List.replicate r false)).1 = 0 := fun r hr ↦
    Fin.ext (by rw [carrierPass_replicate_false_fst_val, Fin.val_zero]
                have := Nat.le_of_lt_succ c.isLt; omega)
  have h0 : ∀ n, carrierPass l (0 : Fin (l + 1)) (List.replicate n false) =
      (0, List.replicate n false) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ, carrierPass_cons, ih]
  refine ⟨hfst m (by omega), ?_⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
  have hrep : List.replicate m false =
      List.replicate (l + r) false ++ List.replicate k false := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hrep, carrierPass_append]; dsimp only
  rw [hfst (l + r) (by omega), h0 k]
  exact ⟨_, by rw [carrierPass_snd_length, List.length_replicate]; omega, rfl⟩

/-- **Empty-block synchronization**: ending a word with `l * t` consecutive `false` boxes resets
ANY initial carrier vector `cs : Fin t → Fin (l + 1)` to `0`. -/
theorem multiPass_emptyBlock_sync (l t : ℕ) (cs : Fin t → Fin (l + 1)) (u : List Bool) :
    (multiPass l t cs (u ++ List.replicate (l * t) false)).1 = 0 := by
  induction t generalizing u with
  | zero => ext s; exact Fin.elim0 s
  | succ t ih =>
    have hs := multiPass_succ l t cs (u ++ List.replicate (l * (t + 1)) false)
    have hrep := carrierPass_replicate_false l (l * (t + 1)) (l * t)
      (carrierPass l (cs 0) u).1 (Nat.le_of_eq (by rw [Nat.mul_succ, Nat.add_comm]))
    have hcp : (carrierPass l (cs 0) (u ++ List.replicate (l * (t + 1)) false)).1 = 0 := by
      rw [carrierPass_append]; exact hrep.1
    obtain ⟨u', _, hu'⟩ := hrep.2
    have hcw : (carrierPass l (cs 0) (u ++ List.replicate (l * (t + 1)) false)).2 =
        ((carrierPass l (cs 0) u).2 ++ u') ++ List.replicate (l * t) false := by
      rw [carrierPass_append]; dsimp only; rw [hu', List.append_assoc]
    have htail : (fun s : Fin t ↦
        (multiPass l (t + 1) cs (u ++ List.replicate (l * (t + 1)) false)).1 s.succ) = 0 := by
      rw [hs.2.1, hcw]; exact ih (fun s ↦ cs s.succ) ((carrierPass l (cs 0) u).2 ++ u')
    funext s; refine Fin.cases ?_ (fun s' ↦ congr_fun htail s') s; rw [hs.1, hcp]; rfl

/-- Left finite-window Boolean word `[ω (-R), ..., ω (-1)]` on `[-R, -1]`. -/
def negWindowWord (ω : ℤ → Bool) (R : ℕ) : List Bool :=
  List.ofFn fun k : Fin R ↦ ω (-(R : ℤ) + k.val)

/-- Definitional equality for `BoxBallSystem.negWindowWord`. -/
lemma negWindowWord_def (ω : ℤ → Bool) (R : ℕ) :
    negWindowWord ω R = List.ofFn (fun k : Fin R ↦ ω (-(R : ℤ) + k.val)) := by rfl

@[simp, grind =] lemma negWindowWord_zero (ω : ℤ → Bool) : negWindowWord ω 0 = [] := by rfl

@[simp, grind =] lemma negWindowWord_succ (ω : ℤ → Bool) (R : ℕ) :
    negWindowWord ω (R + 1) = ω (-(R + 1 : ℤ)) :: negWindowWord ω R := by
  rw [negWindowWord_def, negWindowWord_def, List.ofFn_succ]
  refine congr_arg₂ List.cons (congrArg ω (by simp)) (congrArg List.ofFn ?_)
  funext k; congr 1; simp only [Fin.val_succ]; push_cast; ring

@[simp, grind =] lemma negWindowWord_length (ω : ℤ → Bool) (R : ℕ) :
    (negWindowWord ω R).length = R := by simp [negWindowWord_def]

/-- Truncated finite-window carrier loads at bond `0` after passing sites `-(R : ℤ), ..., -1`. -/
def windowCarrierLoads (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) :
    Fin t → Fin (l + 1) :=
  (multiPass l t cs (negWindowWord ω R)).1

/-- Definitional equality for `BoxBallSystem.windowCarrierLoads`. -/
lemma windowCarrierLoads_def (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) :
    windowCarrierLoads l t R cs ω = (multiPass l t cs (negWindowWord ω R)).1 := by rfl

@[simp, grind =] lemma windowCarrierLoads_zero (l t : ℕ) (cs : Fin t → Fin (l + 1))
    (ω : ℤ → Bool) : windowCarrierLoads l t 0 cs ω = cs := by rfl

@[simp, grind =] lemma windowCarrierLoads_succ (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (ω : ℤ → Bool) :
    windowCarrierLoads l t (R + 1) cs ω =
      windowCarrierLoads l t R (multiStepCarrier l t cs (ω (-(R + 1 : ℤ)))).1 ω := by
  simp [windowCarrierLoads_def]

/-- Truncated output word on sites `-(R : ℤ), ..., -1` after `t` time steps. -/
def windowLeftOutput (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) : List Bool :=
  (multiPass l t cs (negWindowWord ω R)).2

/-- Definitional equality for `BoxBallSystem.windowLeftOutput`. -/
lemma windowLeftOutput_def (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) :
    windowLeftOutput l t R cs ω = (multiPass l t cs (negWindowWord ω R)).2 := by rfl

/-- Total number of balls crossing bond `0` during `t` steps in `[-R, -1]`. -/
def windowTransferred (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) : ℕ :=
  ∑ s : Fin t, (windowCarrierLoads l t R cs ω s).val

/-- Definitional equality for `BoxBallSystem.windowTransferred`. -/
lemma windowTransferred_def (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) :
    windowTransferred l t R cs ω = ∑ s : Fin t, (windowCarrierLoads l t R cs ω s).val := by rfl

/-- Initial left-window charge $Q^L_0 = \sum_{x = -R}^{-1} \omega(x)$. -/
def windowLeftCharge (R : ℕ) (ω : ℤ → Bool) : ℕ := wordBallCount (negWindowWord ω R)

/-- Definitional equality for `BoxBallSystem.windowLeftCharge`. -/
lemma windowLeftCharge_def (R : ℕ) (ω : ℤ → Bool) :
    windowLeftCharge R ω = wordBallCount (negWindowWord ω R) := by rfl

/-- Post-evolution left-window charge $Q^L_t$ in `[-R, -1]`. -/
def windowLeftChargeAfter (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) : ℕ :=
  wordBallCount (windowLeftOutput l t R cs ω)

/-- Definitional equality for `BoxBallSystem.windowLeftChargeAfter`. -/
lemma windowLeftChargeAfter_def (l t R : ℕ) (cs : Fin t → Fin (l + 1)) (ω : ℤ → Bool) :
    windowLeftChargeAfter l t R cs ω = wordBallCount (windowLeftOutput l t R cs ω) := by rfl

/-- Initial right-window charge $Q^R_0 = \sum_{x = 0}^{M - 1} \omega(x)$. -/
def windowRightCharge (M : ℕ) (ω : ℤ → Bool) : ℕ := ∑ k : Fin M, (ω k.val).toNat

/-- Definitional equality for `BoxBallSystem.windowRightCharge`. -/
lemma windowRightCharge_def (M : ℕ) (ω : ℤ → Bool) :
    windowRightCharge M ω = ∑ k : Fin M, (ω k.val).toNat := by rfl

/-- **Finite-step left-truncated conservation law** (`eq` 1211): for zero entering boundary
carriers (`cs = 0`), $N_t = Q^L_0 - Q^L_t$. -/
theorem windowTransferred_eq_sub (l t R : ℕ) (ω : ℤ → Bool) :
    (windowTransferred l t R 0 ω : ℤ) =
      (windowLeftCharge R ω : ℤ) - (windowLeftChargeAfter l t R 0 ω : ℤ) := by
  have hc := multiPass_charge_conservation l t 0 (negWindowWord ω R)
  simp only [Pi.zero_apply, Fin.val_zero, Finset.sum_const_zero, zero_add] at hc
  rw [windowTransferred_def, windowCarrierLoads_def, windowLeftCharge_def,
    windowLeftChargeAfter_def, windowLeftOutput_def]
  omega

/-- Domain-wall projection setting all sites `x ≥ 0` to `false` (`p_right = 0`). -/
def domainWallConfig (ω : ℤ → Bool) : ℤ → Bool := fun x ↦ if x < 0 then ω x else false

/-- Definitional equality for `BoxBallSystem.domainWallConfig`. -/
lemma domainWallConfig_def (ω : ℤ → Bool) :
    domainWallConfig ω = fun x ↦ if x < 0 then ω x else false := by rfl

@[simp, grind =] lemma domainWallConfig_apply (ω : ℤ → Bool) (x : ℤ) :
    domainWallConfig ω x = if x < 0 then ω x else false := by rfl

/-- Domain-wall projection leaves `windowCarrierLoads` invariant (causal non-blocking, Sec. 1). -/
theorem windowCarrierLoads_domainWallConfig (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (ω : ℤ → Bool) :
    windowCarrierLoads l t R cs (domainWallConfig ω) = windowCarrierLoads l t R cs ω := by
  have hneg : negWindowWord (domainWallConfig ω) R = negWindowWord ω R := by
    simp only [negWindowWord_def]; congr 1 with k; simp [show -(R : ℤ) + k.val < 0 by omega]
  simp only [windowCarrierLoads_def, hneg]

/-- Domain-wall invariance of `windowTransferred` on `[-R, ∞)`. -/
theorem windowTransferred_domainWallConfig (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (ω : ℤ → Bool) :
    windowTransferred l t R cs (domainWallConfig ω) = windowTransferred l t R cs ω := by
  simp only [windowTransferred_def, windowCarrierLoads_domainWallConfig]

/-- In a domain-wall configuration (`ω x = false` for `x ≥ 0`), balls transferred across bond `0`
during `t` steps equal the time-`t` ball count in `[0, M)` for `M ≥ l * t`. -/
theorem windowTransferred_eq_domainWall_rightCharge (l t R M : ℕ) (cs : Fin t → Fin (l + 1))
    (ω : ℤ → Bool) (hM : l * t ≤ M) :
    wordBallCount (multiPass l t (windowCarrierLoads l t R cs (domainWallConfig ω))
        (List.replicate M false)).2 = windowTransferred l t R cs ω := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
  have hrep : List.replicate (l * t + r) false =
      List.replicate r false ++ List.replicate (l * t) false := by
    rw [← List.replicate_add, Nat.add_comm]
  have hsync : (multiPass l t (windowCarrierLoads l t R cs (domainWallConfig ω))
      (List.replicate (l * t + r) false)).1 = 0 := by
    rw [hrep]; exact multiPass_emptyBlock_sync _ _ _ _
  have hc := multiPass_charge_conservation l t (windowCarrierLoads l t R cs (domainWallConfig ω))
    (List.replicate (l * t + r) false)
  have hwb : wordBallCount (List.replicate (l * t + r) false) = 0 := by
    simp [wordBallCount_def, List.count_replicate]
  rw [hsync, hwb] at hc
  simp only [Pi.zero_apply, Fin.val_zero, Finset.sum_const_zero, zero_add, add_zero] at hc
  rw [hc, ← windowTransferred_def, windowTransferred_domainWallConfig]

/-- Domain-wall Bernoulli measure on `ℤ → Bool` with left density `p` (`x < 0`) and `0` right. -/
noncomputable def domainWallMeasure (p : unitInterval) : Measure (ℤ → Bool) :=
  bernoulliProdMeasure (fun x : ℤ ↦ if x < 0 then p else 0)

/-- Definitional equality for `BoxBallSystem.domainWallMeasure`. -/
lemma domainWallMeasure_def (p : unitInterval) :
    domainWallMeasure p = bernoulliProdMeasure (fun x : ℤ ↦ if x < 0 then p else 0) := by rfl

instance instIsProbabilityMeasureDomainWallMeasure (p : unitInterval) :
    IsProbabilityMeasure (domainWallMeasure p) := by rw [domainWallMeasure_def]; infer_instance

/-- Pushing `bernoulliHomMeasure ℤ p` forward by `domainWallConfig` yields `domainWallMeasure p`. -/
theorem map_domainWallConfig_bernoulliHomMeasure (p : unitInterval) :
    (bernoulliHomMeasure ℤ p).map domainWallConfig = domainWallMeasure p := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def, domainWallMeasure_def,
    bernoulliProdMeasure_def, show domainWallConfig = fun ω x ↦ if x < 0 then ω x else false from
      funext fun ω ↦ funext fun x ↦ domainWallConfig_apply ω x]
  refine (Measure.infinitePi_map_pi (f := fun x : ℤ ↦ fun b : Bool ↦ if x < 0 then b else false)
    _ fun _ ↦ measurable_of_countable _).trans ?_
  congr 1 with x
  by_cases hx : x < 0
  · simp [hx]
  · simp [hx, bernoulliMeasure_zero]

/-- Exact equivalence of the law of `N_t` under uniform i.i.d. `(p_left = p, p_right = p)` and
domain-wall `(p_left = p, p_right = 0)`. -/
theorem map_windowTransferred_bernoulliHom_eq_domainWall (l t R : ℕ) (cs : Fin t → Fin (l + 1))
    (p : unitInterval) :
    (bernoulliHomMeasure ℤ p).map (windowTransferred l t R cs) =
      (domainWallMeasure p).map (windowTransferred l t R cs) := by
  have heq : windowTransferred l t R cs =
      (fun u : Fin R → Bool ↦ ∑ s : Fin t, ((multiPass l t cs (List.ofFn u)).1 s).val) ∘
        (fun ω (k : Fin R) ↦ ω (-(R : ℤ) + k.val)) := by
    funext ω; simp [windowTransferred_def, windowCarrierLoads_def, negWindowWord_def]
  have hm : Measurable (windowTransferred l t R cs) := by
    rw [heq]
    exact (measurable_of_countable _).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  rw [← map_domainWallConfig_bernoulliHomMeasure p, Measure.map_map hm (Measurable.of_eval fun x ↦
    by by_cases hx : x < 0 <;> simp [hx, measurable_pi_apply, measurable_const])]
  congr 1 with ω; exact (windowTransferred_domainWallConfig l t R cs ω).symm


end BoxBallSystem

end Papers.arxiv_2201_13126
