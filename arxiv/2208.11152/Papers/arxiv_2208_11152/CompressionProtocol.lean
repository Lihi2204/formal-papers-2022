module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.CompressionParts
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compression Protocol Construction and Bit Budget (`compression.tex:328-385`)

This module constructs the full $r$-round stateful compression protocol `compTau` (for `r ≥ 2`,
unifying even and odd `r`), its bit-packing primitives, Part II coin/fallback averaging lemmas,
and its explicit per-round communication cost bound `compTau_hasRoundCost`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Bit-packing helpers and `PMF` product/independence lemmas -/

section Helpers

/-- Length-cast for `BitString` along a natural-number equality. -/
@[expose] def castBitString {m n : ℕ} (h : m = n) (b : BitString m) : BitString n :=
  h ▸ b

@[simp] theorem castBitString_symm {m n : ℕ} (h : m = n) (b : BitString m) :
    castBitString h.symm (castBitString h b) = b := by
  subst h; rfl

/-- Pack a 1-bit validity flag and an `m`-bit correlated-sampling message. -/
@[expose] def packPart1Msg {m : ℕ} (ok : Bool) (w : BitString m) : BitString (1 + m) :=
  appendBitString (fun _ : Fin 1 => ok) w

/-- Unpack a Part I round message into `(ok, w)`. -/
@[expose] def unpackPart1Msg {m : ℕ} (bs : BitString (1 + m)) : Bool × BitString m :=
  (splitBitStringLeft bs 0, splitBitStringRight bs)

@[simp] theorem unpackPart1Msg_packPart1Msg {m : ℕ} (ok : Bool) (w : BitString m) :
    unpackPart1Msg (packPart1Msg ok w) = (ok, w) := by
  simp [unpackPart1Msg, packPart1Msg]

/-- Pack 4 Booleans into `BitString 4`. -/
@[expose] def packBools4 (b0 b1 b2 b3 : Bool) : BitString 4 := fun i =>
  match i.val with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | _ => b3

/-- Pack the Part II payload `(v0, v1, c0, c1, p0, p1)`. -/
@[expose] def packPart2Payload {R : ℕ} (v0 v1 : Fin R) (c0 c1 p0 p1 : Bool) :
    BitString (Nat.clog 2 R + Nat.clog 2 R + 4) :=
  appendBitString (appendBitString (finToBitString v0) (finToBitString v1))
    (packBools4 c0 c1 p0 p1)

/-- Unpack the Part II payload `(v0, v1, c0, c1, p0, p1)`. -/
@[expose] def unpackPart2Payload {R : ℕ} (hR : 0 < R)
    (bs : BitString (Nat.clog 2 R + Nat.clog 2 R + 4)) :
    Fin R × Fin R × Bool × Bool × Bool × Bool :=
  let left := splitBitStringLeft bs
  let right := splitBitStringRight bs
  (bitStringToFin hR (splitBitStringLeft left), bitStringToFin hR (splitBitStringRight left),
    right 0, right 1, right 2, right 3)

@[simp] theorem unpackPart2Payload_packPart2Payload {R : ℕ} (hR : 0 < R)
    (v0 v1 : Fin R) (c0 c1 p0 p1 : Bool) :
    unpackPart2Payload hR (packPart2Payload v0 v1 c0 c1 p0 p1) = (v0, v1, c0, c1, p0, p1) := by
  simp [unpackPart2Payload, packPart2Payload, packBools4]

/-- Coordinate-independence factorization for `Cslib.Probability.PMF.pi`. -/
theorem pmf_pi_bind_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Finite (α i)] {β γ : Type*} [Finite β]
    (q : ∀ i, PMF (α i)) (k : ι)
    (F : (∀ i, α i) → PMF β) (G : β → α k → PMF γ)
    (hF : ∀ s a, F (Function.update s k a) = F s) :
    (Cslib.Probability.PMF.pi q).bind (fun s => (F s).bind (fun b => G b (s k))) =
      ((Cslib.Probability.PMF.pi q).bind F).bind (fun b => (q k).bind (fun a => G b a)) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  let _ : Fintype β := Fintype.ofFinite β
  ext c
  rw [PMF.bind_apply, PMF.bind_apply]
  simp_rw [PMF.bind_apply, tsum_fintype]
  have hpi : ∀ s : ∀ i, α i, Cslib.Probability.PMF.pi q s = ∏ i, q i (s i) := fun s => by
    simp [Cslib.Probability.PMF.pi]
  simp_rw [hpi]
  let e : (∀ i, α i) ≃ α k × (∀ j : {i // i ≠ k}, α j.1) := Equiv.piSplitAt k α
  have hprod_split : ∀ (a : α k) (r : ∀ j : {i // i ≠ k}, α j.1),
      (∏ i, q i (e.symm (a, r) i)) = q k a * ∏ j : {i // i ≠ k}, q j.1 (r j) := by
    intro a r
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    congr 1
    · simp [e]
    · refine Finset.prod_bij (fun (i : ι) (hi : i ∈ Finset.univ.erase k) =>
        (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i // i ≠ k}))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => ?_)
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [e, Equiv.piSplitAt, hne]
  have hF_indep : ∀ (a₁ a₂ : α k) (r : ∀ j : {i // i ≠ k}, α j.1),
      F (e.symm (a₁, r)) = F (e.symm (a₂, r)) := by
    intro a₁ a₂ r
    have hupd : Function.update (e.symm (a₂, r)) k a₁ = e.symm (a₁, r) := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [e]
      · simp [e, Equiv.piSplitAt, hi]
    rw [← hupd, hF]
  have hsum_q : ∑ a : α k, q k a = 1 := by
    simpa [tsum_fintype] using (q k).tsum_coe
  have hlhs : (∑ s : ∀ i, α i, (∏ i, q i (s i)) * ∑ b : β, F s b * G b (s k) c) =
      ∑ r : ∀ j : {i // i ≠ k}, α j.1, (∏ j : {i // i ≠ k}, q j.1 (r j)) *
        ∑ a : α k, q k a * ∑ b : β, F (e.symm (a, r)) b * G b a c := by
    rw [Fintype.sum_equiv e.symm (fun p => (∏ i, q i (e.symm p i)) *
        ∑ b : β, F (e.symm p) b * G b (e.symm p k) c)
        (fun s => (∏ i, q i (s i)) * ∑ b : β, F s b * G b (s k) c) (fun _ => rfl) |>.symm]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hprod_split a r, show e.symm (a, r) k = a by simp [e]]
    ring
  have hrhs : (∑ b : β, (∑ s : ∀ i, α i, (∏ i, q i (s i)) * F s b) *
        ∑ a : α k, q k a * G b a c) =
      ∑ r : ∀ j : {i // i ≠ k}, α j.1, (∏ j : {i // i ≠ k}, q j.1 (r j)) *
        ∑ a : α k, q k a * ∑ b : β, F (e.symm (a, r)) b * G b a c := by
    have hinner : ∀ b : β,
        (∑ s : ∀ i, α i, (∏ i, q i (s i)) * F s b) =
          ∑ r : ∀ j : {i // i ≠ k}, α j.1, (∏ j : {i // i ≠ k}, q j.1 (r j)) *
            ∑ a : α k, q k a * F (e.symm (a, r)) b := by
      intro b
      rw [Fintype.sum_equiv e.symm (fun p => (∏ i, q i (e.symm p i)) * F (e.symm p) b)
          (fun s => (∏ i, q i (s i)) * F s b) (fun _ => rfl) |>.symm]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hprod_split a r]; ring
    simp_rw [hinner]
    have hmove : ∀ b : β,
        (∑ r : ∀ j : {i // i ≠ k}, α j.1, (∏ j : {i // i ≠ k}, q j.1 (r j)) *
          ∑ a' : α k, q k a' * F (e.symm (a', r)) b) *
          (∑ a : α k, q k a * G b a c) =
        ∑ r : ∀ j : {i // i ≠ k}, α j.1, (∏ j : {i // i ≠ k}, q j.1 (r j)) *
          ∑ a : α k, q k a * (F (e.symm (a, r)) b * G b a c) := by
      intro b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hconst : ∑ a' : α k, q k a' * F (e.symm (a', r)) b = F (e.symm (a, r)) b := by
        have hrew : ∀ a' : α k, q k a' * F (e.symm (a', r)) b =
            q k a' * F (e.symm (a, r)) b := fun a' => by rw [hF_indep a' a r]
        simp_rw [hrew, ← Finset.sum_mul, hsum_q, one_mul]
      rw [hconst]; ring
    simp_rw [hmove]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
  rw [hlhs, hrhs]

/-- Pure-map identity on `PMF`. -/
theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single a]
  · simp
  · intro x hx; simp [PMF.pure_apply_of_ne _ _ hx]

/-- Transport a `bind` over `corSampleSeedPMF` across a parameter equality `C' = C`. -/
theorem bind_cast_corSample {U : Type*} [Fintype U] [Nonempty U]
    {C C' δ : ℝ} (hC : C' = C) {α : Type*} (f : CorSampleSeed U C δ → PMF α) :
    (corSampleSeedPMF U C' δ).bind (fun s => f (cast (by rw [hC]) s)) =
      (corSampleSeedPMF U C δ).bind f := by
  subst hC; rfl

/-- Pointwise mass of a 3-fold independent product `PMF`. -/
theorem pmf_prod3_apply_toReal {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p₁ : PMF α) (p₂ : PMF β) (p₃ : PMF γ) (a : α) (b : β) (c : γ) :
    ((p₁.bind fun x => p₂.bind fun y => p₃.map fun z => (x, y, z)) (a, b, c)).toReal =
      (p₁ a).toReal * (p₂ b).toReal * (p₃ c).toReal := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_eq_single a]
  · rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_eq_single b]
    · rw [Cslib.Probability.PMF.map_apply_toReal, Finset.sum_eq_single c]
      · simp [mul_assoc]
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · intro y _ hy
      have h0 : ((p₃.map fun z => (a, y, z)) (a, b, c)).toReal = 0 := by
        rw [Cslib.Probability.PMF.map_apply_toReal]
        exact Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy]
      rw [h0, mul_zero]
    · simp
  · intro x _ hx
    have h0 : ((p₂.bind fun y => p₃.map fun z => (x, y, z)) (a, b, c)).toReal = 0 := by
      rw [Cslib.Probability.PMF.bind_apply_toReal]
      refine Finset.sum_eq_zero fun y _ => ?_
      have h1 : ((p₃.map fun z => (x, y, z)) (a, b, c)).toReal = 0 := by
        rw [Cslib.Probability.PMF.map_apply_toReal]
        exact Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx]
      rw [h1, mul_zero]
    rw [h0, mul_zero]
  · simp

/-- Averaging `if acc then out else fb` over a uniform bit `fb : Bool`. -/
theorem uniform_fallback_avg (acc out target : Bool) :
    ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      (if (if acc then out else fb) = target then (1 : ℝ) else 0) =
      1 / 2 + if acc then (if out = target then (1 : ℝ) else 0) - 1 / 2 else 0 := by
  have hunif : ∀ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal = 1 / 2 := fun fb => by
    rw [PMF.uniformOfFintype_apply, Fintype.card_bool, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]; norm_num
  rw [Fintype.sum_bool]
  simp only [hunif]
  cases acc <;> cases out <;> cases target <;> norm_num

/-- Cast-free index-equality transport for `StatefulProtocol.runPrefix`. -/
theorem runPrefix_map_of_eq {X Y : Type*} {r : ℕ} (P : StatefulProtocol X Y r)
    (pub : P.Pub) (x : X) (y : Y) {a b : ℕ} (hab : a = b) (ha : a ≤ r) (hb : b ≤ r)
    {α : Type*}
    (g : ∀ (k : ℕ) (hk : k ≤ r),
      P.PrefixTr k hk × P.StateA ⟨k, Nat.lt_succ_of_le hk⟩ ×
        P.StateB ⟨k, Nat.lt_succ_of_le hk⟩ → α) :
    (P.runPrefix pub x y a ha).map (g a ha) = (P.runPrefix pub x y b hb).map (g b hb) := by
  subst hab; rfl

end Helpers

/-! ### Explicit Compression Cost Budget and Part II Coin/Final-Bit Primitives -/

section BudgetAndPart2

/-- Explicit per-round communication cost budget for Lemma `lem_compression`
(`compression.tex:27-37`). -/
noncomputable def compBudget (χ θ r δ₁ δ₂ : ℝ) : ℝ :=
  Real.logb 2 (max 1 χ) + 5 * Real.logb 2 (6 * r / δ₁) + 2 * Real.logb 2 (1 / δ₂) +
    2 * Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) + 20

/-- Definitional expansion of `compBudget`. -/
theorem compBudget_eq (χ θ r δ₁ δ₂ : ℝ) :
    compBudget χ θ r δ₁ δ₂ =
      Real.logb 2 (max 1 χ) + 5 * Real.logb 2 (6 * r / δ₁) + 2 * Real.logb 2 (1 / δ₂) +
        2 * Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) + 20 := by rfl

/-- Nonnegativity of `compBudget` for `r ≥ 2` and `δ₁, δ₂ ∈ (0, 1/2)`. -/
theorem compBudget_nonneg {χ θ r δ₁ δ₂ : ℝ} (hr : 2 ≤ r)
    (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1 / 2)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2) :
    0 ≤ compBudget χ θ r δ₁ δ₂ := by
  unfold compBudget
  have h1 : 0 ≤ Real.logb 2 (max 1 χ) := Real.logb_nonneg (by norm_num) (le_max_left 1 χ)
  have h2 : 0 ≤ Real.logb 2 (6 * r / δ₁) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ₁0]; linarith)
  have h3 : 0 ≤ Real.logb 2 (1 / δ₂) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ₂0]; linarith)
  have h4_arg : 1 ≤ 32 * max 3 θ / δ₁ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hδ₁0)]
    have hθ3 : (3 : ℝ) ≤ max 3 θ := le_max_left 3 θ
    nlinarith
  have h4_log : 0 ≤ Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ :=
    div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h4_arg) hδ₂0.le
  have h4 : 0 ≤ Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  linarith

/-- Independent Part II sender coin pair `(c0, c1)` for `m_r = eLast.symm false` and
`m_r = eLast.symm true`. -/
@[expose] noncomputable def compPart2Coins {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (gSend : Transcript r Msg → ℝ)
    (tr : Transcript r Msg) (eLast : Msg (Fin.last r) ≃ Bool) : PMF (Bool × Bool) :=
  let m0 := Function.update tr (Fin.last r) (eLast.symm false)
  let m1 := Function.update tr (Fin.last r) (eLast.symm true)
  (bernPMF (senderPart2Prob (gSend m0)) (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _)).bind
    fun c0 =>
      (bernPMF (senderPart2Prob (gSend m1)) (senderPart2Prob_nonneg _)
        (senderPart2Prob_le_one _)).map fun c1 => (c0, c1)

private theorem compPart2Coins_fst {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (gSend : Transcript r Msg → ℝ) (tr : Transcript r Msg) (eLast : Msg (Fin.last r) ≃ Bool) :
    (compPart2Coins gSend tr eLast).map Prod.fst =
      bernPMF (senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm false))))
        (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _) := by
  unfold compPart2Coins
  rw [PMF.map_bind]
  have h1 : ∀ c0 : Bool,
      ((bernPMF (senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm true))))
        (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _)).map (fun c1 => (c0, c1))).map
          Prod.fst = PMF.pure c0 := fun c0 => by
    rw [PMF.map_comp]
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = c0
    · subst hb
      simpa [tsum_fintype, Fintype.sum_bool] using
        (bernPMF (senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm true))))
          (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _)).tsum_coe
    · simp [hb]
  simp_rw [h1]
  exact PMF.bind_pure _

private theorem compPart2Coins_snd {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (gSend : Transcript r Msg → ℝ) (tr : Transcript r Msg) (eLast : Msg (Fin.last r) ≃ Bool) :
    (compPart2Coins gSend tr eLast).map Prod.snd =
      bernPMF (senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm true))))
        (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _) := by
  unfold compPart2Coins
  rw [PMF.map_bind]
  have h1 : ∀ c0 : Bool,
      ((bernPMF (senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm true))))
        (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _)).map (fun c1 => (c0, c1))).map
          Prod.snd =
      bernPMF (senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm true))))
        (senderPart2Prob_nonneg _) (senderPart2Prob_le_one _) := fun c0 => by
    rw [PMF.map_comp]; exact PMF.map_id _
  simp_rw [h1]
  exact PMF.bind_const _ _

/-- Selecting the `b`-th coin of `compPart2Coins` equals `senderPart2Prob` at `eLast.symm b`. -/
theorem compPart2Coins_select_true {r : ℕ} {Msg : Fin (r + 1) → Type*}
    (gSend : Transcript r Msg → ℝ) (tr : Transcript r Msg)
    (eLast : Msg (Fin.last r) ≃ Bool) (b : Bool) :
    ∑ c : Bool × Bool, (compPart2Coins gSend tr eLast c).toReal *
      (if (if b then c.2 else c.1) = true then (1 : ℝ) else 0) =
      senderPart2Prob (gSend (Function.update tr (Fin.last r) (eLast.symm b))) := by
  classical
  cases b
  · have h := congrArg (fun p : PMF Bool => (p true).toReal) (compPart2Coins_fst gSend tr eLast)
    rw [Cslib.Probability.PMF.map_apply_toReal, bernPMF_true_toReal] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => by by_cases hc : c.1 = true <;> simp [hc]
  · have h := congrArg (fun p : PMF Bool => (p true).toReal) (compPart2Coins_snd gSend tr eLast)
    rw [Cslib.Probability.PMF.map_apply_toReal, bernPMF_true_toReal] at h
    rw [← h]
    exact Finset.sum_congr rfl fun c _ => by by_cases hc : c.2 = true <;> simp [hc]

/-- Final round output-bit distribution given receiver state, hash `h`, and fallback bit `fb`. -/
@[expose] noncomputable def compFinalBit {r : ℕ} {Msg : Fin (r + 1) → Type*}
    {L₁ L₂ E R : ℕ}
    (h : compDom E → Fin R) (fb : Bool)
    (mLastPMF : PMF (Msg (Fin.last r))) (okPre : Bool) (hposLast : Bool)
    (trRecv : Transcript r Msg) (payload : Fin R × Fin R × Bool × Bool × Bool × Bool)
    (eLast : Msg (Fin.last r) ≃ Bool)
    (gRecv : Transcript r Msg → ℝ) (outBitOf : Transcript r Msg → Bool) : PMF Bool :=
  mLastPMF.bind fun m_r =>
    let b := eLast m_r
    let mFull := Function.update trRecv (Fin.last r) m_r
    let vB := if b then payload.2.1 else payload.1
    let cSend := if b then payload.2.2.2.1 else payload.2.2.1
    let okAll := okPre && hposLast
    match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFull)) vB with
    | some e' =>
      if okAll && cSend then
        (bernPMF (recvPart2Prob L₂ (gRecv mFull) e') (recvPart2Prob_nonneg ..)
          (recvPart2Prob_le_one ..)).map fun cRecv =>
            if cRecv then outBitOf mFull else fb
      else PMF.pure fb
    | none => PMF.pure fb

/-- Averaging `compFinalBit` over the uniform fallback bit `fb : Bool`. -/
theorem compFinalBit_avg_fb {r : ℕ} {Msg : Fin (r + 1) → Type*}
    [Fintype (Msg (Fin.last r))] {L₁ L₂ E R : ℕ}
    (h : compDom E → Fin R) (target : Bool)
    (mLastPMF : PMF (Msg (Fin.last r))) (okPre : Bool) (hposLast : Bool)
    (trRecv : Transcript r Msg) (payload : Fin R × Fin R × Bool × Bool × Bool × Bool)
    (eLast : Msg (Fin.last r) ≃ Bool)
    (gRecv : Transcript r Msg → ℝ) (outBitOf : Transcript r Msg → Bool) :
    ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb mLastPMF okPre hposLast trRecv payload eLast
        gRecv outBitOf target).toReal =
      1 / 2 + ∑ m_r : Msg (Fin.last r), (mLastPMF m_r).toReal *
        let b := eLast m_r
        let mFull := Function.update trRecv (Fin.last r) m_r
        let vB := if b then payload.2.1 else payload.1
        let cSend := if b then payload.2.2.2.1 else payload.2.2.1
        let okAll := okPre && hposLast
        match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFull)) vB with
        | some e' =>
          if okAll && cSend then
            recvPart2Prob L₂ (gRecv mFull) e' *
              ((if outBitOf mFull = target then (1 : ℝ) else 0) - 1 / 2)
          else 0
        | none => 0 := by
  classical
  have hfb_half : ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      (if fb = target then (1 : ℝ) else 0) = 1 / 2 := by
    have hu := uniform_fallback_avg false false target
    simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hu
  have hpure_avg : ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      ((PMF.pure fb) target).toReal = 1 / 2 := by
    have hp : ∀ fb : Bool, ((PMF.pure fb) target).toReal = if fb = target then 1 else 0 := by
      intro fb
      by_cases hfb : fb = target
      · subst hfb; simp [PMF.pure_apply]
      · simp [PMF.pure_apply, hfb, Ne.symm hfb]
    simp_rw [hp]
    exact hfb_half
  unfold compFinalBit
  simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum_m : (1 / 2 : ℝ) = ∑ m_r : Msg (Fin.last r), (mLastPMF m_r).toReal * (1 / 2) := by
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  conv_rhs => lhs; rw [hsum_m]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m_r _ => ?_
  rw [← mul_add]
  let mFull := Function.update trRecv (Fin.last r) m_r
  let vB := if eLast m_r then payload.2.1 else payload.1
  let cSend := if eLast m_r then payload.2.2.2.1 else payload.2.2.1
  let stepPMF (fb : Bool) : PMF Bool :=
    match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFull)) vB with
    | some e' =>
      if (okPre && hposLast) && cSend then
        (bernPMF (recvPart2Prob L₂ (gRecv mFull) e') (recvPart2Prob_nonneg ..)
          (recvPart2Prob_le_one ..)).map fun cRecv => if cRecv then outBitOf mFull else fb
      else PMF.pure fb
    | none => PMF.pure fb
  have hpull : (∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      ((mLastPMF m_r).toReal * (stepPMF fb target).toReal)) =
      (mLastPMF m_r).toReal *
        ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal * (stepPMF fb target).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  change (∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      ((mLastPMF m_r).toReal * (stepPMF fb target).toReal)) = _
  rw [hpull]; congr 1
  dsimp only [stepPMF]
  change (∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      ((match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFull)) vB with
      | some e' =>
        if (okPre && hposLast) && cSend then
          (bernPMF (recvPart2Prob L₂ (gRecv mFull) e') (recvPart2Prob_nonneg ..)
            (recvPart2Prob_le_one ..)).map fun cRecv : Bool =>
              if cRecv = true then outBitOf mFull else fb
        else PMF.pure fb
      | none => PMF.pure fb) target).toReal) =
    1 / 2 + match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFull)) vB with
      | some e' =>
        if (okPre && hposLast) && cSend then
          recvPart2Prob L₂ (gRecv mFull) e' *
            ((if outBitOf mFull = target then (1 : ℝ) else 0) - 1 / 2)
        else 0
      | none => 0
  cases uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFull)) vB with
  | none => rw [add_zero]; exact hpure_avg
  | some e' =>
    by_cases hok : ((okPre && hposLast) && cSend) = true
    · simp only [hok, ↓reduceIte]
      have hmap : ∀ fb : Bool,
          (((bernPMF (recvPart2Prob L₂ (gRecv mFull) e') (recvPart2Prob_nonneg ..)
            (recvPart2Prob_le_one ..)).map
              (fun cRecv => if cRecv then outBitOf mFull else fb)) target).toReal =
          recvPart2Prob L₂ (gRecv mFull) e' *
            (if outBitOf mFull = target then (1 : ℝ) else 0) +
          (1 - recvPart2Prob L₂ (gRecv mFull) e') *
            (if fb = target then (1 : ℝ) else 0) := by
        intro fb
        rw [Cslib.Probability.PMF.map_apply_toReal, Fintype.sum_bool, bernPMF_true_toReal,
          bernPMF_false_toReal]
        by_cases h1 : outBitOf mFull = target <;>
          by_cases h2 : fb = target <;> simp [h1, h2, Ne.symm]
      simp_rw [hmap, mul_add, Finset.sum_add_distrib]
      have hsum1 : ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
          (recvPart2Prob L₂ (gRecv mFull) e' *
            (if outBitOf mFull = target then 1 else 0)) =
          recvPart2Prob L₂ (gRecv mFull) e' *
            (if outBitOf mFull = target then 1 else 0) := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      have hsum2 : ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
          ((1 - recvPart2Prob L₂ (gRecv mFull) e') *
            (if fb = target then (1 : ℝ) else 0)) =
          (1 - recvPart2Prob L₂ (gRecv mFull) e') * (1 / 2) := by
        trans (1 - recvPart2Prob L₂ (gRecv mFull) e') *
            ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
              (if fb = target then (1 : ℝ) else 0)
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        · rw [hfb_half]
      rw [hsum1, hsum2]; ring
    · simp only [hok, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hpure_avg

/-- Averaging `compFinalBit` over both `fb` and the sender's Part II coins `compPart2Coins`. -/
theorem compFinalBit_avg_fb_coins {r : ℕ} {Msg : Fin (r + 1) → Type*}
    [Fintype (Msg (Fin.last r))] {L₁ L₂ E R : ℕ}
    (h : compDom E → Fin R) (target : Bool)
    (mLastPMF : PMF (Msg (Fin.last r))) (okPre : Bool) (hposLast : Bool)
    (trSend trRecv : Transcript r Msg) (eLast : Msg (Fin.last r) ≃ Bool)
    (gSend gRecv : Transcript r Msg → ℝ) (hESend : ∀ m, dyadicExp (gSend m) ∈ compDom E)
    (p0 p1 : Bool) (outBitOf : Transcript r Msg → Bool) :
    let m0 := Function.update trSend (Fin.last r) (eLast.symm false)
    let m1 := Function.update trSend (Fin.last r) (eLast.symm true)
    let mkPay (cc : Bool × Bool) :=
      (h ⟨dyadicExp (gSend m0), hESend m0⟩, h ⟨dyadicExp (gSend m1), hESend m1⟩,
        cc.1, cc.2, p0, p1)
    ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
      (∑ cc : Bool × Bool, (compPart2Coins gSend trSend eLast cc).toReal *
        (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb mLastPMF okPre hposLast trRecv
          (mkPay cc) eLast gRecv outBitOf target).toReal) =
      1 / 2 + ∑ m_r : Msg (Fin.last r), (mLastPMF m_r).toReal *
        let mFullS := Function.update trSend (Fin.last r) m_r
        let mFullR := Function.update trRecv (Fin.last r) m_r
        match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFullR))
            (h ⟨dyadicExp (gSend mFullS), hESend mFullS⟩) with
        | some e' =>
          if okPre && hposLast then
            senderPart2Prob (gSend mFullS) * recvPart2Prob L₂ (gRecv mFullR) e' *
              ((if outBitOf mFullR = target then (1 : ℝ) else 0) - 1 / 2)
          else 0
        | none => 0 := by
  classical
  intro m0 m1 mkPay
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcc : ∀ cc : Bool × Bool,
      (∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
        ((compPart2Coins gSend trSend eLast cc).toReal *
          (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb mLastPMF okPre hposLast trRecv
            (mkPay cc) eLast gRecv outBitOf target).toReal)) =
      (compPart2Coins gSend trSend eLast cc).toReal *
        (1 / 2 + ∑ m_r : Msg (Fin.last r), (mLastPMF m_r).toReal *
          let mFullS := Function.update trSend (Fin.last r) m_r
          let mFullR := Function.update trRecv (Fin.last r) m_r
          match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFullR))
              (h ⟨dyadicExp (gSend mFullS), hESend mFullS⟩) with
          | some e' =>
            if (okPre && hposLast) && (if eLast m_r then cc.2 else cc.1) then
              recvPart2Prob L₂ (gRecv mFullR) e' *
                ((if outBitOf mFullR = target then (1 : ℝ) else 0) - 1 / 2)
            else 0
          | none => 0) := by
    intro cc
    trans (compPart2Coins gSend trSend eLast cc).toReal *
        ∑ fb : Bool, (PMF.uniformOfFintype Bool fb).toReal *
          (compFinalBit (L₁ := L₁) (L₂ := L₂) h fb mLastPMF okPre hposLast trRecv
            (mkPay cc) eLast gRecv outBitOf target).toReal
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · congr 1
      rw [compFinalBit_avg_fb]
      congr 1; refine Finset.sum_congr rfl fun m_r _ => ?_
      congr 1
      cases hb : eLast m_r
      · have hm : m_r = eLast.symm false := by rw [← hb, Equiv.symm_apply_apply]
        simp [mkPay, m0, hm]
      · have hm : m_r = eLast.symm true := by rw [← hb, Equiv.symm_apply_apply]
        simp [mkPay, m1, hm]
  simp_rw [hcc, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m_r _ => ?_
  have hpull : ∀ g : Bool × Bool → ℝ,
      (∑ cc : Bool × Bool, (compPart2Coins gSend trSend eLast cc).toReal *
        ((mLastPMF m_r).toReal * g cc)) =
      (mLastPMF m_r).toReal *
        ∑ cc : Bool × Bool, (compPart2Coins gSend trSend eLast cc).toReal * g cc := by
    intro g; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull]; congr 1
  let mFullS := Function.update trSend (Fin.last r) m_r
  let mFullR := Function.update trRecv (Fin.last r) m_r
  change (∑ cc : Bool × Bool, (compPart2Coins gSend trSend eLast cc).toReal *
      match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFullR))
          (h ⟨dyadicExp (gSend mFullS), hESend mFullS⟩) with
      | some e' =>
        if (okPre && hposLast) && (if eLast m_r then cc.2 else cc.1) then
          recvPart2Prob L₂ (gRecv mFullR) e' *
            ((if outBitOf mFullR = target then (1 : ℝ) else 0) - 1 / 2)
        else 0
      | none => 0) =
    match uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFullR))
        (h ⟨dyadicExp (gSend mFullS), hESend mFullS⟩) with
    | some e' =>
      if okPre && hposLast then
        senderPart2Prob (gSend mFullS) * recvPart2Prob L₂ (gRecv mFullR) e' *
          ((if outBitOf mFullR = target then (1 : ℝ) else 0) - 1 / 2)
      else 0
    | none => 0
  cases uniqueHashMatch L₁ L₂ h (dyadicExp (gRecv mFullR))
      (h ⟨dyadicExp (gSend mFullS), hESend mFullS⟩) with
  | none => simp
  | some e' =>
    by_cases hok : (okPre && hposLast) = true
    · simp only [hok, Bool.true_and, ↓reduceIte]
      have hfac : ∀ cc : Bool × Bool,
          (compPart2Coins gSend trSend eLast cc).toReal *
            (if (if eLast m_r then cc.2 else cc.1) = true then
              recvPart2Prob L₂ (gRecv mFullR) e' *
                ((if outBitOf mFullR = target then (1 : ℝ) else 0) - 1 / 2)
            else 0) =
          ((compPart2Coins gSend trSend eLast cc).toReal *
            (if (if eLast m_r then cc.2 else cc.1) = true then (1 : ℝ) else 0)) *
            (recvPart2Prob L₂ (gRecv mFullR) e' *
              ((if outBitOf mFullR = target then (1 : ℝ) else 0) - 1 / 2)) :=
        fun cc => by by_cases hc : (if eLast m_r then cc.2 else cc.1) = true <;> simp [hc]
      simp_rw [hfac]
      rw [← Finset.sum_mul, compPart2Coins_select_true, Equiv.symm_apply_apply]
      ring
    · simp [hok]

end BudgetAndPart2

/-! ### Full `r`-Round Stateful Compression Protocol `compTau` -/

section CompProtocol

variable {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
  {r : ℕ} {Msg : Fin (r + 1) → Type*} [∀ i, Fintype (Msg i)] [∀ i, Nonempty (Msg i)]

/-- Uniform state type for both players at every round of `compTau`. -/
abbrev CompState (r : ℕ) (Msg : Fin (r + 1) → Type*) (R : ℕ) : Type _ :=
  (Transcript r Msg × Bool) × (Fin R × Fin R × Bool × Bool × Bool × Bool)

/-- Public randomness type for `compTau`. -/
abbrev CompPub (r : ℕ) (Msg : Fin (r + 1) → Type*) [∀ i, Fintype (Msg i)]
    (C₀ C₁ δ₂ : ℝ) (E R : ℕ) : Type _ :=
  (Msg 0 × (∀ k : Fin (r - 1),
    CorSampleSeed (Msg ⟨k.val + 1, by omega⟩) (if k.val % 2 = 0 then C₀ else C₁) δ₂)) ×
  (compDom E → Fin R) × Bool

/-- Per-round bit-length schedule for `compTau` (`r ≥ 2`). -/
@[expose] noncomputable def compLen (r : ℕ) (C₀ C₁ δ₂ : ℝ) (R : ℕ) (i : Fin r) : ℕ :=
  if i.val < r - 2 then
    1 + corSampleMsgBits (if i.val % 2 = 0 then C₀ else C₁) δ₂
  else if i.val = r - 2 then
    (1 + corSampleMsgBits (if i.val % 2 = 0 then C₀ else C₁) δ₂) +
      (Nat.clog 2 R + Nat.clog 2 R + 4)
  else 1

/-- Full `r`-round stateful compression protocol `compTau` (`compression.tex:328-385`), unified
for all `r ≥ 2`. -/
noncomputable abbrev compTau (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E) : StatefulProtocol X Y r :=
  let ρ := v.toGenProtocol
  let dflt : Transcript r Msg := fun j => Classical.arbitrary (Msg j)
  let zeroPay : Fin R × Fin R × Bool × Bool × Bool × Bool :=
    (⟨0, NeZero.pos R⟩, ⟨0, NeZero.pos R⟩, false, false, false, false)
  let hRpos : 0 < R := NeZero.pos R
  let lenFn : Fin r → ℕ := compLen r C₀ C₁ δ₂ R
  let p1Pub : PMF (Msg 0 × ∀ k : Fin (r - 1),
      CorSampleSeed (Msg ⟨k.val + 1, by omega⟩) (if k.val % 2 = 0 then C₀ else C₁) δ₂) :=
    (msg0PMF ρ).bind fun m₀ =>
      (Cslib.Probability.PMF.pi fun k : Fin (r - 1) =>
        corSampleSeedPMF (Msg ⟨k.val + 1, by omega⟩)
          (if k.val % 2 = 0 then C₀ else C₁) δ₂).map
        fun seeds => (m₀, seeds)
  { Pub := CompPub r Msg C₀ C₁ δ₂ E R
    pubDist :=
      p1Pub.bind fun p1 =>
        (PMF.uniformOfFintype (compDom E → Fin R)).bind fun h =>
          (PMF.uniformOfFintype Bool).map fun fb => (p1, h, fb)
    len := lenFn
    StateA := fun _ => CompState r Msg R
    StateB := fun _ => CompState r Msg R
    initA := fun pub _ => ((Function.update dflt 0 pub.1.1, true), zeroPay)
    initB := fun pub _ => ((Function.update dflt 0 pub.1.1, true), zeroPay)
    aliceStep := fun i hi pub x sA =>
      if hlt : i.val < r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hlen : 1 + corSampleMsgBits C₀ δ₂ = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_left hlt, ite_eq_left hi]
        let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
          cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
        let pA := condMsgAlicePMF ρ idx x (msgLt sA.1.1 idx)
        let _ := Classical.dec (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x,
          msgLt sA.1.1 idx))
        let hposA : Bool :=
          decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt sA.1.1 idx))
        let okA' := sA.1.2 && hposA
        (corSampleAlice pA C₀ δ₂ seed).map fun am =>
          (castBitString hlen (packPart1Msg okA' am.2),
            ((Function.update sA.1.1 idx am.1, okA'), sA.2))
      else if heq : i.val = r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hlen : (1 + corSampleMsgBits C₀ δ₂) +
            (Nat.clog 2 R + Nat.clog 2 R + 4) = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left hi]
        let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
          cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
        let pA := condMsgAlicePMF ρ idx x (msgLt sA.1.1 idx)
        let _ := Classical.dec (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x,
          msgLt sA.1.1 idx))
        let hposA : Bool :=
          decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt sA.1.1 idx))
        let okA' := sA.1.2 && hposA
        (corSampleAlice pA C₀ δ₂ seed).bind fun am =>
          let trA' := Function.update sA.1.1 idx am.1
          (compPart2Coins (gA x) trA' eLast).map fun cc =>
            let m0 := Function.update trA' (Fin.last r) (eLast.symm false)
            let m1 := Function.update trA' (Fin.last r) (eLast.symm true)
            let v0 := pub.2.1 ⟨dyadicExp (gA x m0), hEA x m0⟩
            let v1 := pub.2.1 ⟨dyadicExp (gA x m1), hEA x m1⟩
            let p0 := majorityBitOn v W f x m0
            let p1 := majorityBitOn v W f x m1
            (castBitString hlen (appendBitString (packPart1Msg okA' am.2)
              (packPart2Payload v0 v1 cc.1 cc.2 p0 p1)), ((trA', okA'), sA.2))
      else
        let hlen : 1 = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_right hlt, ite_eq_right heq]
        let _ := Classical.dec (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
          (x, msgLt sA.1.1 (Fin.last r)))
        let hposA : Bool :=
          decide (0 < probEq ρ (fun q => (q.1, msgLt q.2.2 (Fin.last r)))
            (x, msgLt sA.1.1 (Fin.last r)))
        let pA := condMsgAlicePMF ρ (Fin.last r) x (msgLt sA.1.1 (Fin.last r))
        (compFinalBit (L₁ := L₁) (L₂ := L₂) pub.2.1 pub.2.2 pA sA.1.2 hposA sA.1.1 sA.2
          eLast (gA x) (majorityBitOn v W f x)).map fun outB =>
            (castBitString hlen (fun _ : Fin 1 => outB), sA)
    bobRecv := fun i hi pub y sB msg =>
      if hlt : i.val < r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hlen : 1 + corSampleMsgBits C₀ δ₂ = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_left hlt, ite_eq_left hi]
        let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
          cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
        let qB := condMsgBobPMF ρ idx y (msgLt sB.1.1 idx)
        let ⟨okA', w⟩ := unpackPart1Msg (castBitString hlen.symm msg)
        match corSampleBob qB C₀ δ₂ seed w with
        | some mB => ((Function.update sB.1.1 idx mB, sB.1.2 && okA'), sB.2)
        | none => ((sB.1.1, false), sB.2)
      else if heq : i.val = r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hlen : (1 + corSampleMsgBits C₀ δ₂) +
            (Nat.clog 2 R + Nat.clog 2 R + 4) = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left hi]
        let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
          cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
        let qB := condMsgBobPMF ρ idx y (msgLt sB.1.1 idx)
        let raw := castBitString hlen.symm msg
        let ⟨okA', w⟩ := unpackPart1Msg (splitBitStringLeft raw)
        let pay := unpackPart2Payload hRpos (splitBitStringRight raw)
        match corSampleBob qB C₀ δ₂ seed w with
        | some mB => ((Function.update sB.1.1 idx mB, sB.1.2 && okA'), pay)
        | none => ((sB.1.1, false), pay)
      else sB
    bobStep := fun i hi pub y sB =>
      if hlt : i.val < r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hne0 : ¬ i.val % 2 = 0 := by omega
        let hlen : 1 + corSampleMsgBits C₁ δ₂ = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_left hlt, ite_eq_right hne0]
        let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
          cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
        let pB := condMsgBobPMF ρ idx y (msgLt sB.1.1 idx)
        let _ := Classical.dec (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y,
          msgLt sB.1.1 idx))
        let hposB : Bool :=
          decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt sB.1.1 idx))
        let okB' := sB.1.2 && hposB
        (corSampleAlice pB C₁ δ₂ seed).map fun am =>
          (castBitString hlen (packPart1Msg okB' am.2),
            ((Function.update sB.1.1 idx am.1, okB'), sB.2))
      else if heq : i.val = r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hne0 : ¬ i.val % 2 = 0 := by omega
        let hlen : (1 + corSampleMsgBits C₁ δ₂) +
            (Nat.clog 2 R + Nat.clog 2 R + 4) = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right hne0]
        let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
          cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
        let pB := condMsgBobPMF ρ idx y (msgLt sB.1.1 idx)
        let _ := Classical.dec (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y,
          msgLt sB.1.1 idx))
        let hposB : Bool :=
          decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt sB.1.1 idx))
        let okB' := sB.1.2 && hposB
        (corSampleAlice pB C₁ δ₂ seed).bind fun am =>
          let trB' := Function.update sB.1.1 idx am.1
          (compPart2Coins (gB y) trB' eLast).map fun cc =>
            let m0 := Function.update trB' (Fin.last r) (eLast.symm false)
            let m1 := Function.update trB' (Fin.last r) (eLast.symm true)
            let v0 := pub.2.1 ⟨dyadicExp (gB y m0), hEB y m0⟩
            let v1 := pub.2.1 ⟨dyadicExp (gB y m1), hEB y m1⟩
            (castBitString hlen (appendBitString (packPart1Msg okB' am.2)
              (packPart2Payload v0 v1 cc.1 cc.2 false false)), ((trB', okB'), sB.2))
      else
        let hlen : 1 = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_right hlt, ite_eq_right heq]
        let _ := Classical.dec (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
          (y, msgLt sB.1.1 (Fin.last r)))
        let hposB : Bool :=
          decide (0 < probEq ρ (fun q => (q.2.1, msgLt q.2.2 (Fin.last r)))
            (y, msgLt sB.1.1 (Fin.last r)))
        let pB := condMsgBobPMF ρ (Fin.last r) y (msgLt sB.1.1 (Fin.last r))
        (compFinalBit (L₁ := L₁) (L₂ := L₂) pub.2.1 pub.2.2 pB sB.1.2 hposB sB.1.1 sB.2
          eLast (gB y) (fun mFull => if eLast (mFull (Fin.last r)) then sB.2.2.2.2.2.2
            else sB.2.2.2.2.2.1)).map fun outB =>
            (castBitString hlen (fun _ : Fin 1 => outB), sB)
    aliceRecv := fun i hi pub x sA msg =>
      if hlt : i.val < r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hne0 : ¬ i.val % 2 = 0 := by omega
        let hlen : 1 + corSampleMsgBits C₁ δ₂ = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_left hlt, ite_eq_right hne0]
        let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
          cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
        let qA := condMsgAlicePMF ρ idx x (msgLt sA.1.1 idx)
        let ⟨okB', w⟩ := unpackPart1Msg (castBitString hlen.symm msg)
        match corSampleBob qA C₁ δ₂ seed w with
        | some mA => ((Function.update sA.1.1 idx mA, sA.1.2 && okB'), sA.2)
        | none => ((sA.1.1, false), sA.2)
      else if heq : i.val = r - 2 then
        let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
        let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
        let hne0 : ¬ i.val % 2 = 0 := by omega
        let hlen : (1 + corSampleMsgBits C₁ δ₂) +
            (Nat.clog 2 R + Nat.clog 2 R + 4) = lenFn i := by
          dsimp only [lenFn, compLen]; rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right hne0]
        let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
          cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
        let qA := condMsgAlicePMF ρ idx x (msgLt sA.1.1 idx)
        let raw := castBitString hlen.symm msg
        let ⟨okB', w⟩ := unpackPart1Msg (splitBitStringLeft raw)
        let pay := unpackPart2Payload hRpos (splitBitStringRight raw)
        match corSampleBob qA C₁ δ₂ seed w with
        | some mA => ((Function.update sA.1.1 idx mA, sA.1.2 && okB'), pay)
        | none => ((sA.1.1, false), pay)
      else sA
    output := fun _ tr =>
      let iLast : Fin r := ⟨r - 1, by omega⟩
      have hlen : 1 = lenFn iLast := by
        dsimp only [lenFn, compLen, iLast]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      castBitString hlen.symm (tr iLast) 0 }

/-- Final-round bit-length of `compLen` is `1`. -/
theorem compLen_last (hr : 2 ≤ r) (C₀ C₁ δ₂ : ℝ) (R : ℕ) :
    compLen r C₀ C₁ δ₂ R ⟨r - 1, by omega⟩ = 1 := by
  unfold compLen; dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Round bit-length projection of `compTau`. -/
theorem compTau_len (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E) (i : Fin r) :
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).len i =
      compLen r C₀ C₁ δ₂ R i := by rfl

/-- Output projection of `compTau`. -/
theorem compTau_output (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (pub : (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).Pub)
    (tr : ∀ i : Fin r,
      BitString ((compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).len i)) :
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).output pub tr =
      castBitString (compLen_last hr C₀ C₁ δ₂ R) (tr ⟨r - 1, by omega⟩) 0 := by rfl

/-- Alice's step in `compTau` for `i < r - 2`. -/
theorem compTau_aliceStep_lt (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 0) (hlt : i.val < r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (x : X) (sA : CompState r Msg R) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hlen : 1 + corSampleMsgBits C₀ δ₂ = compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_left hlt, ite_eq_left hi]
    let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
      cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
    let pA := condMsgAlicePMF v.toGenProtocol idx x (msgLt sA.1.1 idx)
    let _ := Classical.dec
      (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt sA.1.1 idx))
    let okA' := sA.1.2 &&
      decide (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt sA.1.1 idx))
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).aliceStep i hi pub x sA =
      (corSampleAlice pA C₀ δ₂ seed).map fun am =>
        (castBitString hlen (packPart1Msg okA' am.2),
          ((Function.update sA.1.1 idx am.1, okA'), sA.2)) := by
  dsimp only [compTau]; rw [dite_eq_left hlt]

/-- Bob's receive update in `compTau` for `i < r - 2`. -/
theorem compTau_bobRecv_lt (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 0) (hlt : i.val < r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (y : Y) (sB : CompState r Msg R)
    (msg : BitString (compLen r C₀ C₁ δ₂ R i)) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hlen : 1 + corSampleMsgBits C₀ δ₂ = compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_left hlt, ite_eq_left hi]
    let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
      cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
    let qB := condMsgBobPMF v.toGenProtocol idx y (msgLt sB.1.1 idx)
    let ⟨okA', w⟩ := unpackPart1Msg (castBitString hlen.symm msg)
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).bobRecv i hi pub y sB msg =
      match corSampleBob qB C₀ δ₂ seed w with
      | some mB => ((Function.update sB.1.1 idx mB, sB.1.2 && okA'), sB.2)
      | none => ((sB.1.1, false), sB.2) := by
  dsimp only [compTau]; rw [dite_eq_left hlt]

/-- Bob's step in `compTau` for `i < r - 2`. -/
theorem compTau_bobStep_lt (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 1) (hlt : i.val < r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (y : Y) (sB : CompState r Msg R) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hne0 : ¬ i.val % 2 = 0 := by omega
    let hlen : 1 + corSampleMsgBits C₁ δ₂ = compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_left hlt, ite_eq_right hne0]
    let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
      cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
    let pB := condMsgBobPMF v.toGenProtocol idx y (msgLt sB.1.1 idx)
    let _ := Classical.dec
      (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt sB.1.1 idx))
    let okB' := sB.1.2 &&
      decide (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt sB.1.1 idx))
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).bobStep i hi pub y sB =
      (corSampleAlice pB C₁ δ₂ seed).map fun am =>
        (castBitString hlen (packPart1Msg okB' am.2),
          ((Function.update sB.1.1 idx am.1, okB'), sB.2)) := by
  dsimp only [compTau]; rw [dite_eq_left hlt]

/-- Alice's receive update in `compTau` for `i < r - 2`. -/
theorem compTau_aliceRecv_lt (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 1) (hlt : i.val < r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (x : X) (sA : CompState r Msg R)
    (msg : BitString (compLen r C₀ C₁ δ₂ R i)) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hne0 : ¬ i.val % 2 = 0 := by omega
    let hlen : 1 + corSampleMsgBits C₁ δ₂ = compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_left hlt, ite_eq_right hne0]
    let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
      cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
    let qA := condMsgAlicePMF v.toGenProtocol idx x (msgLt sA.1.1 idx)
    let ⟨okB', w⟩ := unpackPart1Msg (castBitString hlen.symm msg)
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).aliceRecv i hi pub x sA msg =
      match corSampleBob qA C₁ δ₂ seed w with
      | some mA => ((Function.update sA.1.1 idx mA, sA.1.2 && okB'), sA.2)
      | none => ((sA.1.1, false), sA.2) := by
  dsimp only [compTau]; rw [dite_eq_left hlt]

/-- Alice's step in `compTau` at `i = r - 2`. -/
theorem compTau_aliceStep_eq (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 0) (heq : i.val = r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (x : X) (sA : CompState r Msg R) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hlen : (1 + corSampleMsgBits C₀ δ₂) + (Nat.clog 2 R + Nat.clog 2 R + 4) =
        compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_left hi]
    let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
      cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
    let pA := condMsgAlicePMF v.toGenProtocol idx x (msgLt sA.1.1 idx)
    let _ := Classical.dec
      (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt sA.1.1 idx))
    let okA' := sA.1.2 &&
      decide (0 < probEq v.toGenProtocol (fun q => (q.1, msgLt q.2.2 idx)) (x, msgLt sA.1.1 idx))
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).aliceStep i hi pub x sA =
      (corSampleAlice pA C₀ δ₂ seed).bind fun am =>
        let trA' := Function.update sA.1.1 idx am.1
        (compPart2Coins (gA x) trA' eLast).map fun cc =>
          let m0 := Function.update trA' (Fin.last r) (eLast.symm false)
          let m1 := Function.update trA' (Fin.last r) (eLast.symm true)
          let v0 := pub.2.1 ⟨dyadicExp (gA x m0), hEA x m0⟩
          let v1 := pub.2.1 ⟨dyadicExp (gA x m1), hEA x m1⟩
          let p0 := majorityBitOn v W f x m0
          let p1 := majorityBitOn v W f x m1
          (castBitString hlen (appendBitString (packPart1Msg okA' am.2)
            (packPart2Payload v0 v1 cc.1 cc.2 p0 p1)), ((trA', okA'), sA.2)) := by
  dsimp only [compTau]; rw [dite_eq_right (by omega), dite_eq_left heq]

/-- Bob's receive update in `compTau` at `i = r - 2`. -/
theorem compTau_bobRecv_eq (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 0) (heq : i.val = r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (y : Y) (sB : CompState r Msg R)
    (msg : BitString (compLen r C₀ C₁ δ₂ R i)) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hlen : (1 + corSampleMsgBits C₀ δ₂) + (Nat.clog 2 R + Nat.clog 2 R + 4) =
        compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_left hi]
    let seed : CorSampleSeed (Msg idx) C₀ δ₂ :=
      cast (by simp only [kFin, idx, hi, ↓reduceIte]) (pub.1.2 kFin)
    let qB := condMsgBobPMF v.toGenProtocol idx y (msgLt sB.1.1 idx)
    let raw := castBitString hlen.symm msg
    let ⟨okA', w⟩ := unpackPart1Msg (splitBitStringLeft raw)
    let pay := unpackPart2Payload (NeZero.pos R) (splitBitStringRight raw)
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).bobRecv i hi pub y sB msg =
      match corSampleBob qB C₀ δ₂ seed w with
      | some mB => ((Function.update sB.1.1 idx mB, sB.1.2 && okA'), pay)
      | none => ((sB.1.1, false), pay) := by
  dsimp only [compTau]; rw [dite_eq_right (by omega), dite_eq_left heq]

/-- Bob's step in `compTau` at `i = r - 2`. -/
theorem compTau_bobStep_eq (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 1) (heq : i.val = r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (y : Y) (sB : CompState r Msg R) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hne0 : ¬ i.val % 2 = 0 := by omega
    let hlen : (1 + corSampleMsgBits C₁ δ₂) + (Nat.clog 2 R + Nat.clog 2 R + 4) =
        compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_right hne0]
    let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
      cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
    let pB := condMsgBobPMF v.toGenProtocol idx y (msgLt sB.1.1 idx)
    let _ := Classical.dec
      (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt sB.1.1 idx))
    let okB' := sB.1.2 &&
      decide (0 < probEq v.toGenProtocol (fun q => (q.2.1, msgLt q.2.2 idx)) (y, msgLt sB.1.1 idx))
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).bobStep i hi pub y sB =
      (corSampleAlice pB C₁ δ₂ seed).bind fun am =>
        let trB' := Function.update sB.1.1 idx am.1
        (compPart2Coins (gB y) trB' eLast).map fun cc =>
          let m0 := Function.update trB' (Fin.last r) (eLast.symm false)
          let m1 := Function.update trB' (Fin.last r) (eLast.symm true)
          let v0 := pub.2.1 ⟨dyadicExp (gB y m0), hEB y m0⟩
          let v1 := pub.2.1 ⟨dyadicExp (gB y m1), hEB y m1⟩
          (castBitString hlen (appendBitString (packPart1Msg okB' am.2)
            (packPart2Payload v0 v1 cc.1 cc.2 false false)), ((trB', okB'), sB.2)) := by
  dsimp only [compTau]; rw [dite_eq_right (by omega), dite_eq_left heq]

/-- Alice's receive update in `compTau` at `i = r - 2`. -/
theorem compTau_aliceRecv_eq (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (i : Fin r) (hi : i.val % 2 = 1) (heq : i.val = r - 2)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (x : X) (sA : CompState r Msg R)
    (msg : BitString (compLen r C₀ C₁ δ₂ R i)) :
    let idx : Fin (r + 1) := ⟨i.val + 1, by omega⟩
    let kFin : Fin (r - 1) := ⟨i.val, by omega⟩
    let hne0 : ¬ i.val % 2 = 0 := by omega
    let hlen : (1 + corSampleMsgBits C₁ δ₂) + (Nat.clog 2 R + Nat.clog 2 R + 4) =
        compLen r C₀ C₁ δ₂ R i := by
      unfold compLen; rw [ite_eq_right (by omega), ite_eq_left heq, ite_eq_right hne0]
    let seed : CorSampleSeed (Msg idx) C₁ δ₂ :=
      cast (by simp only [kFin, idx, hne0, ↓reduceIte]) (pub.1.2 kFin)
    let qA := condMsgAlicePMF v.toGenProtocol idx x (msgLt sA.1.1 idx)
    let raw := castBitString hlen.symm msg
    let ⟨okB', w⟩ := unpackPart1Msg (splitBitStringLeft raw)
    let pay := unpackPart2Payload (NeZero.pos R) (splitBitStringRight raw)
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).aliceRecv i hi pub x sA msg =
      match corSampleBob qA C₁ δ₂ seed w with
      | some mA => ((Function.update sA.1.1 idx mA, sA.1.2 && okB'), pay)
      | none => ((sA.1.1, false), pay) := by
  dsimp only [compTau]; rw [dite_eq_right (by omega), dite_eq_left heq]

/-- Alice's final-round step in `compTau` (`i = r - 1`, `r` odd). -/
theorem compTau_aliceStep_last (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (hi : (⟨r - 1, by omega⟩ : Fin r).val % 2 = 0)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (x : X) (sA : CompState r Msg R) :
    let hlen : 1 = compLen r C₀ C₁ δ₂ R ⟨r - 1, by omega⟩ := (compLen_last hr C₀ C₁ δ₂ R).symm
    let _ := Classical.dec (0 < probEq v.toGenProtocol
      (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt sA.1.1 (Fin.last r)))
    let hposA : Bool := decide (0 < probEq v.toGenProtocol
      (fun q => (q.1, msgLt q.2.2 (Fin.last r))) (x, msgLt sA.1.1 (Fin.last r)))
    let pA := condMsgAlicePMF v.toGenProtocol (Fin.last r) x (msgLt sA.1.1 (Fin.last r))
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).aliceStep
        ⟨r - 1, by omega⟩ hi pub x sA =
      (compFinalBit (L₁ := L₁) (L₂ := L₂) pub.2.1 pub.2.2 pA sA.1.2 hposA sA.1.1 sA.2
        eLast (gA x) (majorityBitOn v W f x)).map fun outB =>
          (castBitString hlen (fun _ : Fin 1 => outB), sA) := by
  dsimp only [compTau]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Bob's final-round step in `compTau` (`i = r - 1`, `r` even). -/
theorem compTau_bobStep_last (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    (C₀ C₁ δ₂ : ℝ) (L₁ L₂ E R : ℕ) [NeZero R]
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E)
    (hi : (⟨r - 1, by omega⟩ : Fin r).val % 2 = 1)
    (pub : CompPub r Msg C₀ C₁ δ₂ E R) (y : Y) (sB : CompState r Msg R) :
    let hlen : 1 = compLen r C₀ C₁ δ₂ R ⟨r - 1, by omega⟩ := (compLen_last hr C₀ C₁ δ₂ R).symm
    let _ := Classical.dec (0 < probEq v.toGenProtocol
      (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt sB.1.1 (Fin.last r)))
    let hposB : Bool := decide (0 < probEq v.toGenProtocol
      (fun q => (q.2.1, msgLt q.2.2 (Fin.last r))) (y, msgLt sB.1.1 (Fin.last r)))
    let pB := condMsgBobPMF v.toGenProtocol (Fin.last r) y (msgLt sB.1.1 (Fin.last r))
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).bobStep
        ⟨r - 1, by omega⟩ hi pub y sB =
      (compFinalBit (L₁ := L₁) (L₂ := L₂) pub.2.1 pub.2.2 pB sB.1.2 hposB sB.1.1 sB.2
        eLast (gB y) (fun mFull => if eLast (mFull (Fin.last r)) then sB.2.2.2.2.2.2
          else sB.2.2.2.2.2.1)).map fun outB =>
          (castBitString hlen (fun _ : Fin 1 => outB), sB) := by
  dsimp only [compTau]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Per-round communication cost bound for `compTau`. -/
theorem compTau_hasRoundCost (hr : 2 ≤ r) (v : ProtocolView Ω X Y r Msg) (W : Set Ω)
    (f : X → Y → Bool) (eLast : Msg (Fin.last r) ≃ Bool)
    {χA χB θ δ₁ δ₂ : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1 / 2)
    (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1 / 2) (L₁ L₂ E : ℕ)
    (gA : X → Transcript r Msg → ℝ) (gB : Y → Transcript r Msg → ℝ)
    (hEA : ∀ x m, dyadicExp (gA x m) ∈ compDom E)
    (hEB : ∀ y m, dyadicExp (gB y m) ∈ compDom E) :
    let C₀ := Real.logb 2 (max 1 χA) + 5 * Real.logb 2 (6 * (r : ℝ) / δ₁)
    let C₁ := Real.logb 2 (max 1 χB) + 5 * Real.logb 2 (6 * (r : ℝ) / δ₁)
    let R := compR (max 3 θ) δ₁ δ₂
    (compTau hr v W f eLast C₀ C₁ δ₂ L₁ L₂ E R gA gB hEA hEB).HasRoundCost
      (compBudget χA θ (r : ℝ) δ₁ δ₂) (compBudget χB θ (r : ℝ) δ₁ δ₂) := by
  intro C₀ C₁ R
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog_r_nn : 0 ≤ Real.logb 2 (6 * (r : ℝ) / δ₁) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ₁0]; linarith)
  have hC₀_nn : 0 ≤ C₀ :=
    add_nonneg (Real.logb_nonneg (by norm_num) (le_max_left 1 χA)) (by linarith)
  have hC₁_nn : 0 ≤ C₁ :=
    add_nonneg (Real.logb_nonneg (by norm_num) (le_max_left 1 χB)) (by linarith)
  have hlog_inv_nn : 0 ≤ Real.logb 2 (1 / δ₂) :=
    Real.logb_nonneg (by norm_num) (by rw [one_le_div hδ₂0]; linarith)
  have h32_ge : (1 : ℝ) ≤ 32 * max 3 θ / δ₁ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hδ₁0)]
    have hθ3 : (3 : ℝ) ≤ max 3 θ := le_max_left 3 θ
    nlinarith
  have hlog32_nn : 0 ≤ Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ :=
    div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h32_ge) hδ₂0.le
  have hR_le : (R : ℝ) ≤ Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1 := by
    dsimp only [R]; rw [compR_eq, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hlog32_nn).le
  have hclog_le : (Nat.clog 2 R : ℝ) ≤
      Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) + 1 := by
    have hR1 : 1 ≤ R := le_max_left 1 _
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    calc
      (Nat.clog 2 R : ℝ) ≤ Real.logb 2 (R : ℝ) + 1 := nat_clog_two_le hR1
      _ ≤ Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) + 1 := by
          linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hRpos hR_le]
  have hlogR_nn : 0 ≤ Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hlen_bound : ∀ (C : ℝ), 0 ≤ C → ∀ i : Fin r,
      ((if i.val < r - 2 then 1 + corSampleMsgBits C δ₂
      else if i.val = r - 2 then
        (1 + corSampleMsgBits C δ₂) + (Nat.clog 2 R + Nat.clog 2 R + 4)
      else 1 : ℕ) : ℝ) ≤
      C + 2 * Real.logb 2 (1 / δ₂) +
        2 * Real.logb 2 (Real.logb 2 (32 * max 3 θ / δ₁ ^ 2) / δ₂ + 1) + 20 := by
    intro C hC i
    have hcs : (corSampleHashBits C δ₂ : ℝ) + 1 ≤ C + 2 * Real.logb 2 (1 / δ₂) + 10 := by
      simpa [corSampleMsgBits_eq] using corSampleMsgBits_le hC hδ₂0 hδ₂1
    split_ifs <;> simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;> linarith
  constructor
  · intro i hi
    change (compLen r C₀ C₁ δ₂ R i : ℝ) ≤ compBudget χA θ (r : ℝ) δ₁ δ₂
    unfold compLen compBudget
    simp only [hi, ↓reduceIte]
    simpa [C₀, add_assoc] using hlen_bound C₀ hC₀_nn i
  · intro i hi
    have hne : ¬ i.val % 2 = 0 := by omega
    change (compLen r C₀ C₁ δ₂ R i : ℝ) ≤ compBudget χB θ (r : ℝ) δ₁ δ₂
    unfold compLen compBudget
    simp only [hne, ↓reduceIte]
    simpa [C₁, add_assoc] using hlen_bound C₁ hC₁_nn i

end CompProtocol

end Papers.arxiv_2208_11152
