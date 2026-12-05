module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04986.Segments
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WithBot

/-!
# Base Linear Order and Segment Partition on `A₀` (`arXiv:2207.04986`)

This module constructs the base segment partition (`X₀, L₀^0, …, L₀^{2k}, M₀, R₀^{2k}, …, R₀^0`),
the linear order `<_0`, the universal pins, and the uniform `segmentClosureBound` cardinality bound
on `S₀^{2k} ∪ N(S₀^{2k})` for a single degree-`≤ d` finite structure `A₀` (Section 3.3 of
`arXiv:2207.04986`).
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

universe u v w

/-- Base segment partition and linear order constructed on a single degree-`≤ d` structure `A₀`. -/
structure BaseOrderData {L : Language.{u, v}} [Finite L.Constants] [Finite (Σ l, L.Relations l)]
    (d k μ : ℕ) (A₀ : FinStruct.{u, v, w} L) (hA₀ : HasDegreeLe d A₀) where
  /-- Constructed linear order `<_0` on `A₀`. -/
  lo₀ : LinearOrder A₀.carrier
  /-- Segment index (`0` = `X₀`, `1 + j` = `L₀^j`, `2k + 2` = `M₀`, `4k + 3 - j` = `R₀^j`). -/
  segIdx₀ : A₀.carrier → ℕ
  segIdx₀_le : ∀ a, segIdx₀ a ≤ 4 * k + 3
  segIdx₀_lt_imp_lt : ∀ a b, segIdx₀ a < segIdx₀ b → lo₀.lt a b
  const_segIdx₀ : ∀ c : L.Constants, segIdx₀ (Structure.funMap c Fin.elim0) = 0
  adj_seg₀ : ∀ {r : ℕ}, r < 2 * k → ∀ {a x : A₀.carrier},
    (segIdx₀ a ≤ 1 + r ∨ 4 * k + 3 - r ≤ segIdx₀ a) →
    (gaifmanGraph L A₀.carrier).Adj a x →
    (segIdx₀ x ≤ 1 + (r + 1) ∨ 4 * k + 3 - (r + 1) ≤ segIdx₀ x)
  adj_rare₀ : ∀ {a x : A₀.carrier}, segIdx₀ a = 0 → (gaifmanGraph L A₀.carrier).Adj a x →
    segIdx₀ x ≤ 1
  rare_of_not_freq : ∀ a : A₀.carrier,
    neighTypeOf k A₀ hA₀ a ∉ freqTypes k (pinCount d k μ) (scatterDist k) hA₀ → segIdx₀ a = 0
  /-- Left universal pins in `L₀^j` (`0 ≤ j ≤ k`) realizing each frequent `k`-environment type. -/
  pinL₀ : Fin (k + 1) → (σ : EnvType L d k) →
    σ.toNeighType ∈ freqTypes k (pinCount d k μ) (scatterDist k) hA₀ → Fin μ → A₀.carrier
  /-- Right universal pins in `R₀^j` (`0 ≤ j ≤ k`) realizing each frequent `k`-environment type. -/
  pinR₀ : Fin (k + 1) → (σ : EnvType L d k) →
    σ.toNeighType ∈ freqTypes k (pinCount d k μ) (scatterDist k) hA₀ → Fin μ → A₀.carrier
  pinL₀_ball_segIdx : ∀ j σ hσ t x,
    x ∈ ball L (fun _ : Fin 1 => pinL₀ j σ hσ t) k → segIdx₀ x = 1 + j.val
  pinR₀_ball_segIdx : ∀ j σ hσ t x,
    x ∈ ball L (fun _ : Fin 1 => pinR₀ j σ hσ t) k → segIdx₀ x = 4 * k + 3 - j.val
  pinL₀_envType : ∀ j σ hσ t, envTypeOf k A₀ hA₀ lo₀ (pinL₀ j σ hσ t) = σ
  pinR₀_envType : ∀ j σ hσ t, envTypeOf k A₀ hA₀ lo₀ (pinR₀ j σ hσ t) = σ
  pinL₀_inj : ∀ j σ hσ, Function.Injective (pinL₀ j σ hσ)
  pinR₀_inj : ∀ j σ hσ, Function.Injective (pinR₀ j σ hσ)
  closure_ncard_le :
    ({a : A₀.carrier | segIdx₀ a ≠ 2 * k + 2} ∪
      {x : A₀.carrier | ∃ u, segIdx₀ u ≠ 2 * k + 2 ∧ (gaifmanGraph L A₀.carrier).Adj u x}).ncard ≤
      segmentClosureBound L d k μ

/-- Construct `BaseOrderData` on any degree-`≤ d` finite structure `A₀`. -/
theorem exists_baseOrderData {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d k μ : ℕ} (hμ : 1 ≤ μ)
    {A₀ : FinStruct.{u, v, w} L} (hA₀ : HasDegreeLe d A₀) :
    Nonempty (BaseOrderData d k μ A₀ hA₀) := by
  classical
  let m := pinCount d k μ
  let δ := scatterDist k
  let N := Nat.card (NeighType L d k)
  let T := freqThresholdBound L d k m δ
  let t₀ := minFreqThreshold k m δ hA₀
  let freq := freqTypes k m δ hA₀
  let B_rare₀ : Set A₀.carrier := {a | neighTypeOf k A₀ hA₀ a ∉ freq}
  have hBrare_eq :
      B_rare₀ = {a : A₀.carrier | neighTypeOf k A₀ hA₀ a ∉ freqTypesGe k A₀ hA₀ t₀} := by
    ext a
    simp only [B_rare₀, Set.mem_ofPred_eq, mem_freqTypes_iff, mem_freqTypesGe_iff, freq, t₀]
  have hBrare_card : B_rare₀.ncard = rareOccSum k A₀ hA₀ t₀ :=
    hBrare_eq ▸ rareSet_ncard_eq_rareOccSum k A₀ hA₀ t₀
  let _ : Fintype (NeighType L d k) := Fintype.ofFinite _
  let freqFin : Finset (NeighType L d k) := Finset.univ.filter (fun τ => τ ∈ freq)
  let nFreq := freqFin.card
  have hnFreq_le : nFreq ≤ N := by
    have h1 := Finset.card_le_univ freqFin
    rwa [← Nat.card_eq_fintype_card] at h1
  let eFreq : Fin nFreq ≃ freqFin := (Fintype.equivFinOfCardEq (Fintype.card_coe freqFin)).symm
  let C_occ : Fin nFreq → Set A₀.carrier := fun j =>
    {a : A₀.carrier | neighTypeOf k A₀ hA₀ a = (eFreq j).1}
  have hC_occ : ∀ j, scatterBound d N m δ (rareOccSum k A₀ hA₀ t₀) ≤ (C_occ j).ncard := by
    intro j
    have hmem : (eFreq j).1 ∈ freq := (Finset.mem_filter.1 (eFreq j).2).2
    have ht_le : t₀ ≤ occCount k A₀ hA₀ (eFreq j).1 := mem_freqTypes_iff.1 hmem
    have hspec := (isValidFreqThreshold_iff.1 (minFreqThreshold_spec k m δ hA₀)).2
    rw [occCount_eq] at ht_le
    exact hspec.trans ht_le
  obtain ⟨sc, hsc_mem, hsc_rare, hsc_pair⟩ :=
    exists_scattered hA₀ (le_of_eq hBrare_card) hnFreq_le C_occ hC_occ
  let PinIdx := Bool × Fin (k + 1) × {σ : EnvType L d k // σ.toNeighType ∈ freq} × Fin μ
  have henv_emb : ∀ τ : NeighType L d k, ∃ e : envsOf τ → Fin ((d + 1) ^ k).factorial,
      Function.Injective e := by
    intro τ
    let _ : Fintype (envsOf τ) := Fintype.ofFinite _
    let e0 := Fintype.equivFin (envsOf τ)
    have hle : Fintype.card (envsOf τ) ≤ ((d + 1) ^ k).factorial := by
      have hcard : Fintype.card (envsOf τ) = (envsOf τ).ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hcard ▸ envsOf_ncard_le τ
    exact ⟨fun x => Fin.castLE hle (e0 x), fun x y h => e0.injective (Fin.castLE_injective hle h)⟩
  choose envEmb henvEmb_inj using henv_emb
  let slotOf (side : Bool) (j : Fin (k + 1)) (σ : EnvType L d k) (_ : σ.toNeighType ∈ freq)
      (t : Fin μ) : Fin m :=
    let Mf := ((d + 1) ^ k).factorial
    let sVal := if side then 1 else 0
    let eVal := (envEmb σ.toNeighType ⟨σ, mem_envsOf_iff.2 rfl⟩).val
    ⟨(((sVal * μ + t.val) * (k + 1) + j.val) * Mf + eVal), by
      have ht : t.val < μ := t.isLt
      have hj : j.val < k + 1 := j.isLt
      have he : eVal < Mf := (envEmb σ.toNeighType ⟨σ, mem_envsOf_iff.2 rfl⟩).isLt
      have h1 : sVal * μ + t.val < 2 * μ := by cases side <;> simp [sVal] <;> omega
      have h2 : (sVal * μ + t.val) * (k + 1) + j.val < 2 * μ * (k + 1) := by
        have hstep : (sVal * μ + t.val + 1) * (k + 1) ≤ 2 * μ * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) h1
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
      have h3 : ((sVal * μ + t.val) * (k + 1) + j.val + 1) * Mf ≤ 2 * μ * (k + 1) * Mf :=
        Nat.mul_le_mul_right Mf h2
      rw [Nat.add_mul, Nat.one_mul] at h3
      dsimp only [m]
      rw [pinCount_eq]
      change _ < 2 * μ * (k + 1) * Mf
      omega⟩
  have hslot_inj : ∀ {side₁ side₂ j₁ j₂ σ₁ hσ₁ t₁ σ₂ hσ₂ t₂},
      σ₁.toNeighType = σ₂.toNeighType →
      slotOf side₁ j₁ σ₁ hσ₁ t₁ = slotOf side₂ j₂ σ₂ hσ₂ t₂ →
      side₁ = side₂ ∧ j₁ = j₂ ∧ σ₁ = σ₂ ∧ t₁ = t₂ := by
    have hdivmod : ∀ {a₁ a₂ b₁ b₂ c : ℕ}, 0 < c → b₁ < c → b₂ < c →
        a₁ * c + b₁ = a₂ * c + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ a₂ b₁ b₂ c hc hb₁ hb₂ heq
      have hmod := congrArg (· % c) heq
      rw [Nat.mul_comm a₁ c, Nat.mul_comm a₂ c, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmod
      have hdiv := congrArg (· / c) heq
      rw [Nat.mul_comm a₁ c, Nat.mul_comm a₂ c, Nat.mul_add_div hc, Nat.mul_add_div hc,
        Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂, Nat.add_zero, Nat.add_zero] at hdiv
      exact ⟨hdiv, hmod⟩
    intro side₁ side₂ j₁ j₂ σ₁ hσ₁ t₁ σ₂ hσ₂ t₂ hτ heqSlot
    let Mf := ((d + 1) ^ k).factorial
    have hval := congrArg Fin.val heqSlot
    dsimp only [slotOf] at hval
    obtain ⟨hdiv, hmod⟩ := hdivmod (Nat.factorial_pos _)
      (envEmb σ₁.toNeighType ⟨σ₁, mem_envsOf_iff.2 rfl⟩).isLt
      (envEmb σ₂.toNeighType ⟨σ₂, mem_envsOf_iff.2 rfl⟩).isLt hval
    have hσ_eq : σ₁ = σ₂ := by
      have hsub : (⟨σ₁, mem_envsOf_iff.2 hτ⟩ : envsOf σ₂.toNeighType) =
          ⟨σ₂, mem_envsOf_iff.2 rfl⟩ := by
        apply henvEmb_inj σ₂.toNeighType
        apply Fin.ext
        have hcast : ∀ {τ₁ τ₂ : NeighType L d k} (h : τ₁ = τ₂) (x : envsOf τ₁),
            (envEmb τ₁ x).val = (envEmb τ₂ ⟨x.1, h ▸ x.2⟩).val := by
          rintro τ _ rfl x; rfl
        rw [← hcast hτ ⟨σ₁, mem_envsOf_iff.2 rfl⟩]
        exact hmod
      exact congrArg Subtype.val hsub
    obtain ⟨hj_div, hj_mod⟩ := hdivmod (Nat.succ_pos k) j₁.isLt j₂.isLt hdiv
    obtain ⟨ht_div, ht_mod⟩ := hdivmod (by omega : 0 < μ) t₁.isLt t₂.isLt hj_div
    have hside_eq : side₁ = side₂ := by cases side₁ <;> cases side₂ <;> simp at ht_div ⊢
    exact ⟨hside_eq, Fin.ext hj_mod, hσ_eq, Fin.ext ht_mod⟩
  let pin : PinIdx → A₀.carrier := fun ⟨side, j, ⟨σ, hσ⟩, t⟩ =>
    sc (eFreq.symm ⟨σ.toNeighType, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩)
      (slotOf side j σ hσ t)
  have hpin_tp : ∀ idx : PinIdx, neighTypeOf k A₀ hA₀ (pin idx) = idx.2.2.1.1.toNeighType := by
    rintro ⟨side, j, ⟨σ, hσ⟩, t⟩
    have hmem := hsc_mem (eFreq.symm ⟨σ.toNeighType, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩⟩)
      (slotOf side j σ hσ t)
    simpa [C_occ, pin] using hmem
  have hpin_rare : ∀ idx : PinIdx, ∀ b ∈ B_rare₀,
      (δ : ℕ∞) < (gaifmanGraph L A₀.carrier).edist (pin idx) b := by
    rintro ⟨side, j, ⟨σ, hσ⟩, t⟩ b hb
    exact hsc_rare _ _ b hb
  have hpin_pair : ∀ idx₁ idx₂ : PinIdx, idx₁ ≠ idx₂ →
      (δ : ℕ∞) < (gaifmanGraph L A₀.carrier).edist (pin idx₁) (pin idx₂) := by
    rintro ⟨side₁, j₁, ⟨σ₁, hσ₁⟩, t₁⟩ ⟨side₂, j₂, ⟨σ₂, hσ₂⟩, t₂⟩ hne
    apply hsc_pair
    intro heqp
    have h1 := congrArg Prod.fst heqp
    have h2 := congrArg Prod.snd heqp
    dsimp only at h1 h2
    have hτ : σ₁.toNeighType = σ₂.toNeighType :=
      congrArg Subtype.val (eFreq.symm.injective h1)
    obtain ⟨hs, hj, hσ, ht⟩ := hslot_inj (hσ₁ := hσ₁) (hσ₂ := hσ₂) hτ h2
    subst hs hj hσ ht
    exact hne rfl
  let X₀ : Set A₀.carrier := ⋃ b ∈ B_rare₀, ball L (fun _ : Fin 1 => b) k
  let PL : ℕ → Set A₀.carrier := fun j =>
    {p | ∃ (hj : j < k + 1) (σ : {σ : EnvType L d k // σ.toNeighType ∈ freq}) (t : Fin μ),
      p = pin (false, ⟨j, hj⟩, σ, t)}
  let PR : ℕ → Set A₀.carrier := fun j =>
    {p | ∃ (hj : j < k + 1) (σ : {σ : EnvType L d k // σ.toNeighType ∈ freq}) (t : Fin μ),
      p = pin (true, ⟨j, hj⟩, σ, t)}
  let UL₀ : ℕ → Set A₀.carrier := fun j => ⋃ p ∈ PL j, ball L (fun _ : Fin 1 => p) k
  let UR₀ : ℕ → Set A₀.carrier := fun j => ⋃ p ∈ PR j, ball L (fun _ : Fin 1 => p) k
  have hX₀_dist : ∀ x ∈ X₀, ∃ b ∈ B_rare₀, (gaifmanGraph L A₀.carrier).edist b x ≤ k := by
    intro x hx
    obtain ⟨b, hb, hbx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨b, hb, mem_ball_const.1 hbx⟩
  have hUL₀_dist : ∀ j x, x ∈ UL₀ j → ∃ p ∈ PL j, (gaifmanGraph L A₀.carrier).edist p x ≤ k :=
    fun j x hx => by
      obtain ⟨p, hp, hpx⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨p, hp, mem_ball_const.1 hpx⟩
  have hUR₀_dist : ∀ j x, x ∈ UR₀ j → ∃ p ∈ PR j, (gaifmanGraph L A₀.carrier).edist p x ≤ k :=
    fun j x hx => by
      obtain ⟨p, hp, hpx⟩ := Set.mem_iUnion₂.1 hx
      exact ⟨p, hp, mem_ball_const.1 hpx⟩
  have hUL₀_disj_X₀ : ∀ j, Disjoint (UL₀ j) X₀ := by
    intro j
    rw [Set.disjoint_left]
    intro x hxU hxX
    obtain ⟨p, ⟨hj, σ, t, rfl⟩, hdp⟩ := hUL₀_dist j x hxU
    obtain ⟨b, hb, hdb⟩ := hX₀_dist x hxX
    have hfar := hpin_rare (false, ⟨j, hj⟩, σ, t) b hb
    have htri : (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j, hj⟩, σ, t)) b ≤
        ((k + k : ℕ) : ℕ∞) := by
      calc (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j, hj⟩, σ, t)) b
          ≤ (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j, hj⟩, σ, t)) x +
              (gaifmanGraph L A₀.carrier).edist x b := SimpleGraph.edist_triangle
        _ ≤ (k : ℕ∞) + (k : ℕ∞) := by
            rw [SimpleGraph.edist_comm (u := x) (v := b)]; exact add_le_add hdp hdb
        _ = ((k + k : ℕ) : ℕ∞) := by push_cast; rfl
    have hlt := lt_of_lt_of_le hfar htri
    rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
  have hUL₀_disj_prev : ∀ j, j < k + 1 →
      Disjoint (UL₀ (j + 1)) (leftSegData X₀ UL₀ j).2.2 := by
    intro j hj
    rw [Set.disjoint_left]
    intro x hxU hxP
    obtain ⟨p', ⟨hj', σ', t', rfl⟩, hdp'⟩ := hUL₀_dist (j + 1) x hxU
    rcases leftSeg_dist_bound B_rare₀ PL X₀ hX₀_dist UL₀ hUL₀_dist j x hxP with
        ⟨b, hb, hdb⟩ | ⟨j₀, hj₀, p, ⟨hj₀', σ, t, rfl⟩, hdp⟩
    · have hfar := hpin_rare (false, ⟨j + 1, hj'⟩, σ', t') b hb
      have htri : (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j + 1, hj'⟩, σ', t')) b ≤
          ((k + (k + 1 + j) : ℕ) : ℕ∞) := by
        calc (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j + 1, hj'⟩, σ', t')) b
            ≤ (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j + 1, hj'⟩, σ', t')) x +
                (gaifmanGraph L A₀.carrier).edist x b := SimpleGraph.edist_triangle
          _ ≤ (k : ℕ∞) + ((k + 1 + j : ℕ) : ℕ∞) := by
              rw [SimpleGraph.edist_comm (u := x) (v := b)]; exact add_le_add hdp' hdb
          _ = ((k + (k + 1 + j) : ℕ) : ℕ∞) := by push_cast; rfl
      have hlt := lt_of_lt_of_le hfar htri
      rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
    · have hne : (false, (⟨j + 1, hj'⟩ : Fin (k + 1)), σ', t') ≠
          (false, (⟨j₀, hj₀'⟩ : Fin (k + 1)), σ, t) := by
        intro heq; have := congrArg (fun z : PinIdx => z.2.1.val) heq; dsimp only at this; omega
      have hfar := hpin_pair _ _ hne
      have htri : (gaifmanGraph L A₀.carrier).edist
          (pin (false, ⟨j + 1, hj'⟩, σ', t')) (pin (false, ⟨j₀, hj₀'⟩, σ, t)) ≤
          ((k + (k + (j - j₀)) : ℕ) : ℕ∞) := by
        calc (gaifmanGraph L A₀.carrier).edist
              (pin (false, ⟨j + 1, hj'⟩, σ', t')) (pin (false, ⟨j₀, hj₀'⟩, σ, t))
            ≤ (gaifmanGraph L A₀.carrier).edist (pin (false, ⟨j + 1, hj'⟩, σ', t')) x +
                (gaifmanGraph L A₀.carrier).edist x (pin (false, ⟨j₀, hj₀'⟩, σ, t)) :=
                  SimpleGraph.edist_triangle
          _ ≤ (k : ℕ∞) + ((k + (j - j₀) : ℕ) : ℕ∞) := by
              rw [SimpleGraph.edist_comm (u := x)]; exact add_le_add hdp' hdp
          _ = ((k + (k + (j - j₀)) : ℕ) : ℕ∞) := by push_cast; rfl
      have hlt := lt_of_lt_of_le hfar htri
      rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
  have hUR₀_disj_prev : ∀ j, j < k + 1 →
      Disjoint (UR₀ (j + 1)) (rightSegData UR₀ j).2.2 := by
    intro j hj
    rw [Set.disjoint_left]
    intro x hxU hxP
    obtain ⟨p', ⟨hj', σ', t', rfl⟩, hdp'⟩ := hUR₀_dist (j + 1) x hxU
    obtain ⟨j₀, hj₀, p, ⟨hj₀', σ, t, rfl⟩, hdp⟩ :=
      rightSeg_dist_bound PR UR₀ hUR₀_dist j x hxP
    have hne : (true, (⟨j + 1, hj'⟩ : Fin (k + 1)), σ', t') ≠
        (true, (⟨j₀, hj₀'⟩ : Fin (k + 1)), σ, t) := by
      intro heq; have := congrArg (fun z : PinIdx => z.2.1.val) heq; dsimp only at this; omega
    have hfar := hpin_pair _ _ hne
    have htri : (gaifmanGraph L A₀.carrier).edist
        (pin (true, ⟨j + 1, hj'⟩, σ', t')) (pin (true, ⟨j₀, hj₀'⟩, σ, t)) ≤
        ((k + (k + (j - j₀)) : ℕ) : ℕ∞) := by
      calc (gaifmanGraph L A₀.carrier).edist
            (pin (true, ⟨j + 1, hj'⟩, σ', t')) (pin (true, ⟨j₀, hj₀'⟩, σ, t))
          ≤ (gaifmanGraph L A₀.carrier).edist (pin (true, ⟨j + 1, hj'⟩, σ', t')) x +
              (gaifmanGraph L A₀.carrier).edist x (pin (true, ⟨j₀, hj₀'⟩, σ, t)) :=
                SimpleGraph.edist_triangle
        _ ≤ (k : ℕ∞) + ((k + (j - j₀) : ℕ) : ℕ∞) := by
            rw [SimpleGraph.edist_comm (u := x)]; exact add_le_add hdp' hdp
        _ = ((k + (k + (j - j₀)) : ℕ) : ℕ∞) := by push_cast; rfl
    have hlt := lt_of_lt_of_le hfar htri
    rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
  have hLR_disj : Disjoint (leftSegData X₀ UL₀ (2 * k)).2.2 (rightSegData UR₀ (2 * k)).2.2 := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    obtain ⟨jR, hjR, pR, ⟨hjR', σR, tR, rfl⟩, hdpR⟩ :=
      rightSeg_dist_bound PR UR₀ hUR₀_dist (2 * k) x hxR
    rcases leftSeg_dist_bound B_rare₀ PL X₀ hX₀_dist UL₀ hUL₀_dist (2 * k) x hxL with
        ⟨b, hb, hdb⟩ | ⟨jL, hjL, pL, ⟨hjL', σL, tL, rfl⟩, hdpL⟩
    · have hfar := hpin_rare (true, ⟨jR, hjR'⟩, σR, tR) b hb
      have htri : (gaifmanGraph L A₀.carrier).edist (pin (true, ⟨jR, hjR'⟩, σR, tR)) b ≤
          (((k + (2 * k - jR)) + (k + 1 + 2 * k) : ℕ) : ℕ∞) := by
        calc (gaifmanGraph L A₀.carrier).edist (pin (true, ⟨jR, hjR'⟩, σR, tR)) b
            ≤ (gaifmanGraph L A₀.carrier).edist (pin (true, ⟨jR, hjR'⟩, σR, tR)) x +
                (gaifmanGraph L A₀.carrier).edist x b := SimpleGraph.edist_triangle
          _ ≤ ((k + (2 * k - jR) : ℕ) : ℕ∞) + ((k + 1 + 2 * k : ℕ) : ℕ∞) := by
              rw [SimpleGraph.edist_comm (u := x) (v := b)]; exact add_le_add hdpR hdb
          _ = (((k + (2 * k - jR)) + (k + 1 + 2 * k) : ℕ) : ℕ∞) := by push_cast; rfl
      have hlt := lt_of_lt_of_le hfar htri
      rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
    · have hne : (true, (⟨jR, hjR'⟩ : Fin (k + 1)), σR, tR) ≠
          (false, (⟨jL, hjL'⟩ : Fin (k + 1)), σL, tL) := by
        intro heq; exact Bool.noConfusion (congrArg Prod.fst heq)
      have hfar := hpin_pair _ _ hne
      have htri : (gaifmanGraph L A₀.carrier).edist
          (pin (true, ⟨jR, hjR'⟩, σR, tR)) (pin (false, ⟨jL, hjL'⟩, σL, tL)) ≤
          (((k + (2 * k - jR)) + (k + (2 * k - jL)) : ℕ) : ℕ∞) := by
        calc (gaifmanGraph L A₀.carrier).edist
              (pin (true, ⟨jR, hjR'⟩, σR, tR)) (pin (false, ⟨jL, hjL'⟩, σL, tL))
            ≤ (gaifmanGraph L A₀.carrier).edist (pin (true, ⟨jR, hjR'⟩, σR, tR)) x +
                (gaifmanGraph L A₀.carrier).edist x (pin (false, ⟨jL, hjL'⟩, σL, tL)) :=
                  SimpleGraph.edist_triangle
          _ ≤ ((k + (2 * k - jR) : ℕ) : ℕ∞) + ((k + (2 * k - jL) : ℕ) : ℕ∞) := by
              rw [SimpleGraph.edist_comm (u := x)]; exact add_le_add hdpR hdpL
          _ = (((k + (2 * k - jR)) + (k + (2 * k - jL)) : ℕ) : ℕ∞) := by push_cast; rfl
      have hlt := lt_of_lt_of_le hfar htri
      rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
  let segIdx₀ : A₀.carrier → ℕ := fun a =>
    if a ∈ X₀ then 0
    else if hL : a ∈ (leftSegData X₀ UL₀ (2 * k)).2.2 then
      1 + Nat.find (⟨2 * k, hL⟩ : ∃ j, a ∈ (leftSegData X₀ UL₀ j).2.2)
    else if hR : a ∈ (rightSegData UR₀ (2 * k)).2.2 then
      4 * k + 3 - Nat.find (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2)
    else 2 * k + 2
  have hsegIdx₀_le : ∀ a, segIdx₀ a ≤ 4 * k + 3 := by
    intro a
    by_cases hX : a ∈ X₀
    · simp [segIdx₀, hX]
    · by_cases hL : a ∈ (leftSegData X₀ UL₀ (2 * k)).2.2
      · have hle : Nat.find (⟨2 * k, hL⟩ : ∃ j, a ∈ (leftSegData X₀ UL₀ j).2.2) ≤ 2 * k :=
          Nat.find_min' _ hL
        simp only [segIdx₀, hX, hL, ↓reduceIte, ↓reduceDIte]
        omega
      · by_cases hR : a ∈ (rightSegData UR₀ (2 * k)).2.2
        · simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte]; omega
        · simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte]; omega
  have hsegIdx₀_zero_iff : ∀ a, segIdx₀ a = 0 ↔ a ∈ X₀ := by
    intro a
    by_cases hX : a ∈ X₀
    · simp [segIdx₀, hX]
    · by_cases hL : a ∈ (leftSegData X₀ UL₀ (2 * k)).2.2
      · simp [segIdx₀, hX, hL]
      · by_cases hR : a ∈ (rightSegData UR₀ (2 * k)).2.2
        · have hle : Nat.find (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2) ≤ 2 * k :=
            Nat.find_min' _ hR
          simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte, iff_false]
          omega
        · simp [segIdx₀, hX, hL, hR]
  have hsegIdx₀_le_iff : ∀ {r : ℕ}, r ≤ 2 * k → ∀ a,
      segIdx₀ a ≤ 1 + r ↔ a ∈ (leftSegData X₀ UL₀ r).2.2 := by
    intro r hr a
    by_cases hX : a ∈ X₀
    · simp [segIdx₀, hX, leftSeg_X_subset X₀ UL₀ r hX]
    · by_cases hL : a ∈ (leftSegData X₀ UL₀ (2 * k)).2.2
      · simp only [segIdx₀, hX, hL, ↓reduceIte, ↓reduceDIte]
        constructor
        · intro hle
          have hj : Nat.find (⟨2 * k, hL⟩ : ∃ j, a ∈ (leftSegData X₀ UL₀ j).2.2) ≤ r := by omega
          exact leftSeg_prefix_mono X₀ UL₀ hj
            (Nat.find_spec (⟨2 * k, hL⟩ : ∃ j, a ∈ (leftSegData X₀ UL₀ j).2.2))
        · intro har
          have hj : Nat.find (⟨2 * k, hL⟩ : ∃ j, a ∈ (leftSegData X₀ UL₀ j).2.2) ≤ r :=
            Nat.find_min' _ har
          omega
      · constructor
        · intro hle
          by_cases hR : a ∈ (rightSegData UR₀ (2 * k)).2.2
          · have hfind : Nat.find (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2) ≤ 2 * k :=
              Nat.find_min' _ hR
            simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte] at hle
            omega
          · simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte] at hle
            omega
        · intro har
          exact absurd (leftSeg_prefix_mono X₀ UL₀ hr har) hL
  have hsegIdx₀_ge_iff : ∀ {r : ℕ}, r ≤ 2 * k → ∀ a,
      4 * k + 3 - r ≤ segIdx₀ a ↔ a ∈ (rightSegData UR₀ r).2.2 := by
    intro r hr a
    by_cases hX : a ∈ X₀
    · have hnotR : a ∉ (rightSegData UR₀ r).2.2 := fun hR =>
        Set.disjoint_left.1 hLR_disj (leftSeg_X_subset X₀ UL₀ (2 * k) hX)
          (rightSeg_prefix_mono UR₀ hr hR)
      simp only [segIdx₀, hX, ↓reduceIte, hnotR, iff_false]
      omega
    · by_cases hL : a ∈ (leftSegData X₀ UL₀ (2 * k)).2.2
      · have hnotR : a ∉ (rightSegData UR₀ r).2.2 := fun hR =>
          Set.disjoint_left.1 hLR_disj hL (rightSeg_prefix_mono UR₀ hr hR)
        have hfind : Nat.find (⟨2 * k, hL⟩ : ∃ j, a ∈ (leftSegData X₀ UL₀ j).2.2) ≤ 2 * k :=
          Nat.find_min' _ hL
        simp only [segIdx₀, hX, hL, ↓reduceIte, ↓reduceDIte, hnotR, iff_false]
        omega
      · by_cases hR : a ∈ (rightSegData UR₀ (2 * k)).2.2
        · have hfind : Nat.find (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2) ≤ 2 * k :=
            Nat.find_min' _ hR
          simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte]
          constructor
          · intro hge
            have hj : Nat.find (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2) ≤ r := by omega
            exact rightSeg_prefix_mono UR₀ hj
              (Nat.find_spec (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2))
          · intro har
            have hj : Nat.find (⟨2 * k, hR⟩ : ∃ j, a ∈ (rightSegData UR₀ j).2.2) ≤ r :=
              Nat.find_min' _ har
            omega
        · have hnotR : a ∉ (rightSegData UR₀ r).2.2 := fun h => hR (rightSeg_prefix_mono UR₀ hr h)
          simp only [segIdx₀, hX, hL, hR, ↓reduceIte, ↓reduceDIte, hnotR, iff_false]
          omega
  have hsegIdx₀_ne_mid_iff : ∀ a, segIdx₀ a ≠ 2 * k + 2 ↔
      a ∈ (leftSegData X₀ UL₀ (2 * k)).2.2 ∪ (rightSegData UR₀ (2 * k)).2.2 := by
    intro a
    rw [Set.mem_union, ← hsegIdx₀_le_iff le_rfl, ← hsegIdx₀_ge_iff le_rfl]
    have := hsegIdx₀_le a
    omega
  have hpinL_segIdx : ∀ j σ hσ t {x : A₀.carrier},
      x ∈ ball L (fun _ : Fin 1 => pin (false, j, ⟨σ, hσ⟩, t)) k →
      segIdx₀ x = 1 + j.val := by
    intro j σ hσ t x hx
    have hxU : x ∈ UL₀ j.val :=
      Set.mem_iUnion₂.2 ⟨pin (false, j, ⟨σ, hσ⟩, t), ⟨j.isLt, ⟨σ, hσ⟩, t, rfl⟩, hx⟩
    have hx_notX : x ∉ X₀ := Set.disjoint_left.1 (hUL₀_disj_X₀ j.val) hxU
    have hx_in : x ∈ (leftSegData X₀ UL₀ j.val).2.2 := leftSeg_UL_subset X₀ UL₀ j.val hxU
    have hle : segIdx₀ x ≤ 1 + j.val := (hsegIdx₀_le_iff (by omega) x).2 hx_in
    have hge : 1 + j.val ≤ segIdx₀ x := by
      cases hj : j.val with
      | zero =>
        have hne0 : segIdx₀ x ≠ 0 := fun h => hx_notX ((hsegIdx₀_zero_iff x).1 h)
        omega
      | succ j' =>
        by_contra hlt
        push Not at hlt
        have hprev : x ∈ (leftSegData X₀ UL₀ j').2.2 :=
          (hsegIdx₀_le_iff (by omega) x).1 (by omega)
        exact Set.disjoint_left.1 (hUL₀_disj_prev j' (by omega)) (hj ▸ hxU) hprev
    omega
  have hpinR_segIdx : ∀ j σ hσ t {x : A₀.carrier},
      x ∈ ball L (fun _ : Fin 1 => pin (true, j, ⟨σ, hσ⟩, t)) k →
      segIdx₀ x = 4 * k + 3 - j.val := by
    intro j σ hσ t x hx
    have hxU : x ∈ UR₀ j.val :=
      Set.mem_iUnion₂.2 ⟨pin (true, j, ⟨σ, hσ⟩, t), ⟨j.isLt, ⟨σ, hσ⟩, t, rfl⟩, hx⟩
    have hx_in : x ∈ (rightSegData UR₀ j.val).2.2 := rightSeg_UR_subset UR₀ j.val hxU
    have hge : 4 * k + 3 - j.val ≤ segIdx₀ x := (hsegIdx₀_ge_iff (by omega) x).2 hx_in
    have hle : segIdx₀ x ≤ 4 * k + 3 - j.val := by
      cases hj : j.val with
      | zero => exact hsegIdx₀_le x
      | succ j' =>
        by_contra hgt
        push Not at hgt
        have hprev : x ∈ (rightSegData UR₀ j').2.2 :=
          (hsegIdx₀_ge_iff (by omega) x).1 (by omega)
        exact Set.disjoint_left.1 (hUR₀_disj_prev j' (by omega)) (hj ▸ hxU) hprev
    omega
  have hpin_segIdx_eq : ∀ (idx : PinIdx) {x y : A₀.carrier},
      x ∈ ball L (fun _ : Fin 1 => pin idx) k →
      y ∈ ball L (fun _ : Fin 1 => pin idx) k → segIdx₀ x = segIdx₀ y := by
    rintro ⟨side, j, ⟨σ, hσ⟩, t⟩ x y hx hy
    cases side
    · rw [hpinL_segIdx j σ hσ t hx, hpinL_segIdx j σ hσ t hy]
    · rw [hpinR_segIdx j σ hσ t hx, hpinR_segIdx j σ hσ t hy]
  -- Lexicographic linear order lo₀ on A₀.
  have hball_pin_disj : ∀ {idx₁ idx₂ : PinIdx} {x : A₀.carrier},
      x ∈ ball L (fun _ : Fin 1 => pin idx₁) k →
      x ∈ ball L (fun _ : Fin 1 => pin idx₂) k → idx₁ = idx₂ := by
    intro idx₁ idx₂ x hx₁ hx₂
    by_contra hne
    have hfar := hpin_pair idx₁ idx₂ hne
    have h1 := mem_ball_const.1 hx₁
    have h2 := mem_ball_const.1 hx₂
    have htri : (gaifmanGraph L A₀.carrier).edist (pin idx₁) (pin idx₂) ≤ ((k + k : ℕ) : ℕ∞) := by
      calc (gaifmanGraph L A₀.carrier).edist (pin idx₁) (pin idx₂)
          ≤ (gaifmanGraph L A₀.carrier).edist (pin idx₁) x +
              (gaifmanGraph L A₀.carrier).edist x (pin idx₂) := SimpleGraph.edist_triangle
        _ ≤ (k : ℕ∞) + (k : ℕ∞) := by
            rw [SimpleGraph.edist_comm (u := x)]; exact add_le_add h1 h2
        _ = ((k + k : ℕ) : ℕ∞) := by push_cast; rfl
    have hlt := lt_of_lt_of_le hfar htri
    rw [Nat.cast_lt] at hlt; simp only [δ, scatterDist_eq] at hlt; omega
  have hloPin_ex : ∀ idx : PinIdx,
      ∃ loB : LinearOrder (ball L (fun _ : Fin 1 => pin idx) k),
        ∀ lo : LinearOrder A₀.carrier,
          (∀ x (hx : x ∈ ball L (fun _ : Fin 1 => pin idx) k)
             y (hy : y ∈ ball L (fun _ : Fin 1 => pin idx) k),
            lo.lt x y ↔ loB.lt ⟨x, hx⟩ ⟨y, hy⟩) →
          envTypeOf k A₀ hA₀ lo (pin idx) = idx.2.2.1.1 := fun idx =>
    exists_ball_linearOrder_of_mem_envsOf k hA₀ (pin idx) (hpin_tp idx).symm
  choose loPin hloPin using hloPin_ex
  let rankPin : ∀ idx : PinIdx, ball L (fun _ : Fin 1 => pin idx) k → ℕ := fun idx x =>
    let _ := loPin idx
    let _ : Fintype (ball L (fun _ : Fin 1 => pin idx) k) := Fintype.ofFinite _
    ((Fintype.orderIsoFinOfCardEq (ball L (fun _ : Fin 1 => pin idx) k) rfl).symm x).val
  have hrankPin_lt : ∀ idx (x y : ball L (fun _ : Fin 1 => pin idx) k),
      rankPin idx x < rankPin idx y ↔ (loPin idx).lt x y := by
    intro idx x y
    let _ := loPin idx
    let _ : Fintype (ball L (fun _ : Fin 1 => pin idx) k) := Fintype.ofFinite _
    let iso := (Fintype.orderIsoFinOfCardEq (ball L (fun _ : Fin 1 => pin idx) k) rfl).symm
    change (iso x).val < (iso y).val ↔ x < y
    exact iso.lt_iff_lt
  let loBase₀ : LinearOrder A₀.carrier := (exists_linearOrder_of_finite A₀.carrier).some
  let _ : Finite PinIdx := inferInstance
  let loPinIdx : LinearOrder PinIdx := (exists_linearOrder_of_finite PinIdx).some
  let instLex₀ : LinearOrder (ℕ ×ₗ (WithBot PinIdx ×ₗ (ℕ ×ₗ A₀.carrier))) :=
    let _ : LinearOrder A₀.carrier := loBase₀
    let _ : LinearOrder PinIdx := loPinIdx
    inferInstance
  let key₀ : A₀.carrier → ℕ ×ₗ (WithBot PinIdx ×ₗ (ℕ ×ₗ A₀.carrier)) := fun a =>
    if h : ∃ idx : PinIdx, a ∈ ball L (fun _ : Fin 1 => pin idx) k then
      let idx := Classical.choose h
      toLex (segIdx₀ a, toLex ((idx : WithBot PinIdx),
        toLex (rankPin idx ⟨a, Classical.choose_spec h⟩, a)))
    else
      toLex (segIdx₀ a, toLex ((⊥ : WithBot PinIdx), toLex (0, a)))
  have hkey₀_inj : Function.Injective key₀ := by
    intro a b hab
    have hlast : ∀ x, (ofLex (ofLex (ofLex (key₀ x)).2).2).2 = x := fun x => by
      by_cases h : ∃ idx : PinIdx, x ∈ ball L (fun _ : Fin 1 => pin idx) k <;> simp [key₀, h]
    rw [← hlast a, ← hlast b, hab]
  let lo₀ : LinearOrder A₀.carrier := @LinearOrder.lift' _ _ instLex₀ key₀ hkey₀_inj
  have hlo₀_lt_iff : ∀ a b, lo₀.lt a b ↔ instLex₀.lt (key₀ a) (key₀ b) := fun _ _ => Iff.rfl
  have hsegIdx₀_lt_imp : ∀ a b, segIdx₀ a < segIdx₀ b → lo₀.lt a b := by
    intro a b hlt
    rw [hlo₀_lt_iff]
    let _ : LinearOrder A₀.carrier := loBase₀
    let _ : LinearOrder PinIdx := loPinIdx
    have hfst : ∀ x, (ofLex (key₀ x)).1 = segIdx₀ x := fun x => by
      by_cases h : ∃ idx : PinIdx, x ∈ ball L (fun _ : Fin 1 => pin idx) k <;> simp [key₀, h]
    exact Prod.Lex.lt_iff.2 (.inl (by rw [hfst a, hfst b]; exact hlt))
  have hpin_env₀ : ∀ idx : PinIdx, envTypeOf k A₀ hA₀ lo₀ (pin idx) = idx.2.2.1.1 := by
    intro idx
    refine hloPin idx lo₀ fun x hx y hy => ?_
    let _ : LinearOrder A₀.carrier := loBase₀
    let _ : LinearOrder PinIdx := loPinIdx
    have hkey_eq : ∀ z (hz : z ∈ ball L (fun _ : Fin 1 => pin idx) k),
        key₀ z = toLex (segIdx₀ z, toLex ((idx : WithBot PinIdx),
          toLex (rankPin idx ⟨z, hz⟩, z))) := by
      intro z hz
      have hex : ∃ i : PinIdx, z ∈ ball L (fun _ : Fin 1 => pin i) k := ⟨idx, hz⟩
      have hch : Classical.choose hex = idx := hball_pin_disj (Classical.choose_spec hex) hz
      simp only [key₀, hex, ↓reduceDIte]
      have haux : ∀ (i : PinIdx) (hi : z ∈ ball L (fun _ : Fin 1 => pin i) k), i = idx →
          toLex (segIdx₀ z, toLex ((i : WithBot PinIdx), toLex (rankPin i ⟨z, hi⟩, z))) =
          toLex (segIdx₀ z, toLex ((idx : WithBot PinIdx), toLex (rankPin idx ⟨z, hz⟩, z))) := by
        rintro _ hi rfl; rfl
      exact haux (Classical.choose hex) (Classical.choose_spec hex) hch
    rw [hlo₀_lt_iff, hkey_eq x hx, hkey_eq y hy, hpin_segIdx_eq idx hx hy]
    change toLex (segIdx₀ y, toLex ((idx : WithBot PinIdx), toLex (rankPin idx ⟨x, hx⟩, x))) <
        toLex (segIdx₀ y, toLex ((idx : WithBot PinIdx), toLex (rankPin idx ⟨y, hy⟩, y))) ↔
      (loPin idx).lt ⟨x, hx⟩ ⟨y, hy⟩
    rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
    simp only [ofLex_toLex, lt_self_iff_false, false_or, true_and]
    constructor
    · rintro (h | ⟨heq, hlt⟩)
      · exact (hrankPin_lt idx ⟨x, hx⟩ ⟨y, hy⟩).1 h
      · have hxy : (⟨x, hx⟩ : ball L (fun _ : Fin 1 => pin idx) k) = ⟨y, hy⟩ := by
          let _ := loPin idx
          rcases lt_trichotomy (⟨x, hx⟩ : ball L (fun _ : Fin 1 => pin idx) k) ⟨y, hy⟩ with
              h1 | h2 | h3
          · exact absurd heq (ne_of_lt ((hrankPin_lt idx _ _).2 h1))
          · exact h2
          · exact absurd heq (ne_of_gt ((hrankPin_lt idx _ _).2 h3))
        exact absurd (congrArg Subtype.val hxy) (ne_of_lt hlt)
    · intro h
      exact .inl ((hrankPin_lt idx ⟨x, hx⟩ ⟨y, hy⟩).2 h)
  -- Closure cardinality bound.
  let S₀_all : Set A₀.carrier := {a | segIdx₀ a ≠ 2 * k + 2}
  let S_cl : Set A₀.carrier := S₀_all ∪ {x | ∃ u ∈ S₀_all, (gaifmanGraph L A₀.carrier).Adj u x}
  let Seeds : Set A₀.carrier := B_rare₀ ∪ Set.range (fun p : Fin nFreq × Fin m => sc p.1 p.2)
  have hSeeds_le : Seeds.ncard ≤ N * (T + m) := by
    have h1 : Seeds.ncard ≤ B_rare₀.ncard +
        (Set.range (fun p : Fin nFreq × Fin m => sc p.1 p.2)).ncard := Set.ncard_union_le _ _
    have hBr : B_rare₀.ncard ≤ N * T := by
      rw [hBrare_card, rareOccSum_eq_sum k A₀ hA₀ t₀]
      calc ∑ τ ∈ Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A₀ hA₀ t₀), occCount k A₀ hA₀ τ
          ≤ ∑ _τ ∈ Finset.univ.filter (fun τ => τ ∉ freqTypesGe k A₀ hA₀ t₀), T := by
            refine Finset.sum_le_sum fun τ hτ => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_freqTypesGe_iff,
              not_le] at hτ
            exact le_trans (le_of_lt hτ)
              (isValidFreqThreshold_iff.1 (minFreqThreshold_spec k m δ hA₀)).1
        _ ≤ Finset.univ.card * T := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right T (Finset.card_le_univ _)
        _ = N * T := by dsimp only [N]; rw [Finset.card_univ, Nat.card_eq_fintype_card]
    have hSc : (Set.range (fun p : Fin nFreq × Fin m => sc p.1 p.2)).ncard ≤ N * m := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le (Set.toFinite Set.univ)).trans ?_
      rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]
      exact Nat.mul_le_mul_right m hnFreq_le
    rw [Nat.mul_add]
    omega
  have hScl_sub : S_cl ⊆ ⋃ s ∈ Seeds, ball L (fun _ : Fin 1 => s) (3 * k + 2) := by
    have hS0_dist : ∀ u ∈ S₀_all, ∃ s ∈ Seeds,
        (gaifmanGraph L A₀.carrier).edist s u ≤ ((3 * k + 1 : ℕ) : ℕ∞) := by
      intro u hu
      rcases (hsegIdx₀_ne_mid_iff u).1 hu with huL | huR
      · rcases leftSeg_dist_bound B_rare₀ PL X₀ hX₀_dist UL₀ hUL₀_dist (2 * k) u huL with
            ⟨b, hb, hdb⟩ | ⟨j₀, hj₀, p, ⟨hj₀', σ, t, rfl⟩, hdp⟩
        · exact ⟨b, .inl hb, hdb.trans (by exact_mod_cast (by omega : k + 1 + 2 * k ≤ 3 * k + 1))⟩
        · exact ⟨pin (false, ⟨j₀, hj₀'⟩, σ, t), .inr ⟨(_, _), rfl⟩,
            hdp.trans (by exact_mod_cast (by omega : k + (2 * k - j₀) ≤ 3 * k + 1))⟩
      · obtain ⟨j₀, hj₀, p, ⟨hj₀', σ, t, rfl⟩, hdp⟩ :=
          rightSeg_dist_bound PR UR₀ hUR₀_dist (2 * k) u huR
        exact ⟨pin (true, ⟨j₀, hj₀'⟩, σ, t), .inr ⟨(_, _), rfl⟩,
          hdp.trans (by exact_mod_cast (by omega : k + (2 * k - j₀) ≤ 3 * k + 1))⟩
    intro x hx
    rcases hx with hx0 | ⟨u, hu, hadj⟩
    · obtain ⟨s, hs, hds⟩ := hS0_dist x hx0
      exact Set.mem_iUnion₂.2 ⟨s, hs, mem_ball_const.2
        (hds.trans (by exact_mod_cast (by omega : 3 * k + 1 ≤ 3 * k + 2)))⟩
    · obtain ⟨s, hs, hds⟩ := hS0_dist u hu
      have h1 : (gaifmanGraph L A₀.carrier).edist u x ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl hadj)
      refine Set.mem_iUnion₂.2 ⟨s, hs, mem_ball_const.2 ?_⟩
      calc (gaifmanGraph L A₀.carrier).edist s x
          ≤ (gaifmanGraph L A₀.carrier).edist s u + (gaifmanGraph L A₀.carrier).edist u x :=
            SimpleGraph.edist_triangle
        _ ≤ ((3 * k + 1 : ℕ) : ℕ∞) + 1 := add_le_add hds h1
        _ = ((3 * k + 2 : ℕ) : ℕ∞) := by push_cast; rfl
  have hScl_card : S_cl.ncard ≤ segmentClosureBound L d k μ := by
    rw [segmentClosureBound_eq]
    calc S_cl.ncard ≤ (⋃ s ∈ Seeds, ball L (fun _ : Fin 1 => s) (3 * k + 2)).ncard :=
          Set.ncard_le_ncard hScl_sub
      _ ≤ Seeds.ncard * (d + 1) ^ (3 * k + 2) := biUnion_ball_ncard_le hA₀ Seeds (3 * k + 2)
      _ ≤ N * (T + m) * (d + 1) ^ (3 * k + 2) := Nat.mul_le_mul_right _ hSeeds_le
  refine ⟨{
    lo₀ := lo₀
    segIdx₀ := segIdx₀
    segIdx₀_le := hsegIdx₀_le
    segIdx₀_lt_imp_lt := hsegIdx₀_lt_imp
    const_segIdx₀ := fun c => by
      rw [hsegIdx₀_zero_iff]
      have hc_rare : Structure.funMap c Fin.elim0 ∈ B_rare₀ :=
        not_mem_freqTypes_of_const_in_ball (pow_le_pinCount hμ) hA₀ c (mem_ball_self _ k 0)
      exact Set.mem_iUnion₂.2 ⟨Structure.funMap c Fin.elim0, hc_rare, mem_ball_self _ k 0⟩
    adj_seg₀ := fun {r} hr {a x} ha hadj => by
      rcases ha with haL | haR
      · left
        rw [hsegIdx₀_le_iff (by omega)] at haL ⊢
        exact leftSeg_adj_mem_succ X₀ UL₀ r haL hadj
      · right
        rw [hsegIdx₀_ge_iff (by omega)] at haR ⊢
        exact rightSeg_adj_mem_succ UR₀ r haR hadj
    adj_rare₀ := fun {a x} ha hadj => by
      rw [hsegIdx₀_zero_iff] at ha
      rw [hsegIdx₀_le_iff (Nat.zero_le _)]
      exact leftSeg_adj_mem_zero X₀ UL₀ ha hadj
    rare_of_not_freq := fun a hnr =>
      (hsegIdx₀_zero_iff a).2 (Set.mem_iUnion₂.2 ⟨a, hnr, mem_ball_self _ k 0⟩)
    pinL₀ := fun j σ hσ t => pin (false, j, ⟨σ, hσ⟩, t)
    pinR₀ := fun j σ hσ t => pin (true, j, ⟨σ, hσ⟩, t)
    pinL₀_ball_segIdx := fun j σ hσ t x hx => hpinL_segIdx j σ hσ t hx
    pinR₀_ball_segIdx := fun j σ hσ t x hx => hpinR_segIdx j σ hσ t hx
    pinL₀_envType := fun j σ hσ t => hpin_env₀ (false, j, ⟨σ, hσ⟩, t)
    pinR₀_envType := fun j σ hσ t => hpin_env₀ (true, j, ⟨σ, hσ⟩, t)
    pinL₀_inj := fun j σ hσ t₁ t₂ h => by
      dsimp only at h
      by_contra hne
      have hfar := hpin_pair (false, j, ⟨σ, hσ⟩, t₁) (false, j, ⟨σ, hσ⟩, t₂)
        (fun heq => hne (by cases heq; rfl))
      rw [h, SimpleGraph.edist_self] at hfar
      exact not_lt_of_ge zero_le hfar
    pinR₀_inj := fun j σ hσ t₁ t₂ h => by
      dsimp only at h
      by_contra hne
      have hfar := hpin_pair (true, j, ⟨σ, hσ⟩, t₁) (true, j, ⟨σ, hσ⟩, t₂)
        (fun heq => hne (by cases heq; rfl))
      rw [h, SimpleGraph.edist_self] at hfar
      exact not_lt_of_ge zero_le hfar
    closure_ncard_le := hScl_card
  }⟩

end Papers.arxiv_2207_04986
