module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09334.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction from Blocked Lopsided Set Disjointness to Small-Universe $3\mathrm{SUM}$-Indexing

This module formalizes Section 3 (`LSD.tex:1-28`) of Eldon Chung and Kasper Green Larsen, *Stronger
3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`), proving Theorem 3 (,
`intro.tex:58-61`) strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) for both cyclic groups `ZMod m` with `m = Ω(n ^ (1 + δ))` (subsuming
`m = Θ(n ^ (1 + δ))`) and XOR groups `Fin L → ZMod 2` with `2 ^ L = Ω(n ^ (1 + δ))` (subsuming
`L = (1 + δ) * log₂ n + O(1)`):
1. **Grouped Blocked-LSD batch reduction (`LSD.tex:16-26`)**: partitions `N = Q * ℓ` blocks of
   size `B` into `Q` groups of `ℓ` consecutive blocks, encoding Bob's set `Y` into `A₁`
   (`|A₁| ≤ Q * ℓ * B ≤ n`) and all single-zero-digit `ℓ`-vectors into `A₂`
   (`|A₂| ≤ ℓ * B ^ (ℓ - 1) ≤ n`) in base `2 * B + 1` (cyclic) and blockwise binary (XOR), so
   Alice's `Q` group queries determine `blockedDisjoint (Q * ℓ) B x Y`.
2. **Parallel batch simulation and asymmetric rectangle trade-off (`LSD.tex:10-15, 27-28`)**:
   composes `exists_protocol_of_solves_withinProbes` with `blocked_lsd_sqrt_lower_bound` on
   `B = 2 ^ (4 * b₀) ≈ w ^ 4` (`√B ≥ w ^ 2`) and maximal `ℓ = Θ(δ * log₂ n / log₂ w)` to deduce
   `T = Ω(log₂ n / log₂(S * w / n))`.

## Main results

* `Papers.arxiv_2203_09334.exists_blocked_lsd_protocol_of_zmod_threeSum`: batch communication
  protocol for `blockedDisjoint (Q * ℓ) B` from a `ZMod m` $3\mathrm{SUM}$-Indexing scheme.
* `Papers.arxiv_2203_09334.exists_blocked_lsd_protocol_of_xor_threeSum`: batch communication
  protocol for `blockedDisjoint (Q * ℓ) B` from a `Fin L → ZMod 2` $3\mathrm{SUM}$-Indexing scheme.
* `Papers.arxiv_2203_09334.smallUniverse_threeSum_zmod_lower_bound`: Theorem 3
  (, cyclic group `ZMod m`).
* `Papers.arxiv_2203_09334.smallUniverse_threeSum_xor_lower_bound`: Theorem 3
  (, XOR group `Fin L → ZMod 2`).
* `Papers.arxiv_2203_09334.exists_smallUniverse_threeSum_zmod_witness`,
  `Papers.arxiv_2203_09334.exists_smallUniverse_threeSum_xor_witness`: non-degenerate
  intended-domain joint-hypothesis witnesses at `δ = 1 / 2`.
-/

public section

namespace Papers.arxiv_2203_09334

open PaperLib PaperLib.CellProbe PaperLib.CommunicationComplexity Cslib.Communication

/-! ### 1. Grouped Base-`(2B + 1)` and Blockwise-XOR Reductions (`LSD.tex:16-26`) -/

section GroupedReduction

private def packDigits (R : ℕ) : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, u => u 0 + R * packDigits R (Fin.tail u)

private lemma packDigits_add (R : ℕ) :
    ∀ {m : ℕ} (u v : Fin m → ℕ),
      packDigits R (fun i ↦ u i + v i) = packDigits R u + packDigits R v
  | 0, _, _ => by simp [packDigits]
  | _ + 1, u, v => by
    simp only [packDigits]
    change u 0 + v 0 + R * packDigits R (fun i ↦ u i.succ + v i.succ) =
      (u 0 + R * packDigits R (fun i ↦ u i.succ)) +
        (v 0 + R * packDigits R (fun i ↦ v i.succ))
    rw [packDigits_add R (fun i ↦ u i.succ) (fun i ↦ v i.succ)]
    ring

private lemma packDigits_lt {R : ℕ} (hR : 1 ≤ R) :
    ∀ {m : ℕ} {u : Fin m → ℕ}, (∀ i : Fin m, u i < R) → packDigits R u < R ^ m
  | 0, _, _ => by simp [packDigits]
  | m + 1, u, hu => by
    have h0 : u 0 < R := hu 0
    have htail : packDigits R (Fin.tail u) < R ^ m :=
      packDigits_lt hR fun i ↦ hu i.succ
    have hle := Nat.succ_le_of_lt htail
    calc
      u 0 + R * packDigits R (Fin.tail u)
        < R + R * packDigits R (Fin.tail u) := Nat.add_lt_add_right h0 _
      _ = R * (packDigits R (Fin.tail u) + 1) := by ring
      _ ≤ R * R ^ m := Nat.mul_le_mul_left R hle
      _ = R ^ (m + 1) := by rw [pow_succ']

private lemma eq_and_eq_of_add_mul_eq {a₁ a₂ q₁ q₂ M : ℕ}
    (ha₁ : a₁ < M) (ha₂ : a₂ < M) (h : a₁ + M * q₁ = a₂ + M * q₂) :
    a₁ = a₂ ∧ q₁ = q₂ := by
  have hM : 0 < M := by omega
  have hmod := congrArg (· % M) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  subst hmod
  exact ⟨rfl, Nat.mul_left_cancel hM (Nat.add_left_cancel h)⟩

private lemma eq_of_packDigits_eq {R : ℕ} :
    ∀ {m : ℕ} {u v : Fin m → ℕ},
      (∀ i : Fin m, u i < R) → (∀ i : Fin m, v i < R) →
      packDigits R u = packDigits R v → u = v
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | _ + 1, u, v, hu, hv, h => by
    obtain ⟨h0, htail⟩ := eq_and_eq_of_add_mul_eq (hu 0) (hv 0) h
    have htail_eq := eq_of_packDigits_eq (fun i ↦ hu i.succ) (fun i ↦ hv i.succ) htail
    funext i
    refine Fin.cases h0 (fun j ↦ ?_) i
    exact congrFun htail_eq j

private abbrev LsdWildcard (B ℓ : ℕ) : Type :=
  Σ j₀ : Fin ℓ, ({j : Fin ℓ // j ≠ j₀} → Fin B)

private lemma card_lsdWildcard (B ℓ : ℕ) :
    Fintype.card (LsdWildcard B ℓ) = ℓ * B ^ (ℓ - 1) := by
  simp

private def lsdElemDigits {B ℓ : ℕ} (j₁ : Fin ℓ) (b : Fin B) : Fin ℓ → ℕ :=
  fun j ↦ if j = j₁ then b.1 + 1 else 0

private def lsdWildcardDigits {B ℓ : ℕ} (w : LsdWildcard B ℓ) : Fin ℓ → ℕ :=
  fun j ↦ if hj : j = w.1 then 0 else (w.2 ⟨j, hj⟩).1 + 1

private def lsdQueryDigits {Q B ℓ : ℕ} (x : BlockedAlice (Q * ℓ) B) (i : Fin Q) : Fin ℓ → ℕ :=
  fun j ↦ (x (finProdFinEquiv (i, j))).1 + 1

private lemma exists_lsd_digits_sum_eq_iff {Q B ℓ : ℕ}
    (x : BlockedAlice (Q * ℓ) B) (Y : Finset (Fin (Q * ℓ) × Fin B)) (i : Fin Q) :
    (∃ (p : Fin (Q * ℓ) × Fin B), p ∈ Y ∧
      ∃ w : LsdWildcard B ℓ,
        (finProdFinEquiv.symm p.1).1 = i ∧
        (fun j ↦ lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2 j + lsdWildcardDigits w j) =
          lsdQueryDigits x i) ↔
      ∃ j : Fin ℓ, (finProdFinEquiv (i, j), x (finProdFinEquiv (i, j))) ∈ Y := by
  constructor
  · rintro ⟨⟨idx, b⟩, hpY, ⟨j₀, u⟩, hi_eq, hdigits⟩
    dsimp only at hi_eq hdigits
    have hj₀ := congrFun hdigits j₀
    simp only [lsdElemDigits, lsdWildcardDigits, lsdQueryDigits, ↓reduceDIte, add_zero] at hj₀
    split_ifs at hj₀ with hjeq
    have hj_eq : (finProdFinEquiv.symm idx).2 = j₀ := hjeq.symm
    have hb_eq : b = x (finProdFinEquiv (i, j₀)) := Fin.ext (by omega)
    have hidx_eq : idx = finProdFinEquiv (i, j₀) := by
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext hi_eq hj_eq
    refine ⟨j₀, ?_⟩
    rwa [← hb_eq, ← hidx_eq]
  · rintro ⟨j₁, hj₁Y⟩
    let w : LsdWildcard B ℓ := ⟨j₁, fun ⟨j, _⟩ ↦ x (finProdFinEquiv (i, j))⟩
    refine ⟨(finProdFinEquiv (i, j₁), x (finProdFinEquiv (i, j₁))), hj₁Y, w, ?_, ?_⟩
    · simp
    · funext j
      dsimp [lsdElemDigits, lsdWildcardDigits, lsdQueryDigits, w]
      by_cases hj : j = j₁ <;> simp [hj]

private lemma blockedDisjoint_prod_iff {Q B ℓ : ℕ}
    (x : BlockedAlice (Q * ℓ) B) (Y : Finset (Fin (Q * ℓ) × Fin B)) :
    blockedDisjoint (Q * ℓ) B x Y = true ↔
      ∀ i : Fin Q, ¬ ∃ j : Fin ℓ, (finProdFinEquiv (i, j), x (finProdFinEquiv (i, j))) ∈ Y := by
  rw [blockedDisjoint_eq_true_iff, Finset.disjoint_left]
  constructor
  · intro hdisj i ⟨j, hjY⟩
    exact hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ (finProdFinEquiv (i, j)))) hjY
  · intro hall p hpA hpY
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hpA
    let ij := finProdFinEquiv.symm idx
    have hidx : finProdFinEquiv (ij.1, ij.2) = idx := finProdFinEquiv.apply_symm_apply idx
    exact hall ij.1 ⟨ij.2, by simpa [hidx] using hpY⟩

/-- **Grouped Cyclic-Group Blocked-LSD Batch Simulation (`LSD.tex:10-26`)**: whenever `1 ≤ B`,
`1 ≤ ℓ`, `1 ≤ Q`, `Q * ℓ * B ≤ n`, `ℓ * B ^ (ℓ - 1) ≤ n`, and
`4 * Q * (2 * B + 1) ^ (ℓ + 1) + 2 * n ≤ m`, any adaptive `(S, w)`-scheme solving
`threeSumIndexing (ZMod m) n` within `T` probes yields a deterministic protocol solving
`blockedDisjoint (Q * ℓ) B` with Alice cost `≤ T * batchAliceBitBudget S Q + 1` and Bob cost
`≤ T * Q * w`. -/
theorem exists_blocked_lsd_protocol_of_zmod_threeSum {Q B ℓ n m S w T : ℕ}
    (hB : 1 ≤ B) (hQ : 1 ≤ Q)
    (hn₁ : Q * ℓ * B ≤ n) (hn₂ : ℓ * B ^ (ℓ - 1) ≤ n)
    (hm : 4 * Q * (2 * B + 1) ^ (ℓ + 1) + 2 * n ≤ m)
    {D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w}
    (hSolves : D.Solves (threeSumIndexing (ZMod m) n))
    (hProbes : D.WithinProbes T) :
    ∃ P : Protocol (BlockedAlice (Q * ℓ) B) (Finset (Fin (Q * ℓ) × Fin B)) Bool,
      P.run = blockedDisjoint (Q * ℓ) B ∧
      aliceCost P ≤ T * batchAliceBitBudget S Q + 1 ∧
      bobCost P ≤ T * Q * w := by
  let R : ℕ := 2 * B + 1
  have hR3 : 3 ≤ R := by dsimp [R]; omega
  let W : ℕ := R ^ (ℓ + 1)
  let M : ℕ := Q * W
  have h4M : 4 * M + 2 * n ≤ m := by dsimp [M, W, R]; linarith
  let encElem : Fin (Q * ℓ) × Fin B → ℕ := fun p ↦
    let ij := finProdFinEquiv.symm p.1
    packDigits R (lsdElemDigits ij.2 p.2) + W * ij.1.1
  let encWild : LsdWildcard B ℓ → ℕ := fun w ↦
    packDigits R (lsdWildcardDigits w)
  let mkA₁ : Finset (Fin (Q * ℓ) × Fin B) → Finset ℕ := fun Y ↦ Y.image encElem
  let A₂ : Finset ℕ := (Finset.univ : Finset (LsdWildcard B ℓ)).image encWild
  have helem_digits_lt : ∀ (j₁ : Fin ℓ) (b : Fin B) (j : Fin ℓ),
      lsdElemDigits j₁ b j ≤ B := fun j₁ b j ↦ by
    dsimp [lsdElemDigits]
    split_ifs
    · exact Nat.succ_le_of_lt b.2
    · exact Nat.zero_le B
  have hwild_digits_lt : ∀ (w : LsdWildcard B ℓ) (j : Fin ℓ),
      lsdWildcardDigits w j ≤ B := fun w j ↦ by
    dsimp [lsdWildcardDigits]
    split_ifs with hj
    · exact Nat.zero_le B
    · exact Nat.succ_le_of_lt (w.2 ⟨j, hj⟩).2
  have hpack_elem_lt : ∀ p : Fin (Q * ℓ) × Fin B,
      packDigits R (lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2) < R ^ ℓ := fun p ↦
    packDigits_lt (by omega) fun j ↦ (helem_digits_lt _ _ j).trans_lt (by dsimp [R]; omega)
  have hpack_wild_lt : ∀ w : LsdWildcard B ℓ,
      packDigits R (lsdWildcardDigits w) < R ^ ℓ := fun w ↦
    packDigits_lt (by omega) fun j ↦ (hwild_digits_lt w j).trans_lt (by dsimp [R]; omega)
  have hRℓ_add_lt_W : R ^ ℓ + R ^ ℓ < W := by
    dsimp [W]
    rw [pow_succ']
    have : 1 ≤ R ^ ℓ := Nat.one_le_pow ℓ R (by omega)
    nlinarith
  have hA₁_lt : ∀ Y, ∀ a ∈ mkA₁ Y, a < M := by
    intro Y a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    have hlow : packDigits R (lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2) < W :=
      (hpack_elem_lt p).trans (by omega)
    have hi_lt : (finProdFinEquiv.symm p.1).1.1 + 1 ≤ Q := (finProdFinEquiv.symm p.1).1.2
    dsimp [encElem, M]
    calc
      packDigits R _ + W * (finProdFinEquiv.symm p.1).1.1
        < W + W * (finProdFinEquiv.symm p.1).1.1 := Nat.add_lt_add_right hlow _
      _ = W * ((finProdFinEquiv.symm p.1).1.1 + 1) := by ring
      _ ≤ W * Q := Nat.mul_le_mul_left W hi_lt
      _ = Q * W := Nat.mul_comm W Q
  have hA₂_lt : ∀ a ∈ A₂, a < M := by
    intro a ha
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
    have hlow : encWild w < W := (hpack_wild_lt w).trans (by omega)
    exact hlow.trans_le (Nat.le_mul_of_pos_left W hQ)
  have hA₁_card : ∀ Y, (mkA₁ Y).card ≤ n := fun Y ↦
    Finset.card_image_le.trans
      ((Finset.card_le_univ Y).trans
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hn₁))
  have hA₂_card : A₂.card ≤ n :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_lsdWildcard]; exact hn₂)
  let fY : Finset (Fin (Q * ℓ) × Fin B) → ThreeSumInput (ZMod m) n := fun Y ↦
    padZModThreeSumInput (mkA₁ Y) A₂ (hA₁_lt Y) hA₂_lt (hA₁_card Y) hA₂_card h4M
  let qNat : BlockedAlice (Q * ℓ) B → Fin Q → ℕ := fun x i ↦
    packDigits R (lsdQueryDigits x i) + W * i.1
  have hq_digits_lt : ∀ (x : BlockedAlice (Q * ℓ) B) (i : Fin Q) (j : Fin ℓ),
      lsdQueryDigits x i j < R := fun x i j ↦ by
    dsimp [lsdQueryDigits, R]; have := (x (finProdFinEquiv (i, j))).2; omega
  have hq_lt : ∀ x i, qNat x i < 2 * M := by
    intro x i
    have hlow : packDigits R (lsdQueryDigits x i) < W :=
      (packDigits_lt (by omega) (hq_digits_lt x i)).trans (by omega)
    have hi_lt : i.1 + 1 ≤ Q := i.2
    have hltM : qNat x i < M := by
      dsimp [qNat, M]
      calc
        packDigits R (lsdQueryDigits x i) + W * i.1
          < W + W * i.1 := Nat.add_lt_add_right hlow _
        _ = W * (i.1 + 1) := by ring
        _ ≤ W * Q := Nat.mul_le_mul_left W hi_lt
        _ = Q * W := Nat.mul_comm W Q
    exact hltM.trans_le (by omega)
  let fX : BlockedAlice (Q * ℓ) B → Fin Q → ZMod m := fun x i ↦ (qNat x i : ZMod m)
  let ψ : BlockedAlice (Q * ℓ) B → (Fin Q → Bool) → Bool :=
    fun _ ansVec ↦ decide (∀ i : Fin Q, ansVec i = false)
  obtain ⟨P, hRun, ha, hb⟩ :=
    exists_protocol_of_solves_withinProbes hSolves hProbes fX fY ψ
  rw [Fintype.card_fin] at ha hb
  refine ⟨P, ?_, ha, hb⟩
  funext x Y
  rw [congrFun₂ hRun x Y]
  dsimp only [ψ, fY, fX]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, blockedDisjoint_prod_iff]
  refine forall_congr' fun i ↦ ?_
  rw [threeSumIndexing_padZModThreeSumInput (mkA₁ Y) A₂ (hA₁_lt Y) hA₂_lt
    (hA₁_card Y) hA₂_card h4M (hq_lt x i), decide_eq_false_iff_not,
    ← exists_lsd_digits_sum_eq_iff x Y i]
  refine not_congr ?_
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, hsum⟩
    obtain ⟨p, hpY, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha₂
    dsimp only [encElem, encWild, qNat] at hsum
    have hsum_rew :
        (packDigits R (lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2) +
          packDigits R (lsdWildcardDigits w)) + W * (finProdFinEquiv.symm p.1).1.1 =
        packDigits R (lsdQueryDigits x i) + W * i.1 := by linarith
    have hlhs_lt : packDigits R (lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2) +
        packDigits R (lsdWildcardDigits w) < W :=
      (Nat.add_lt_add (hpack_elem_lt p) (hpack_wild_lt w)).trans hRℓ_add_lt_W
    have hrhs_lt : packDigits R (lsdQueryDigits x i) < W :=
      (packDigits_lt (by omega) (hq_digits_lt x i)).trans (by omega)
    obtain ⟨hpack_eq, hi_val⟩ := eq_and_eq_of_add_mul_eq hlhs_lt hrhs_lt hsum_rew
    rw [← packDigits_add] at hpack_eq
    have hsum_digits_lt : ∀ j : Fin ℓ,
        lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2 j + lsdWildcardDigits w j < R := fun j ↦ by
      have h1 := helem_digits_lt (finProdFinEquiv.symm p.1).2 p.2 j
      have h2 := hwild_digits_lt w j
      dsimp [R]; omega
    exact ⟨p, hpY, w, Fin.ext hi_val,
      eq_of_packDigits_eq hsum_digits_lt (hq_digits_lt x i) hpack_eq⟩
  · rintro ⟨p, hpY, w, hi_eq, hdigits⟩
    refine ⟨encElem p, Finset.mem_image_of_mem _ hpY,
      encWild w, Finset.mem_image_of_mem _ (Finset.mem_univ w), ?_⟩
    dsimp only [encElem, encWild, qNat]
    have hpack : packDigits R (lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2) +
        packDigits R (lsdWildcardDigits w) = packDigits R (lsdQueryDigits x i) := by
      rw [← packDigits_add, hdigits]
    rw [hi_eq]
    linarith

/-! #### Grouped Blockwise-XOR Reduction -/

private abbrev LsdBitIdx (r_i r_b ℓ : ℕ) : Type :=
  Fin r_i ⊕ (Fin ℓ × Fin r_b)

private lemma card_lsdBitIdx (r_i r_b ℓ : ℕ) :
    Fintype.card (LsdBitIdx r_i r_b ℓ) = r_i + ℓ * r_b := by
  simp [LsdBitIdx, Fintype.card_sum, Fintype.card_prod]

private def bitZMod2 (x j : ℕ) : ZMod 2 :=
  if x.testBit j then 1 else 0

@[simp]
private lemma bitZMod2_zero (j : ℕ) : bitZMod2 0 j = 0 := by
  simp [bitZMod2]

private lemma eq_of_bitZMod2_eq {m x y : ℕ} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (h : ∀ j : Fin m, bitZMod2 x j.1 = bitZMod2 y j.1) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · have hcoord := h ⟨j, hj⟩
    dsimp [bitZMod2] at hcoord
    cases hx_j : x.testBit j <;> cases hy_j : y.testBit j <;> simp_all
  · have hge : m ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) hge)),
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by norm_num) hge))]

private def lsdElemXorRaw {Q B r_i r_b ℓ : ℕ} (p : Fin (Q * ℓ) × Fin B) :
    LsdBitIdx r_i r_b ℓ → ZMod 2
  | .inl k => bitZMod2 (finProdFinEquiv.symm p.1).1.1 k.1
  | .inr (j, k) => bitZMod2 (lsdElemDigits (finProdFinEquiv.symm p.1).2 p.2 j) k.1

private def lsdWildXorRaw {B r_i r_b ℓ : ℕ} (w : LsdWildcard B ℓ) :
    LsdBitIdx r_i r_b ℓ → ZMod 2
  | .inl _ => 0
  | .inr (j, k) => bitZMod2 (lsdWildcardDigits w j) k.1

private def lsdQueryXorRaw {Q B r_i r_b ℓ : ℕ} (x : BlockedAlice (Q * ℓ) B) (i : Fin Q) :
    LsdBitIdx r_i r_b ℓ → ZMod 2
  | .inl k => bitZMod2 i.1 k.1
  | .inr (j, k) => bitZMod2 (lsdQueryDigits x i j) k.1

/-- **Grouped XOR-Group Blocked-LSD Batch Simulation (`LSD.tex:3, 10-26`)**: whenever
`B + 1 ≤ 2 ^ r_b`, `Q * ℓ * B ≤ n`, `ℓ * B ^ (ℓ - 1) ≤ n`, `Nat.clog 2 Q + 2 + ℓ * r_b ≤ L`,
and `n ≤ 2 ^ (L - 2)`, any adaptive `(S, w)`-scheme solving `threeSumIndexing (Fin L → ZMod 2) n`
within `T` probes yields a deterministic protocol solving `blockedDisjoint (Q * ℓ) B` with Alice
cost `≤ T * batchAliceBitBudget S Q + 1` and Bob cost `≤ T * Q * w`. -/
theorem exists_blocked_lsd_protocol_of_xor_threeSum {Q B r_b ℓ n L S w T : ℕ}
    (hr_b : B + 1 ≤ 2 ^ r_b)
    (hn₁ : Q * ℓ * B ≤ n) (hn₂ : ℓ * B ^ (ℓ - 1) ≤ n)
    (hL : Nat.clog 2 Q + 2 + ℓ * r_b ≤ L)
    (hn_pow : n ≤ 2 ^ (L - 2))
    {D : StaticScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool S w}
    (hSolves : D.Solves (threeSumIndexing (Fin L → ZMod 2) n))
    (hProbes : D.WithinProbes T) :
    ∃ P : Protocol (BlockedAlice (Q * ℓ) B) (Finset (Fin (Q * ℓ) × Fin B)) Bool,
      P.run = blockedDisjoint (Q * ℓ) B ∧
      aliceCost P ≤ T * batchAliceBitBudget S Q + 1 ∧
      bobCost P ≤ T * Q * w := by
  let r_i := Nat.clog 2 Q
  have hQ_pow : Q ≤ 2 ^ r_i := Nat.le_pow_clog (by norm_num) Q
  let L₀ := r_i + ℓ * r_b
  have hL₀ : L₀ + 2 ≤ L := by dsimp [L₀, r_i]; omega
  let eqv : LsdBitIdx r_i r_b ℓ ≃ Fin L₀ :=
    (Fintype.equivFin (LsdBitIdx r_i r_b ℓ)).trans (finCongr (card_lsdBitIdx r_i r_b ℓ))
  let toVec : (LsdBitIdx r_i r_b ℓ → ZMod 2) → (Fin L₀ → ZMod 2) :=
    fun f idx ↦ f (eqv.symm idx)
  have htoVec_add : ∀ f g, toVec (f + g) = toVec f + toVec g := fun _ _ ↦ rfl
  have htoVec_inj : Function.Injective toVec := fun f g hfg ↦
    funext fun idx ↦ by simpa [toVec] using congrFun hfg (eqv idx)
  let mkA₁ : Finset (Fin (Q * ℓ) × Fin B) → Finset (Fin L₀ → ZMod 2) := fun Y ↦
    Y.image fun p ↦ toVec (lsdElemXorRaw p)
  let A₂ : Finset (Fin L₀ → ZMod 2) :=
    (Finset.univ : Finset (LsdWildcard B ℓ)).image fun w ↦ toVec (lsdWildXorRaw w)
  have hA₁_card : ∀ Y, (mkA₁ Y).card ≤ n := fun Y ↦
    Finset.card_image_le.trans
      ((Finset.card_le_univ Y).trans
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hn₁))
  have hA₂_card : A₂.card ≤ n :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, card_lsdWildcard]; exact hn₂)
  let fY : Finset (Fin (Q * ℓ) × Fin B) → ThreeSumInput (Fin L → ZMod 2) n := fun Y ↦
    padXorThreeSumInput (mkA₁ Y) A₂ (hA₁_card Y) hA₂_card hL₀ hn_pow
  let fX : BlockedAlice (Q * ℓ) B → Fin Q → (Fin L → ZMod 2) := fun x i ↦
    embedXor L (toVec (lsdQueryXorRaw x i))
  let ψ : BlockedAlice (Q * ℓ) B → (Fin Q → Bool) → Bool :=
    fun _ ansVec ↦ decide (∀ i : Fin Q, ansVec i = false)
  obtain ⟨P, hRun, ha, hb⟩ :=
    exists_protocol_of_solves_withinProbes hSolves hProbes fX fY ψ
  rw [Fintype.card_fin] at ha hb
  refine ⟨P, ?_, ha, hb⟩
  funext x Y
  rw [congrFun₂ hRun x Y]
  dsimp only [ψ, fY, fX]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, blockedDisjoint_prod_iff]
  refine forall_congr' fun i ↦ ?_
  rw [threeSumIndexing_padXorThreeSumInput (mkA₁ Y) A₂ (hA₁_card Y) hA₂_card hL₀ hn_pow,
    decide_eq_false_iff_not]
  refine not_congr ?_
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, hsum⟩
    obtain ⟨⟨idx, b⟩, hpY, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨⟨j₀, u⟩, _, rfl⟩ := Finset.mem_image.mp ha₂
    rw [← htoVec_add] at hsum
    have hraw := htoVec_inj hsum
    have hi_eq : (finProdFinEquiv.symm idx).1 = i := by
      refine Fin.ext (eq_of_bitZMod2_eq ((finProdFinEquiv.symm idx).1.2.trans_le hQ_pow)
        (i.2.trans_le hQ_pow) fun k ↦ ?_)
      simpa [lsdElemXorRaw, lsdWildXorRaw, lsdQueryXorRaw] using congrFun hraw (.inl k)
    have hdig_j₀ : lsdElemDigits (finProdFinEquiv.symm idx).2 b j₀ = lsdQueryDigits x i j₀ := by
      have helem_lt : lsdElemDigits (finProdFinEquiv.symm idx).2 b j₀ < 2 ^ r_b := by
        dsimp [lsdElemDigits]
        split_ifs
        · have := b.2; omega
        · positivity
      have hq_lt : lsdQueryDigits x i j₀ < 2 ^ r_b := by
        dsimp [lsdQueryDigits]; have := (x (finProdFinEquiv (i, j₀))).2; omega
      refine eq_of_bitZMod2_eq helem_lt hq_lt fun k ↦ ?_
      have hk := congrFun hraw (.inr (j₀, k))
      simpa [lsdElemXorRaw, lsdWildXorRaw, lsdQueryXorRaw, lsdWildcardDigits] using hk
    dsimp [lsdElemDigits, lsdQueryDigits] at hdig_j₀
    split_ifs at hdig_j₀ with hjeq
    have hj_eq : (finProdFinEquiv.symm idx).2 = j₀ := hjeq.symm
    have hb_eq : b = x (finProdFinEquiv (i, j₀)) := Fin.ext (by omega)
    have hidx_eq : idx = finProdFinEquiv (i, j₀) := by
      apply finProdFinEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      exact Prod.ext hi_eq hj_eq
    refine ⟨j₀, ?_⟩
    rwa [← hb_eq, ← hidx_eq]
  · rintro ⟨j₁, hj₁Y⟩
    let w : LsdWildcard B ℓ := ⟨j₁, fun ⟨j, _⟩ ↦ x (finProdFinEquiv (i, j))⟩
    let p : Fin (Q * ℓ) × Fin B := (finProdFinEquiv (i, j₁), x (finProdFinEquiv (i, j₁)))
    refine ⟨toVec (lsdElemXorRaw p), Finset.mem_image_of_mem _ hj₁Y,
      toVec (lsdWildXorRaw w), Finset.mem_image_of_mem _ (Finset.mem_univ w), ?_⟩
    rw [← htoVec_add]
    congr 1
    funext idx
    rcases idx with k | ⟨j, k⟩
    · simp [lsdElemXorRaw, lsdWildXorRaw, lsdQueryXorRaw, p]
    · dsimp [lsdElemXorRaw, lsdWildXorRaw, lsdQueryXorRaw, lsdElemDigits, lsdWildcardDigits,
        lsdQueryDigits, p, w]
      rw [Equiv.symm_apply_apply]
      by_cases hj : j = j₁ <;> simp [hj]

end GroupedReduction

/-! ### 2. Master Parameter Selection and Theorem 3 (, `intro.tex:58-61`) -/

section SmallUniverseTheorems

private lemma exists_maximal_ell {R M_cap : ℕ} (hR : 4 ≤ R) (h1 : R ^ 8 ≤ M_cap) :
    ∃ ℓ : ℕ, 6 ≤ ℓ ∧ R ^ (ℓ + 2) ≤ M_cap ∧ M_cap < R ^ (ℓ + 3) := by
  let P : ℕ → Prop := fun k ↦ M_cap < R ^ (k + 3)
  have hex : ∃ k : ℕ, P k := by
    refine ⟨M_cap, ?_⟩
    dsimp [P]
    calc
      M_cap < 2 ^ M_cap := Nat.lt_two_pow_self
      _ ≤ R ^ M_cap := Nat.pow_le_pow_left (by omega : 2 ≤ R) _
      _ ≤ R ^ (M_cap + 3) := Nat.pow_le_pow_right (by omega : 0 < R) (by omega)
  classical
  let ℓ := Nat.find hex
  have hℓ_spec : P ℓ := Nat.find_spec hex
  have hℓ_ge6 : 6 ≤ ℓ := by
    by_contra hlt
    have hle5 : ℓ + 3 ≤ 8 := by omega
    have hpow_le : R ^ (ℓ + 3) ≤ M_cap :=
      (Nat.pow_le_pow_right (by omega) hle5).trans h1
    dsimp [P] at hℓ_spec
    omega
  have hℓ_prev : ¬ P (ℓ - 1) := Nat.find_min hex (by omega)
  dsimp [P] at hℓ_prev hℓ_spec
  rw [show ℓ - 1 + 3 = ℓ + 2 by omega] at hℓ_prev
  exact ⟨ℓ, hℓ_ge6, not_lt.mp hℓ_prev, hℓ_spec⟩

private theorem lsd_core_lower_bound {δ c₁ c_w : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hcw : 0 < c_w) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n S w T : ℕ},
      N₀ ≤ n → n ≤ S → c_w * Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
      1 ≤ T →
      (∀ {b₀ ℓ Q : ℕ}, 2 ≤ b₀ → 6 ≤ ℓ → 1 ≤ Q →
        Q * ℓ * 2 ^ (4 * b₀) ≤ n →
        (4 * 2 ^ (4 * b₀) : ℝ) ^ (ℓ + 2) ≤ min c₁ 1 / 16 * (n : ℝ) ^ (min δ (1 / 4)) →
        ∃ P : Protocol (BlockedAlice (Q * ℓ) (2 ^ (4 * b₀)))
            (Finset (Fin (Q * ℓ) × Fin (2 ^ (4 * b₀)))) Bool,
          P.run = blockedDisjoint (Q * ℓ) (2 ^ (4 * b₀)) ∧
          aliceCost P ≤ T * batchAliceBitBudget S Q + 1 ∧
          bobCost P ≤ T * Q * w) →
      c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  let δ₀ : ℝ := min δ (1 / 4)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_right δ (1 / 4)
  let c₀ : ℝ := min c₁ 1 / 16
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le : c₀ ≤ 1 / 16 := by dsimp [c₀]; linarith [min_le_right c₁ 1]
  let c_alice_den : ℝ := 14 + Real.logb 2 (4 / c_w + 2)
  have hc_alice_den_pos : 0 < c_alice_den := by
    have h4cw_pos : 0 < 4 / c_w := by positivity
    have : 0 ≤ Real.logb 2 (4 / c_w + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    dsimp [c_alice_den]; linarith
  let c_out : ℝ := min (min (δ₀ / 256) (c_w / 4)) (δ₀ / (32 * c_alice_den))
  have hc_out_pos : 0 < c_out := by positivity
  let exp_thr : ℝ := max ((4 / c₀) ^ (2 / δ₀)) (16384 ^ (2 / δ₀))
  let N₀ : ℕ := max 4096 (max (Nat.ceil exp_thr + 2) (2 ^ (Nat.ceil (4 / c_w) + 4)))
  refine ⟨c_out, hc_out_pos, N₀, ?_⟩
  intro n S w T hn hS hw hT1 hProto
  have hn4096 : 4096 ≤ n := (le_max_left 4096 _).trans hn
  have hn_exp : exp_thr < (n : ℝ) := by
    have h1 : Nat.ceil exp_thr + 2 ≤ n :=
      (le_max_left _ _).trans ((le_max_right 4096 _).trans hn)
    have h2 : exp_thr ≤ (Nat.ceil exp_thr : ℝ) := Nat.le_ceil exp_thr
    have h3 : (Nat.ceil exp_thr : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hw_ge4 : 4 ≤ w := by
    have hpow : 2 ^ (Nat.ceil (4 / c_w) + 4) ≤ n :=
      (le_max_right _ _).trans ((le_max_right 4096 _).trans hn)
    have hlog_ge : (Nat.ceil (4 / c_w) + 4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (by exact_mod_cast hpow : ((2 : ℝ) ^ (Nat.ceil (4 / c_w) + 4)) ≤ (n : ℝ))
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_add,
        Nat.cast_ofNat] at hle
    have h4le : 4 ≤ c_w * Real.logb 2 (n : ℝ) := by
      have := (div_le_iff₀ hcw).mp (Nat.le_ceil (4 / c_w))
      nlinarith
    exact_mod_cast h4le.trans hw
  let ratio : ℝ := ((S : ℝ) * (w : ℝ)) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hratio_ge4 : (4 : ℝ) ≤ ratio := by
    dsimp [ratio]; rw [le_div_iff₀ hn_pos]
    have hSR : (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
    have hwR : (4 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge4
    nlinarith
  have hlog_ratio_ge2 : (2 : ℝ) ≤ Real.logb 2 ratio := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ ratio := by norm_num; exact hratio_ge4
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at hle
  -- Set `b₀ = max 2 (Nat.clog 2 w)` and `B = 2 ^ (4 * b₀)`.
  let b₀ : ℕ := max 2 (Nat.clog 2 w)
  have hb₀2 : 2 ≤ b₀ := le_max_left 2 _
  let B : ℕ := 2 ^ (4 * b₀)
  have hB256 : 256 ≤ B := by
    dsimp [B]
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * b₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw_le_2b₀ : w ≤ 2 ^ b₀ :=
    (Nat.le_pow_clog (by norm_num) w).trans (Nat.pow_le_pow_right (by norm_num) (le_max_right 2 _))
  have hsqrtB_ge_w2 : (w : ℝ) ^ 2 ≤ Real.sqrt (B : ℝ) := by
    have hsqrt_eq : Real.sqrt (B : ℝ) = ((2 ^ (2 * b₀) : ℕ) : ℝ) := by
      dsimp [B]
      rw [show 4 * b₀ = (2 * b₀) * 2 by omega, pow_mul, Nat.cast_pow,
        Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    have hnat : w ^ 2 ≤ 2 ^ (2 * b₀) := by
      rw [mul_comm 2 b₀, pow_mul]
      exact Nat.pow_le_pow_left hw_le_2b₀ 2
    exact_mod_cast hnat
  have h2b₀_le_2w : 2 ^ b₀ ≤ 2 * w := by
    by_cases hb_eq : b₀ = 2
    · rw [hb_eq]; omega
    · have hb_clog : b₀ = Nat.clog 2 w :=
        max_eq_right (not_le.mp fun hle ↦ hb_eq (max_eq_left hle)).le
      rw [hb_clog]
      have hcpos : 1 ≤ Nat.clog 2 w := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 w - 1) < w := Nat.pow_pred_clog_lt_self 2 (by omega)
      have heq : 2 ^ Nat.clog 2 w = 2 * 2 ^ (Nat.clog 2 w - 1) := by
        conv_lhs => rw [show Nat.clog 2 w = (Nat.clog 2 w - 1) + 1 by omega, pow_succ']
      omega
  have hB_le_16w4 : B ≤ 16 * w ^ 4 := by
    dsimp [B]
    rw [mul_comm 4 b₀, pow_mul]
    calc (2 ^ b₀) ^ 4 ≤ (2 * w) ^ 4 := Nat.pow_le_pow_left h2b₀_le_2w 4
      _ = 16 * w ^ 4 := by ring
  let M_cap : ℕ := Nat.floor (c₀ * (n : ℝ) ^ δ₀)
  have hn1_R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_δ₀_half : max (4 / c₀) 16384 ≤ (n : ℝ) ^ (δ₀ / 2) := by
    have hexp_le : exp_thr ^ (δ₀ / 2) ≤ (n : ℝ) ^ (δ₀ / 2) :=
      Real.rpow_le_rpow (by positivity) hn_exp.le (by positivity)
    refine max_le_iff.mpr ?_
    have h1 : 4 / c₀ ≤ ((4 / c₀) ^ (2 / δ₀)) ^ (δ₀ / 2) := by
      rw [← Real.rpow_mul (by positivity),
        show (2 / δ₀) * (δ₀ / 2) = 1 by field_simp [hδ₀_pos.ne'], Real.rpow_one]
    have h2 : (16384 : ℝ) ≤ ((16384 : ℝ) ^ (2 / δ₀)) ^ (δ₀ / 2) := by
      rw [← Real.rpow_mul (by norm_num),
        show (2 / δ₀) * (δ₀ / 2) = 1 by field_simp [hδ₀_pos.ne'], Real.rpow_one]
    exact ⟨(h1.trans (Real.rpow_le_rpow (by positivity) (le_max_left _ _) (by positivity))).trans
        hexp_le,
      (h2.trans (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity))).trans
        hexp_le⟩
  have hn_δ₀_ge_4c₀ : 4 ≤ c₀ * (n : ℝ) ^ (δ₀ / 2) := by
    have : 4 / c₀ ≤ (n : ℝ) ^ (δ₀ / 2) := (le_max_left _ _).trans hn_δ₀_half
    linarith [(div_le_iff₀ hc₀_pos).mp this]
  have hn_δ₀_split : (n : ℝ) ^ δ₀ = (n : ℝ) ^ (δ₀ / 2) * (n : ℝ) ^ (δ₀ / 2) := by
    rw [← Real.rpow_add hn_pos, add_halves]
  have hc₀_nδ_ge4 : 4 * (n : ℝ) ^ (δ₀ / 2) ≤ c₀ * (n : ℝ) ^ δ₀ := by
    rw [hn_δ₀_split]
    have hnn : 0 ≤ (n : ℝ) ^ (δ₀ / 2) := by positivity
    nlinarith only [hn_δ₀_ge_4c₀, hnn]
  have hM_cap_ge : c₀ * (n : ℝ) ^ δ₀ - 1 ≤ (M_cap : ℝ) :=
    (Nat.sub_one_lt_floor (c₀ * (n : ℝ) ^ δ₀)).le
  have hM_cap_le : (M_cap : ℝ) ≤ c₀ * (n : ℝ) ^ δ₀ := Nat.floor_le (by positivity)
  have hProtoB : ∀ {ℓ Q : ℕ}, 6 ≤ ℓ → 1 ≤ Q →
      Q * ℓ * B ≤ n →
      (4 * (B : ℝ)) ^ (ℓ + 2) ≤ c₀ * (n : ℝ) ^ δ₀ →
      ∃ P : Protocol (BlockedAlice (Q * ℓ) B) (Finset (Fin (Q * ℓ) × Fin B)) Bool,
        P.run = blockedDisjoint (Q * ℓ) B ∧
        aliceCost P ≤ T * batchAliceBitBudget S Q + 1 ∧
        bobCost P ≤ T * Q * w := by
    intro ℓ Q hℓ6 hQ1 hQℓB hcap
    have hB_cast : (B : ℝ) = (2 : ℝ) ^ (4 * b₀) := by dsimp [B]; push_cast; rfl
    exact hProto hb₀2 hℓ6 hQ1 hQℓB (by rwa [← hB_cast])
  revert hB256 hsqrtB_ge_w2 hB_le_16w4 hProtoB
  generalize B = B_val
  intro hB256 hsqrtB_ge_w2 hB_le_16w4 hProtoB
  revert hM_cap_ge hM_cap_le
  generalize M_cap = M_val
  intro hM_cap_ge hM_cap_le
  clear hn hn_exp hProto B hb₀2 hw_le_2b₀ h2b₀_le_2w b₀ M_cap N₀ exp_thr
  let R : ℕ := 4 * B_val
  by_cases hsmall : R ^ 8 ≤ M_val
  · -- Case A (`(4 * B_val) ^ 8 ≤ M_val`): select maximal `ℓ ≥ 6` and run the Blocked-LSD reduction.
    obtain ⟨ℓ, hℓ6, hℓ_le, hℓ_gt⟩ := exists_maximal_ell (by dsimp [R]; omega) hsmall
    have hℓ_le_real : (4 * (B_val : ℝ)) ^ (ℓ + 2) ≤ c₀ * (n : ℝ) ^ δ₀ := by
      have hcast : ((R ^ (ℓ + 2) : ℕ) : ℝ) ≤ (M_val : ℝ) := by exact_mod_cast hℓ_le
      have hcast' : (4 * (B_val : ℝ)) ^ (ℓ + 2) ≤ (M_val : ℝ) := by
        simpa [R] using hcast
      exact hcast'.trans hM_cap_le
    -- Bound `B_val * ℓ` well below `n` so `Q = n / (B_val * ℓ) ≥ 4096`.
    have hBℓ_le_Rℓ : B_val * ℓ ≤ R ^ (ℓ + 2) := by
      have hℓ_le_pow : ℓ ≤ 4 ^ (ℓ + 2) := by
        calc
          ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
          _ ≤ 4 ^ ℓ := Nat.pow_le_pow_left (by norm_num) ℓ
          _ ≤ 4 ^ (ℓ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hB_le_pow : B_val ≤ B_val ^ (ℓ + 2) := Nat.le_self_pow (by omega) B_val
      calc
        B_val * ℓ ≤ B_val ^ (ℓ + 2) * 4 ^ (ℓ + 2) := Nat.mul_le_mul hB_le_pow hℓ_le_pow
        _ = R ^ (ℓ + 2) := by dsimp [R]; rw [mul_comm, mul_pow]
    have hBℓ_small : 8192 * (B_val * ℓ) ≤ n := by
      have hBℓ_R : ((B_val * ℓ : ℕ) : ℝ) ≤ c₀ * (n : ℝ) ^ δ₀ := by
        have h1 : ((B_val * ℓ : ℕ) : ℝ) ≤ ((R ^ (ℓ + 2) : ℕ) : ℝ) := by exact_mod_cast hBℓ_le_Rℓ
        exact h1.trans ((by exact_mod_cast hℓ_le : ((R ^ (ℓ + 2) : ℕ) : ℝ) ≤ M_val).trans
          hM_cap_le)
      have hn_split1 : (n : ℝ) ^ (1 : ℝ) =
          (n : ℝ) ^ δ₀ * (n : ℝ) ^ (1 - δ₀) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hn_rest : (16384 : ℝ) ≤ (n : ℝ) ^ (1 - δ₀) := by
        have hexp : δ₀ / 2 ≤ 1 - δ₀ := by linarith only [hδ₀_le]
        exact ((le_max_right _ _).trans hn_δ₀_half).trans
          (Real.rpow_le_rpow_of_exponent_le hn1_R hexp)
      have hprod_R : 8192 * ((B_val * ℓ : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1 : 8192 * (c₀ * (n : ℝ) ^ δ₀) ≤ (n : ℝ) ^ δ₀ * 16384 := by
          have hnn : 0 ≤ (n : ℝ) ^ δ₀ := by positivity
          nlinarith only [hc₀_le, hnn]
        calc
          8192 * ((B_val * ℓ : ℕ) : ℝ) ≤ 8192 * (c₀ * (n : ℝ) ^ δ₀) := by linarith only [hBℓ_R]
          _ ≤ (n : ℝ) ^ δ₀ * (n : ℝ) ^ (1 - δ₀) :=
              h1.trans (mul_le_mul_of_nonneg_left hn_rest (by positivity))
          _ = (n : ℝ) := by rw [← hn_split1, Real.rpow_one]
      exact_mod_cast hprod_R
    let Q : ℕ := n / (B_val * ℓ)
    have hQ_ge4096 : 4096 ≤ Q :=
      (Nat.le_div_iff_mul_le (by positivity : 0 < B_val * ℓ)).mpr (by linarith only [hBℓ_small])
    have hQ1 : 1 ≤ Q := by omega
    have hQℓB_le_n : Q * ℓ * B_val ≤ n := by
      rw [show Q * ℓ * B_val = Q * (B_val * ℓ) by ring]
      exact Nat.div_mul_le_self n (B_val * ℓ)
    have hn_lt_2QBℓ : (n : ℝ) ≤ 2 * (Q : ℝ) * (B_val : ℝ) * (ℓ : ℝ) := by
      have hdiv_lt : n < (B_val * ℓ) * (Q + 1) :=
        Nat.lt_mul_div_succ n (by positivity : 0 < B_val * ℓ)
      have hQ1_le : Q + 1 ≤ 2 * Q := by omega
      have hnat : n ≤ 2 * Q * B_val * ℓ := by
        calc n ≤ (B_val * ℓ) * (Q + 1) := hdiv_lt.le
          _ ≤ (B_val * ℓ) * (2 * Q) := Nat.mul_le_mul_left _ hQ1_le
          _ = 2 * Q * B_val * ℓ := by ring
      exact_mod_cast hnat
    obtain ⟨P, hP_run, haP, hbP⟩ := hProtoB hℓ6 hQ1 hQℓB_le_n hℓ_le_real
    revert hQ_ge4096 hQ1 hQℓB_le_n hn_lt_2QBℓ P hP_run haP hbP
    generalize Q = Q_val
    intro hQ_ge4096 hQ1 hQℓB_le_n hn_lt_2QBℓ P hP_run haP hbP
    clear Q
    have hN1 : 1 ≤ Q_val * ℓ := Nat.mul_pos (by omega : 0 < Q_val) (by omega : 0 < ℓ)
    have hN_ge4096 : (4096 : ℝ) ≤ ((Q_val * ℓ : ℕ) : ℝ) := by
      have : 4096 ≤ Q_val * ℓ := by nlinarith only [hQ_ge4096, hℓ6]
      exact_mod_cast this
    -- Lower-bound `ℓ * log₂ B_val ≥ (δ₀ / 4) * log₂ n`.
    have hℓ_logB_ge : δ₀ / 4 * Real.logb 2 (n : ℝ) ≤ (ℓ : ℝ) * Real.logb 2 (B_val : ℝ) := by
      have hn_half_le : (n : ℝ) ^ (δ₀ / 2) ≤ ((R ^ (ℓ + 3) : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ^ (δ₀ / 2) ≤ (M_val : ℝ) := by
          have hone : 1 ≤ (n : ℝ) ^ (δ₀ / 2) := Real.one_le_rpow hn1_R (by positivity)
          linarith only [hc₀_nδ_ge4, hM_cap_ge, hone]
        exact h1.trans (by exact_mod_cast hℓ_gt.le)
      have hpow_le_B2ℓ : ((R ^ (ℓ + 3) : ℕ) : ℝ) ≤ (B_val : ℝ) ^ (2 * ℓ) := by
        have h4_pow : 4 ^ (ℓ + 3) ≤ B_val ^ (ℓ - 3) := by
          have h44 : 4 ^ 4 ≤ B_val := by norm_num; exact hB256
          have hexp : ℓ + 3 ≤ 4 * (ℓ - 3) := by omega
          calc 4 ^ (ℓ + 3) ≤ 4 ^ (4 * (ℓ - 3)) := Nat.pow_le_pow_right (by norm_num) hexp
            _ = (4 ^ 4) ^ (ℓ - 3) := by rw [pow_mul]
            _ ≤ B_val ^ (ℓ - 3) := Nat.pow_le_pow_left h44 _
        have hnat2 : R ^ (ℓ + 3) ≤ B_val ^ (2 * ℓ) := by
          dsimp [R]
          rw [mul_pow]
          calc 4 ^ (ℓ + 3) * B_val ^ (ℓ + 3)
            ≤ B_val ^ (ℓ - 3) * B_val ^ (ℓ + 3) := Nat.mul_le_mul_right _ h4_pow
            _ = B_val ^ ((ℓ - 3) + (ℓ + 3)) := (pow_add B_val _ _).symm
            _ = B_val ^ (2 * ℓ) := by congr 1; omega
        exact_mod_cast hnat2
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (hn_half_le.trans hpow_le_B2ℓ)
      rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow, Nat.cast_mul,
        Nat.cast_ofNat] at hle
      linarith only [hle]
    -- Invoke `blocked_lsd_sqrt_lower_bound` on `P`.
    rcases blocked_lsd_sqrt_lower_bound (by omega : 64 ≤ B_val) hN1 hP_run with hAlice | hBob
    · -- Alice branch: `((Q_val * ℓ) * log₂ B_val) / 4 ≤ aliceCost P + 1`.
      have hlogB_ge8 : (8 : ℝ) ≤ Real.logb 2 (B_val : ℝ) := by
        have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (B_val : ℝ) := by norm_num; exact_mod_cast hB256
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h256
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
      have haP_R : (aliceCost P : ℝ) + 1 ≤
          (T : ℝ) * (batchAliceBitBudget S Q_val : ℝ) + 2 := by
        have : (aliceCost P : ℝ) ≤ (T : ℝ) * (batchAliceBitBudget S Q_val : ℝ) + 1 := by
          exact_mod_cast haP
        linarith only [this]
      have h2_le : (2 : ℝ) ≤ ((Q_val * ℓ : ℕ) : ℝ) * Real.logb 2 (B_val : ℝ) / 8 := by
        nlinarith only [hN_ge4096, hlogB_ge8]
      have hA_step : (Q_val : ℝ) * (ℓ : ℝ) * Real.logb 2 (B_val : ℝ) / 8 ≤
          (T : ℝ) * (batchAliceBitBudget S Q_val : ℝ) := by
        rw [Nat.cast_mul] at hAlice h2_le
        linarith only [hAlice, haP_R, h2_le]
      -- Bound `1 + S / Q_val ≤ (4 / c_w + 2) * ratio ^ 9`.
      have hℓ_le_logn : (ℓ : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have h2ℓ_le_n : (2 : ℝ) ^ ℓ ≤ (n : ℝ) := by
          have h1_nat : 2 ^ ℓ ≤ R ^ (ℓ + 2) :=
            (Nat.pow_le_pow_left (by dsimp [R]; omega : 2 ≤ R) ℓ).trans
              (Nat.pow_le_pow_right (by dsimp [R]; omega : 0 < R) (by omega))
          have h1 : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((R ^ (ℓ + 2) : ℕ) : ℝ) := by exact_mod_cast h1_nat
          have h2 : c₀ * (n : ℝ) ^ δ₀ ≤ (n : ℝ) := by
            have hn1_le : (n : ℝ) ^ δ₀ ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn1_R (hδ₀_le.trans (by norm_num))
            rw [Real.rpow_one] at hn1_le
            have hnn : 0 ≤ (n : ℝ) ^ δ₀ := by positivity
            nlinarith only [hn1_le, hc₀_le, hnn]
          exact (h1.trans ((by exact_mod_cast hℓ_le : ((R ^ (ℓ + 2) : ℕ) : ℝ) ≤ M_val).trans
            (hM_cap_le.trans h2))).trans_eq' (by push_cast; rfl)
        have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2ℓ_le_n
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
      have hℓ_le_w : (ℓ : ℝ) ≤ (w : ℝ) / c_w :=
        (le_div_iff₀ hcw).mpr ((mul_comm (ℓ : ℝ) c_w).trans_le
          ((mul_le_mul_of_nonneg_left hℓ_le_logn hcw.le).trans hw))
      have hSQ_le : 1 + (S : ℝ) / (Q_val : ℝ) ≤ (4 / c_w + 2) * ratio ^ 9 := by
        have hQ_pos : (0 : ℝ) < (Q_val : ℝ) := by positivity
        have hSn : (1 : ℝ) ≤ (S : ℝ) / (n : ℝ) :=
          (one_le_div hn_pos).mpr (by exact_mod_cast hS)
        have hSn_pow : (S : ℝ) / (n : ℝ) * (w : ℝ) ^ 5 ≤ ratio ^ 5 := by
          dsimp [ratio]
          have hSn5 : (S : ℝ) / (n : ℝ) ≤ ((S : ℝ) / (n : ℝ)) ^ 5 := by
            simpa using pow_le_pow_right₀ hSn (by omega : 1 ≤ 5)
          calc
            (S : ℝ) / (n : ℝ) * (w : ℝ) ^ 5
              ≤ ((S : ℝ) / (n : ℝ)) ^ 5 * (w : ℝ) ^ 5 :=
                mul_le_mul_of_nonneg_right hSn5 (by positivity)
            _ = (((S : ℝ) * (w : ℝ)) / (n : ℝ)) ^ 5 := by ring
        have hdivQ : (S : ℝ) / (Q_val : ℝ) ≤ (32 / c_w) * ratio ^ 5 := by
          rw [div_le_iff₀ hQ_pos]
          have hmulS := mul_le_mul_of_nonneg_left hn_lt_2QBℓ (Nat.cast_nonneg (α := ℝ) S)
          have hB_R : (B_val : ℝ) ≤ 16 * (w : ℝ) ^ 4 := by exact_mod_cast hB_le_16w4
          have hchain : (S : ℝ) * (n : ℝ) ≤
              (32 / c_w) * ((S : ℝ) * (w : ℝ) ^ 5) * (Q_val : ℝ) := by
            calc
              (S : ℝ) * (n : ℝ) ≤ (S : ℝ) * (2 * (Q_val : ℝ) * (B_val : ℝ) * (ℓ : ℝ)) := hmulS
              _ ≤ (S : ℝ) * (2 * (Q_val : ℝ) * (16 * (w : ℝ) ^ 4) * ((w : ℝ) / c_w)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg S)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hB_R (by positivity))
                    hℓ_le_w (by positivity) (by positivity)
              _ = (32 / c_w) * ((S : ℝ) * (w : ℝ) ^ 5) * (Q_val : ℝ) := by ring
          have hdiv_n :
              (S : ℝ) ≤ (32 / c_w) * ((S : ℝ) / (n : ℝ) * (w : ℝ) ^ 5) * (Q_val : ℝ) := by
            have h1 := (le_div_iff₀ hn_pos).mpr hchain
            have heq : (32 / c_w * ((S : ℝ) * (w : ℝ) ^ 5) * (Q_val : ℝ)) / (n : ℝ) =
                (32 / c_w) * ((S : ℝ) / (n : ℝ) * (w : ℝ) ^ 5) * (Q_val : ℝ) := by ring
            linarith only [h1, heq]
          exact hdiv_n.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSn_pow (by positivity)) hQ_pos.le)
        have h8_le_r4 : (8 : ℝ) ≤ ratio ^ 4 := by
          calc (8 : ℝ) ≤ 4 ^ 4 := by norm_num
            _ ≤ ratio ^ 4 := pow_le_pow_left₀ (by norm_num) hratio_ge4 4
        have h1_le_r9 : (1 : ℝ) ≤ ratio ^ 9 := one_le_pow₀ (by linarith only [hratio_ge4])
        have heq32 : (32 / c_w) * ratio ^ 5 = (4 / c_w) * 8 * ratio ^ 5 := by ring
        calc
          1 + (S : ℝ) / (Q_val : ℝ) ≤ 1 + (4 / c_w) * 8 * ratio ^ 5 := by
              linarith only [hdivQ, heq32]
          _ ≤ ratio ^ 9 + (4 / c_w) * ratio ^ 4 * ratio ^ 5 := by
              have hstep : (4 / c_w) * 8 * ratio ^ 5 ≤ (4 / c_w) * ratio ^ 4 * ratio ^ 5 := by
                have hpos : 0 ≤ (4 / c_w) * ratio ^ 5 := by positivity
                have hrew1 : (4 / c_w) * 8 * ratio ^ 5 = 8 * ((4 / c_w) * ratio ^ 5) := by ring
                have hrew2 : (4 / c_w) * ratio ^ 4 * ratio ^ 5 =
                    ratio ^ 4 * ((4 / c_w) * ratio ^ 5) := by ring
                nlinarith only [h8_le_r4, hpos, hrew1, hrew2]
              linarith only [h1_le_r9, hstep]
          _ ≤ (4 / c_w + 2) * ratio ^ 9 := by
              have hr9_nn : 0 ≤ ratio ^ 9 := by positivity
              have hr45 : ratio ^ 4 * ratio ^ 5 = ratio ^ 9 := by ring
              have hexp9 : (4 / c_w + 2) * ratio ^ 9 =
                  2 * ratio ^ 9 + (4 / c_w) * ratio ^ 9 := by ring
              nlinarith only [hr9_nn, hr45, hexp9]
      have hbudget_le : (batchAliceBitBudget S Q_val : ℝ) ≤
          c_alice_den * (Q_val : ℝ) * Real.logb 2 ratio := by
        have hb := batchAliceBitBudget_le S hQ1
        have hlog_SQ : Real.logb 2 (1 + (S : ℝ) / (Q_val : ℝ)) ≤
            Real.logb 2 (4 / c_w + 2) + 9 * Real.logb 2 ratio := by
          have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hSQ_le
          rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
            Nat.cast_ofNat] at hle
        have hQ1_R : (1 : ℝ) ≤ (Q_val : ℝ) := by exact_mod_cast hQ1
        have h4cw_pos : 0 < 4 / c_w := by positivity
        have hlogK_nn : 0 ≤ Real.logb 2 (4 / c_w + 2) :=
          Real.logb_nonneg (by norm_num) (by linarith only [h4cw_pos])
        have h1_le_QL : (1 : ℝ) ≤ (Q_val : ℝ) * Real.logb 2 ratio := by
          nlinarith only [hQ1_R, hlog_ratio_ge2]
        have hinner : 2 + Real.logb 2 (1 + (S : ℝ) / (Q_val : ℝ)) ≤
            (13 + Real.logb 2 (4 / c_w + 2)) * Real.logb 2 ratio := by
          have hrew : (13 + Real.logb 2 (4 / c_w + 2)) * Real.logb 2 ratio =
              13 * Real.logb 2 ratio + Real.logb 2 (4 / c_w + 2) * Real.logb 2 ratio := by ring
          nlinarith only [hlog_SQ, hlogK_nn, hlog_ratio_ge2, hrew]
        calc
          (batchAliceBitBudget S Q_val : ℝ)
            ≤ (Q_val : ℝ) * (2 + Real.logb 2 (1 + (S : ℝ) / (Q_val : ℝ))) + 1 := hb
          _ ≤ (Q_val : ℝ) * ((13 + Real.logb 2 (4 / c_w + 2)) * Real.logb 2 ratio) +
                (Q_val : ℝ) * Real.logb 2 ratio :=
              add_le_add (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg Q_val)) h1_le_QL
          _ = c_alice_den * (Q_val : ℝ) * Real.logb 2 ratio := by dsimp only [c_alice_den]; ring
      have hprod_le : (Q_val : ℝ) * (δ₀ / 4 * Real.logb 2 (n : ℝ)) / 8 ≤
          (T : ℝ) * (c_alice_den * (Q_val : ℝ) * Real.logb 2 ratio) := by
        have h1 : (Q_val : ℝ) * (δ₀ / 4 * Real.logb 2 (n : ℝ)) / 8 ≤
            (Q_val : ℝ) * (ℓ : ℝ) * Real.logb 2 (B_val : ℝ) / 8 := by
          have hQ_nn : 0 ≤ (Q_val : ℝ) := by positivity
          nlinarith only [hℓ_logB_ge, hQ_nn]
        exact h1.trans (hA_step.trans (mul_le_mul_of_nonneg_left hbudget_le (Nat.cast_nonneg T)))
      have hQ_pos : (0 : ℝ) < (Q_val : ℝ) := by positivity
      have hcancelQ : δ₀ / 32 * Real.logb 2 (n : ℝ) ≤
          (T : ℝ) * (c_alice_den * Real.logb 2 ratio) := by
        refine le_of_mul_le_mul_left ?_ hQ_pos
        have hlhs : (Q_val : ℝ) * (δ₀ / 32 * Real.logb 2 (n : ℝ)) =
            (Q_val : ℝ) * (δ₀ / 4 * Real.logb 2 (n : ℝ)) / 8 := by ring
        have hrhs : (Q_val : ℝ) * ((T : ℝ) * (c_alice_den * Real.logb 2 ratio)) =
            (T : ℝ) * (c_alice_den * (Q_val : ℝ) * Real.logb 2 ratio) := by ring
        linarith only [hprod_le, hlhs, hrhs]
      have hdiv_bound : (δ₀ / (32 * c_alice_den)) *
          (Real.logb 2 (n : ℝ) / Real.logb 2 ratio) ≤ (T : ℝ) := by
        rw [div_mul_div_comm, div_le_iff₀
          (mul_pos (by positivity) (by linarith only [hlog_ratio_ge2]))]
        have heq : (T : ℝ) * (32 * c_alice_den * Real.logb 2 ratio) =
            32 * ((T : ℝ) * (c_alice_den * Real.logb 2 ratio)) := by ring
        linarith only [hcancelQ, heq]
      have hc_le : c_out ≤ δ₀ / (32 * c_alice_den) := min_le_right _ _
      have hdiv_nn : 0 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 ratio :=
        div_nonneg (Real.logb_nonneg (by norm_num) hn1_R) (by linarith only [hlog_ratio_ge2])
      exact (mul_le_mul_of_nonneg_right hc_le hdiv_nn).trans hdiv_bound
    · -- Bob branch: `((Q_val * ℓ) * √B_val) / 2 ≤ bobCost P + 1 ≤ T * Q_val * w + 1`.
      have hsqrtB_ge16 : (16 : ℝ) ≤ Real.sqrt (B_val : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
        exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hB256)
      have hbP_R : (bobCost P : ℝ) + 1 ≤ (T : ℝ) * (Q_val : ℝ) * (w : ℝ) + 1 := by
        have : (bobCost P : ℝ) ≤ (T : ℝ) * (Q_val : ℝ) * (w : ℝ) := by exact_mod_cast hbP
        linarith only [this]
      have hB_step : (Q_val : ℝ) * (ℓ : ℝ) * (w : ℝ) ^ 2 / 4 ≤
          (T : ℝ) * (Q_val : ℝ) * (w : ℝ) := by
        rw [Nat.cast_mul] at hBob hN_ge4096
        have h1_le : (1 : ℝ) ≤ (Q_val : ℝ) * (ℓ : ℝ) * Real.sqrt (B_val : ℝ) / 4 := by
          nlinarith only [hN_ge4096, hsqrtB_ge16]
        have h1 : (Q_val : ℝ) * (ℓ : ℝ) * Real.sqrt (B_val : ℝ) / 4 ≤
            (T : ℝ) * (Q_val : ℝ) * (w : ℝ) := by linarith only [hBob, hbP_R, h1_le]
        have h2 : (Q_val : ℝ) * (ℓ : ℝ) * (w : ℝ) ^ 2 / 4 ≤
            (Q_val : ℝ) * (ℓ : ℝ) * Real.sqrt (B_val : ℝ) / 4 := by
          have hQℓ_nn : 0 ≤ (Q_val : ℝ) * (ℓ : ℝ) := by positivity
          nlinarith only [hsqrtB_ge_w2, hQℓ_nn]
        exact h2.trans h1
      have hQw_pos : 0 < (Q_val : ℝ) * (w : ℝ) := by positivity
      have hw_le_4T : (w : ℝ) ≤ 4 * (T : ℝ) := by
        have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
        have hmul :
            ((Q_val : ℝ) * (w : ℝ)) * (w : ℝ) ≤ ((Q_val : ℝ) * (w : ℝ)) * (4 * (T : ℝ)) := by
          have hQw2_nn : 0 ≤ (Q_val : ℝ) * (w : ℝ) ^ 2 := by positivity
          have hlhs : ((Q_val : ℝ) * (w : ℝ)) * (w : ℝ) = (Q_val : ℝ) * (w : ℝ) ^ 2 := by ring
          have hrhs : ((Q_val : ℝ) * (w : ℝ)) * (4 * (T : ℝ)) =
              4 * ((T : ℝ) * (Q_val : ℝ) * (w : ℝ)) := by ring
          have hstep2 : (Q_val : ℝ) * (w : ℝ) ^ 2 ≤ (Q_val : ℝ) * (ℓ : ℝ) * (w : ℝ) ^ 2 := by
            have heq : (Q_val : ℝ) * (ℓ : ℝ) * (w : ℝ) ^ 2 =
                (ℓ : ℝ) * ((Q_val : ℝ) * (w : ℝ) ^ 2) := by ring
            nlinarith only [hℓ1, hQw2_nn, heq]
          linarith only [hB_step, hstep2, hlhs, hrhs]
        exact le_of_mul_le_mul_left hmul hQw_pos
      have hlog_div_le : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤ Real.logb 2 (n : ℝ) :=
        div_le_self (Real.logb_nonneg (by norm_num) hn1_R) (by linarith only [hlog_ratio_ge2])
      have hc_le : c_out ≤ c_w / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have hdiv_nn : 0 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 ratio :=
        div_nonneg (Real.logb_nonneg (by norm_num) hn1_R) (by linarith only [hlog_ratio_ge2])
      calc
        c_out * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio)
          ≤ (c_w / 4) * Real.logb 2 (n : ℝ) :=
            (mul_le_mul_of_nonneg_right hc_le hdiv_nn).trans
              (mul_le_mul_of_nonneg_left hlog_div_le (by positivity))
        _ ≤ (w : ℝ) / 4 := by linarith only [hw]
        _ ≤ (T : ℝ) := by linarith only [hw_le_4T]
  · -- Case B (`M_val < (4 * B_val) ^ 8`): `w` is already polynomial in `n`, so `1 ≤ T` suffices.
    push Not at hsmall
    have hn_half_le_R8 : (n : ℝ) ^ (δ₀ / 2) ≤ ((R ^ 8 : ℕ) : ℝ) := by
      have h1 : (n : ℝ) ^ (δ₀ / 2) ≤ (M_val : ℝ) := by
        have hone : 1 ≤ (n : ℝ) ^ (δ₀ / 2) := Real.one_le_rpow hn1_R (by positivity)
        linarith only [hc₀_nδ_ge4, hM_cap_ge, hone]
      exact h1.trans (by exact_mod_cast hsmall.le)
    have hR8_le_ratio64 : ((R ^ 8 : ℕ) : ℝ) ≤ ratio ^ 64 := by
      have hw_le_ratio : (w : ℝ) ≤ ratio := by
        dsimp [ratio]; rw [le_div_iff₀ hn_pos]
        have hSR : (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
        have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
        nlinarith only [hSR, hw_nn]
      have hR_le_ratio8 : (R : ℝ) ≤ ratio ^ 8 := by
        have hB_R : (B_val : ℝ) ≤ 16 * (w : ℝ) ^ 4 := by exact_mod_cast hB_le_16w4
        have h64_le : (64 : ℝ) ≤ ratio ^ 4 := by
          calc (64 : ℝ) ≤ 4 ^ 4 := by norm_num
            _ ≤ ratio ^ 4 := pow_le_pow_left₀ (by norm_num) hratio_ge4 4
        have hw4_le : (w : ℝ) ^ 4 ≤ ratio ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg w) hw_le_ratio 4
        dsimp [R]; push_cast
        calc
          4 * (B_val : ℝ) ≤ 64 * (w : ℝ) ^ 4 := by linarith only [hB_R]
          _ ≤ ratio ^ 4 * ratio ^ 4 := mul_le_mul h64_le hw4_le (by positivity) (by positivity)
          _ = ratio ^ 8 := by ring
      push_cast
      calc
        (R : ℝ) ^ 8 ≤ (ratio ^ 8) ^ 8 := pow_le_pow_left₀ (by positivity) hR_le_ratio8 8
        _ = ratio ^ 64 := by rw [← pow_mul]
    have hlog_n_le : δ₀ / 2 * Real.logb 2 (n : ℝ) ≤ 64 * Real.logb 2 ratio := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
        (hn_half_le_R8.trans hR8_le_ratio64)
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_pow, Nat.cast_ofNat] at hle
    have hdiv_le : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤ 128 / δ₀ := by
      rw [div_le_iff₀ (by linarith only [hlog_ratio_ge2])]
      have h1 := (le_div_iff₀ hδ₀_pos).mpr
        (by linarith only [hlog_n_le] : (Real.logb 2 (n : ℝ)) * δ₀ ≤ 128 * Real.logb 2 ratio)
      have h2 : 128 * Real.logb 2 ratio / δ₀ = (128 / δ₀) * Real.logb 2 ratio := by ring
      linarith only [h1, h2]
    have hc_le : c_out ≤ δ₀ / 256 := (min_le_left _ _).trans (min_le_left _ _)
    have hdiv_nn : 0 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 ratio :=
      div_nonneg (Real.logb_nonneg (by norm_num) hn1_R) (by linarith only [hlog_ratio_ge2])
    have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    calc
      c_out * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio)
        ≤ (δ₀ / 256) * (128 / δ₀) :=
          (mul_le_mul_of_nonneg_right hc_le hdiv_nn).trans
            (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
      _ = 1 / 2 := by field_simp [hδ₀_pos.ne']; ring
      _ ≤ 1 := by norm_num
      _ ≤ (T : ℝ) := hT1_R

/-- **Theorem 3 — Cyclic Group (, `intro.tex:58-61`, `LSD.tex:1-28`)**: for
any constants `δ > 0`, `c₁ > 0`, and `c_w > 0`, there exist `c > 0` and `N₀ : ℕ` such that for all
`n ≥ N₀`, moduli `m` with `c₁ * n ^ (1 + δ) ≤ m` (including `m = Θ(n ^ (1 + δ))`), cell counts
`S ≥ n`, and word widths `w ≥ c_w * log₂ n`, every adaptive `(S, w)`-cell-probe scheme solving
`threeSumIndexing (ZMod m) n` within `T` probes satisfies `c * (log₂ n / log₂(S * w / n)) ≤ T`. -/
theorem smallUniverse_threeSum_zmod_lower_bound {δ c₁ c_w : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hcw : 0 < c_w) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n m S w T : ℕ},
      N₀ ≤ n → c₁ * (n : ℝ) ^ (1 + δ) ≤ (m : ℝ) → n ≤ S →
      c_w * Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
      ∀ {D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w},
        D.Solves (threeSumIndexing (ZMod m) n) →
        D.WithinProbes T →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  obtain ⟨c, hc, N₀_core, hcore⟩ := lsd_core_lower_bound hδ hc₁ hcw
  let δ₀ : ℝ := min δ (1 / 4)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let N₀ : ℕ := max N₀_core (Nat.ceil ((4 / c₁) ^ (1 / δ₀)) + 2)
  refine ⟨c, hc, N₀, ?_⟩
  intro n m S w T hn hm_orig hS hw D hSolves hProbes
  have hn_core : N₀_core ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by
    have : Nat.ceil ((4 / c₁) ^ (1 / δ₀)) + 2 ≤ n := (le_max_right _ _).trans hn
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm : c₁ * (n : ℝ) ^ (1 + δ₀) ≤ (m : ℝ) := by
    have hrpow : (n : ℝ) ^ (1 + δ₀) ≤ (n : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (by dsimp [δ₀]; linarith [min_le_left δ (1 / 4)])
    exact (mul_le_mul_of_nonneg_left hrpow hc₁.le).trans hm_orig
  have hn_δ₀_gt : 4 / c₁ < (n : ℝ) ^ δ₀ := by
    have h1 : Nat.ceil ((4 / c₁) ^ (1 / δ₀)) + 2 ≤ n := (le_max_right _ _).trans hn
    have h2 : (4 / c₁) ^ (1 / δ₀) < (n : ℝ) := by
      have := Nat.le_ceil ((4 / c₁) ^ (1 / δ₀))
      have h1R : (Nat.ceil ((4 / c₁) ^ (1 / δ₀)) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h3 : ((4 / c₁) ^ (1 / δ₀)) ^ δ₀ < (n : ℝ) ^ δ₀ :=
      Real.rpow_lt_rpow (by positivity) h2 hδ₀_pos
    rwa [← Real.rpow_mul (by positivity),
      show (1 / δ₀) * δ₀ = 1 by field_simp [hδ₀_pos.ne'], Real.rpow_one] at h3
  have hm_split : (n : ℝ) ^ (1 + δ₀) = (n : ℝ) * (n : ℝ) ^ δ₀ := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have h4n_le_m : 4 * (n : ℝ) ≤ (m : ℝ) := by
    have h4 : 4 < (n : ℝ) ^ δ₀ * c₁ := (div_lt_iff₀ hc₁).mp hn_δ₀_gt
    rw [hm_split] at hm
    nlinarith only [h4, hm, hn_pos]
  have hm_ge2n : 2 * n ≤ m := by
    have : (2 * n : ℝ) ≤ (m : ℝ) := by linarith only [h4n_le_m, hn_pos]
    exact_mod_cast this
  have : NeZero m := ⟨by omega⟩
  have hT1 : 1 ≤ T :=
    one_le_probes_of_solves_threeSumIndexing hn1 (by rw [ZMod.card]; exact hm_ge2n) hSolves hProbes
  refine hcore hn_core hS hw hT1 fun {b₀ ℓ Q} _hb₀2 _hℓ6 hQ1 hQℓB hcap ↦ ?_
  let B : ℕ := 2 ^ (4 * b₀)
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hB_cast : (B : ℝ) = (2 : ℝ) ^ (4 * b₀) := by dsimp [B]; push_cast; rfl
  have hcapB : (4 * (B : ℝ)) ^ (ℓ + 2) ≤ min c₁ 1 / 16 * (n : ℝ) ^ δ₀ := by rwa [hB_cast]
  have hn₂ : ℓ * B ^ (ℓ - 1) ≤ n := by
    have h1 : ℓ * B ^ (ℓ - 1) ≤ (4 * B) ^ (ℓ + 2) := by
      have hℓ_pow : ℓ ≤ 4 ^ (ℓ + 2) :=
        Nat.lt_two_pow_self.le.trans
          ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) ℓ).trans
            (Nat.pow_le_pow_right (by norm_num : 0 < 4) (by omega)))
      calc ℓ * B ^ (ℓ - 1) ≤ 4 ^ (ℓ + 2) * B ^ (ℓ + 2) :=
            Nat.mul_le_mul hℓ_pow (Nat.pow_le_pow_right hB1 (by omega))
        _ = (4 * B) ^ (ℓ + 2) := (mul_pow 4 B (ℓ + 2)).symm
    have h2 : (4 * (B : ℝ)) ^ (ℓ + 2) ≤ (n : ℝ) := by
      have hn_le1 : (n : ℝ) ^ δ₀ ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          ((min_le_right δ (1 / 4)).trans (by norm_num))
      rw [Real.rpow_one] at hn_le1
      have hmin1 : min c₁ 1 ≤ 1 := min_le_right c₁ 1
      have hrhs : min c₁ 1 / 16 * (n : ℝ) ^ δ₀ ≤ (n : ℝ) := by
        have hnδ_nn : 0 ≤ (n : ℝ) ^ δ₀ := by positivity
        nlinarith only [hn_le1, hmin1, hnδ_nn]
      exact hcapB.trans hrhs
    have h2_cast : (((4 * B) ^ (ℓ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; exact h2
    have h2_nat : (4 * B) ^ (ℓ + 2) ≤ n := Nat.cast_le.mp h2_cast
    exact h1.trans h2_nat
  have hm_bound : 4 * Q * (2 * B + 1) ^ (ℓ + 1) + 2 * n ≤ m := by
    have hQ_le : Q ≤ n := (Nat.le_mul_of_pos_right Q (by positivity : 0 < ℓ * B)).trans
      (by rwa [mul_assoc] at hQℓB)
    have h2B1_le : 2 * B + 1 ≤ 4 * B := by omega
    have hpow_le : (2 * B + 1) ^ (ℓ + 1) ≤ (4 * B) ^ (ℓ + 2) :=
      (Nat.pow_le_pow_left h2B1_le (ℓ + 1)).trans
        (Nat.pow_le_pow_right (by positivity) (by omega))
    have hterm1 : ((4 * Q * (2 * B + 1) ^ (ℓ + 1) : ℕ) : ℝ) ≤ c₁ / 2 * (n : ℝ) ^ (1 + δ₀) := by
      have hnat : 4 * Q * (2 * B + 1) ^ (ℓ + 1) ≤ 4 * n * (4 * B) ^ (ℓ + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hQ_le) hpow_le
      have hR : ((4 * Q * (2 * B + 1) ^ (ℓ + 1) : ℕ) : ℝ) ≤
          4 * (n : ℝ) * (4 * (B : ℝ)) ^ (ℓ + 2) := by
        calc
          ((4 * Q * (2 * B + 1) ^ (ℓ + 1) : ℕ) : ℝ)
            ≤ ((4 * n * (4 * B) ^ (ℓ + 2) : ℕ) : ℝ) := by exact_mod_cast hnat
          _ = 4 * (n : ℝ) * (4 * (B : ℝ)) ^ (ℓ + 2) := by push_cast; ring
      have hmin_c₁ : min c₁ 1 ≤ c₁ := min_le_left c₁ 1
      rw [hm_split]
      calc
        ((4 * Q * (2 * B + 1) ^ (ℓ + 1) : ℕ) : ℝ)
          ≤ 4 * (n : ℝ) * (min c₁ 1 / 16 * (n : ℝ) ^ δ₀) :=
            hR.trans (mul_le_mul_of_nonneg_left hcapB (by positivity))
        _ = (min c₁ 1 / 4) * ((n : ℝ) * (n : ℝ) ^ δ₀) := by ring
        _ ≤ c₁ / 2 * ((n : ℝ) * (n : ℝ) ^ δ₀) :=
            mul_le_mul_of_nonneg_right (by linarith only [hmin_c₁, hc₁]) (by positivity)
    have hterm2 : 2 * (n : ℝ) ≤ c₁ / 2 * (n : ℝ) ^ (1 + δ₀) := by
      have h4 : 4 < (n : ℝ) ^ δ₀ * c₁ := (div_lt_iff₀ hc₁).mp hn_δ₀_gt
      rw [hm_split]
      nlinarith only [h4, hn_pos]
    have hsum_R : ((4 * Q * (2 * B + 1) ^ (ℓ + 1) + 2 * n : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul (2 : ℕ) n, Nat.cast_ofNat]
      linarith only [hterm1, hterm2, hm]
    exact_mod_cast hsum_R
  exact exists_blocked_lsd_protocol_of_zmod_threeSum hB1 hQ1 hQℓB hn₂ hm_bound hSolves hProbes

/-- **Theorem 3 — XOR Group (, `intro.tex:58-61`, `LSD.tex:3, 27-28`)**:
for any constants `δ > 0`, `c₁ > 0`, and `c_w > 0`, there exist `c > 0` and `N₀ : ℕ` such that for
all `n ≥ N₀`, bit-lengths `L` with `c₁ * n ^ (1 + δ) ≤ 2 ^ L` (including
`L = (1 + δ) * log₂ n + O(1)`), cell counts `S ≥ n`, and word widths `w ≥ c_w * log₂ n`, every
adaptive `(S, w)`-cell-probe scheme solving `threeSumIndexing (Fin L → ZMod 2) n` within `T` probes
satisfies `c * (log₂ n / log₂(S * w / n)) ≤ T`. -/
theorem smallUniverse_threeSum_xor_lower_bound {δ c₁ c_w : ℝ}
    (hδ : 0 < δ) (hc₁ : 0 < c₁) (hcw : 0 < c_w) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n L S w T : ℕ},
      N₀ ≤ n → c₁ * (n : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ L → n ≤ S →
      c_w * Real.logb 2 (n : ℝ) ≤ (w : ℝ) →
      ∀ {D : StaticScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool S w},
        D.Solves (threeSumIndexing (Fin L → ZMod 2) n) →
        D.WithinProbes T →
        c * (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  obtain ⟨c, hc, N₀_core, hcore⟩ := lsd_core_lower_bound hδ hc₁ hcw
  let δ₀ : ℝ := min δ (1 / 4)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let N₀ : ℕ := max N₀_core (Nat.ceil ((4 / c₁) ^ (1 / δ₀)) + 2)
  refine ⟨c, hc, N₀, ?_⟩
  intro n L S w T hn hL_orig hS hw D hSolves hProbes
  have hn_core : N₀_core ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by
    have : Nat.ceil ((4 / c₁) ^ (1 / δ₀)) + 2 ≤ n := (le_max_right _ _).trans hn
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pow : c₁ * (n : ℝ) ^ (1 + δ₀) ≤ (2 : ℝ) ^ L := by
    have hrpow : (n : ℝ) ^ (1 + δ₀) ≤ (n : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
        (by dsimp [δ₀]; linarith [min_le_left δ (1 / 4)])
    exact (mul_le_mul_of_nonneg_left hrpow hc₁.le).trans hL_orig
  have hn_δ₀_gt : 4 / c₁ < (n : ℝ) ^ δ₀ := by
    have h1 : Nat.ceil ((4 / c₁) ^ (1 / δ₀)) + 2 ≤ n := (le_max_right _ _).trans hn
    have h2 : (4 / c₁) ^ (1 / δ₀) < (n : ℝ) := by
      have := Nat.le_ceil ((4 / c₁) ^ (1 / δ₀))
      have h1R : (Nat.ceil ((4 / c₁) ^ (1 / δ₀)) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h3 := Real.rpow_lt_rpow (by positivity) h2 hδ₀_pos
    rwa [← Real.rpow_mul (by positivity),
      show (1 / δ₀) * δ₀ = 1 by field_simp [hδ₀_pos.ne'], Real.rpow_one] at h3
  have hm_split : (n : ℝ) ^ (1 + δ₀) = (n : ℝ) * (n : ℝ) ^ δ₀ := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have h4n_le_2L : 4 * (n : ℝ) ≤ (2 : ℝ) ^ L := by
    have h4 : 4 < (n : ℝ) ^ δ₀ * c₁ := (div_lt_iff₀ hc₁).mp hn_δ₀_gt
    rw [hm_split] at hL_pow
    nlinarith only [h4, hL_pow, hn_pos]
  have h4n_nat : 4 * n ≤ 2 ^ L := by exact_mod_cast h4n_le_2L
  have hL_ge2 : 2 ≤ L := by
    by_contra hlt
    have : L = 0 ∨ L = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hn_pow : n ≤ 2 ^ (L - 2) := by
    have h2L : 2 ^ L = 4 * 2 ^ (L - 2) := by
      calc
        2 ^ L = 2 ^ ((L - 2) + 2) := by congr 1; omega
        _ = 2 ^ (L - 2) * 2 ^ 2 := pow_add 2 (L - 2) 2
        _ = 4 * 2 ^ (L - 2) := by ring
    omega
  have hcard_xor : Fintype.card (Fin L → ZMod 2) = 2 ^ L := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hT1 : 1 ≤ T :=
    one_le_probes_of_solves_threeSumIndexing hn1 (by rw [hcard_xor]; omega) hSolves hProbes
  refine hcore hn_core hS hw hT1 fun {b₀ ℓ Q} _hb₀2 _hℓ6 hQ1 hQℓB hcap ↦ ?_
  let B : ℕ := 2 ^ (4 * b₀)
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hB_cast : (B : ℝ) = (2 : ℝ) ^ (4 * b₀) := by dsimp [B]; push_cast; rfl
  have hcapB : (4 * (B : ℝ)) ^ (ℓ + 2) ≤ min c₁ 1 / 16 * (n : ℝ) ^ δ₀ := by rwa [hB_cast]
  let r_b : ℕ := 4 * b₀ + 1
  have hr_b : B + 1 ≤ 2 ^ r_b := by
    dsimp [B, r_b]; rw [pow_succ]; omega
  have hn₂ : ℓ * B ^ (ℓ - 1) ≤ n := by
    have h1 : ℓ * B ^ (ℓ - 1) ≤ (4 * B) ^ (ℓ + 2) := by
      have hℓ_pow : ℓ ≤ 4 ^ (ℓ + 2) :=
        Nat.lt_two_pow_self.le.trans
          ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) ℓ).trans
            (Nat.pow_le_pow_right (by norm_num : 0 < 4) (by omega)))
      calc ℓ * B ^ (ℓ - 1) ≤ 4 ^ (ℓ + 2) * B ^ (ℓ + 2) :=
            Nat.mul_le_mul hℓ_pow (Nat.pow_le_pow_right hB1 (by omega))
        _ = (4 * B) ^ (ℓ + 2) := (mul_pow 4 B (ℓ + 2)).symm
    have h2 : (4 * (B : ℝ)) ^ (ℓ + 2) ≤ (n : ℝ) := by
      have hn_le1 : (n : ℝ) ^ δ₀ ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          ((min_le_right δ (1 / 4)).trans (by norm_num))
      rw [Real.rpow_one] at hn_le1
      have hmin1 : min c₁ 1 ≤ 1 := min_le_right c₁ 1
      have hrhs : min c₁ 1 / 16 * (n : ℝ) ^ δ₀ ≤ (n : ℝ) := by
        have hnδ_nn : 0 ≤ (n : ℝ) ^ δ₀ := by positivity
        nlinarith only [hn_le1, hmin1, hnδ_nn]
      exact hcapB.trans hrhs
    have h2_cast : (((4 * B) ^ (ℓ + 2) : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; exact h2
    exact h1.trans (Nat.cast_le.mp h2_cast)
  have hL_bound : Nat.clog 2 Q + 2 + ℓ * r_b ≤ L := by
    let E_bits : ℕ := Nat.clog 2 Q + 2 + ℓ * r_b
    suffices h2_le : 2 ^ E_bits ≤ 2 ^ L from
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2_le
    have hQ_le : Q ≤ n := (Nat.le_mul_of_pos_right Q (by positivity : 0 < ℓ * B)).trans
      (by rwa [mul_assoc] at hQℓB)
    have hclog_le : 2 ^ Nat.clog 2 Q ≤ 2 * Q := by
      rcases eq_or_lt_of_le hQ1 with rfl | hQ_gt1
      · simp
      · have hcpos : 1 ≤ Nat.clog 2 Q := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (Nat.clog 2 Q - 1) < Q := Nat.pow_pred_clog_lt_self 2 (by omega)
        have heq : 2 ^ Nat.clog 2 Q = 2 * 2 ^ (Nat.clog 2 Q - 1) := by
          conv_lhs => rw [show Nat.clog 2 Q = (Nat.clog 2 Q - 1) + 1 by omega, pow_succ']
        omega
    have h2rb : 2 ^ (ℓ * r_b) ≤ (4 * B) ^ (ℓ + 2) := by
      dsimp [r_b]
      rw [mul_comm ℓ (4 * b₀ + 1), pow_mul]
      have hbase : 2 ^ (4 * b₀ + 1) ≤ 4 * B := by dsimp [B]; rw [pow_succ]; omega
      exact (Nat.pow_le_pow_left hbase ℓ).trans
        (Nat.pow_le_pow_right (by positivity) (by omega))
    have h2E : 2 ^ E_bits ≤ 8 * n * (4 * B) ^ (ℓ + 2) := by
      dsimp [E_bits]
      rw [pow_add, pow_add]
      calc
        2 ^ Nat.clog 2 Q * 2 ^ 2 * 2 ^ (ℓ * r_b)
          ≤ (2 * Q) * 4 * (4 * B) ^ (ℓ + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul hclog_le (by norm_num)) h2rb
        _ = 8 * Q * (4 * B) ^ (ℓ + 2) := by ring
        _ ≤ 8 * n * (4 * B) ^ (ℓ + 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hQ_le)
    have h8_le_2L : ((8 * n * (4 * B) ^ (ℓ + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
      have hmin_c₁ : min c₁ 1 ≤ c₁ := min_le_left c₁ 1
      rw [hm_split] at hL_pow
      calc
        ((8 * n * (4 * B) ^ (ℓ + 2) : ℕ) : ℝ)
          = 8 * (n : ℝ) * (4 * (B : ℝ)) ^ (ℓ + 2) := by push_cast; ring
        _ ≤ 8 * (n : ℝ) * (min c₁ 1 / 16 * (n : ℝ) ^ δ₀) :=
            mul_le_mul_of_nonneg_left hcapB (by positivity)
        _ = (min c₁ 1 / 2) * ((n : ℝ) * (n : ℝ) ^ δ₀) := by ring
        _ ≤ c₁ * ((n : ℝ) * (n : ℝ) ^ δ₀) :=
            mul_le_mul_of_nonneg_right (by linarith only [hmin_c₁, hc₁]) (by positivity)
        _ ≤ (2 : ℝ) ^ L := hL_pow
    have h8_cast : ((8 * n * (4 * B) ^ (ℓ + 2) : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_pow (2 : ℕ) L, Nat.cast_ofNat]
      exact h8_le_2L
    exact h2E.trans (Nat.cast_le.mp h8_cast)
  exact exists_blocked_lsd_protocol_of_xor_threeSum hr_b hQℓB hn₂ hL_bound hn_pow hSolves hProbes

/-- **Joint Non-Vacuity Witness for Theorem 3 (Cyclic Group, `δ = 1 / 2`)**: for `δ = 1 / 2`,
`c₁ = 1`, and `c_w = 1`, at any threshold `N₀`, choosing `k = max N₀ 2`, `n = k ^ 2`, `m = k ^ 3`
(`m = n ^ (3 / 2)`), `S = m`, `w = n`, and `T = 1` simultaneously satisfies all hypotheses of
`smallUniverse_threeSum_zmod_lower_bound`. -/
theorem exists_smallUniverse_threeSum_zmod_witness (N₀ : ℕ) :
    ∃ (n m S w T : ℕ) (D : StaticScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool S w),
      N₀ ≤ n ∧ (1 : ℝ) * (n : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ (m : ℝ) ∧ n ≤ S ∧
        (1 : ℝ) * Real.logb 2 (n : ℝ) ≤ (w : ℝ) ∧
        D.Solves (threeSumIndexing (ZMod m) n) ∧ D.WithinProbes T := by
  let k : ℕ := max N₀ 2
  let n : ℕ := k ^ 2
  let m : ℕ := k ^ 3
  have hk2 : 2 ≤ k := le_max_right N₀ 2
  have hn_pos : 0 < n := by positivity
  have hm_pos : 0 < m := by positivity
  have : NeZero m := ⟨hm_pos.ne'⟩
  let e : ZMod m ≃ Fin m := (ZMod.finEquiv m).toEquiv.symm
  let N : NonAdaptiveScheme (ThreeSumInput (ZMod m) n) (ZMod m) Bool m n 1 :=
    NonAdaptiveScheme.ofTuple
      (fun x i _ ↦ threeSumIndexing (ZMod m) n x (e.symm i))
      (fun z _ ↦ e z)
      (fun _ ρ ↦ ρ 0 ⟨0, hn_pos⟩)
  refine ⟨n, m, m, n, 1, N.toStaticScheme, ?_, ?_, ?_, ?_,
    N.solves_toStaticScheme_iff.mpr ?_, N.withinProbes_toStaticScheme⟩
  · have : k ≤ n := by dsimp [n]; nlinarith
    exact (le_max_left N₀ 2).trans this
  · dsimp [n, m]
    rw [one_mul, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (k : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg k),
      show ((2 : ℕ) : ℝ) * (1 + 1 / 2) = ((3 : ℕ) : ℝ) by push_cast; norm_num,
      Real.rpow_natCast]
  · dsimp [n, m]
    calc k ^ 2 = k ^ 2 * 1 := (mul_one _).symm
      _ ≤ k ^ 2 * k := Nat.mul_le_mul_left _ (by omega)
      _ = k ^ 3 := by ring
  · rw [one_mul]
    have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  · rw [NonAdaptiveScheme.solves_iff]; intro x z; simp [N]

/-- **Joint Non-Vacuity Witness for Theorem 3 (XOR Group, `δ = 1 / 2`)**: for `δ = 1 / 2`,
`c₁ = 1`, and `c_w = 1`, at any threshold `N₀`, choosing `k = max N₀ 2`, `n = 2 ^ (2 * k)`,
`L = 3 * k` (`2 ^ L = n ^ (3 / 2)`), `S = 2 ^ L`, `w = n`, and `T = 1` simultaneously satisfies
all hypotheses of `smallUniverse_threeSum_xor_lower_bound`. -/
theorem exists_smallUniverse_threeSum_xor_witness (N₀ : ℕ) :
    ∃ (n L S w T : ℕ)
      (D : StaticScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool S w),
      N₀ ≤ n ∧ (1 : ℝ) * (n : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ L ∧ n ≤ S ∧
        (1 : ℝ) * Real.logb 2 (n : ℝ) ≤ (w : ℝ) ∧
        D.Solves (threeSumIndexing (Fin L → ZMod 2) n) ∧ D.WithinProbes T := by
  let k : ℕ := max N₀ 2
  let n : ℕ := 2 ^ (2 * k)
  let L : ℕ := 3 * k
  have hk2 : 2 ≤ k := le_max_right N₀ 2
  have hn_pos : 0 < n := Nat.two_pow_pos (2 * k)
  have hcard : Fintype.card (Fin L → ZMod 2) = 2 ^ L := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let e : (Fin L → ZMod 2) ≃ Fin (2 ^ L) :=
    (Fintype.equivFin (Fin L → ZMod 2)).trans (finCongr hcard)
  let N : NonAdaptiveScheme (ThreeSumInput (Fin L → ZMod 2) n) (Fin L → ZMod 2) Bool (2 ^ L) n 1 :=
    NonAdaptiveScheme.ofTuple
      (fun x i _ ↦ threeSumIndexing (Fin L → ZMod 2) n x (e.symm i))
      (fun z _ ↦ e z)
      (fun _ ρ ↦ ρ 0 ⟨0, hn_pos⟩)
  refine ⟨n, L, 2 ^ L, n, 1, N.toStaticScheme, ?_, ?_, ?_, ?_,
    N.solves_toStaticScheme_iff.mpr ?_, N.withinProbes_toStaticScheme⟩
  · have : 2 * k ≤ n := Nat.lt_two_pow_self.le
    exact (le_max_left N₀ 2).trans (by omega)
  · dsimp [n, L]
    rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (2 * k),
      ← Real.rpow_mul (by norm_num),
      show ((2 * k : ℕ) : ℝ) * (1 + 1 / 2) = ((3 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  · dsimp [n, L]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [one_mul]
    have hlt : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlt
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
  · rw [NonAdaptiveScheme.solves_iff]; intro x z; simp [N]

end SmallUniverseTheorems

end Papers.arxiv_2203_09334
