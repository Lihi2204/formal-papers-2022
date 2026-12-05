module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.LargeDegreeSMLBinary
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# VNP Membership for the Appendix E Large-Degree Set-Multilinear Hard Family

Formalization of the explicitness / `VNP K` membership claim in Appendix E (`app_sml.tex:9-21`)
of `arXiv:2211.07691` over **every** field `K` (including characteristic `2`):

- `smlHardFamily`: the polynomial family `n ↦ rename eX (smlHardPoly K (h_fn n) (d_fn n))` for any
  schedule `(h_fn, d_fn)` with `15 ≤ h_fn n`, `1 ≤ d_fn n ≤ 2 ^ h_fn n`, and polynomially bounded
  `2 ^ h_fn n` (for instance `h_fn n = max 15 (Nat.log 2 n)` and `d_fn n = 2 ^ h_fn n`).
- `smlHardFamily_mem_VNP`: `smlHardFamily K h_fn d_fn ∈ VNP K`, proved via an explicit polynomial-
  size, polynomial-degree witness polynomial `smlVNPWitnessPoly` checking
  `rank_A(m_+) = rank_B(m_-)`
  by ripple-carry binary Horner evaluation over `{0, 1}` witnesses, combined with `VP.of_synthesis`.
- `smlHardDiagFamily` and `smlHardDiagFamily_mem_VNP`: specialization to the diagonal schedule
  `d = n = 2 ^ h` achieving the `N^{Ω(N^{1/4})}` lower bound (`sml_depth_two_lb_diag`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Arithmetic-circuit synthesis helpers over `Cslib.Circuits.arithSignature K` -/

section VNPProof

variable {K : Type*} [Field K]

/-- `booleanSum` of `smlVNPWitnessPoly` equals `rename eX (smlHardPoly K h d)` over **any** field
`K`. -/
private theorem booleanSum_smlVNPWitnessPoly {h d : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h)
    (eX : SMLVar h d ≃ Fin (Fintype.card (SMLVar h d)))
    (eW : SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card ≃
      Fin (Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) :
    booleanSum _ (smlVNPWitnessPoly K h d eX eW) = rename eX (smlHardPoly K h d) := by
  classical
  obtain ⟨_, _, hn0_1, hn0_le⟩ := smlNegSize_spec hh hd1 hdn
  let a := (smlPosBlocks h d).card
  let b := (smlNegBlocks h d).card
  let L := a * h
  let n₀ := smlNegSize h d
  let N := Fintype.card (SMLVar h d)
  let M := Fintype.card (SMLWitnessIdx h a b)
  let evalW (w : Fin M → Bool) : MvPolynomial (Fin N) K :=
    projection (booleanAssignment w) (smlVNPWitnessPoly K h d eX eW)
  let R := (2 ^ h) ^ a
  let Csz := n₀ ^ b
  have hpowL : 2 ^ L = R := by dsimp only [L, R]; rw [mul_comm a h, pow_mul]
  let mkWit (r : Fin (min R Csz)) : Fin M → Bool := fun idx =>
    let rv : ℕ := r.1
    let vDig (q : Fin b) : Fin n₀ :=
      (baseRankEquiv n₀ b).symm ⟨rv, lt_of_lt_of_le r.2 (min_le_right _ _)⟩ q
    let recS (q : ℕ) : ℕ :=
      if hqb : q ≤ b then
        baseRank n₀ (fun j : Fin q => vDig ⟨j.1, by omega⟩)
      else 0
    let recT (q : Fin b) (j : ℕ) : ℕ :=
      (vDig q).1 + recS q.1 * (∑ u ∈ Finset.range j, if n₀.testBit u then 2 ^ u else 0)
    match eW.symm idx with
    | .inl t => rv.testBit t.1
    | .inr (.inl (q, t)) => (vDig q).1.testBit t.1
    | .inr (.inr (.inl (q, j, t))) => (recT q (j.1 + 1)).testBit t.1
    | .inr (.inr (.inr (q, j, t))) =>
      let op1B : Fin L → Bool := fun u =>
        if j.1 = 0 then if hu : u.1 < h then (vDig q).1.testBit u.1 else false
        else (recT q j.1).testBit u.1
      let op2B : Fin L → Bool := fun u =>
        if n₀.testBit j.1 then if j.1 ≤ u.1 then (recS q.1).testBit (u.1 - j.1) else false
        else false
      decide ((0 : ℕ) <
        ((∑ u : Fin t.1, if op1B ⟨u.1, lt_trans u.2 t.2⟩ then (2 ^ u.1 : ℕ) else 0) +
         (∑ u : Fin t.1, if op2B ⟨u.1, lt_trans u.2 t.2⟩ then (2 ^ u.1 : ℕ) else 0)) / 2 ^ t.1)
  have hmkWit_inj : Function.Injective mkWit := by
    intro r₁ r₂ heq
    have hbits : (fun t : Fin L => r₁.1.testBit t.1) = fun t : Fin L => r₂.1.testBit t.1 := by
      funext t
      have ht := congrFun heq (eW (Sum.inl t))
      simpa [mkWit] using ht
    have h1 := bitsToNat_nat_testBit
      (lt_of_lt_of_le r₁.2 (by rw [hpowL]; exact min_le_left _ _))
    have h2 := bitsToNat_nat_testBit
      (lt_of_lt_of_le r₂.2 (by rw [hpowL]; exact min_le_left _ _))
    exact Fin.ext (by rw [← h1, hbits, h2])
  have hn0_bits : ∑ u ∈ Finset.range (h + 1), (if n₀.testBit u then 2 ^ u else 0) = n₀ := by
    have hlt : n₀ < 2 ^ (h + 1) := by rw [pow_succ]; omega
    have h1 := bitsToNat_nat_testBit hlt
    rw [bitsToNat_eq_sum,
      Fin.sum_univ_eq_sum_range (fun u => if n₀.testBit u then 2 ^ u else 0)] at h1
    exact h1
  have ha1 : 1 ≤ a := smlPosBlocks_card_pos hd1
  have hhL : h ≤ L := Nat.le_mul_of_pos_left h ha1
  have hevalW_eq : ∀ w : Fin M → Bool,
      evalW w =
        if hex : ∃ r : Fin (min R Csz), w = mkWit r then
          let r := hex.choose
          monomial (Finsupp.mapDomain eX
            (blockMonomial Sigma.fst (smlPosBlocks h d)
                ((smlPosRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩) +
             blockMonomial Sigma.fst (smlNegBlocks h d)
                ((smlNegRank h d).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩))) (1 : K)
        else 0 := by
    intro w
    let eB : Fin L → Bool := fun t => w (eW (Sum.inl t))
    let vB : Fin b → Fin h → Bool := fun q t => w (eW (Sum.inr (Sum.inl (q, t))))
    let tB : Fin b → Fin (h + 1) → Fin L → Bool := fun q j t =>
      w (eW (Sum.inr (Sum.inr (Sum.inl (q, j, t)))))
    let cB : Fin b → Fin (h + 1) → Fin L → Bool := fun q j t =>
      w (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t)))))
    let sB (q : ℕ) (hq : q ≤ b) (t : Fin L) : Bool :=
      if hq0 : q = 0 then false else tB ⟨q - 1, by omega⟩ ⟨h, Nat.lt_succ_self h⟩ t
    let op1B (q : Fin b) (j : Fin (h + 1)) (t : Fin L) : Bool :=
      if hj0 : j.1 = 0 then if ht : t.1 < h then vB q ⟨t.1, ht⟩ else false
      else tB q ⟨j.1 - 1, by omega⟩ t
    let op2B (q : Fin b) (j : Fin (h + 1)) (t : Fin L) : Bool :=
      if n₀.testBit j.1 then
        if htj : j.1 ≤ t.1 then sB q.1 q.2.le ⟨t.1 - j.1, by omega⟩ else false
      else false
    have hproj_x : ∀ u : SMLVar h d,
        projection (booleanAssignment w)
          (X (Fin.castAdd M (eX u)) : MvPolynomial (Fin (N + M)) K) = X (eX u) :=
      fun u => by simp [booleanAssignment]
    have hproj_w : ∀ idx : SMLWitnessIdx h a b,
        projection (booleanAssignment w)
          (X (Fin.natAdd N (eW idx)) : MvPolynomial (Fin (N + M)) K) =
          if w (eW idx) then 1 else 0 := fun idx => by
      simp only [projection_X, booleanAssignment, Fin.append_right, Sum.elim_inr]
      cases w (eW idx) <;> simp
    have hproj_bm : ∀ (bit : Bool) (u : MvPolynomial (Fin (N + M)) K) (ub : Bool),
        projection (booleanAssignment w) u = (if ub then 1 else 0) →
        projection (booleanAssignment w) (bitMatch bit u) = if bit = ub then 1 else 0 := by
      intro bit u ub hu
      cases bit
      · change projection (booleanAssignment w) (1 - u) = _
        rw [map_sub, map_one, hu]; cases ub <;> simp
      · change projection (booleanAssignment w) u = _
        rw [hu]; cases ub <;> simp
    have hproj_sB : ∀ (q : ℕ) (hq : q ≤ b) (t : Fin L),
        projection (booleanAssignment w)
          (if hq0 : q = 0 then (0 : MvPolynomial (Fin (N + M)) K)
           else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl
             (⟨q - 1, by omega⟩, ⟨h, Nat.lt_succ_self h⟩, t))))))) =
        if sB q hq t then 1 else 0 := by
      intro q hq t; by_cases hq0 : q = 0 <;> simp [sB, tB, hq0, hproj_w]
    have hproj_op1 : ∀ q j t,
        projection (booleanAssignment w)
          (if hj0 : j.1 = 0 then
            if ht : t.1 < h then X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩)))))
            else (0 : MvPolynomial (Fin (N + M)) K)
           else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, ⟨j.1 - 1, by omega⟩, t))))))) =
        if op1B q j t then 1 else 0 := by
      intro q j t
      by_cases hj0 : j.1 = 0
      · by_cases ht : t.1 < h
        · simp only [hj0, ht, ↓reduceDIte, op1B, hproj_w]; rfl
        · simp only [hj0, ht, ↓reduceDIte, op1B, map_zero, Bool.false_eq_true, ↓reduceIte]
      · simp only [hj0, ↓reduceDIte, op1B, hproj_w]; rfl
    have hproj_op2 : ∀ q j t,
        projection (booleanAssignment w)
          (if n₀.testBit j.1 then
            if htj : j.1 ≤ t.1 then
              (if hq0 : q.1 = 0 then (0 : MvPolynomial (Fin (N + M)) K)
               else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                 ⟨h, Nat.lt_succ_self h⟩, ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
            else 0
           else 0) =
        if op2B q j t then 1 else 0 := by
      intro q j t
      by_cases h1 : n₀.testBit j.1 <;> by_cases h2 : j.1 ≤ t.1 <;> by_cases h3 : q.1 = 0 <;>
        simp [op2B, sB, tB, h1, h2, h3, hproj_w]
    let Padd : Prop :=
      ∀ q : Fin b, ∀ j : Fin (h + 1),
        (∀ hL0 : 0 < L, cB q j ⟨0, hL0⟩ = false) ∧
        ∀ t : Fin L, (op1B q j t).toNat + (op2B q j t).toNat + (cB q j t).toNat =
          (tB q j t).toNat + 2 * (if ht : t.1 + 1 < L then (cB q j ⟨t.1 + 1, ht⟩).toNat else 0)
    let PnoOv : Prop :=
      ∀ q : Fin b, ∀ j : Fin (h + 1), ∀ t : Fin L,
        n₀.testBit j.1 → L ≤ t.1 + j.1 → sB q.1 q.2.le t = false
    let Peq : Prop := ∀ t : Fin L, sB b le_rfl t = eB t
    let Valid : Prop := (∀ q : Fin b, bitsToNat (vB q) < n₀) ∧ Padd ∧ PnoOv ∧ Peq
    have hValid_iff : Valid ↔ ∃ r : Fin (min R Csz), w = mkWit r := by
      constructor
      · intro ⟨hv_lt, hadd, hnoOv, heq⟩
        let vDig : Fin b → Fin n₀ := fun q => ⟨bitsToNat (vB q), hv_lt q⟩
        have hhorner : ∀ q (hq : q ≤ b),
            bitsToNat (sB q hq) = baseRank n₀ (fun i : Fin q => vDig ⟨i.1, by omega⟩) ∧
            ∀ (q' : Fin b), q'.1 < q → ∀ j : Fin (h + 1),
              bitsToNat (tB q' j) =
                (vDig q').1 +
                  baseRank n₀ (fun i : Fin q'.1 => vDig ⟨i.1, by omega⟩) *
                    (∑ u ∈ Finset.range (j.1 + 1), if n₀.testBit u then 2 ^ u else 0) := by
          intro q
          induction q with
          | zero =>
            intro _; refine ⟨by simp [sB, bitsToNat_false, baseRank_zero], fun q' hq' => by omega⟩
          | succ q ih =>
            intro hqb
            obtain ⟨hs_prev, ht_prev⟩ := ih (by omega)
            let qF : Fin b := ⟨q, by omega⟩
            have hTstep : ∀ (j : ℕ) (hj : j ≤ h),
                bitsToNat (tB qF ⟨j, by omega⟩) =
                  (vDig qF).1 + bitsToNat (sB q (by omega)) *
                    (∑ u ∈ Finset.range (j + 1), if n₀.testBit u then 2 ^ u else 0) := by
              intro j
              induction j with
              | zero =>
                intro _
                have hrip := (ripple_adder_spec _ _ _ _ (hadd qF 0).1 (hadd qF 0).2).1
                have hop1 : bitsToNat (op1B qF 0) = (vDig qF).1 := by
                  dsimp only [op1B, vDig]
                  rw [bitsToNat_eq_sum, bitsToNat_eq_sum]
                  calc ∑ t : Fin L,
                          (if (if ht : t.1 < h then vB qF ⟨t.1, ht⟩ else false) then 2 ^ t.1 else 0)
                      = ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.1 < h),
                          if (if ht : t.1 < h then vB qF ⟨t.1, ht⟩ else false) then 2 ^ t.1
                          else 0 := by
                        symm
                        refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnt => ?_
                        have : ¬ t.1 < h := by simpa using hnt
                        simp [this]
                    _ = ∑ t : Fin h, if vB qF t then 2 ^ t.1 else 0 := by
                        symm
                        refine Finset.sum_nbij
                          (fun t : Fin h => (⟨t.1, lt_of_lt_of_le t.2 hhL⟩ : Fin L))
                          (fun t _ => by simp)
                          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L → ℕ) h))
                          (fun u hu => ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _,
                            Fin.ext rfl⟩)
                          (fun t _ => by simp)
                have hop2 : bitsToNat (op2B qF 0) =
                    bitsToNat (sB q (by omega)) * (if n₀.testBit 0 then 1 else 0) := by
                  dsimp only [op2B]
                  rw [bitsToNat_eq_sum, bitsToNat_eq_sum]
                  by_cases hb0 : n₀.testBit 0
                  · simp only [hb0, Fin.val_zero, Nat.zero_le, ↓reduceDIte, ↓reduceIte, mul_one]
                    exact Finset.sum_congr rfl fun t _ => by
                      have : (⟨t.1 - 0, by omega⟩ : Fin L) = t := Fin.ext (Nat.sub_zero t.1)
                      rw [this]
                  · simp [hb0]
                rw [show (⟨0, by omega⟩ : Fin (h + 1)) = 0 from rfl, hrip, hop1, hop2,
                  Finset.range_one, Finset.sum_singleton, pow_zero]
              | succ j ihj =>
                intro hj
                have hrip := (ripple_adder_spec _ _ _ _ (hadd qF ⟨j + 1, by omega⟩).1
                  (hadd qF ⟨j + 1, by omega⟩).2).1
                have hop1 : bitsToNat (op1B qF ⟨j + 1, by omega⟩) =
                    bitsToNat (tB qF ⟨j, by omega⟩) := by simp [op1B]
                have hop2 : bitsToNat (op2B qF ⟨j + 1, by omega⟩) =
                    bitsToNat (sB q (by omega)) *
                      (if n₀.testBit (j + 1) then 2 ^ (j + 1) else 0) := by
                  dsimp only [op2B]
                  rw [bitsToNat_eq_sum, bitsToNat_eq_sum]
                  by_cases hbj : n₀.testBit (j + 1)
                  · simp only [hbj, ↓reduceIte]
                    rw [Finset.sum_mul]
                    have hsum_L : ∑ t : Fin L,
                        (if (if htj : j + 1 ≤ t.1 then sB q (by omega) ⟨t.1 - (j + 1), by omega⟩
                          else false) then 2 ^ t.1 else 0) =
                        ∑ t ∈ Finset.univ.filter (fun t : Fin L => j + 1 ≤ t.1),
                          if sB q (by omega) ⟨t.1 - (j + 1), by omega⟩ then 2 ^ t.1 else 0 := by
                      rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : Fin L => j + 1 ≤ t.1)]
                      have h0 : ∑ t ∈ Finset.univ.filter (fun t : Fin L => ¬ j + 1 ≤ t.1),
                          (if (if htj : j + 1 ≤ t.1 then sB q (by omega) ⟨t.1 - (j + 1), by omega⟩
                            else false) then 2 ^ t.1 else 0) = 0 :=
                        Finset.sum_eq_zero fun t ht => by
                          have hnt : ¬ j + 1 ≤ t.1 := (Finset.mem_filter.mp ht).2
                          simp [hnt]
                      rw [h0, add_zero]
                      refine Finset.sum_congr rfl fun t ht => by
                        have htj : j + 1 ≤ t.1 := (Finset.mem_filter.mp ht).2
                        simp [htj]
                    have hsum_R : ∑ t : Fin L,
                        (if sB q (by omega) t then 2 ^ t.1 else 0) * 2 ^ (j + 1) =
                        ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.1 + (j + 1) < L),
                          (if sB q (by omega) t then 2 ^ t.1 else 0) * 2 ^ (j + 1) := by
                      symm
                      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnt => ?_
                      have hge : L ≤ t.1 + (j + 1) := by
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnt; omega
                      rw [hnoOv qF ⟨j + 1, by omega⟩ t hbj hge]; simp
                    rw [hsum_L, hsum_R]
                    refine Finset.sum_nbij'
                      (fun t => if htj : j + 1 ≤ t.1 then ⟨t.1 - (j + 1), by omega⟩ else t)
                      (fun t => if hlt : t.1 + (j + 1) < L then ⟨t.1 + (j + 1), hlt⟩ else t)
                      ?_ ?_ ?_ ?_ ?_
                    · intro t ht
                      have htj : j + 1 ≤ t.1 := (Finset.mem_filter.mp ht).2
                      simp only [htj, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                      omega
                    · intro t ht
                      have hlt : t.1 + (j + 1) < L := (Finset.mem_filter.mp ht).2
                      simp only [hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
                      omega
                    · intro t ht
                      have htj : j + 1 ≤ t.1 := (Finset.mem_filter.mp ht).2
                      have hlt : t.1 - (j + 1) + (j + 1) < L := by omega
                      simp only [htj, hlt, ↓reduceDIte]
                      exact Fin.ext (by dsimp only; omega)
                    · intro t ht
                      have hlt : t.1 + (j + 1) < L := (Finset.mem_filter.mp ht).2
                      have htj : j + 1 ≤ t.1 + (j + 1) := by omega
                      simp only [hlt, htj, ↓reduceDIte]
                      exact Fin.ext (by dsimp only; omega)
                    · intro t ht
                      have htj : j + 1 ≤ t.1 := (Finset.mem_filter.mp ht).2
                      simp only [htj, ↓reduceDIte]
                      split_ifs
                      · rw [← pow_add, Nat.sub_add_cancel htj]
                      · simp
                  · simp [hbj]
                rw [hrip, hop1, hop2, ihj (by omega), Finset.sum_range_succ _ (j + 1), mul_add]
                ring
            have hT_last := hTstep h le_rfl
            rw [hn0_bits, hs_prev] at hT_last
            have hs_next : bitsToNat (sB (q + 1) hqb) =
                baseRank n₀ (fun i : Fin (q + 1) => vDig ⟨i.1, by omega⟩) := by
              have hs_eq : sB (q + 1) hqb = tB qF ⟨h, Nat.lt_succ_self h⟩ := by
                funext t; simp [sB, qF]
              rw [hs_eq, hT_last, baseRank_succ]
              simp only [Fin.val_castSucc, Fin.val_last, qF]; ring
            refine ⟨hs_next, fun q' hq' j => ?_⟩
            by_cases hlt : q'.1 < q
            · exact ht_prev q' hlt j
            · have hqeq : q' = qF := Fin.ext (by dsimp only [qF]; omega)
              subst hqeq
              simpa [hs_prev] using hTstep j.1 (Nat.lt_succ_iff.mp j.2)
        obtain ⟨hs_final, ht_all⟩ := hhorner b le_rfl
        have he_eq_s : bitsToNat eB = baseRank n₀ vDig := by
          have : eB = sB b le_rfl := funext fun t => (heq t).symm
          rw [this, hs_final]
        have hr_lt_R : bitsToNat eB < R := hpowL ▸ bitsToNat_lt eB
        have hr_lt_C : bitsToNat eB < Csz := he_eq_s ▸ baseRank_lt n₀ vDig
        let r : Fin (min R Csz) := ⟨bitsToNat eB, lt_min hr_lt_R hr_lt_C⟩
        refine ⟨r, ?_⟩
        have hvDig_eq : vDig =
            (baseRankEquiv n₀ b).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩ := by
          apply (baseRankEquiv n₀ b).injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (by rw [baseRankEquiv_apply]; exact he_eq_s.symm)
        funext idx
        have hidx : idx = eW (eW.symm idx) := (eW.apply_symm_apply idx).symm
        conv_lhs => rw [hidx]
        dsimp only [mkWit]
        cases hu : eW.symm idx with
        | inl t =>
          have h1 : eB = fun t : Fin L => r.1.testBit t.1 :=
            bitsToNat_injective (by rw [bitsToNat_nat_testBit (hpowL.symm ▸ hr_lt_R)])
          exact congrFun h1 t
        | inr u =>
          rcases u with ⟨q, t⟩ | ⟨q, j, t⟩ | ⟨q, j, t⟩
          · have h1 : vB q = fun t : Fin h => (vDig q).1.testBit t.1 :=
              bitsToNat_injective (by
                rw [bitsToNat_nat_testBit (lt_of_lt_of_le (vDig q).2 hn0_le)])
            have h2 := congrFun h1 t
            simpa [hvDig_eq, vB] using h2
          · have h1 : tB q j = fun t : Fin L =>
                ((vDig q).1 + baseRank n₀ (fun i : Fin q.1 => vDig ⟨i.1, by omega⟩) *
                  (∑ u ∈ Finset.range (j.1 + 1), if n₀.testBit u then 2 ^ u else 0)).testBit
                  t.1 :=
              bitsToNat_injective (by
                rw [ht_all q q.2 j,
                  bitsToNat_nat_testBit (ht_all q q.2 j ▸ bitsToNat_lt (tB q j))])
            have h2 := congrFun h1 t
            simpa [hvDig_eq, tB, q.2.le] using h2
          · have hrip_c := (ripple_adder_spec _ _ _ _ (hadd q j).1 (hadd q j).2).2 t
            have hop1_eq : op1B q j = fun u =>
                if j.1 = 0 then if hu : u.1 < h then (vDig q).1.testBit u.1 else false
                else ((vDig q).1 + baseRank n₀ (fun i : Fin q.1 => vDig ⟨i.1, by omega⟩) *
                  (∑ x ∈ Finset.range j.1, if n₀.testBit x then 2 ^ x else 0)).testBit u.1 := by
              funext u; dsimp only [op1B]
              split_ifs with hj0 hu
              · have h1 : vB q = fun t : Fin h => (vDig q).1.testBit t.1 :=
                  bitsToNat_injective (by
                    rw [bitsToNat_nat_testBit (lt_of_lt_of_le (vDig q).2 hn0_le)])
                exact congrFun h1 ⟨u.1, hu⟩
              · rfl
              · have h1 : tB q ⟨j.1 - 1, by omega⟩ = fun t : Fin L =>
                    ((vDig q).1 + baseRank n₀ (fun i : Fin q.1 => vDig ⟨i.1, by omega⟩) *
                      (∑ x ∈ Finset.range j.1, if n₀.testBit x then 2 ^ x else 0)).testBit t.1 :=
                  bitsToNat_injective (by
                    have hprev := ht_all q q.2 ⟨j.1 - 1, by omega⟩
                    rw [show j.1 - 1 + 1 = j.1 by omega] at hprev
                    rw [hprev, bitsToNat_nat_testBit (hprev ▸ bitsToNat_lt _)])
                exact congrFun h1 u
            have hop2_eq : op2B q j = fun u =>
                if n₀.testBit j.1 then
                  if j.1 ≤ u.1 then
                    (baseRank n₀ (fun i : Fin q.1 => vDig ⟨i.1, by omega⟩)).testBit (u.1 - j.1)
                  else false
                else false := by
              funext u; dsimp only [op2B]
              split_ifs with hbj hju
              · have h1 : sB q.1 q.2.le = fun t : Fin L =>
                    (baseRank n₀ (fun i : Fin q.1 => vDig ⟨i.1, by omega⟩)).testBit t.1 :=
                  bitsToNat_injective (by
                    have hqS := (hhorner q.1 q.2.le).1
                    rw [hqS, bitsToNat_nat_testBit (hqS ▸ bitsToNat_lt _)])
                exact congrFun h1 ⟨u.1 - j.1, by omega⟩
              · rfl
              · rfl
            have hbool_eq : cB q j t =
                decide (0 < ((∑ u : Fin t.1,
                    if op1B q j ⟨u.1, lt_trans u.2 t.2⟩ then 2 ^ u.1 else 0) +
                  (∑ u : Fin t.1,
                    if op2B q j ⟨u.1, lt_trans u.2 t.2⟩ then 2 ^ u.1 else 0)) / 2 ^ t.1) := by
              cases hc : cB q j t <;> rw [hc] at hrip_c <;> simp at hrip_c <;> simp [← hrip_c]
            rw [show w (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t))))) = cB q j t from rfl, hbool_eq,
              hop1_eq, hop2_eq]
            have hqb : q.1 ≤ b := q.2.le
            simp [hvDig_eq, hqb]
      · rintro ⟨r, rfl⟩
        let vDig : Fin b → Fin n₀ :=
          (baseRankEquiv n₀ b).symm ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩
        have hvDig_rank : baseRank n₀ vDig = r.1 := by
          have h1 := (baseRankEquiv n₀ b).apply_symm_apply
            ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩
          have h2 := congrArg Fin.val h1
          rwa [baseRankEquiv_apply] at h2
        let recS (q : ℕ) : ℕ :=
          if hqb : q ≤ b then baseRank n₀ (fun j : Fin q => vDig ⟨j.1, by omega⟩) else 0
        let recT (q : Fin b) (j : ℕ) : ℕ :=
          (vDig q).1 + recS q.1 * (∑ u ∈ Finset.range j, if n₀.testBit u then 2 ^ u else 0)
        have hrecS_le : ∀ q (hq : q ≤ b), recS q ≤ r.1 := by
          intro q hq
          have hup : ∀ m (hm : m < b), recS m ≤ recS (m + 1) := fun m hm => by
            dsimp only [recS]
            simp only [hm.le, show m + 1 ≤ b by omega, ↓reduceDIte, baseRank_succ]
            calc baseRank n₀ (fun j : Fin m => vDig ⟨j.1, by omega⟩)
                ≤ baseRank n₀ (fun j : Fin m => vDig ⟨j.1, by omega⟩) * n₀ :=
                  Nat.le_mul_of_pos_right _ hn0_1
              _ ≤ _ := Nat.le_add_right _ _
          have hchain : ∀ k (hk : q + k ≤ b), recS q ≤ recS (q + k) := fun k => by
            induction k with
            | zero => intro _; exact le_rfl
            | succ k ih => intro hk; exact (ih (by omega)).trans (hup (q + k) (by omega))
          have hfin := hchain (b - q) (by omega)
          rw [Nat.add_sub_of_le hq] at hfin
          have hSb : recS b = r.1 := by
            dsimp only [recS]; simp only [le_rfl, ↓reduceDIte]
            exact hvDig_rank
          omega
        have hrecT_lt : ∀ (q : Fin b) (j : ℕ), j ≤ h + 1 → recT q j < 2 ^ L := fun q j hj => by
          have hsum_le : ∑ u ∈ Finset.range j, (if n₀.testBit u then 2 ^ u else 0) ≤ n₀ :=
            (Finset.sum_le_sum_of_subset
              (f := fun u => if n₀.testBit u then 2 ^ u else 0)
              (Finset.range_mono hj)).trans_eq hn0_bits
          have h1 : recT q j ≤ recS (q.1 + 1) := by
            dsimp only [recT, recS]
            simp only [q.2.le, show q.1 + 1 ≤ b by omega, ↓reduceDIte, baseRank_succ]
            have := Nat.mul_le_mul_left
              (baseRank n₀ (fun i : Fin q.1 => vDig ⟨i.1, by omega⟩)) hsum_le
            simp only [Fin.val_castSucc, Fin.val_last, Fin.eta]; omega
          have hr_lt : r.1 < 2 ^ L := hpowL.symm ▸ lt_of_lt_of_le r.2 (min_le_left _ _)
          exact lt_of_le_of_lt (h1.trans (hrecS_le (q.1 + 1) (by omega))) hr_lt
        have heB_eq : ∀ t, eB t = r.1.testBit t.1 := fun t => by simp [eB, mkWit]
        have hvB_eq : ∀ q t, vB q t = (vDig q).1.testBit t.1 := fun q t => by
          simp [vB, mkWit, vDig]
        have htB_eq : ∀ q j t, tB q j t = (recT q (j.1 + 1)).testBit t.1 := fun q j t => by
          simp [tB, mkWit, vDig, recT, recS]
        have hsB_eq : ∀ q (hq : q ≤ b) t, sB q hq t = (recS q).testBit t.1 := fun q hq t => by
          dsimp only [sB]
          split_ifs with hq0
          · subst hq0; simp [recS, baseRank_zero]
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
            rw [htB_eq]
            have hT_end : recT ⟨m, by omega⟩ (h + 1) = recS (m + 1) := by
              dsimp only [recT, recS]
              rw [hn0_bits]
              simp only [show m ≤ b by omega, hq, ↓reduceDIte, baseRank_succ,
                Fin.val_castSucc, Fin.val_last]
              ring
            simp only [Nat.succ_sub_one]
            exact congrArg (fun x => x.testBit t.1) hT_end
        have hv_lt : ∀ q : Fin b, bitsToNat (vB q) < n₀ := fun q => by
          have : bitsToNat (vB q) = (vDig q).1 := by
            have hfun : vB q = fun t : Fin h => (vDig q).1.testBit t.1 := funext (hvB_eq q)
            rw [hfun]
            exact bitsToNat_nat_testBit (lt_of_lt_of_le (vDig q).2 hn0_le)
          rw [this]; exact (vDig q).2
        have hnoOv : PnoOv := by
          intro q j t hbj hge
          rw [hsB_eq q.1 q.2.le]
          by_contra htrue
          have hbit1 : (recS q.1).testBit t.1 = true := Bool.eq_true_of_not_eq_false htrue
          have hge_pow : 2 ^ t.1 ≤ recS q.1 := Nat.ge_two_pow_of_testBit hbit1
          have hterm_le : 2 ^ j.1 ≤
              ∑ u ∈ Finset.range (j.1 + 1), if n₀.testBit u then 2 ^ u else 0 := by
            have hmem : j.1 ∈ Finset.range (j.1 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
            have := Finset.single_le_sum (f := fun u => if n₀.testBit u then 2 ^ u else 0)
              (fun _ _ => Nat.zero_le _) hmem
            simpa [hbj] using this
          have hbig : 2 ^ L ≤ recT q (j.1 + 1) := by
            dsimp only [recT]
            calc 2 ^ L ≤ 2 ^ (t.1 + j.1) := Nat.pow_le_pow_right two_pos hge
              _ = 2 ^ t.1 * 2 ^ j.1 := pow_add 2 t.1 j.1
              _ ≤ recS q.1 * (∑ u ∈ Finset.range (j.1 + 1), if n₀.testBit u then 2 ^ u else 0) :=
                  Nat.mul_le_mul hge_pow hterm_le
              _ ≤ _ := Nat.le_add_left _ _
          have hlt := hrecT_lt q (j.1 + 1) (by omega)
          omega
        refine ⟨hv_lt, fun q j => ?_, hnoOv, fun t => ?_⟩
        · have hop1_val : bitsToNat (op1B q j) = recT q j.1 := by
            dsimp only [op1B]
            split_ifs with hj0
            · rw [hj0]
              have hsum_v : bitsToNat (fun t : Fin L =>
                  if ht : t.1 < h then vB q ⟨t.1, ht⟩ else false) = (vDig q).1 := by
                have h1 : bitsToNat (vB q) = (vDig q).1 := by
                  have hfun : vB q = fun t : Fin h => (vDig q).1.testBit t.1 := funext (hvB_eq q)
                  rw [hfun]
                  exact bitsToNat_nat_testBit (lt_of_lt_of_le (vDig q).2 hn0_le)
                rw [← h1, bitsToNat_eq_sum, bitsToNat_eq_sum]
                calc ∑ t : Fin L,
                        (if (if ht : t.1 < h then vB q ⟨t.1, ht⟩ else false) then 2 ^ t.1 else 0)
                    = ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.1 < h),
                        if (if ht : t.1 < h then vB q ⟨t.1, ht⟩ else false) then 2 ^ t.1
                        else 0 := by
                      symm
                      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ hnt => ?_
                      have : ¬ t.1 < h := by simpa using hnt
                      simp [this]
                  _ = ∑ t : Fin h, if vB q t then 2 ^ t.1 else 0 := by
                      symm
                      refine Finset.sum_nbij
                        (fun t : Fin h => (⟨t.1, lt_of_lt_of_le t.2 hhL⟩ : Fin L))
                        (fun t _ => by simp)
                        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin L → ℕ) h))
                        (fun u hu => ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _,
                          Fin.ext rfl⟩)
                        (fun t _ => by simp)
              simpa [recT] using hsum_v
            · simp_rw [htB_eq, show j.1 - 1 + 1 = j.1 by omega]
              exact bitsToNat_nat_testBit (hrecT_lt q j.1 (by omega))
          have hop2_val : bitsToNat (op2B q j) =
              recS q.1 * (if n₀.testBit j.1 then 2 ^ j.1 else 0) := by
            dsimp only [op2B]
            by_cases hbj : n₀.testBit j.1
            · simp only [hbj, ↓reduceIte]
              have hS_lt : recS q.1 * 2 ^ j.1 < 2 ^ L := by
                have hterm : 2 ^ j.1 ≤
                    ∑ u ∈ Finset.range (j.1 + 1), if n₀.testBit u then 2 ^ u else 0 := by
                  have := Finset.single_le_sum (f := fun u => if n₀.testBit u then 2 ^ u else 0)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j.1))
                  simpa [hbj] using this
                have h1 : recS q.1 * 2 ^ j.1 ≤ recT q (j.1 + 1) := by
                  dsimp only [recT]
                  exact (Nat.mul_le_mul_left _ hterm).trans (Nat.le_add_left _ _)
                exact lt_of_le_of_lt h1 (hrecT_lt q (j.1 + 1) (by omega))
              have hbit_eq : (fun t : Fin L =>
                  if htj : j.1 ≤ t.1 then sB q.1 q.2.le ⟨t.1 - j.1, by omega⟩ else false) =
                  fun t : Fin L => (recS q.1 * 2 ^ j.1).testBit t.1 := by
                funext t; simp only [hsB_eq]
                rw [mul_comm, Nat.testBit_two_pow_mul]
                split_ifs with htj <;> simp [htj]
              rw [hbit_eq, bitsToNat_nat_testBit hS_lt]
            · simp [hbj, bitsToNat_false]
          have hsum_eq : bitsToNat (op1B q j) + bitsToNat (op2B q j) = recT q (j.1 + 1) := by
            rw [hop1_val, hop2_val]
            dsimp only [recT]; rw [Finset.sum_range_succ, mul_add]; ring
          have hex := exists_ripple_adder (op1B q j) (op2B q j)
            (hsum_eq ▸ hrecT_lt q (j.1 + 1) (by omega))
          have htB_match : tB q j = fun t : Fin L =>
              (bitsToNat (op1B q j) + bitsToNat (op2B q j)).testBit t.1 := by
            funext t; rw [hsum_eq, htB_eq]
          have hcB_match : cB q j = fun t : Fin L =>
              decide (0 < ((∑ u : Fin t.1, if op1B q j ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) +
                (∑ u : Fin t.1, if op2B q j ⟨u.1, by omega⟩ then 2 ^ u.1 else 0)) / 2 ^ t.1) := by
            funext t
            have h1 : op1B q j = fun u =>
                if j.1 = 0 then if hu : u.1 < h then (vDig q).1.testBit u.1 else false
                else (recT q j.1).testBit u.1 := by
              funext u; dsimp only [op1B]
              by_cases hj0 : j.1 = 0
              · by_cases hu : u.1 < h <;> simp [hj0, hu, hvB_eq]
              · simp [hj0, htB_eq, show j.1 - 1 + 1 = j.1 by omega]
            have h2 : op2B q j = fun u =>
                if n₀.testBit j.1 then if j.1 ≤ u.1 then (recS q.1).testBit (u.1 - j.1) else false
                else false := by
              funext u; dsimp only [op2B]; split_ifs <;> simp [hsB_eq]
            simp only [cB, mkWit, Equiv.symm_apply_apply, h1, h2]
            rfl
          rw [htB_match, hcB_match]; exact hex
        · rw [hsB_eq b le_rfl, heB_eq]
          have hSb : recS b = r.1 := by
            dsimp only [recS]; simp only [le_rfl, ↓reduceDIte]; exact hvDig_rank
          rw [hSb]
    -- Evaluate each of the 5 projected factors of `evalW w`!
    dsimp only [evalW]
    rw [smlVNPWitnessPoly_eq_prod]
    dsimp only
    simp only [map_mul, map_prod, map_sum]
    have hF3_eval :
        (∏ q : Fin b, ∏ j : Fin (h + 1),
          projection (booleanAssignment w)
            (if hL0 : 0 < L then bitMatch false (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr
              (q, j, ⟨0, hL0⟩))))))) else 1) *
          ∏ t : Fin L, projection (booleanAssignment w)
            (fullAdderIndicator
              (if hj0 : j.1 = 0 then
                if ht : t.1 < h then X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩)))))
                else 0
               else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, ⟨j.1 - 1, by omega⟩, t)))))))
              (if n₀.testBit j.1 then
                if htj : j.1 ≤ t.1 then
                  (if hq0 : q.1 = 0 then 0
                   else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                     ⟨h, Nat.lt_succ_self h⟩,
                     ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
                else 0
               else 0)
              (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t)))))))
              (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, j, t)))))))
              (if ht : t.1 + 1 < L then
                X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
               else 0))) =
        if Padd then (1 : MvPolynomial (Fin N) K) else 0 := by
      have hinner : ∀ (q : Fin b) (j : Fin (h + 1)),
          projection (booleanAssignment w)
            (if hL0 : 0 < L then bitMatch false (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr
              (q, j, ⟨0, hL0⟩))))))) else 1) *
          ∏ t : Fin L, projection (booleanAssignment w)
            (fullAdderIndicator
              (if hj0 : j.1 = 0 then
                if ht : t.1 < h then X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩)))))
                else 0
               else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, ⟨j.1 - 1, by omega⟩, t)))))))
              (if n₀.testBit j.1 then
                if htj : j.1 ≤ t.1 then
                  (if hq0 : q.1 = 0 then 0
                   else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                     ⟨h, Nat.lt_succ_self h⟩,
                     ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
                else 0
               else 0)
              (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t)))))))
              (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, j, t)))))))
              (if ht : t.1 + 1 < L then
                X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
               else 0)) =
          if (∀ hL0 : 0 < L, cB q j ⟨0, hL0⟩ = false) ∧
            ∀ t : Fin L, (op1B q j t).toNat + (op2B q j t).toNat + (cB q j t).toNat =
              (tB q j t).toNat + 2 * (if ht : t.1 + 1 < L then (cB q j ⟨t.1 + 1, ht⟩).toNat else 0)
          then (1 : MvPolynomial (Fin N) K) else 0 := by
        intro q j
        have hc0_eval : projection (booleanAssignment w)
            (if hL0 : 0 < L then bitMatch false (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr
              (q, j, ⟨0, hL0⟩))))))) else 1) =
            if (∀ hL0 : 0 < L, cB q j ⟨0, hL0⟩ = false) then (1 : MvPolynomial (Fin N) K)
            else 0 := by
          by_cases hL0 : 0 < L
          · simp only [hL0, ↓reduceDIte, forall_true_left]
            rw [hproj_bm false _ (cB q j ⟨0, hL0⟩) (hproj_w _)]
            cases cB q j ⟨0, hL0⟩ <;> simp
          · simp [hL0]
        have hfa_eval : ∀ t : Fin L,
            projection (booleanAssignment w)
              (fullAdderIndicator
                (if hj0 : j.1 = 0 then
                  if ht : t.1 < h then X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩)))))
                  else 0
                 else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl
                   (q, ⟨j.1 - 1, by omega⟩, t)))))))
                (if n₀.testBit j.1 then
                  if htj : j.1 ≤ t.1 then
                    (if hq0 : q.1 = 0 then 0
                     else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                       ⟨h, Nat.lt_succ_self h⟩,
                       ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
                  else 0
                 else 0)
                (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t)))))))
                (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, j, t)))))))
                (if ht : t.1 + 1 < L then
                  X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
                 else 0)) =
            if (op1B q j t).toNat + (op2B q j t).toNat + (cB q j t).toNat =
              (tB q j t).toNat + 2 * (if ht : t.1 + 1 < L then (cB q j ⟨t.1 + 1, ht⟩).toNat else 0)
            then (1 : MvPolynomial (Fin N) K) else 0 := by
          intro t
          let coutB : Bool := if ht : t.1 + 1 < L then cB q j ⟨t.1 + 1, ht⟩ else false
          have hcout_proj : projection (booleanAssignment w)
              (if ht : t.1 + 1 < L then
                X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
               else (0 : MvPolynomial (Fin (N + M)) K)) =
              if coutB then 1 else 0 := by
            dsimp only [coutB]
            by_cases ht : t.1 + 1 < L
            · simp only [ht, ↓reduceDIte, hproj_w]; rfl
            · simp [ht]
          have hfa_hom : ∀ (x y cin z cout : MvPolynomial (Fin (N + M)) K),
              projection (booleanAssignment w) (fullAdderIndicator x y cin z cout) =
              fullAdderIndicator (projection (booleanAssignment w) x)
                (projection (booleanAssignment w) y) (projection (booleanAssignment w) cin)
                (projection (booleanAssignment w) z) (projection (booleanAssignment w) cout) :=
            fun x y cin z cout =>
              fullAdderIndicator_map (projection (booleanAssignment w)).toRingHom x y cin z cout
          rw [hfa_hom, hproj_op1, hproj_op2, hproj_w, hproj_w, hcout_proj, fullAdderIndicator_bool]
          have hcout_nat : coutB.toNat =
              if ht : t.1 + 1 < L then (cB q j ⟨t.1 + 1, ht⟩).toNat else 0 := by
            dsimp only [coutB]; split_ifs <;> rfl
          rw [hcout_nat]
        rw [hc0_eval]
        simp only [hfa_eval, finset_prod_ite_one_zero, Finset.mem_univ, forall_true_left]
        by_cases h1 : ∀ hL0 : 0 < L, cB q j ⟨0, hL0⟩ = false <;>
          by_cases h2 : ∀ t : Fin L, (op1B q j t).toNat + (op2B q j t).toNat + (cB q j t).toNat =
            (tB q j t).toNat +
              2 * (if ht : t.1 + 1 < L then (cB q j ⟨t.1 + 1, ht⟩).toNat else 0) <;>
          simp [h1, h2]
      simp only [hinner, finset_prod_ite_one_zero, Finset.mem_univ, forall_true_left]
      rfl
    have hF4_eval :
        (∏ q : Fin b, ∏ j : Fin (h + 1), ∏ t : Fin L,
          projection (booleanAssignment w)
            (if n₀.testBit j.1 ∧ L ≤ t.1 + j.1 then
              bitMatch false (if hq0 : q.1 = 0 then (0 : MvPolynomial (Fin (N + M)) K)
                else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                  ⟨h, Nat.lt_succ_self h⟩, t)))))))
             else 1)) =
        if PnoOv then (1 : MvPolynomial (Fin N) K) else 0 := by
      have hterm : ∀ (q : Fin b) (j : Fin (h + 1)) (t : Fin L),
          projection (booleanAssignment w)
            (if n₀.testBit j.1 ∧ L ≤ t.1 + j.1 then
              bitMatch false (if hq0 : q.1 = 0 then (0 : MvPolynomial (Fin (N + M)) K)
                else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                  ⟨h, Nat.lt_succ_self h⟩, t)))))))
             else 1) =
          if (n₀.testBit j.1 → L ≤ t.1 + j.1 → sB q.1 q.2.le t = false) then 1 else 0 := by
        intro q j t
        by_cases h1 : n₀.testBit j.1
        · by_cases h2 : L ≤ t.1 + j.1
          · simp only [h1, h2, and_self, ↓reduceIte, true_implies]
            rw [hproj_bm false _ (sB q.1 q.2.le t) (hproj_sB q.1 q.2.le t)]
            cases sB q.1 q.2.le t <;> simp
          · simp [h1, h2]
        · simp [h1]
      simp only [hterm, finset_prod_ite_one_zero, Finset.mem_univ, forall_true_left]
      rfl
    have hF5_eval :
        (∏ t : Fin L,
          projection (booleanAssignment w)
            ((if hq0 : b = 0 then (0 : MvPolynomial (Fin (N + M)) K)
              else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
                ⟨h, Nat.lt_succ_self h⟩, t))))))) *
              X (Fin.natAdd N (eW (Sum.inl t))) +
             (1 - (if hq0 : b = 0 then 0
              else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
                ⟨h, Nat.lt_succ_self h⟩, t)))))))) *
              (1 - X (Fin.natAdd N (eW (Sum.inl t)))))) =
        if Peq then (1 : MvPolynomial (Fin N) K) else 0 := by
      have hterm : ∀ t : Fin L,
          projection (booleanAssignment w)
            ((if hq0 : b = 0 then (0 : MvPolynomial (Fin (N + M)) K)
              else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
                ⟨h, Nat.lt_succ_self h⟩, t))))))) *
              X (Fin.natAdd N (eW (Sum.inl t))) +
             (1 - (if hq0 : b = 0 then 0
              else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
                ⟨h, Nat.lt_succ_self h⟩, t)))))))) *
              (1 - X (Fin.natAdd N (eW (Sum.inl t))))) =
          if sB b le_rfl t = eB t then 1 else 0 := by
        intro t
        simp only [map_add, map_mul, map_sub, map_one, hproj_sB b le_rfl t, hproj_w]
        change (if sB b le_rfl t then (1 : MvPolynomial (Fin N) K) else 0) *
            (if eB t then 1 else 0) +
            (1 - if sB b le_rfl t then 1 else 0) * (1 - if eB t then 1 else 0) =
            if sB b le_rfl t = eB t then 1 else 0
        cases sB b le_rfl t <;> cases eB t <;> simp
      simp only [hterm, finset_prod_ite_one_zero, Finset.mem_univ, forall_true_left]
      rfl
    rw [hF3_eval, hF4_eval, hF5_eval]
    by_cases hV : Valid
    · have hex : ∃ r : Fin (min R Csz), w = mkWit r := hValid_iff.mp hV
      simp only [hex, ↓reduceDIte]
      set r := hex.choose
      have hr_eq : w = mkWit r := hex.choose_spec
      obtain ⟨hv_lt, hadd, hnoOv, heq⟩ := hV
      simp only [hadd, hnoOv, heq, ↓reduceIte, mul_one]
      let rPos : Fin R := ⟨r.1, lt_of_lt_of_le r.2 (min_le_left _ _)⟩
      let rNeg : Fin Csz := ⟨r.1, lt_of_lt_of_le r.2 (min_le_right _ _)⟩
      let xDig : Fin a → Fin (2 ^ h) := (baseRankEquiv (2 ^ h) a).symm rPos
      let yDig : Fin b → Fin n₀ := (baseRankEquiv n₀ b).symm rNeg
      have hxDig_rank : baseRank (2 ^ h) xDig = r.1 := by
        have h1 := (baseRankEquiv (2 ^ h) a).apply_symm_apply rPos
        have h2 := congrArg Fin.val h1
        rwa [baseRankEquiv_apply] at h2
      have hF1 :
          (∏ p : Fin a, ∑ x : Fin (2 ^ h),
            projection (booleanAssignment w)
              (X (Fin.castAdd M (eX ⟨(posBlockOrder h d p).1,
                x.cast (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩))) *
            ∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch (x.1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
                  have h1 : a - 1 - p.1 + 1 ≤ a := by omega
                  have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                    rw [add_mul, one_mul]; omega
                  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)))))) =
          monomial (Finsupp.mapDomain eX
            (blockMonomial Sigma.fst (smlPosBlocks h d) ((smlPosRank h d).symm rPos))) (1 : K) := by
        rw [← prod_X_posChoice eX rPos]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (xDig p)]
        · rw [hproj_x]
          have hprod1 : (∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch ((xDig p).1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
                  have h1 : a - 1 - p.1 + 1 ≤ a := by omega
                  have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                    rw [add_mul, one_mul]; omega
                  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)))))) =
              (1 : MvPolynomial (Fin N) K) := by
            refine Finset.prod_eq_one fun t _ => ?_
            rw [hproj_bm _ _ (w (eW (Sum.inl _))) (hproj_w _)]
            have hbit : w (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
                  have h1 : a - 1 - p.1 + 1 ≤ a := by omega
                  have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                    rw [add_mul, one_mul]; omega
                  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)) =
                (xDig p).1.testBit t.1 := by
              rw [congrFun hr_eq _]
              simp only [mkWit, Equiv.symm_apply_apply]
              rw [← hxDig_rank, baseRank_two_pow_testBit]
            simp [hbit]
          rw [hprod1, mul_one]
        · intro x _ hne
          have hprod0 : (∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch (x.1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
                  have h1 : a - 1 - p.1 + 1 ≤ a := by omega
                  have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                    rw [add_mul, one_mul]; omega
                  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)))))) =
              (0 : MvPolynomial (Fin N) K) := by
            have hdiff : ∃ t : Fin h, x.1.testBit t.1 ≠ (xDig p).1.testBit t.1 := by
              by_contra hall
              push Not at hall
              have hfun : (fun t : Fin h => x.1.testBit t.1) =
                  fun t : Fin h => (xDig p).1.testBit t.1 := funext hall
              have h1 := bitsToNat_nat_testBit x.2
              have h2 := bitsToNat_nat_testBit (xDig p).2
              exact hne (Fin.ext (by rw [← h1, hfun, h2]))
            obtain ⟨t, ht⟩ := hdiff
            refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
            rw [hproj_bm _ _ (w (eW (Sum.inl _))) (hproj_w _)]
            have hbit : w (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
                  have h1 : a - 1 - p.1 + 1 ≤ a := by omega
                  have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                    rw [add_mul, one_mul]; omega
                  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)) =
                (xDig p).1.testBit t.1 := by
              rw [congrFun hr_eq _]
              simp only [mkWit, Equiv.symm_apply_apply]
              rw [← hxDig_rank, baseRank_two_pow_testBit]
            simp [hbit, ht]
          rw [hprod0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hF2 :
          (∏ q : Fin b, ∑ y : Fin n₀,
            projection (booleanAssignment w)
              (X (Fin.castAdd M (eX ⟨(negBlockOrder h d q).1,
                y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩))) *
            ∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch (y.1.testBit t.1) (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t)))))))) =
          monomial (Finsupp.mapDomain eX
            (blockMonomial Sigma.fst (smlNegBlocks h d) ((smlNegRank h d).symm rNeg))) (1 : K) := by
        rw [← prod_X_negChoice eX rNeg]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (yDig q)]
        · rw [hproj_x]
          have hprod1 : (∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch ((yDig q).1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t)))))))) =
              (1 : MvPolynomial (Fin N) K) := by
            refine Finset.prod_eq_one fun t _ => ?_
            rw [hproj_bm _ _ (w (eW (Sum.inr (Sum.inl (q, t))))) (hproj_w _)]
            have hbit : w (eW (Sum.inr (Sum.inl (q, t)))) = (yDig q).1.testBit t.1 := by
              rw [congrFun hr_eq _]; simp [mkWit, yDig, rNeg]
            simp [hbit]
          rw [hprod1, mul_one]
        · intro y _ hne
          have hprod0 : (∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch (y.1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t)))))))) =
              (0 : MvPolynomial (Fin N) K) := by
            have hdiff : ∃ t : Fin h, y.1.testBit t.1 ≠ (yDig q).1.testBit t.1 := by
              by_contra hall
              push Not at hall
              have hfun : (fun t : Fin h => y.1.testBit t.1) =
                  fun t : Fin h => (yDig q).1.testBit t.1 := funext hall
              have h1 := bitsToNat_nat_testBit (lt_of_lt_of_le y.2 hn0_le)
              have h2 := bitsToNat_nat_testBit (lt_of_lt_of_le (yDig q).2 hn0_le)
              exact hne (Fin.ext (by rw [← h1, hfun, h2]))
            obtain ⟨t, ht⟩ := hdiff
            refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
            rw [hproj_bm _ _ (w (eW (Sum.inr (Sum.inl (q, t))))) (hproj_w _)]
            have hbit : w (eW (Sum.inr (Sum.inl (q, t)))) = (yDig q).1.testBit t.1 := by
              rw [congrFun hr_eq _]; simp [mkWit, yDig, rNeg]
            simp [hbit, ht]
          rw [hprod0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hF1, hF2, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.mapDomain_add]
    · have hnex : ¬ ∃ r : Fin (min R Csz), w = mkWit r := fun hex => hV (hValid_iff.mpr hex)
      simp only [hnex, ↓reduceDIte]
      by_cases h1 : ∀ q : Fin b, bitsToNat (vB q) < n₀
      · by_cases h2 : Padd
        · by_cases h3 : PnoOv
          · have h4 : ¬ Peq := fun h4 => hV ⟨h1, h2, h3, h4⟩
            simp [h4]
          · simp [h3]
        · simp [h2]
      · push Not at h1
        obtain ⟨q0, hq0⟩ := h1
        have hF2_zero :
            (∏ q : Fin b, ∑ y : Fin n₀,
              projection (booleanAssignment w)
                (X (Fin.castAdd M (eX ⟨(negBlockOrder h d q).1,
                  y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩))) *
              ∏ t : Fin h, projection (booleanAssignment w)
                (bitMatch (y.1.testBit t.1)
                  (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t)))))))) =
              (0 : MvPolynomial (Fin N) K) := by
          refine Finset.prod_eq_zero (Finset.mem_univ q0) ?_
          refine Finset.sum_eq_zero fun y _ => ?_
          have hdiff : ∃ t : Fin h, y.1.testBit t.1 ≠ vB q0 t := by
            by_contra hall
            push Not at hall
            have hfun : (fun t : Fin h => y.1.testBit t.1) = vB q0 := funext hall
            have h1 := bitsToNat_nat_testBit (lt_of_lt_of_le y.2 hn0_le)
            have : y.1 = bitsToNat (vB q0) := by rw [← h1, hfun]
            omega
          obtain ⟨t, ht⟩ := hdiff
          have hprod0 : (∏ t : Fin h, projection (booleanAssignment w)
              (bitMatch (y.1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q0, t)))))))) =
              (0 : MvPolynomial (Fin N) K) := by
            refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
            rw [hproj_bm _ _ (vB q0 t) (hproj_w _)]
            simp [ht]
          rw [hprod0, mul_zero]
        rw [hF2_zero, mul_zero, zero_mul, zero_mul, zero_mul]
  rw [booleanSum]
  change ∑ w : Fin M → Bool, evalW w = _
  simp_rw [hevalW_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkWit))]
  · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hmkWit_inj h), smlHardPoly_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hex : ∃ r' : Fin (min R Csz), mkWit r = mkWit r' := ⟨r, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = r := (hmkWit_inj hex.choose_spec).symm
    rw [hch, rename_monomial]
  · intro w _ hnot
    have hnex : ¬ ∃ r : Fin (min R Csz), w = mkWit r := by
      rintro ⟨r, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    simp only [hnex, ↓reduceDIte]


end VNPProof

/-- The hard set-multilinear polynomial family `n ↦ rename eX (smlHardPoly K (h_fn n) (d_fn n))`
from Appendix E (`app_sml.tex:9-21`). -/
noncomputable def smlHardFamily (K : Type*) [Field K] (h_fn d_fn : ℕ → ℕ) :
    PolynomialFamily K where
  vars n := Fintype.card (SMLVar (h_fn n) (d_fn n))
  poly n := rename (Fintype.equivFin (SMLVar (h_fn n) (d_fn n)))
    (smlHardPoly K (h_fn n) (d_fn n))

/-- **Appendix E `VNP` Membership Theorem** (`app_sml.tex:9-21`): over **every** field `K`
(including characteristic `2`), for any schedule `(h_fn, d_fn)` with `15 ≤ h_fn n`,
`1 ≤ d_fn n ≤ 2 ^ h_fn n`, and polynomially bounded `n ↦ 2 ^ h_fn n`, the hard polynomial family
`smlHardFamily K h_fn d_fn` belongs to Valiant's class `VNP K`. -/
theorem smlHardFamily_mem_VNP {K : Type*} [Field K] (h_fn d_fn : ℕ → ℕ)
    (hh : ∀ n, 15 ≤ h_fn n) (hd1 : ∀ n, 1 ≤ d_fn n) (hdn : ∀ n, d_fn n ≤ 2 ^ h_fn n)
    (h2h_poly : PolynomiallyBounded (fun n => 2 ^ h_fn n)) :
    smlHardFamily K h_fn d_fn ∈ VNP K := by
  classical
  let eX (n : ℕ) := Fintype.equivFin (SMLVar (h_fn n) (d_fn n))
  let eW (n : ℕ) := Fintype.equivFin
    (SMLWitnessIdx (h_fn n) (smlPosBlocks (h_fn n) (d_fn n)).card
      (smlNegBlocks (h_fn n) (d_fn n)).card)
  let m (n : ℕ) : ℕ :=
    Fintype.card (SMLWitnessIdx (h_fn n) (smlPosBlocks (h_fn n) (d_fn n)).card
      (smlNegBlocks (h_fn n) (d_fn n)).card)
  let g (n : ℕ) : MvPolynomial (Fin ((smlHardFamily K h_fn d_fn).vars n + m n)) K :=
    smlVNPWitnessPoly K (h_fn n) (d_fn n) (eX n) (eW n)
  have hd_poly : PolynomiallyBounded d_fn := h2h_poly.mono_of_le hdn
  have hh_poly : PolynomiallyBounded h_fn :=
    h2h_poly.mono_of_le fun n => Nat.le_of_lt Nat.lt_two_pow_self
  have hvars_poly : PolynomiallyBounded (fun n => (smlHardFamily K h_fn d_fn).vars n) :=
    (h2h_poly.mul hd_poly).mono_of_le fun n => card_smlVar_le (hh n) (hd1 n) (hdn n)
  have hm_poly : PolynomiallyBounded m := by
    have hcard_le : ∀ n, m n ≤
        d_fn n * h_fn n + d_fn n * h_fn n +
          2 * (d_fn n * (h_fn n + 1) * (d_fn n * h_fn n)) := fun n => by
      have ha : (smlPosBlocks (h_fn n) (d_fn n)).card ≤ d_fn n :=
        (Finset.card_le_univ _).trans (by simp)
      have hb : (smlNegBlocks (h_fn n) (d_fn n)).card ≤ d_fn n :=
        (Finset.card_le_univ _).trans (by simp)
      dsimp only [m]
      rw [card_smlWitnessIdx]
      have h1 : (smlPosBlocks (h_fn n) (d_fn n)).card * h_fn n ≤ d_fn n * h_fn n :=
        Nat.mul_le_mul_right _ ha
      have h2 : (smlNegBlocks (h_fn n) (d_fn n)).card * h_fn n ≤ d_fn n * h_fn n :=
        Nat.mul_le_mul_right _ hb
      have h3 : (smlNegBlocks (h_fn n) (d_fn n)).card *
          ((h_fn n + 1) * ((smlPosBlocks (h_fn n) (d_fn n)).card * h_fn n)) ≤
          d_fn n * (h_fn n + 1) * (d_fn n * h_fn n) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul hb (Nat.mul_le_mul_left _ h1)
      omega
    have hdh := hd_poly.mul hh_poly
    have hbig := ((hd_poly.mul (hh_poly.add (PolynomiallyBounded.const 1))).mul hdh)
    exact ((hdh.add hdh).add ((PolynomiallyBounded.const 2).mul hbig)).mono_of_le hcard_le
  have hdeg_poly : PolynomiallyBounded (fun n => (g n).totalDegree) := by
    have hh1 := hh_poly.add (PolynomiallyBounded.const 1)
    have hdh := hd_poly.mul hh_poly
    have hbd : PolynomiallyBounded (fun n =>
        2 * d_fn n * (h_fn n + 1) + d_fn n * (h_fn n + 1) * (1 + 6 * (d_fn n * h_fn n)) +
          2 * (d_fn n * h_fn n)) :=
      ((((PolynomiallyBounded.const 2).mul hd_poly).mul hh1).add
        ((hd_poly.mul hh1).mul
          ((PolynomiallyBounded.const 1).add ((PolynomiallyBounded.const 6).mul hdh)))).add
        ((PolynomiallyBounded.const 2).mul hdh)
    exact hbd.mono_of_le fun n => totalDegree_smlVNPWitnessPoly_le (eX n) (eW n)
  have hcost_poly : PolynomiallyBounded (fun n => smlWitnessCost (h_fn n) (d_fn n)) := by
    have hh1 := hh_poly.add (PolynomiallyBounded.const 1)
    have hdh := hd_poly.mul hh_poly
    have h1 := (PolynomiallyBounded.const 1).add (hd_poly.mul
      ((PolynomiallyBounded.const 2).add (h2h_poly.mul
        ((PolynomiallyBounded.const 3).add ((PolynomiallyBounded.const 5).mul hh_poly)))))
    have h3 := (PolynomiallyBounded.const 1).add (hd_poly.mul
      ((PolynomiallyBounded.const 2).add (hh1.mul
        ((PolynomiallyBounded.const 8).add (hdh.mul (PolynomiallyBounded.const 242))))))
    have h4 := (PolynomiallyBounded.const 1).add (hd_poly.mul
      ((PolynomiallyBounded.const 2).add (hh1.mul
        ((PolynomiallyBounded.const 2).add (hdh.mul (PolynomiallyBounded.const 6))))))
    have h5 := (PolynomiallyBounded.const 1).add (hdh.mul (PolynomiallyBounded.const 16))
    exact (((((h1.add h1).add h3).add h4).add h5).add (PolynomiallyBounded.const 4))
  have hg_VP : (⟨fun n => (smlHardFamily K h_fn d_fn).vars n + m n, g⟩ :
      PolynomialFamily K) ∈ VP K :=
    VP.of_synthesis ⟨hvars_poly.add hm_poly, hdeg_poly⟩ hcost_poly
      (fun n => smlVNPWitnessFun K (h_fn n) (d_fn n) (eX n) (eW n))
      (fun _ => rfl)
      (fun n => synth_smlVNPWitnessFun (hh n) (hd1 n) (hdn n) (eX n) (eW n))
  exact ⟨m, g, hg_VP, fun n => (booleanSum_smlVNPWitnessPoly (hh n) (hd1 n) (hdn n)
    (eX n) (eW n)).symm⟩

/-- Diagonal `d = n = 2 ^ h` family (`app_sml.tex:10`): `h_fn n = max 15 (Nat.log 2 n)` and
`d_fn n = 2 ^ h_fn n`, achieving the `N^{Ω(N^{1/4})}` lower bound (`sml_depth_two_lb_diag`) while
belonging to `VNP K` over every field `K`. -/
noncomputable def smlHardDiagFamily (K : Type*) [Field K] : PolynomialFamily K :=
  smlHardFamily K (fun n => max 15 (Nat.log 2 n)) (fun n => 2 ^ max 15 (Nat.log 2 n))

theorem smlHardDiagFamily_mem_VNP {K : Type*} [Field K] : smlHardDiagFamily K ∈ VNP K := by
  refine smlHardFamily_mem_VNP _ _ (fun _ => le_max_left _ _)
    (fun _ => Nat.one_le_two_pow) (fun _ => le_rfl) ?_
  refine (PolynomiallyBounded.of_forall_le (2 ^ 15) 1 fun n => ?_)
  by_cases hle : Nat.log 2 n ≤ 15
  · rw [max_eq_left hle, pow_one]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  · push Not at hle
    rw [max_eq_right hle.le, pow_one]
    have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
      intro h0; subst h0; simp at hle)
    calc 2 ^ Nat.log 2 n ≤ n := hlog
      _ ≤ 2 ^ 15 * (n + 1) := by omega

end Papers.arxiv_2211_07691
