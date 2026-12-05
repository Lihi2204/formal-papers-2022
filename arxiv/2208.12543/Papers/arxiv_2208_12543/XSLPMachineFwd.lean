module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.XSLPMachineFwdSound
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forward Direction of Theorem `thm:machine-characterization`: `XSLP ⊆ DecidedByXSLPAROSM`

This module proves soundness, completeness, and XSLP resource bounds for the `BinCSPTD` AROSM
defined by `fwdStep` in `XSLPMachineFwdSound.lean`, compiles it via `exists_compiled_AROSM_typed`
into a finite-state unconditionally sound AROSM `binCSPTD_decidedByXSLPAROSM_sound`, and pulls
this back along any `pl`-reduction via `decidedByXSLPAROSM_of_plReducible_sound` to obtain:

* `xslp_imp_decidedByXSLPAROSM : A ∈ XSLP enc κ → DecidedByXSLPAROSM enc κ A`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

private theorem TypedProgTree.AllRegs_cast {ρ : Type} {step : ρ → AROSMCmd ρ} {P : ρ → Prop}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂)
    {T : TypedProgTree step r₁ s₁} : (T.cast hr hs).AllRegs P ↔ T.AllRegs P := by
  subst hr; subst hs; rfl

private theorem TypedProgTree.stackSize_cast {ρ : Type} {step : ρ → AROSMCmd ρ}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (T : TypedProgTree step r₁ s₁) : (T.cast hr hs).stackSize = T.stackSize := by
  subst hr; subst hs; rfl

private theorem TypedProgTree.nondeterminism_cast {ρ : Type} {step : ρ → AROSMCmd ρ}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (T : TypedProgTree step r₁ s₁) : (T.cast hr hs).nondeterminism = T.nondeterminism := by
  subst hr; subst hs; rfl

private theorem TypedProgTree.conondeterminism_cast {ρ : Type} {step : ρ → AROSMCmd ρ}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (T : TypedProgTree step r₁ s₁) : (T.cast hr hs).conondeterminism = T.conondeterminism := by
  subst hr; subst hs; rfl

private theorem TypedProgTree.alternationAux_cast {ρ : Type} {step : ρ → AROSMCmd ρ}
    {r₁ r₂ : ρ} {s₁ s₂ : List Bool} (hr : r₁ = r₂) (hs : s₁ = s₂) (prev : Option Bool)
    (T : TypedProgTree step r₁ s₁) :
    (T.cast hr hs).alternationAux prev = T.alternationAux prev := by
  subst hr; subst hs; rfl

private theorem encCmdBits_fwdStep_length_le {I : BinCSPTDInstance} {r : FwdReg}
    (hr : fwdRegOk I r) :
    (encCmdBits encFwdReg (fwdStep (r, I))).length ≤
      260 * (Nat.log2 (encBinCSPTD I).length + 7) + 300 := by
  have hmk : ∀ tag a b c d e f, tag ≤ 16 → a ≤ fwdCap I → b ≤ fwdCap I → c ≤ fwdCap I →
      d ≤ fwdCap I → e ≤ fwdCap I → f ≤ fwdCap I →
      (encFwdReg (mkFwdReg tag a b c d e f)).length ≤
        64 * (Nat.log2 (encBinCSPTD I).length + 7) + 20 :=
    fun tag a b c d e f h0 h1 h2 h3 h4 h5 h6 =>
      encFwdReg_length_le (I := I) ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have hpl : ∀ o : Option Bool, (encPush o).length = 2 := by
    intro o; cases o with | none => rfl | some x => cases x <;> rfl
  have hL_le : I.csp.graph.vertices.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hB_le : fwdBitWidth I ≤ fwdCap I := le_of_lt (fwdBitWidth_lt_fwdCap I)
  have hcap_pos : 0 < fwdCap I := by simp only [fwdCap_eq]; omega
  cases r with
  | none =>
    simp only [fwdStep_none]
    split_ifs
    · have h1 := hmk 0 0 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      simp only [encCmdBits_det, List.length_append, List.length_cons, List.length_nil,
        length_frame, hpl]
      omega
    · simp [encCmdBits_halt]
  | some p =>
    rcases p with ⟨⟨⟨tag0, a0⟩, ⟨b0, c0⟩⟩, ⟨⟨d0, e0⟩, f0⟩⟩
    obtain ⟨ht0, ha0, hb0, hc0, hd0, he0, hf0⟩ := hr
    have h2cap : ∀ x ≤ fwdCap I, (encNat (2 * x + 1)).length ≤
        Nat.log2 (encBinCSPTD I).length + 8 := by
      intro x hx
      have h1 := encNat_le_of_le_fwdCap I hx
      have hxlt : x < 2 ^ (Nat.log2 (encBinCSPTD I).length + 7) := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le] at h1; exact h1
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le, pow_succ]
      omega
    have h2cap0 : ∀ x ≤ fwdCap I, (encNat (2 * x)).length ≤
        Nat.log2 (encBinCSPTD I).length + 8 := by
      intro x hx
      have h1 := h2cap x hx
      have hle : (encNat (2 * x)).length ≤ (encNat (2 * x + 1)).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      omega
    have hidx_big : ∀ a b c : ℕ, a ≤ fwdCap I → c ≤ fwdCap I →
        (encNat (2 + a * (2 * fwdBitWidth I) + 2 * c + 1)).length ≤
          4 * (Nat.log2 (encBinCSPTD I).length + 7) + 10 := by
      intro a b c ha hc
      have h1 := encNat_le_of_le_fwdCap I ha
      have h2 := encNat_le_of_le_fwdCap I hc
      have h3 := encNat_le_of_le_fwdCap I hB_le
      set M := Nat.log2 (encBinCSPTD I).length + 7
      have ha' : a < 2 ^ M := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le] at h1; exact h1
      have hc' : c < 2 ^ M := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le] at h2; exact h2
      have hB' : fwdBitWidth I < 2 ^ M := by
        rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le] at h3; exact h3
      have hprod : a * fwdBitWidth I < 2 ^ M * 2 ^ M := Nat.mul_lt_mul'' ha' hB'
      have hmul2 : a * (2 * fwdBitWidth I) = 2 * (a * fwdBitWidth I) := by ring
      have hpow1 : 2 ^ M * 2 ^ M = 2 ^ (2 * M) := by rw [← pow_add, two_mul]
      have hleM : 2 ^ M ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hposM : 1 ≤ 2 ^ (2 * M) := Nat.two_pow_pos _
      have hpow2 : 2 ^ (4 * M + 10) ≥ 16 * 2 ^ (2 * M) := by
        calc 16 * 2 ^ (2 * M) = 2 ^ (2 * M + 4) := by rw [pow_add]; ring
          _ ≤ 2 ^ (4 * M + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      omega
    have hcand_len : ∀ p, (fwdCandList I p).length ≤ I.csp.graph.vertices.length := by
      intro p; simp only [fwdCandList_eq]; split_ifs <;>
        exact (List.length_filter_le _ _).trans (by simp)
    have hcand_elem : ∀ p j : ℕ, ((fwdCandList I p)[j]?).getD 0 ≤ I.csp.graph.vertices.length := by
      intro p j
      cases hget : (fwdCandList I p)[j]? with
      | none => simp
      | some v =>
        simp only [Option.getD_some]
        obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.1 hget
        have hm : v ∈ fwdCandList I p := hv ▸ List.getElem_mem hj
        simp only [fwdCandList_eq] at hm
        split_ifs at hm <;> exact le_of_lt (List.mem_range.1 (List.mem_filter.1 hm).1)
    have hsucc_le : ∀ x ≤ fwdCap I, (encNat (x + 1)).length ≤
        Nat.log2 (encBinCSPTD I).length + 8 := by
      intro x hx
      have h1 := h2cap x hx
      have hle : (encNat (x + 1)).length ≤ (encNat (2 * x + 1)).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      omega
    have hreg_any : ∀ tag a b c d e f, tag ≤ 16 →
        (encNat a).length ≤ Nat.log2 (encBinCSPTD I).length + 8 →
        (encNat b).length ≤ Nat.log2 (encBinCSPTD I).length + 8 →
        (encNat c).length ≤ Nat.log2 (encBinCSPTD I).length + 8 →
        (encNat d).length ≤ Nat.log2 (encBinCSPTD I).length + 8 →
        (encNat e).length ≤ Nat.log2 (encBinCSPTD I).length + 8 →
        (encNat f).length ≤ Nat.log2 (encBinCSPTD I).length + 8 →
        (encFwdReg (mkFwdReg tag a b c d e f)).length ≤
          64 * (Nat.log2 (encBinCSPTD I).length + 7) + 50 := by
      intro tag a b c d e f ht ha hb hc hd he hf
      have h0 := encNat_le_of_le_fwdCap I (ht.trans (by simp only [fwdCap_eq]; omega))
      simp only [mkFwdReg_eq, encFwdReg_eq, encFwdPayload_eq, encOption_some, List.length_cons,
        length_encPair]
      omega
    have he1 : ∀ x ≤ fwdCap I, (encNat x).length ≤ Nat.log2 (encBinCSPTD I).length + 8 :=
      fun _ hx => (encNat_le_of_le_fwdCap I hx).trans (Nat.le_succ _)
    have hm_le : ∀ p lo hi, lo ≤ fwdCap I → hi ≤ fwdCap I → lo < hi →
        weightedMid (fwdCandWeight I p) lo hi ≤ fwdCap I := by
      intro p lo hi _ hhi hlt
      exact (weightedMid_spec (fwdCandWeight I p) (le_of_lt hlt)).2.1.trans hhi
    simp only [fwdStep_some, Nat.min_eq_left ht0, Nat.min_eq_left ha0, Nat.min_eq_left hb0,
      Nat.min_eq_left hc0, Nat.min_eq_left hd0, Nat.min_eq_left he0, Nat.min_eq_left hf0]
    by_cases ht_0 : tag0 = 0
    · simp only [ht_0, ↓reduceIte]
      split_ifs <;>
        simp only [encCmdBits_det, List.length_append, List.length_cons, List.length_nil,
          length_frame, hpl]
      · have := hmk 8 0 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega); omega
      · have := hmk 1 I.csp.graph.vertices.length 0
          ((fwdCandList I I.csp.graph.vertices.length).length - 1) 0 0 0 (by omega) hL_le
          (by omega) (by have := hcand_len I.csp.graph.vertices.length; omega)
          (by omega) (by omega) (by omega); omega
    · simp only [ht_0, ↓reduceIte]
      by_cases ht_1 : tag0 = 1
      · simp only [ht_1, ↓reduceIte]
        by_cases hbc : b0 < c0
        · simp only [hbc, ↓reduceIte]
          split_ifs with hwm1 hwm2 <;>
            simp only [encCmdBits_univ, List.length_append, List.length_cons, List.length_nil,
              length_frame, hpl]
          · have hA := hreg_any 1 a0 b0 b0 d0 0 0 (by omega) (he1 _ ha0) (he1 _ hb0) (he1 _ hb0)
              (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
            have hB := hreg_any 1 a0 (b0 + 1) c0 d0 0 0 (by omega) (he1 _ ha0) (hsucc_le _ hb0)
              (he1 _ hc0) (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
            omega
          · have hA := hreg_any 1 a0 c0 c0 d0 0 0 (by omega) (he1 _ ha0) (he1 _ hc0) (he1 _ hc0)
              (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
            have hB := hreg_any 1 a0 b0 (c0 - 1) d0 0 0 (by omega) (he1 _ ha0) (he1 _ hb0)
              (he1 _ (by omega)) (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
            omega
          · have hm := hm_le a0 b0 c0 hb0 hc0 hbc
            have hA := hreg_any 1 a0 b0 (weightedMid (fwdCandWeight I a0) b0 c0 - 1) d0 0 0
              (by omega) (he1 _ ha0) (he1 _ hb0) (he1 _ (by omega)) (he1 _ hd0) (he1 _ (by omega))
              (he1 _ (by omega))
            have hB := hreg_any 10 a0 (weightedMid (fwdCandWeight I a0) b0 c0) c0 d0 0 0 (by omega)
              (he1 _ ha0) (he1 _ hm) (he1 _ hc0) (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
            omega
        · simp only [hbc, ↓reduceIte, encCmdBits_det, List.length_append, List.length_cons,
            List.length_nil, length_frame, hpl]
          have := hmk 2 (((fwdCandList I a0)[b0]?).getD 0) d0 0 0 0 0 (by omega)
            ((hcand_elem a0 b0).trans hL_le) hd0 (by omega) (by omega) (by omega) (by omega); omega
      · simp only [ht_1, ↓reduceIte]
        by_cases ht_10 : tag0 = 10
        · simp only [ht_10, ↓reduceIte, encCmdBits_univ, List.length_append, List.length_cons,
            List.length_nil, length_frame, hpl]
          have hA := hreg_any 1 a0 b0 b0 d0 0 0 (by omega) (he1 _ ha0) (he1 _ hb0) (he1 _ hb0)
            (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
          have hB := hreg_any 1 a0 (b0 + 1) c0 d0 0 0 (by omega) (he1 _ ha0) (hsucc_le _ hb0)
            (he1 _ hc0) (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
          omega
        · simp only [ht_10, ↓reduceIte]
          by_cases ht_2 : tag0 = 2
          · simp only [ht_2, ↓reduceIte]
            split_ifs <;>
              simp only [encCmdBits_halt, encCmdBits_exist, encCmdBits_univ,
                List.length_append, List.length_cons, List.length_nil, length_frame, hpl]
            · have hA := hreg_any 3 a0 b0 c0 (2 * d0) 0 0 (by omega) (he1 _ ha0) (he1 _ hb0)
                (he1 _ hc0) (h2cap0 _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
              have hB := hreg_any 3 a0 b0 c0 (2 * d0 + 1) 0 0 (by omega) (he1 _ ha0) (he1 _ hb0)
                (he1 _ hc0) (h2cap _ hd0) (he1 _ (by omega)) (he1 _ (by omega))
              omega
            · have hA := hmk 8 0 0 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega)
              have hB := hmk 7 a0 b0 0 0 0 0 (by omega) ha0 hb0 (by omega) (by omega) (by omega)
                (by omega)
              omega
            · have hA := hmk 4 a0 b0 d0 0 (b0 - 1) 0 (by omega) ha0 hb0 hd0 (by omega) (by omega)
                (by omega)
              have hB := hmk 7 a0 b0 0 0 0 0 (by omega) ha0 hb0 (by omega) (by omega) (by omega)
                (by omega)
              omega
            · simp [encNat_apply]
          · simp only [ht_2, ↓reduceIte]
            by_cases ht_3 : tag0 = 3
            · simp only [ht_3, ↓reduceIte, encCmdBits_det, List.length_append, List.length_cons,
                List.length_nil, length_frame, hpl]
              have := hreg_any 2 a0 b0 (c0 + 1) d0 0 0 (by omega) (he1 _ ha0) (he1 _ hb0)
                (hsucc_le _ hc0) (he1 _ hd0) (he1 _ (by omega)) (he1 _ (by omega)); omega
            · simp only [ht_3, ↓reduceIte]
              by_cases ht_4 : tag0 = 4
              · simp only [ht_4, ↓reduceIte]
                split_ifs <;>
                  simp only [encCmdBits_halt, encCmdBits_det, encCmdBits_univ,
                    List.length_append, List.length_cons, List.length_nil, length_frame, hpl]
                · have hmid : (d0 + e0) / 2 ≤ fwdCap I := by omega
                  have hA := hreg_any 4 a0 b0 c0 d0 ((d0 + e0) / 2) 0 (by omega) (he1 _ ha0)
                    (he1 _ hb0) (he1 _ hc0) (he1 _ hd0) (he1 _ hmid) (he1 _ (by omega))
                  have hB := hreg_any 4 a0 b0 c0 ((d0 + e0) / 2 + 1) e0 0 (by omega) (he1 _ ha0)
                    (he1 _ hb0) (he1 _ hc0) (hsucc_le _ hmid) (he1 _ he0) (he1 _ (by omega))
                  omega
                · have := hmk 5 a0 b0 c0 d0 0 0 (by omega) ha0 hb0 hc0 hd0 (by omega) (by omega)
                  omega
                · simp [encNat_apply]
              · simp only [ht_4, ↓reduceIte]
                by_cases ht_5 : tag0 = 5
                · simp only [ht_5, ↓reduceIte]
                  split_ifs <;>
                    simp only [encCmdBits_halt, encCmdBits_det, encCmdBits_exist,
                      List.length_append, List.length_cons, List.length_nil, length_frame, hpl]
                  · have hA := hreg_any 5 a0 b0 c0 d0 (e0 + 1) (2 * f0) (by omega) (he1 _ ha0)
                      (he1 _ hb0) (he1 _ hc0) (he1 _ hd0) (hsucc_le _ he0) (h2cap0 _ hf0)
                    have hB := hreg_any 5 a0 b0 c0 d0 (e0 + 1) (2 * f0 + 1) (by omega) (he1 _ ha0)
                      (he1 _ hb0) (he1 _ hc0) (he1 _ hd0) (hsucc_le _ he0) (h2cap _ hf0)
                    omega
                  · have := hmk 6 d0 f0 0 (fwdBitWidth I - 1) 0 0 (by omega) hd0 hf0 (by omega)
                      (by omega) (by omega) (by omega); omega
                  · simp [encNat_apply]
                · simp only [ht_5, ↓reduceIte]
                  by_cases ht_6 : tag0 = 6
                  · simp only [ht_6, ↓reduceIte]
                    by_cases hcd : c0 < d0
                    · simp only [hcd, ↓reduceIte,
                      encCmdBits_univ, List.length_append, List.length_cons,
                        List.length_nil, length_frame, hpl]
                      have hmid : (c0 + d0) / 2 ≤ fwdCap I := by omega
                      have hA := hreg_any 6 a0 b0 c0 ((c0 + d0) / 2) 0 0 (by omega) (he1 _ ha0)
                        (he1 _ hb0) (he1 _ hc0) (he1 _ hmid) (he1 _ (by omega)) (he1 _ (by omega))
                      have hB := hreg_any 6 a0 b0 ((c0 + d0) / 2 + 1) d0 0 0 (by omega) (he1 _ ha0)
                        (he1 _ hb0) (hsucc_le _ hmid) (he1 _ hd0) (he1 _ (by omega))
                        (he1 _ (by omega))
                      omega
                    · simp only [hcd, ↓reduceIte, encCmdBits_halt,
                      List.length_append, List.length_cons, List.length_nil]
                      have hbig := hidx_big a0 b0 c0 ha0 hc0
                      have hle : (encNat (2 + a0 * (2 * fwdBitWidth I) + 2 * c0 +
                            if b0.testBit (fwdBitWidth I - 1 - c0) = true then 0 else 1)).length ≤
                          (encNat (2 + a0 * (2 * fwdBitWidth I) + 2 * c0 + 1)).length := by
                        simp only [encNat_apply, Nat.size_eq_bits_len]
                        exact Nat.size_le_size (by split_ifs <;> omega)
                      omega
                  · simp only [ht_6, ↓reduceIte]
                    by_cases ht_7 : tag0 = 7
                    · simp only [ht_7, ↓reduceIte]
                      split_ifs <;>
                        simp only [encCmdBits_halt, encCmdBits_det,
                          List.length_append, List.length_cons, List.length_nil, length_frame, hpl]
                      · simp [encNat_apply]
                      · have := hreg_any 1 a0 0 ((fwdCandList I a0).length - 1) (b0 + 1) 0 0
                          (by omega) (he1 _ ha0) (he1 _ (by omega))
                          (he1 _ (by have := hcand_len a0; omega)) (hsucc_le _ hb0)
                          (he1 _ (by omega)) (he1 _ (by omega)); omega
                    · simp only [ht_7, ↓reduceIte]
                      split_ifs <;> simp [encCmdBits_halt, encNat_apply]

/-! ### Completeness and XSLP resource bounds for `fwdStep` -/

private theorem size_sub_le_of_halve {lo hi : ℕ} (hlt : lo < hi) :
    Nat.size ((lo + hi) / 2 - lo) + 1 ≤ Nat.size (hi - lo) ∧
    Nat.size (hi - ((lo + hi) / 2 + 1)) + 1 ≤ Nat.size (hi - lo) := by
  have h1 : (lo + hi) / 2 - lo ≤ (hi - lo) / 2 := by omega
  have h2 : hi - ((lo + hi) / 2 + 1) ≤ (hi - lo) / 2 := by omega
  have hpos : 0 < hi - lo := by omega
  have hsz : Nat.size ((hi - lo) / 2) + 1 ≤ Nat.size (hi - lo) := by
    have hge : 1 ≤ Nat.size (hi - lo) := Nat.size_pos.2 hpos
    have hlt2 : hi - lo < 2 ^ Nat.size (hi - lo) := Nat.lt_size_self _
    have hdiv : (hi - lo) / 2 < 2 ^ (Nat.size (hi - lo) - 1) := by
      have heq : Nat.size (hi - lo) = (Nat.size (hi - lo) - 1) + 1 := by omega
      have hpow : 2 ^ Nat.size (hi - lo) = 2 * 2 ^ (Nat.size (hi - lo) - 1) := by
        conv_lhs => rw [heq, pow_succ]
        ring
      omega
    have := Nat.size_le.2 hdiv
    omega
  exact ⟨by have := Nat.size_le_size h1; omega, by have := Nat.size_le_size h2; omega⟩

private theorem tag6_complete {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk extra : List Bool}
    (hAnc : AncStack I anc stk) {s lo hi : ℕ}
    (hs : s < anc.length) (hs_cap : s ≤ fwdCap I)
    (hlo : lo ≤ hi) (hhi : hi < fwdBitWidth I) :
    ∃ T : TypedProgTree (fun r => fwdStep (r, I))
        (mkFwdReg 6 s anc[s].2 lo hi 0 0) (stk ++ extra), T.Accepting ∧
      T.AllRegs (fwdRegOk I) ∧
      T.stackSize ≤ (stk ++ extra).length ∧
      T.nondeterminism = 0 ∧
      T.conondeterminism ≤ Nat.size (hi - lo) ∧
      T.alternationAux (some true) = 0 := by
  set j := anc[s].2
  have hj_lt : j < I.csp.domains.length := (hAnc.all_dom anc[s] (List.getElem_mem hs)).1
  have hj_cap : j ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hB_cap : fwdBitWidth I < fwdCap I := fwdBitWidth_lt_fwdCap I
  have hlo_cap : lo ≤ fwdCap I := by omega
  have hhi_cap : hi ≤ fwdCap I := by omega
  have hreg : fwdRegOk I (mkFwdReg 6 s j lo hi 0 0) :=
    ⟨by omega, hs_cap, hj_cap, hlo_cap, hhi_cap, by omega, by omega⟩
  by_cases hlt : lo < hi
  · have hcmd : fwdStep (mkFwdReg 6 s j lo hi 0 0, I) =
        .univ none (mkFwdReg 6 s j lo ((lo + hi) / 2) 0 0)
          none (mkFwdReg 6 s j ((lo + hi) / 2 + 1) hi 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hs_cap, Nat.min_eq_left hj_cap,
        Nat.min_eq_left hlo_cap, Nat.min_eq_left hhi_cap, hlt]
    obtain ⟨Tl, l1, l2, l3, l4, l5, l6⟩ := tag6_complete hAnc (extra := extra) hs hs_cap
      (lo := lo) (hi := (lo + hi) / 2) (by omega) (by omega)
    obtain ⟨Tr, r1, r2, r3, r4, r5, r6⟩ := tag6_complete hAnc (extra := extra) hs hs_cap
      (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) hhi
    have hsz := size_sub_le_of_halve hlt
    have hnil : stk ++ extra = stk ++ extra ++ (none : Option Bool).toList := by simp
    refine ⟨.univ hcmd (Tl.cast rfl hnil) (Tr.cast rfl hnil),
      ⟨TypedProgTree.Accepting_cast rfl hnil l1, TypedProgTree.Accepting_cast rfl hnil r1⟩,
      ⟨hreg, (TypedProgTree.AllRegs_cast rfl hnil).2 l2,
        (TypedProgTree.AllRegs_cast rfl hnil).2 r2⟩, ?_, ?_, ?_, ?_⟩
    · simp only [TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]; omega
    · simp only [TypedProgTree.nondeterminism_univ,
      TypedProgTree.nondeterminism_cast, l4, r4, max_self]
    · simp only [TypedProgTree.conondeterminism_univ, TypedProgTree.conondeterminism_cast]; omega
    · simp only [TypedProgTree.alternationAux_univ, TypedProgTree.alternationAux_cast, ↓reduceIte,
        zero_add, l6, r6, max_self]
  · have heq : hi = lo := by omega
    subst hi
    have hcmd : fwdStep (mkFwdReg 6 s j lo lo 0 0, I) =
        .halt (2 + s * (2 * fwdBitWidth I) + 2 * lo +
          if j.testBit (fwdBitWidth I - 1 - lo) then 0 else 1) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hs_cap, Nat.min_eq_left hj_cap,
        Nat.min_eq_left hlo_cap]
    refine ⟨.halt hcmd, ?_, hreg, le_rfl, rfl, Nat.zero_le _, rfl⟩
    have hidx_lt : 2 + s * (2 * fwdBitWidth I) + 2 * lo +
        (if j.testBit (fwdBitWidth I - 1 - lo) then 0 else 1) < stk.length := by
      rw [hAnc.length_stk]
      have hmul : (s + 1) * (2 * fwdBitWidth I) ≤ anc.length * (2 * fwdBitWidth I) :=
        Nat.mul_le_mul_right _ (by omega)
      have hdist : (s + 1) * (2 * fwdBitWidth I) =
          s * (2 * fwdBitWidth I) + 2 * fwdBitWidth I := by ring
      split_ifs <;> omega
    have hget := hAnc.get_dualRail hs hhi (j.testBit (fwdBitWidth I - 1 - lo))
    simp only [TypedProgTree.Accepting_halt, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hidx_lt]
    rw [List.getD_eq_getElem?_getD] at hget
    rw [hget]
    cases j.testBit (fwdBitWidth I - 1 - lo) <;> rfl
termination_by hi - lo
decreasing_by all_goals omega

private theorem tag5_complete {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {anc : List (ℕ × ℕ)} {stk extra : List Bool}
    (hAnc : AncStack I anc stk) {uIdx idx_u s : ℕ}
    (hu_can : fwdIsCanon I uIdx = true)
    (hlink : ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true)
    (hs : s < anc.length) (hidx_u : idx_u < I.csp.domains.length)
    (hallow : I.csp.allows ((I.csp.graph.vertices[anc[s].1]?).getD 0)
      ((I.csp.graph.vertices[uIdx]?).getD 0)
      ((I.csp.domains[anc[s].2]?).getD (0, 0)).2 ((I.csp.domains[idx_u]?).getD (0, 0)).2)
    {r : ℕ} (hr : r ≤ fwdBitWidth I) :
    ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
        (mkFwdReg 5 uIdx anc.length idx_u s r (anc[s].2 / 2 ^ (fwdBitWidth I - r))) (stk ++ extra),
      T.Accepting ∧
      T.AllRegs (fwdRegOk I) ∧
      T.stackSize ≤ (stk ++ extra).length ∧
      T.nondeterminism ≤ fwdBitWidth I - r ∧
      T.conondeterminism ≤ Nat.size (fwdBitWidth I) ∧
      T.alternationAux (some true) ≤ 2 ∧
      T.alternationAux (some false) ≤ 1 := by
  set B := fwdBitWidth I
  set j := anc[s].2
  have ⟨hdep_lt, hiter_u⟩ := ancStack_parent_and_depth hF hAnc hu_can (Or.inr hlink)
  have hu_lt : uIdx < I.csp.graph.vertices.length := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
  have hu_cap : uIdx ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hdep_cap : anc.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hidx_cap : idx_u ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hs_cap : s ≤ fwdCap I := by omega
  have hj_dom := hAnc.all_dom anc[s] (List.getElem_mem hs)
  have hj_cap : j ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hr_cap : r ≤ fwdCap I := le_of_lt (hr.trans_lt (fwdBitWidth_lt_fwdCap I))
  have hf_cap : j / 2 ^ (B - r) ≤ fwdCap I := (Nat.div_le_self _ _).trans hj_cap
  have hreg : fwdRegOk I (mkFwdReg 5 uIdx anc.length idx_u s r (j / 2 ^ (B - r))) :=
    ⟨by omega, hu_cap, hdep_cap, hidx_cap, hs_cap, hr_cap, hf_cap⟩
  have hnil : stk ++ extra = stk ++ extra ++ (none : Option Bool).toList := by simp
  by_cases hlt : r < B
  · have hcmd : fwdStep (mkFwdReg 5 uIdx anc.length idx_u s r (j / 2 ^ (B - r)), I) =
        .exist none (mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (2 * (j / 2 ^ (B - r))))
          none (mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (2 * (j / 2 ^ (B - r)) + 1)) := by
      simp [fwdStep_some, mkFwdReg_eq, B, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hs_cap, Nat.min_eq_left hr_cap,
        Nat.min_eq_left hf_cap, hlt]
    obtain ⟨Tch, c1, c2, c3, c4, c5, _, c7⟩ := tag5_complete hF hAnc (extra := extra) hu_can hlink
      hs hidx_u hallow (r := r + 1) (by omega)
    have hdiv_step : j / 2 ^ (B - (r + 1)) =
        2 * (j / 2 ^ (B - r)) + (j / 2 ^ (B - (r + 1))) % 2 := by
      have hpow : 2 ^ (B - r) = 2 ^ (B - (r + 1)) * 2 := by
        rw [show B - r = (B - (r + 1)) + 1 by omega, pow_succ]
      rw [hpow, ← Nat.div_div_eq_div_mul]
      omega
    rcases Nat.mod_two_eq_zero_or_one (j / 2 ^ (B - (r + 1))) with hm0 | hm1
    · rw [hm0, add_zero] at hdiv_step
      have hr_eq : mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (j / 2 ^ (B - (r + 1))) =
          mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (2 * (j / 2 ^ (B - r))) := by
        rw [hdiv_step]
      let Tch' := Tch.cast hr_eq hnil
      refine ⟨.exist hcmd false Tch', TypedProgTree.Accepting_cast hr_eq hnil c1,
        ⟨hreg, (TypedProgTree.AllRegs_cast hr_eq hnil).2 c2⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Tch', TypedProgTree.stackSize_exist, TypedProgTree.stackSize_cast]; omega
      · simp only [Tch', TypedProgTree.nondeterminism_exist,
        TypedProgTree.nondeterminism_cast]; omega
      · simp only [Tch', TypedProgTree.conondeterminism_exist, TypedProgTree.conondeterminism_cast]
        exact c5
      · simp only [Tch', TypedProgTree.alternationAux_exist, TypedProgTree.alternationAux_cast,
          Option.some.injEq, Bool.true_eq_false, ↓reduceIte]; omega
      · simp only [Tch', TypedProgTree.alternationAux_exist, TypedProgTree.alternationAux_cast,
          ↓reduceIte, zero_add]; exact c7
    · rw [hm1] at hdiv_step
      have hr_eq : mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (j / 2 ^ (B - (r + 1))) =
          mkFwdReg 5 uIdx anc.length idx_u s (r + 1) (2 * (j / 2 ^ (B - r)) + 1) := by
        rw [hdiv_step]
      let Tch' := Tch.cast hr_eq hnil
      refine ⟨.exist hcmd true Tch', TypedProgTree.Accepting_cast hr_eq hnil c1,
        ⟨hreg, (TypedProgTree.AllRegs_cast hr_eq hnil).2 c2⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Tch', TypedProgTree.stackSize_exist, TypedProgTree.stackSize_cast]; omega
      · simp only [Tch', TypedProgTree.nondeterminism_exist,
        TypedProgTree.nondeterminism_cast]; omega
      · simp only [Tch', TypedProgTree.conondeterminism_exist, TypedProgTree.conondeterminism_cast]
        exact c5
      · simp only [Tch', TypedProgTree.alternationAux_exist, TypedProgTree.alternationAux_cast,
          Option.some.injEq, Bool.true_eq_false, ↓reduceIte]; omega
      · simp only [Tch', TypedProgTree.alternationAux_exist, TypedProgTree.alternationAux_cast,
          ↓reduceIte, zero_add]; exact c7
  · have hreq : r = B := by omega
    subst r
    have hancIdx : (parentIdxOf I.forest I.csp.graph)^[min (anc.length - s)
        I.csp.graph.vertices.length] (min uIdx I.csp.graph.vertices.length) = anc[s].1 := by
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (le_of_lt hu_lt)]
      exact hiter_u s hs
    have hallowB : allowsB I.csp ((I.csp.graph.vertices[anc[s].1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0)
        ((I.csp.domains[j]?).getD (0, 0)).2 ((I.csp.domains[idx_u]?).getD (0, 0)).2 = true :=
      (allowsB_eq_true_iff I.csp _ _ _ _).2 hallow
    have hdivB : j / 2 ^ (B - B) = j := by simp
    have hcmd : fwdStep (mkFwdReg 5 uIdx anc.length idx_u s B (j / 2 ^ (B - B)), I) =
        .det none (mkFwdReg 6 s j 0 (B - 1) 0 0) := by
      rw [hdivB]
      have hj_lt : anc[s].2 < I.csp.domains.length := hj_dom.1
      have hj_v : ((I.csp.domains[anc[s].2]?).getD (0, 0)).1 =
          (I.csp.graph.vertices[anc[s].1]?).getD 0 := hj_dom.2
      have hr_cap' : fwdBitWidth I ≤ fwdCap I := hr_cap
      have hj_cap' : anc[s].2 ≤ fwdCap I := hj_cap
      have hallowB' : allowsB I.csp ((I.csp.graph.vertices[anc[s].1]?).getD 0)
          ((I.csp.graph.vertices[uIdx]?).getD 0)
          ((I.csp.domains[anc[s].2]?).getD (0, 0)).2 ((I.csp.domains[idx_u]?).getD (0, 0)).2 =
          true := hallowB
      rw [List.getElem?_eq_getElem hj_lt, Option.getD_some] at hj_v hallowB'
      simp [fwdStep_some, mkFwdReg_eq, B, j, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hs_cap, Nat.min_eq_left hr_cap',
        Nat.min_eq_left hj_cap', hancIdx, hj_lt, hj_v, hallowB']
    have hBpos := fwdBitWidth_pos I
    obtain ⟨T6, t1, t2, t3, t4, t5, t6⟩ := tag6_complete hAnc (extra := extra) hs hs_cap
      (lo := 0) (hi := B - 1) (Nat.zero_le _) (by omega)
    let T6' := T6.cast rfl hnil
    refine ⟨.det hcmd T6', TypedProgTree.Accepting_cast rfl hnil t1,
      ⟨hreg, (TypedProgTree.AllRegs_cast rfl hnil).2 t2⟩,
      by simp only [T6', TypedProgTree.stackSize_det, TypedProgTree.stackSize_cast]; omega,
      by simp only [T6', TypedProgTree.nondeterminism_det, TypedProgTree.nondeterminism_cast, t4]
         omega, ?_, ?_, ?_⟩
    · simp only [T6', TypedProgTree.conondeterminism_det, TypedProgTree.conondeterminism_cast]
      exact t5.trans (Nat.size_le_size (by omega))
    · simp only [T6', TypedProgTree.alternationAux_det,
      TypedProgTree.alternationAux_cast, t6]; omega
    · simp only [T6', TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_cast]
      have hsw : ∀ {r' sk'} (U : TypedProgTree (fun reg => fwdStep (reg, I)) r' sk'),
          U.alternationAux (some true) = 0 → U.alternationAux (some false) ≤ 1 := by
        intro r' sk' U
        induction U with
        | halt _ => intro _; simp [TypedProgTree.alternationAux_halt]
        | det _ ch ih => exact ih
        | exist _ _ _ _ => intro h; simp [TypedProgTree.alternationAux_exist] at h
        | univ _ l r' _ _ =>
          intro h
          simp only [TypedProgTree.alternationAux_univ, ↓reduceIte,
            zero_add, Option.some.injEq, Bool.false_eq_true] at h ⊢
          omega
      exact hsw T6 t6
termination_by fwdBitWidth I - r
decreasing_by omega

private theorem tag4_complete {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {anc : List (ℕ × ℕ)} {stk extra : List Bool}
    (hAnc : AncStack I anc stk) {uIdx idx_u lo hi : ℕ}
    (hu_can : fwdIsCanon I uIdx = true)
    (hlink : ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true)
    (hidx_u : idx_u < I.csp.domains.length)
    (hlo : lo ≤ hi) (hhi : hi < anc.length)
    (hcompat : ∀ s (_h1 : lo ≤ s) (_h2 : s ≤ hi),
      I.csp.graph.toSimpleGraph.Adj ((I.csp.graph.vertices[(anc[s]'(by omega)).1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0) →
      I.csp.allows ((I.csp.graph.vertices[(anc[s]'(by omega)).1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0)
        ((I.csp.domains[(anc[s]'(by omega)).2]?).getD (0, 0)).2
        ((I.csp.domains[idx_u]?).getD (0, 0)).2) :
    ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
        (mkFwdReg 4 uIdx anc.length idx_u lo hi 0) (stk ++ extra), T.Accepting ∧
      T.AllRegs (fwdRegOk I) ∧
      T.stackSize ≤ (stk ++ extra).length ∧
      T.nondeterminism ≤ fwdBitWidth I ∧
      T.conondeterminism ≤ Nat.size (hi - lo) + Nat.size (fwdBitWidth I) ∧
      T.alternationAux (some true) ≤ 2 := by
  have ⟨hdep_lt, hiter_u⟩ := ancStack_parent_and_depth hF hAnc hu_can (Or.inr hlink)
  have hu_lt : uIdx < I.csp.graph.vertices.length := by
    simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
  have hu_cap : uIdx ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hdep_cap : anc.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hidx_cap : idx_u ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hlo_cap : lo ≤ fwdCap I := by omega
  have hhi_cap : hi ≤ fwdCap I := by omega
  have hreg : fwdRegOk I (mkFwdReg 4 uIdx anc.length idx_u lo hi 0) :=
    ⟨by omega, hu_cap, hdep_cap, hidx_cap, hlo_cap, hhi_cap, by omega⟩
  have hnil : stk ++ extra = stk ++ extra ++ (none : Option Bool).toList := by simp
  by_cases hlt : lo < hi
  · have hcmd : fwdStep (mkFwdReg 4 uIdx anc.length idx_u lo hi 0, I) =
        .univ none (mkFwdReg 4 uIdx anc.length idx_u lo ((lo + hi) / 2) 0)
          none (mkFwdReg 4 uIdx anc.length idx_u ((lo + hi) / 2 + 1) hi 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
        Nat.min_eq_left hidx_cap, Nat.min_eq_left hlo_cap, Nat.min_eq_left hhi_cap, hlt]
    obtain ⟨Tl, l1, l2, l3, l4, l5, l6⟩ := tag4_complete hF hAnc (extra := extra) hu_can hlink
      hidx_u (lo := lo) (hi := (lo + hi) / 2) (by omega) (by omega)
      fun s h1 h2 => hcompat s h1 (by omega)
    obtain ⟨Tr, r1, r2, r3, r4, r5, r6⟩ := tag4_complete hF hAnc (extra := extra) hu_can hlink
      hidx_u (lo := (lo + hi) / 2 + 1) (hi := hi) (by omega) hhi
      fun s h1 h2 => hcompat s (by omega) h2
    have hsz := size_sub_le_of_halve hlt
    refine ⟨.univ hcmd (Tl.cast rfl hnil) (Tr.cast rfl hnil),
      ⟨TypedProgTree.Accepting_cast rfl hnil l1, TypedProgTree.Accepting_cast rfl hnil r1⟩,
      ⟨hreg, (TypedProgTree.AllRegs_cast rfl hnil).2 l2,
        (TypedProgTree.AllRegs_cast rfl hnil).2 r2⟩, ?_, ?_, ?_, ?_⟩
    · simp only [TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]; omega
    · simp only [TypedProgTree.nondeterminism_univ, TypedProgTree.nondeterminism_cast]; omega
    · simp only [TypedProgTree.conondeterminism_univ, TypedProgTree.conondeterminism_cast]; omega
    · simp only [TypedProgTree.alternationAux_univ,
      TypedProgTree.alternationAux_cast, ↓reduceIte, zero_add]; omega
  · have heq : hi = lo := by omega
    subst hi
    have hancIdx : (parentIdxOf I.forest I.csp.graph)^[min (anc.length - lo)
        I.csp.graph.vertices.length] (min uIdx I.csp.graph.vertices.length) = anc[lo].1 := by
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (le_of_lt hu_lt)]
      exact hiter_u lo hhi
    by_cases hadj : isAdjB I.csp.graph ((I.csp.graph.vertices[anc[lo].1]?).getD 0)
        ((I.csp.graph.vertices[uIdx]?).getD 0) = true
    · have hcmd : fwdStep (mkFwdReg 4 uIdx anc.length idx_u lo lo 0, I) =
          .det none (mkFwdReg 5 uIdx anc.length idx_u lo 0 0) := by
        simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap,
          Nat.min_eq_left hidx_cap, Nat.min_eq_left hlo_cap, hancIdx, hadj]
      have hallow := hcompat lo le_rfl le_rfl ((isAdjB_eq_true_iff _ _ _).1 hadj)
      obtain ⟨T5, t1, t2, t3, t4, t5, t6, _⟩ := tag5_complete hF hAnc (extra := extra) hu_can hlink
        hhi hidx_u hallow (r := 0) (Nat.zero_le _)
      have hdiv0 : anc[lo].2 / 2 ^ (fwdBitWidth I - 0) = 0 := by
        rw [Nat.sub_zero]
        exact Nat.div_eq_of_lt ((hAnc.all_dom anc[lo] (List.getElem_mem hhi)).1.trans
          (domLen_lt_two_pow_fwdBitWidth I))
      have hr_eq : mkFwdReg 5 uIdx anc.length idx_u lo 0 (anc[lo].2 / 2 ^ (fwdBitWidth I - 0)) =
          mkFwdReg 5 uIdx anc.length idx_u lo 0 0 := by rw [hdiv0]
      let T5' := T5.cast hr_eq hnil
      refine ⟨.det hcmd T5', TypedProgTree.Accepting_cast hr_eq hnil t1,
        ⟨hreg, (TypedProgTree.AllRegs_cast hr_eq hnil).2 t2⟩,
        by simp only [T5', TypedProgTree.stackSize_det, TypedProgTree.stackSize_cast]; omega,
        by simp only [T5', TypedProgTree.nondeterminism_det,
          TypedProgTree.nondeterminism_cast]; omega,
        by simp only [T5', TypedProgTree.conondeterminism_det, TypedProgTree.conondeterminism_cast]
           omega, by simp only [T5', TypedProgTree.alternationAux_det,
          TypedProgTree.alternationAux_cast]; omega⟩
    · have hcmd : fwdStep (mkFwdReg 4 uIdx anc.length idx_u lo lo 0, I) = .halt 0 := by
        simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap,
          Nat.min_eq_left hdep_cap, Nat.min_eq_left hlo_cap, hancIdx, hadj]
      have h0 : (stk ++ extra).getD 0 false = true := by rw [hAnc.stk_eq]; rfl
      refine ⟨.halt hcmd, h0, hreg, le_rfl, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
termination_by hi - lo
decreasing_by all_goals omega

private theorem tag1_complete_of_tag2 {I : BinCSPTDInstance} {anc : List (ℕ × ℕ)} {stk : List Bool}
    {p S_st S_nd S_co_base S_alt : ℕ}
    (hp_cap : p ≤ fwdCap I) (hdep_cap : anc.length ≤ fwdCap I)
    (hstk_le : stk.length ≤ S_st)
    (hw_pos : ∀ idx < (fwdCandList I p).length, 1 ≤ fwdCandWeight I p idx)
    (htag2 : ∀ idx < (fwdCandList I p).length, ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 2 (((fwdCandList I p)[idx]?).getD 0) anc.length 0 0 0 0) stk, T.Accepting ∧
        T.AllRegs (fwdRegOk I) ∧
        T.stackSize ≤ S_st ∧
        T.nondeterminism ≤ S_nd ∧
        T.conondeterminism ≤ S_co_base + 2 * Nat.log2 (fwdCandWeight I p idx) ∧
        T.alternationAux (some true) ≤ S_alt)
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < (fwdCandList I p).length) :
    ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
        (mkFwdReg 1 p lo hi anc.length 0 0) stk, T.Accepting ∧
      T.AllRegs (fwdRegOk I) ∧
      T.stackSize ≤ S_st ∧
      T.nondeterminism ≤ S_nd ∧
      T.conondeterminism ≤ S_co_base + 2 * Nat.log2 (rangeWeight (fwdCandWeight I p) lo hi) + 2 ∧
      T.alternationAux (some true) ≤ S_alt := by
  have hclen_le : (fwdCandList I p).length ≤ I.csp.graph.vertices.length := by
    simp only [fwdCandList_eq]
    split_ifs <;> exact (List.length_filter_le _ _).trans (by simp)
  have hlo_cap : lo ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hhi_cap : hi ≤ fwdCap I := by simp only [fwdCap_eq]; omega
  have hreg1 : fwdRegOk I (mkFwdReg 1 p lo hi anc.length 0 0) :=
    ⟨by omega, hp_cap, hlo_cap, hhi_cap, hdep_cap, by omega, by omega⟩
  have hnil : stk = stk ++ (none : Option Bool).toList := by simp
  have hlog_mono : ∀ {a b : ℕ}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
    intro a b hab; rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hab
  have hlog_half : ∀ {a b : ℕ}, 1 ≤ a → 2 * a ≤ b → Nat.log2 a + 1 ≤ Nat.log2 b := by
    intro a b ha hab
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    have h1 : Nat.log 2 (2 * a) = Nat.log 2 a + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
    rw [← h1]; exact Nat.log_mono_right hab
  by_cases hlt : lo < hi
  · set w := fwdCandWeight I p
    set m := weightedMid w lo hi
    have hspec := weightedMid_spec w (le_of_lt hlt)
    have hcmd : fwdStep (mkFwdReg 1 p lo hi anc.length 0 0, I) =
        if m = lo then
          .univ none (mkFwdReg 1 p lo lo anc.length 0 0)
            none (mkFwdReg 1 p (lo + 1) hi anc.length 0 0)
        else if m = hi then
          .univ none (mkFwdReg 1 p hi hi anc.length 0 0)
            none (mkFwdReg 1 p lo (hi - 1) anc.length 0 0)
        else
          .univ none (mkFwdReg 1 p lo (m - 1) anc.length 0 0)
            none (mkFwdReg 10 p m hi anc.length 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, m, w, Nat.min_eq_left hp_cap,
        Nat.min_eq_left hlo_cap, Nat.min_eq_left hhi_cap, Nat.min_eq_left hdep_cap, hlt]
    have hleaf_co : ∀ j, lo ≤ j → j ≤ hi →
        ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
            (mkFwdReg 1 p j j anc.length 0 0) stk,
          T.Accepting ∧ T.AllRegs (fwdRegOk I) ∧ T.stackSize ≤ S_st ∧
          T.nondeterminism ≤ S_nd ∧
          T.conondeterminism ≤ S_co_base + 2 * Nat.log2 (rangeWeight w lo hi) ∧
          T.alternationAux (some true) ≤ S_alt := by
      intro j hj1 hj2
      have hj_cap : j ≤ fwdCap I := by omega
      have hcmd_j : fwdStep (mkFwdReg 1 p j j anc.length 0 0, I) =
          .det none (mkFwdReg 2 (((fwdCandList I p)[j]?).getD 0) anc.length 0 0 0 0) := by
        simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hp_cap,
          Nat.min_eq_left hj_cap, Nat.min_eq_left hdep_cap]
      obtain ⟨T2, t1, t2, t3, t4, t5, t6⟩ := htag2 j (by omega)
      have hw_le : w j ≤ rangeWeight w lo hi := rangeWeight_ge_self w hj1 hj2
      have hlg := hlog_mono hw_le
      let T2' := T2.cast rfl hnil
      refine ⟨.det hcmd_j T2', TypedProgTree.Accepting_cast rfl hnil t1,
        ⟨⟨by omega, hp_cap, hj_cap, hj_cap, hdep_cap, by omega, by omega⟩,
          (TypedProgTree.AllRegs_cast rfl hnil).2 t2⟩,
        by simp only [T2', TypedProgTree.stackSize_det, TypedProgTree.stackSize_cast]; omega, by
          simp only [T2', TypedProgTree.nondeterminism_det, TypedProgTree.nondeterminism_cast]
          exact t4, by
          simp only [T2', TypedProgTree.conondeterminism_det, TypedProgTree.conondeterminism_cast]
          omega, by
          simp only [T2', TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_cast]
          exact t6⟩
    split_ifs at hcmd with hml hmh
    · obtain ⟨Tl, l1, l2, l3, l4, l5, l6⟩ := hleaf_co lo le_rfl (le_of_lt hlt)
      obtain ⟨Tr, r1, r2, r3, r4, r5, r6⟩ := tag1_complete_of_tag2 hp_cap hdep_cap hstk_le hw_pos
        htag2 (lo := lo + 1) (hi := hi) (by omega) hhi
      have hhalf : 2 * rangeWeight w (lo + 1) hi ≤ rangeWeight w lo hi := by
        have h1 := hspec.2.2.2.2 (by omega : m < hi)
        change 2 * rangeWeight w (m + 1) hi ≤ rangeWeight w lo hi at h1
        rwa [hml] at h1
      have hpos := rangeWeight_pos w (lo := lo + 1) (hi := hi) (by omega)
        fun t ht1 ht2 => hw_pos t (by omega)
      have hlg := hlog_half hpos hhalf
      dsimp only [w] at l5 r5 hlg ⊢
      refine ⟨.univ hcmd (Tl.cast rfl hnil) (Tr.cast rfl hnil),
        ⟨TypedProgTree.Accepting_cast rfl hnil l1, TypedProgTree.Accepting_cast rfl hnil r1⟩,
        ⟨hreg1, (TypedProgTree.AllRegs_cast rfl hnil).2 l2,
          (TypedProgTree.AllRegs_cast rfl hnil).2 r2⟩, ?_, ?_, ?_, ?_⟩
      · simp only [TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]; omega
      · simp only [TypedProgTree.nondeterminism_univ, TypedProgTree.nondeterminism_cast]; omega
      · simp only [TypedProgTree.conondeterminism_univ, TypedProgTree.conondeterminism_cast]; omega
      · simp only [TypedProgTree.alternationAux_univ,
        TypedProgTree.alternationAux_cast, ↓reduceIte, zero_add]; omega
    · obtain ⟨Tl, l1, l2, l3, l4, l5, l6⟩ := hleaf_co hi (le_of_lt hlt) le_rfl
      obtain ⟨Tr, r1, r2, r3, r4, r5, r6⟩ := tag1_complete_of_tag2 hp_cap hdep_cap hstk_le hw_pos
        htag2 (lo := lo) (hi := hi - 1) (by omega) (by omega)
      have hhalf : 2 * rangeWeight w lo (hi - 1) < rangeWeight w lo hi := by
        have h1 := hspec.2.2.2.1 (by omega : lo < m)
        change 2 * rangeWeight w lo (m - 1) < rangeWeight w lo hi at h1
        rwa [hmh] at h1
      have hpos := rangeWeight_pos w (lo := lo) (hi := hi - 1) (by omega)
        fun t ht1 ht2 => hw_pos t (by omega)
      have hlg := hlog_half hpos (le_of_lt hhalf)
      dsimp only [w] at l5 r5 hlg ⊢
      refine ⟨.univ hcmd (Tl.cast rfl hnil) (Tr.cast rfl hnil),
        ⟨TypedProgTree.Accepting_cast rfl hnil l1, TypedProgTree.Accepting_cast rfl hnil r1⟩,
        ⟨hreg1, (TypedProgTree.AllRegs_cast rfl hnil).2 l2,
          (TypedProgTree.AllRegs_cast rfl hnil).2 r2⟩, ?_, ?_, ?_, ?_⟩
      · simp only [TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]; omega
      · simp only [TypedProgTree.nondeterminism_univ, TypedProgTree.nondeterminism_cast]; omega
      · simp only [TypedProgTree.conondeterminism_univ, TypedProgTree.conondeterminism_cast]; omega
      · simp only [TypedProgTree.alternationAux_univ,
        TypedProgTree.alternationAux_cast, ↓reduceIte, zero_add]; omega
    · have hm_lt_hi : m < hi := lt_of_le_of_ne hspec.2.1 hmh
      have hlo_lt_m : lo < m := lt_of_le_of_ne hspec.1 (Ne.symm hml)
      obtain ⟨Tl, l1, l2, l3, l4, l5, l6⟩ := tag1_complete_of_tag2 hp_cap hdep_cap hstk_le hw_pos
        htag2 (lo := lo) (hi := m - 1) (by omega) (by omega)
      obtain ⟨Tm, m1, m2, m3, m4, m5, m6⟩ := hleaf_co m (le_of_lt hlo_lt_m) (le_of_lt hm_lt_hi)
      obtain ⟨Tr, r1, r2, r3, r4, r5, r6⟩ := tag1_complete_of_tag2 hp_cap hdep_cap hstk_le hw_pos
        htag2 (lo := m + 1) (hi := hi) (by omega) hhi
      have hm_cap : m ≤ fwdCap I := by omega
      have hcmd10 : fwdStep (mkFwdReg 10 p m hi anc.length 0 0, I) =
          .univ none (mkFwdReg 1 p m m anc.length 0 0)
            none (mkFwdReg 1 p (m + 1) hi anc.length 0 0) := by
        simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hp_cap,
          Nat.min_eq_left hm_cap, Nat.min_eq_left hhi_cap, Nat.min_eq_left hdep_cap]
      have hreg10 : fwdRegOk I (mkFwdReg 10 p m hi anc.length 0 0) :=
        ⟨by omega, hp_cap, hm_cap, hhi_cap, hdep_cap, by omega, by omega⟩
      have hhalfL : 2 * rangeWeight w lo (m - 1) < rangeWeight w lo hi := hspec.2.2.2.1 hlo_lt_m
      have hhalfR : 2 * rangeWeight w (m + 1) hi ≤ rangeWeight w lo hi := hspec.2.2.2.2 hm_lt_hi
      have hposL := rangeWeight_pos w (lo := lo) (hi := m - 1) (by omega)
        fun t ht1 ht2 => hw_pos t (by omega)
      have hposR := rangeWeight_pos w (lo := m + 1) (hi := hi) (by omega)
        fun t ht1 ht2 => hw_pos t (by omega)
      have hlgL := hlog_half hposL (le_of_lt hhalfL)
      have hlgR := hlog_half hposR hhalfR
      dsimp only [w] at l5 m5 r5 hlgL hlgR ⊢
      let Tr10 : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 10 p m hi anc.length 0 0) stk :=
        .univ hcmd10 (Tm.cast rfl hnil) (Tr.cast rfl hnil)
      have hTr10_acc : Tr10.Accepting :=
        ⟨TypedProgTree.Accepting_cast rfl hnil m1, TypedProgTree.Accepting_cast rfl hnil r1⟩
      have hTr10_reg : Tr10.AllRegs (fwdRegOk I) :=
        ⟨hreg10, (TypedProgTree.AllRegs_cast rfl hnil).2 m2,
          (TypedProgTree.AllRegs_cast rfl hnil).2 r2⟩
      refine ⟨.univ hcmd (Tl.cast rfl hnil) (Tr10.cast rfl hnil),
        ⟨TypedProgTree.Accepting_cast rfl hnil l1, TypedProgTree.Accepting_cast rfl hnil hTr10_acc⟩,
        ⟨hreg1, (TypedProgTree.AllRegs_cast rfl hnil).2 l2,
          (TypedProgTree.AllRegs_cast rfl hnil).2 hTr10_reg⟩, ?_, ?_, ?_, ?_⟩
      · simp only [Tr10, TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]; omega
      · simp only [Tr10, TypedProgTree.nondeterminism_univ,
        TypedProgTree.nondeterminism_cast]; omega
      · simp only [Tr10, TypedProgTree.conondeterminism_univ,
        TypedProgTree.conondeterminism_cast]; omega
      · simp only [Tr10, TypedProgTree.alternationAux_univ,
        TypedProgTree.alternationAux_cast, ↓reduceIte, zero_add]; omega
  · have heq : hi = lo := by omega
    subst hi
    have hcmd : fwdStep (mkFwdReg 1 p lo lo anc.length 0 0, I) =
        .det none (mkFwdReg 2 (((fwdCandList I p)[lo]?).getD 0) anc.length 0 0 0 0) := by
      simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hp_cap,
        Nat.min_eq_left hlo_cap, Nat.min_eq_left hdep_cap]
    obtain ⟨T2, t1, t2, t3, t4, t5, t6⟩ := htag2 lo hhi
    let T2' := T2.cast rfl hnil
    refine ⟨.det hcmd T2', TypedProgTree.Accepting_cast rfl hnil t1,
      ⟨hreg1, (TypedProgTree.AllRegs_cast rfl hnil).2 t2⟩,
      by simp only [T2', TypedProgTree.stackSize_det, TypedProgTree.stackSize_cast]; omega,
      by simp only [T2', TypedProgTree.nondeterminism_det,
        TypedProgTree.nondeterminism_cast]; exact t4,
      by simp only [T2', TypedProgTree.conondeterminism_det,
        TypedProgTree.conondeterminism_cast, rangeWeight_self]; omega,
      by simp only [T2', TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_cast]
         exact t6⟩
termination_by hi - lo
decreasing_by
  · omega
  · omega
  · dsimp only [m, w] at hm_lt_hi; omega
  · dsimp only [m, w] at hlo_lt_m; omega

private theorem tag2_complete {I : BinCSPTDInstance} (hF : I.forest.IsValidFor I.csp.graph)
    {η : ℕ → ℕ} (hη : I.csp.IsSatisfyingAssignment η) :
    ∀ (rem : ℕ) {anc : List (ℕ × ℕ)} {stk : List Bool}, I.forest.depth - anc.length ≤ rem →
      AncStack I anc stk →
      (∀ p ∈ anc, ((I.csp.domains[p.2]?).getD (0, 0)).2 = η ((I.csp.graph.vertices[p.1]?).getD 0)) →
      ∀ {uIdx : ℕ}, fwdIsCanon I uIdx = true →
        ((anc = [] ∧ fwdIsRoot I uIdx = true) ∨
          ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true) →
        ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
            (mkFwdReg 2 uIdx anc.length 0 0 0 0) stk, T.Accepting ∧
          T.AllRegs (fwdRegOk I) ∧
          T.stackSize ≤ 2 + I.forest.depth * (2 * fwdBitWidth I) ∧
          T.nondeterminism ≤ (I.forest.depth - anc.length + 1) * fwdBitWidth I ∧
          T.conondeterminism ≤ 3 * (I.forest.depth - anc.length) +
            2 * Nat.log2 (fwdSubWeight I uIdx) + Nat.size I.forest.depth +
            Nat.size (fwdBitWidth I) + 3 ∧
          T.alternationAux (some true) ≤ 2 * (I.forest.depth - anc.length) + 2 := by
  set G := I.csp.graph; set V := G.vertices; set L := V.length; set D := I.csp.domains
  set B := fwdBitWidth I; set K := I.forest.depth
  intro rem
  induction rem with
  | zero =>
    intro anc stk hrem hAnc _ uIdx hu_can hlink
    have ⟨hdep_lt, _⟩ := ancStack_parent_and_depth hF hAnc hu_can hlink
    omega
  | succ rem ih =>
    intro anc stk hrem hAnc hanc_η uIdx hu_can hlink
    have ⟨hdep_lt, _⟩ := ancStack_parent_and_depth hF hAnc hu_can hlink
    have hu_lt : uIdx < L := by
      simp only [fwdIsCanon_eq, Bool.and_eq_true, decide_eq_true_eq] at hu_can; exact hu_can.1
    have hu_mem : (V[uIdx]?).getD 0 ∈ V := by
      rw [List.getElem?_eq_getElem hu_lt, Option.getD_some]; exact List.getElem_mem hu_lt
    obtain ⟨dIdx, hd_lt, hd_eq⟩ := List.getElem_of_mem (hη.1 _ hu_mem)
    have hd_get : (D[dIdx]?).getD (0, 0) = ((V[uIdx]?).getD 0, η ((V[uIdx]?).getD 0)) := by
      rw [List.getElem?_eq_getElem hd_lt, Option.getD_some, hd_eq]
    have hd_v : ((D[dIdx]?).getD (0, 0)).1 = (V[uIdx]?).getD 0 := by rw [hd_get]
    have hd_val : ((D[dIdx]?).getD (0, 0)).2 = η ((V[uIdx]?).getD 0) := by rw [hd_get]
    have hu_cap : uIdx ≤ fwdCap I := by dsimp only [L, V, G] at hu_lt; simp only [fwdCap_eq]; omega
    have hdep_cap : anc.length ≤ fwdCap I := by simp only [fwdCap_eq]; omega
    have hd_cap : dIdx ≤ fwdCap I := by simp only [fwdCap_eq]; omega
    have hAnc' : AncStack I (anc ++ [(uIdx, dIdx)]) (stk ++ dualRailPrefix B dIdx) :=
      hAnc.extend hu_can hd_lt hd_v hlink
    have hstk'_le : (stk ++ dualRailPrefix B dIdx).length ≤ 2 + K * (2 * B) := by
      rw [hAnc'.length_stk, List.length_append, List.length_singleton]
      have h1 : (anc.length + 1) * (2 * B) ≤ K * (2 * B) := Nat.mul_le_mul_right _ (by omega)
      dsimp only [K, B] at h1 ⊢
      omega
    -- Build the Descend tree (tag 7)
    have hdesc : ∃ Td : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 7 uIdx anc.length 0 0 0 0) (stk ++ dualRailPrefix B dIdx),
        Td.Accepting ∧ Td.AllRegs (fwdRegOk I) ∧
        Td.stackSize ≤ 2 + K * (2 * B) ∧
        Td.nondeterminism ≤ (K - (anc.length + 1) + 1) * B ∧
        Td.conondeterminism ≤ 3 * (K - (anc.length + 1)) + 2 * Nat.log2 (fwdSubWeight I uIdx) +
          Nat.size K + Nat.size B + 5 ∧
        Td.alternationAux (some true) ≤ 2 * (K - (anc.length + 1)) + 2 := by
      have hreg7 : fwdRegOk I (mkFwdReg 7 uIdx anc.length 0 0 0 0) :=
        ⟨by omega, hu_cap, hdep_cap, by omega, by omega, by omega, by omega⟩
      have hcmd7 : fwdStep (mkFwdReg 7 uIdx anc.length 0 0 0 0, I) =
          if (fwdCandList I uIdx).length = 0 then .halt 0
          else .det none (mkFwdReg 1 uIdx 0 ((fwdCandList I uIdx).length - 1)
            (anc.length + 1) 0 0) := by
        simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap, Nat.min_eq_left hdep_cap]
      split_ifs at hcmd7 with hcl0
      · have h0 : (stk ++ dualRailPrefix B dIdx).getD 0 false = true := by
          rw [hAnc.stk_eq]; rfl
        refine ⟨.halt hcmd7, h0, hreg7, hstk'_le, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      · have hlen' : (anc ++ [(uIdx, dIdx)]).length = anc.length + 1 := by simp
        have hrem' : K - (anc ++ [(uIdx, dIdx)]).length ≤ rem := by rw [hlen']; omega
        have hanc'_η : ∀ p ∈ anc ++ [(uIdx, dIdx)],
            ((D[p.2]?).getD (0, 0)).2 = η ((V[p.1]?).getD 0) := by
          intro p hp; rw [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hanc_η p hp
          · exact hd_val
        have hu_neL : uIdx ≠ I.csp.graph.vertices.length := by
          dsimp only [L, V, G] at hu_lt; omega
        have hw_pos : ∀ idx < (fwdCandList I uIdx).length, 1 ≤ fwdCandWeight I uIdx idx := by
          intro idx hidx
          have hmem : ((fwdCandList I uIdx)[idx]?).getD 0 ∈ fwdCandList I uIdx := by
            rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem _
          have hcan : fwdIsCanon I (((fwdCandList I uIdx)[idx]?).getD 0) = true := by
            have hmem' : ((fwdCandList I uIdx)[idx]?).getD 0 ∈
                (List.range I.csp.graph.vertices.length).filter (fwdIsChild I uIdx) := by
              simpa [fwdCandList_eq, hu_neL] using hmem
            exact (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
              (List.mem_filter.1 hmem').2).1).1
          exact fwdSubWeight_pos hF hcan
        have hdep'_cap : (anc ++ [(uIdx, dIdx)]).length ≤ fwdCap I := by
          rw [hlen']; simp only [fwdCap_eq]; omega
        obtain ⟨T1, t1, t2, t3, t4, t5, t6⟩ := tag1_complete_of_tag2 (I := I)
          (anc := anc ++ [(uIdx, dIdx)]) (stk := stk ++ dualRailPrefix B dIdx)
          (p := uIdx) (S_st := 2 + K * (2 * B)) (S_nd := (K - (anc.length + 1) + 1) * B)
          (S_co_base := 3 * (K - (anc.length + 1)) + Nat.size K + Nat.size B + 3)
          (S_alt := 2 * (K - (anc.length + 1)) + 2)
          hu_cap hdep'_cap hstk'_le hw_pos
          (fun idx hidx => by
            have hmem : ((fwdCandList I uIdx)[idx]?).getD 0 ∈ fwdCandList I uIdx := by
              rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem _
            have hch : fwdIsChild I uIdx (((fwdCandList I uIdx)[idx]?).getD 0) = true := by
              have hmem' : ((fwdCandList I uIdx)[idx]?).getD 0 ∈
                  (List.range I.csp.graph.vertices.length).filter (fwdIsChild I uIdx) := by
                simpa [fwdCandList_eq, hu_neL] using hmem
              exact (List.mem_filter.1 hmem').2
            have hcan : fwdIsCanon I (((fwdCandList I uIdx)[idx]?).getD 0) = true :=
              (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hch).1).1
            have hlink' : ∃ hp0 : 0 < (anc ++ [(uIdx, dIdx)]).length,
                fwdIsChild I (anc ++ [(uIdx, dIdx)])[(anc ++ [(uIdx, dIdx)]).length - 1].1
                  (((fwdCandList I uIdx)[idx]?).getD 0) = true :=
              ⟨by omega, by simpa using hch⟩
            obtain ⟨Tc, c1, c2, c3, c4, c5, c6⟩ := ih hrem' hAnc' hanc'_η hcan (Or.inr hlink')
            have c4' : Tc.nondeterminism ≤ (K - (anc.length + 1) + 1) * B := by
              simpa [hlen'] using c4
            have c5' : Tc.conondeterminism ≤ 3 * (K - (anc.length + 1)) +
                2 * Nat.log2 (fwdSubWeight I (((fwdCandList I uIdx)[idx]?).getD 0)) +
                Nat.size K + Nat.size B + 3 := by simpa [hlen'] using c5
            have c6' : Tc.alternationAux (some true) ≤ 2 * (K - (anc.length + 1)) + 2 := by
              simpa [hlen'] using c6
            exact ⟨Tc, c1, c2, c3, c4', by simp only [fwdCandWeight_eq]; omega, c6'⟩)
          (lo := 0) (hi := (fwdCandList I uIdx).length - 1) (Nat.zero_le _) (by omega)
        have hrw_le : rangeWeight (fwdCandWeight I uIdx) 0 ((fwdCandList I uIdx).length - 1) ≤
            fwdSubWeight I uIdx := by
          have hsum_eq : rangeWeight (fwdCandWeight I uIdx) 0 ((fwdCandList I uIdx).length - 1) =
              ((fwdCandList I uIdx).map (fwdSubWeight I)).sum := by
            simp only [rangeWeight_eq, fwdCandWeight_eq]
            have hsub : (fwdCandList I uIdx).length - 1 + 1 - 0 = (fwdCandList I uIdx).length := by
              omega
            rw [hsub]
            have hmap : ((List.range (fwdCandList I uIdx).length).map fun k =>
                fwdSubWeight I (((fwdCandList I uIdx)[0 + k]?).getD 0)) =
                (fwdCandList I uIdx).map (fwdSubWeight I) := by
              refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
              simp only [List.getElem_map, List.getElem_range, zero_add]
              rw [List.getElem?_eq_getElem (by simpa using hi2), Option.getD_some]
            rw [hmap]
          rw [hsum_eq]
          have hle := fwdCandList_weight_sum_le hF (p := uIdx) (Or.inr hu_can)
          simpa [hu_neL] using hle
        have hlg_le : Nat.log2 (rangeWeight (fwdCandWeight I uIdx) 0
              ((fwdCandList I uIdx).length - 1)) ≤ Nat.log2 (fwdSubWeight I uIdx) := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hrw_le
        have hr_eq : mkFwdReg 1 uIdx 0 ((fwdCandList I uIdx).length - 1)
            (anc ++ [(uIdx, dIdx)]).length 0 0 =
            mkFwdReg 1 uIdx 0 ((fwdCandList I uIdx).length - 1) (anc.length + 1) 0 0 := by
          rw [hlen']
        have hnil' : stk ++ dualRailPrefix B dIdx =
            stk ++ dualRailPrefix B dIdx ++ (none : Option Bool).toList := by simp
        let T1' := T1.cast hr_eq hnil'
        refine ⟨.det hcmd7 T1', TypedProgTree.Accepting_cast hr_eq hnil' t1,
          ⟨hreg7, (TypedProgTree.AllRegs_cast hr_eq hnil').2 t2⟩,
          by simp only [T1', TypedProgTree.stackSize_det, TypedProgTree.stackSize_cast]; omega,
          by simp only [T1', TypedProgTree.nondeterminism_det, TypedProgTree.nondeterminism_cast]
             exact t4, by simp only [T1', TypedProgTree.conondeterminism_det,
               TypedProgTree.conondeterminism_cast]; omega,
          by simp only [T1', TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_cast]
             exact t6⟩
    -- Build the Verify tree (tag 8 if anc.length = 0, tag 4 otherwise)
    obtain ⟨Td, d1, d2, d3, d4, d5, d6⟩ := hdesc
    have hfinish : ∃ Tfin : TypedProgTree (fun reg => fwdStep (reg, I))
          (mkFwdReg 2 uIdx anc.length B dIdx 0 0) (stk ++ dualRailPrefix B dIdx),
        Tfin.Accepting ∧ Tfin.AllRegs (fwdRegOk I) ∧
        Tfin.stackSize ≤ 2 + K * (2 * B) ∧
        Tfin.nondeterminism ≤ (K - anc.length) * B ∧
        Tfin.conondeterminism ≤ 3 * (K - anc.length) + 2 * Nat.log2 (fwdSubWeight I uIdx) +
          Nat.size K + Nat.size B + 3 ∧
        Tfin.alternationAux (some false) ≤ 2 * (K - anc.length) + 1 := by
      have hB_cap : B ≤ fwdCap I := le_of_lt (fwdBitWidth_lt_fwdCap I)
      have hreg2B : fwdRegOk I (mkFwdReg 2 uIdx anc.length B dIdx 0 0) :=
        ⟨by omega, hu_cap, hdep_cap, hB_cap, hd_cap, by omega, by omega⟩
      have hcmd2B : fwdStep (mkFwdReg 2 uIdx anc.length B dIdx 0 0, I) =
          if anc.length = 0 then
            .univ none (mkFwdReg 8 0 0 0 0 0 0) none (mkFwdReg 7 uIdx anc.length 0 0 0 0)
          else
            .univ none (mkFwdReg 4 uIdx anc.length dIdx 0 (anc.length - 1) 0)
              none (mkFwdReg 7 uIdx anc.length 0 0 0 0) := by
        have hd_lt' : dIdx < I.csp.domains.length := hd_lt
        have hd_v' : ((I.csp.domains[dIdx]?).getD (0, 0)).1 =
            (I.csp.graph.vertices[uIdx]?).getD 0 := hd_v
        rw [List.getElem?_eq_getElem hd_lt', Option.getD_some] at hd_v'
        have hB_cap' : fwdBitWidth I ≤ fwdCap I := hB_cap
        simp [fwdStep_some, mkFwdReg_eq, B, Nat.min_eq_left hu_cap,
          Nat.min_eq_left hdep_cap, Nat.min_eq_left hB_cap', Nat.min_eq_left hd_cap, hd_lt', hd_v']
      have hnd_eq : (K - (anc.length + 1) + 1) * B = (K - anc.length) * B := by
        congr 1; omega
      have hB_le_nd : B ≤ (K - anc.length) * B :=
        Nat.le_mul_of_pos_left B (by omega)
      have hnil' : stk ++ dualRailPrefix B dIdx =
          stk ++ dualRailPrefix B dIdx ++ (none : Option Bool).toList := by simp
      split_ifs at hcmd2B with h0
      · have hcmd8 : fwdStep (mkFwdReg 8 0 0 0 0 0 0, I) = .halt 0 := by simp [
        fwdStep_some, mkFwdReg_eq]
        have hacc8 : (stk ++ dualRailPrefix B dIdx ++ (none : Option Bool).toList).getD 0 false =
            true := by rw [hAnc.stk_eq]; rfl
        have hreg8 : fwdRegOk I (mkFwdReg 8 0 0 0 0 0 0) :=
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        let Td' := Td.cast rfl hnil'
        refine ⟨.univ hcmd2B (.halt hcmd8) Td', ⟨hacc8, TypedProgTree.Accepting_cast rfl hnil' d1⟩,
          ⟨hreg2B, hreg8, (TypedProgTree.AllRegs_cast rfl hnil').2 d2⟩, ?_, ?_, ?_, ?_⟩
        · simp only [Td', TypedProgTree.stackSize_halt,
          TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]
          simp only [Option.toList_none, List.append_nil]; omega
        · simp only [Td', TypedProgTree.nondeterminism_halt, TypedProgTree.nondeterminism_univ,
          TypedProgTree.nondeterminism_cast]; omega
        · simp only [Td', TypedProgTree.conondeterminism_halt, TypedProgTree.conondeterminism_univ,
          TypedProgTree.conondeterminism_cast]
          omega
        · simp only [Td', TypedProgTree.alternationAux_halt, TypedProgTree.alternationAux_univ,
          TypedProgTree.alternationAux_cast, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
          omega
      · have hlink_pos : ∃ hp : 0 < anc.length, fwdIsChild I anc[anc.length - 1].1 uIdx = true := by
          rcases hlink with ⟨rfl, _⟩ | hpos
          · simp at h0
          · exact hpos
        obtain ⟨Tv, v1, v2, v3, v4, v5, v6⟩ := tag4_complete hF hAnc
          (extra := dualRailPrefix B dIdx) hu_can hlink_pos hd_lt (lo := 0) (hi := anc.length - 1)
          (Nat.zero_le _) (by omega) fun s _ hs2 hadj => by
            have hs_lt : s < anc.length := by omega
            have hcan_s := hAnc.all_canon anc[s] (List.getElem_mem hs_lt)
            have hslt_V : anc[s].1 < L := by
              simp only [fwdIsCanon_eq, Bool.and_eq_true,
                decide_eq_true_eq] at hcan_s; exact hcan_s.1
            have hsm : (V[anc[s].1]?).getD 0 ∈ V := by
              rw [List.getElem?_eq_getElem hslt_V, Option.getD_some]; exact List.getElem_mem hslt_V
            rw [hanc_η anc[s] (List.getElem_mem hs_lt), hd_val]
            exact hη.2 _ hsm _ hu_mem hadj
        have hsz_anc : Nat.size (anc.length - 1 - 0) ≤ Nat.size K := Nat.size_le_size (by omega)
        let Tv' := Tv.cast rfl hnil'
        let Td' := Td.cast rfl hnil'
        refine ⟨.univ hcmd2B Tv' Td',
          ⟨TypedProgTree.Accepting_cast rfl hnil' v1, TypedProgTree.Accepting_cast rfl hnil' d1⟩,
          ⟨hreg2B, (TypedProgTree.AllRegs_cast rfl hnil').2 v2,
            (TypedProgTree.AllRegs_cast rfl hnil').2 d2⟩, ?_, ?_, ?_, ?_⟩
        · simp only [Tv', Td', TypedProgTree.stackSize_univ, TypedProgTree.stackSize_cast]; omega
        · simp only [Tv', Td', TypedProgTree.nondeterminism_univ, TypedProgTree.nondeterminism_cast]
          dsimp only [B] at hB_le_nd hnd_eq d4 ⊢; omega
        · simp only [Tv', Td',
          TypedProgTree.conondeterminism_univ, TypedProgTree.conondeterminism_cast]
          dsimp only [B, K] at hsz_anc d5 ⊢; omega
        · simp only [Tv', Td', TypedProgTree.alternationAux_univ,
          TypedProgTree.alternationAux_cast, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
          omega
    -- Prepend the B existential bit-guessing steps (tags 2 and 3)
    obtain ⟨Tfin, f1, f2, f3, f4, f5, f6⟩ := hfinish
    suffices hguess : ∀ (k : ℕ) {r : ℕ}, B - r = k → r ≤ B →
        ∃ T : TypedProgTree (fun reg => fwdStep (reg, I))
            (mkFwdReg 2 uIdx anc.length r (dIdx / 2 ^ (B - r)) 0 0)
            (stk ++ dualRailPrefix r (dIdx / 2 ^ (B - r))), T.Accepting ∧ T.AllRegs (fwdRegOk I) ∧
          T.stackSize ≤ 2 + K * (2 * B) ∧
          T.nondeterminism ≤ (K - anc.length) * B + (B - r) ∧
          T.conondeterminism ≤ 3 * (K - anc.length) + 2 * Nat.log2 (fwdSubWeight I uIdx) +
            Nat.size K + Nat.size B + 3 ∧
          T.alternationAux (some true) ≤ 2 * (K - anc.length) + 2 ∧
          T.alternationAux (some false) ≤ 2 * (K - anc.length) + 1 by
      obtain ⟨T0, o1, o2, o3, o4, o5, o6, _⟩ := hguess B (r := 0) (by omega) (Nat.zero_le _)
      have hdiv0 : dIdx / 2 ^ (B - 0) = 0 := by
        rw [Nat.sub_zero]; exact Nat.div_eq_of_lt (hd_lt.trans (domLen_lt_two_pow_fwdBitWidth I))
      have hr0 : mkFwdReg 2 uIdx anc.length 0 (dIdx / 2 ^ (B - 0)) 0 0 =
          mkFwdReg 2 uIdx anc.length 0 0 0 0 := by rw [hdiv0]
      have hs0 : stk ++ dualRailPrefix 0 (dIdx / 2 ^ (B - 0)) = stk := by
        rw [dualRailPrefix_zero, List.append_nil]
      have hnd_mul : (K - anc.length) * B + (B - 0) = (K - anc.length + 1) * B := by
        rw [Nat.sub_zero]; ring
      exact ⟨T0.cast hr0 hs0, TypedProgTree.Accepting_cast hr0 hs0 o1,
        (TypedProgTree.AllRegs_cast hr0 hs0).2 o2, by rw [TypedProgTree.stackSize_cast]; exact o3,
        by rw [TypedProgTree.nondeterminism_cast]; omega,
        by rw [TypedProgTree.conondeterminism_cast]; exact o5,
        by rw [TypedProgTree.alternationAux_cast]; exact o6⟩
    intro k
    induction k with
    | zero =>
      intro r hkr hr
      have hreq : r = B := by omega
      subst r
      have hdivB : dIdx / 2 ^ (B - B) = dIdx := by simp
      have hrB : mkFwdReg 2 uIdx anc.length B dIdx 0 0 =
          mkFwdReg 2 uIdx anc.length B (dIdx / 2 ^ (B - B)) 0 0 := by rw [hdivB]
      have hsB : stk ++ dualRailPrefix B dIdx =
          stk ++ dualRailPrefix B (dIdx / 2 ^ (B - B)) := by rw [hdivB]
      have hsw : ∀ {r' sk'} (U : TypedProgTree (fun reg => fwdStep (reg, I)) r' sk'),
          U.alternationAux (some true) ≤ 1 + U.alternationAux (some false) := by
        intro r' sk' U
        induction U with
        | halt _ => simp [TypedProgTree.alternationAux_halt]
        | det _ _ ih => exact ih
        | exist _ _ _ _ => simp [TypedProgTree.alternationAux_exist]
        | univ _ _ _ _ _ =>
          simp only [TypedProgTree.alternationAux_univ, ↓reduceIte,
            zero_add, Option.some.injEq, Bool.false_eq_true]
          omega
      have hsw_fin := hsw Tfin
      exact ⟨Tfin.cast hrB hsB, TypedProgTree.Accepting_cast hrB hsB f1,
        (TypedProgTree.AllRegs_cast hrB hsB).2 f2, by rw [TypedProgTree.stackSize_cast]; exact f3,
        by rw [TypedProgTree.nondeterminism_cast]; omega,
        by rw [TypedProgTree.conondeterminism_cast]; exact f5,
        by rw [TypedProgTree.alternationAux_cast]; omega,
        by rw [TypedProgTree.alternationAux_cast]; exact f6⟩
    | succ k ihk =>
      intro r hkr hr
      have hlt : r < B := by omega
      obtain ⟨Tnext, n1, n2, n3, n4, n5, _, n7⟩ := ihk (r := r + 1) (by omega) (by omega)
      have hr_cap : r ≤ fwdCap I := le_of_lt (hlt.trans (fwdBitWidth_lt_fwdCap I))
      have ha_cap : dIdx / 2 ^ (B - r) ≤ fwdCap I := (Nat.div_le_self _ _).trans hd_cap
      have hreg2 : fwdRegOk I (mkFwdReg 2 uIdx anc.length r (dIdx / 2 ^ (B - r)) 0 0) :=
        ⟨by omega, hu_cap, hdep_cap, hr_cap, ha_cap, by omega, by omega⟩
      have hcmd2 : fwdStep (mkFwdReg 2 uIdx anc.length r (dIdx / 2 ^ (B - r)) 0 0, I) =
          .exist (some false) (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r))) 0 0)
            (some true) (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r)) + 1) 0 0) := by
        simp [fwdStep_some, mkFwdReg_eq, B, Nat.min_eq_left hu_cap,
          Nat.min_eq_left hdep_cap, Nat.min_eq_left hr_cap, Nat.min_eq_left ha_cap, hlt]
      have hdiv_step : dIdx / 2 ^ (B - (r + 1)) =
          2 * (dIdx / 2 ^ (B - r)) + (dIdx / 2 ^ (B - (r + 1))) % 2 := by
        have hpow : 2 ^ (B - r) = 2 ^ (B - (r + 1)) * 2 := by
          rw [show B - r = (B - (r + 1)) + 1 by omega, pow_succ]
        rw [hpow, ← Nat.div_div_eq_div_mul]; omega
      have hnext_cap : dIdx / 2 ^ (B - (r + 1)) ≤ fwdCap I := (Nat.div_le_self _ _).trans hd_cap
      have hlen_cur : (stk ++ dualRailPrefix r (dIdx / 2 ^ (B - r))).length + 1 ≤
          2 + K * (2 * B) := by
        rw [List.length_append, hAnc.length_stk, dualRailPrefix_length]
        have h1 : anc.length * (2 * B) + 2 * B = (anc.length + 1) * (2 * B) := by ring
        have h2 : (anc.length + 1) * (2 * B) ≤ K * (2 * B) := Nat.mul_le_mul_right _ (by omega)
        dsimp only [B] at h1 h2 ⊢
        omega
      rcases Nat.mod_two_eq_zero_or_one (dIdx / 2 ^ (B - (r + 1))) with hm0 | hm1
      · rw [hm0, add_zero] at hdiv_step
        have h2a_cap : 2 * (dIdx / 2 ^ (B - r)) ≤ fwdCap I := by rw [← hdiv_step]; exact hnext_cap
        have hreg3 : fwdRegOk I (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r))) 0 0) :=
          ⟨by omega, hu_cap, hdep_cap, hr_cap, h2a_cap, by omega, by omega⟩
        have hcmd3 : fwdStep (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r))) 0 0, I) =
            .det (some true)
              (mkFwdReg 2 uIdx anc.length (r + 1) (2 * (dIdx / 2 ^ (B - r))) 0 0) := by
          simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap,
            Nat.min_eq_left hdep_cap, Nat.min_eq_left hr_cap, Nat.min_eq_left h2a_cap]
        have hreq_n : mkFwdReg 2 uIdx anc.length (r + 1) (dIdx / 2 ^ (B - (r + 1))) 0 0 =
            mkFwdReg 2 uIdx anc.length (r + 1) (2 * (dIdx / 2 ^ (B - r))) 0 0 := by rw [hdiv_step]
        have hstk_eq : stk ++ dualRailPrefix (r + 1) (dIdx / 2 ^ (B - (r + 1))) =
            (stk ++ dualRailPrefix r (dIdx / 2 ^ (B - r))) ++ (some false).toList ++
              (some true).toList := by
          rw [hdiv_step]
          have := dualRailPrefix_step r (dIdx / 2 ^ (B - r)) false
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false] at this
          rw [this, List.append_assoc, List.append_assoc]; rfl
        let Tnext' := Tnext.cast hreq_n hstk_eq
        let T3 : TypedProgTree (fun reg => fwdStep (reg, I))
            (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r))) 0 0)
            ((stk ++ dualRailPrefix r (dIdx / 2 ^ (B - r))) ++ (some false).toList) :=
          .det hcmd3 Tnext'
        refine ⟨.exist hcmd2 false T3, TypedProgTree.Accepting_cast hreq_n hstk_eq n1,
          ⟨hreg2, hreg3, (TypedProgTree.AllRegs_cast hreq_n hstk_eq).2 n2⟩, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [T3, Tnext', TypedProgTree.stackSize_det,
          TypedProgTree.stackSize_exist, TypedProgTree.stackSize_cast,
            Bool.false_eq_true, ↓reduceIte]
          simp only [List.length_append, Option.toList_some, List.length_singleton]
          rw [List.length_append] at hlen_cur; omega
        · simp only [T3, Tnext',
          TypedProgTree.nondeterminism_det, TypedProgTree.nondeterminism_exist,
          TypedProgTree.nondeterminism_cast]
          omega
        · simp only [T3, Tnext',
          TypedProgTree.conondeterminism_det, TypedProgTree.conondeterminism_exist,
          TypedProgTree.conondeterminism_cast]; exact n5
        · simp only [T3, Tnext',
          TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_exist,
          TypedProgTree.alternationAux_cast,
            Option.some.injEq, Bool.true_eq_false, ↓reduceIte]; omega
        · simp only [T3, Tnext',
          TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_exist,
          TypedProgTree.alternationAux_cast, ↓reduceIte, zero_add]; exact n7
      · rw [hm1] at hdiv_step
        have h2a_cap : 2 * (dIdx / 2 ^ (B - r)) + 1 ≤ fwdCap I := by
          rw [← hdiv_step]; exact hnext_cap
        have hreg3 : fwdRegOk I (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r)) + 1) 0 0) :=
          ⟨by omega, hu_cap, hdep_cap, hr_cap, h2a_cap, by omega, by omega⟩
        have hcmd3 : fwdStep (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r)) + 1) 0 0, I) =
            .det (some false)
              (mkFwdReg 2 uIdx anc.length (r + 1) (2 * (dIdx / 2 ^ (B - r)) + 1) 0 0) := by
          simp [fwdStep_some, mkFwdReg_eq, Nat.min_eq_left hu_cap,
            Nat.min_eq_left hdep_cap, Nat.min_eq_left hr_cap, Nat.min_eq_left h2a_cap]
        have hreq_n : mkFwdReg 2 uIdx anc.length (r + 1) (dIdx / 2 ^ (B - (r + 1))) 0 0 =
            mkFwdReg 2 uIdx anc.length (r + 1) (2 * (dIdx / 2 ^ (B - r)) + 1) 0 0 := by
          rw [hdiv_step]
        have hstk_eq : stk ++ dualRailPrefix (r + 1) (dIdx / 2 ^ (B - (r + 1))) =
            (stk ++ dualRailPrefix r (dIdx / 2 ^ (B - r))) ++ (some true).toList ++
              (some false).toList := by
          rw [hdiv_step]
          have := dualRailPrefix_step r (dIdx / 2 ^ (B - r)) true
          simp only [↓reduceIte, Bool.not_true] at this
          rw [this, List.append_assoc, List.append_assoc]; rfl
        let Tnext' := Tnext.cast hreq_n hstk_eq
        let T3 : TypedProgTree (fun reg => fwdStep (reg, I))
            (mkFwdReg 3 uIdx anc.length r (2 * (dIdx / 2 ^ (B - r)) + 1) 0 0)
            ((stk ++ dualRailPrefix r (dIdx / 2 ^ (B - r))) ++ (some true).toList) :=
          .det hcmd3 Tnext'
        refine ⟨.exist hcmd2 true T3, TypedProgTree.Accepting_cast hreq_n hstk_eq n1,
          ⟨hreg2, hreg3, (TypedProgTree.AllRegs_cast hreq_n hstk_eq).2 n2⟩, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [T3, Tnext', TypedProgTree.stackSize_det, TypedProgTree.stackSize_exist,
          TypedProgTree.stackSize_cast, ↓reduceIte]
          simp only [List.length_append, Option.toList_some, List.length_singleton]
          rw [List.length_append] at hlen_cur; omega
        · simp only [T3, Tnext',
          TypedProgTree.nondeterminism_det, TypedProgTree.nondeterminism_exist,
          TypedProgTree.nondeterminism_cast]
          omega
        · simp only [T3, Tnext',
          TypedProgTree.conondeterminism_det, TypedProgTree.conondeterminism_exist,
          TypedProgTree.conondeterminism_cast]; exact n5
        · simp only [T3, Tnext',
          TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_exist,
          TypedProgTree.alternationAux_cast,
            Option.some.injEq, Bool.true_eq_false, ↓reduceIte]; omega
        · simp only [T3, Tnext',
          TypedProgTree.alternationAux_det, TypedProgTree.alternationAux_exist,
          TypedProgTree.alternationAux_cast, ↓reduceIte, zero_add]; exact n7

private theorem fwdTree_complete {I : BinCSPTDInstance} (hI : I ∈ BinCSPTD) :
    ∃ T : TypedProgTree (fun r => fwdStep (r, I)) none [], T.Accepting ∧
      T.AllRegs (fwdRegOk I) ∧
      T.stackSize ≤ 2 + I.forest.depth * (2 * fwdBitWidth I) ∧
      T.nondeterminism ≤ (I.forest.depth + 1) * fwdBitWidth I ∧
      T.conondeterminism ≤ 3 * I.forest.depth + 2 * Nat.log2 I.csp.graph.vertices.length +
        Nat.size I.forest.depth + Nat.size (fwdBitWidth I) + 5 ∧
      T.alternation ≤ 2 * I.forest.depth + 3 := by
  obtain ⟨hF, η, hη⟩ := hI
  set G := I.csp.graph; set V := G.vertices; set L := V.length
  set B := fwdBitWidth I; set K := I.forest.depth
  have hvf : checkValidForest I.forest G = true := (checkValidForest_eq_true_iff _ _).2 hF
  have hcmd_none : fwdStep (none, I) = .det (some true) (mkFwdReg 0 0 0 0 0 0 0) := by
    simp [fwdStep_none, G, hvf]
  have hcmd_tag0 : fwdStep (mkFwdReg 0 0 0 0 0 0 0, I) =
      if (fwdCandList I L).length = 0 then .det (some false) (mkFwdReg 8 0 0 0 0 0 0)
      else .det (some false) (mkFwdReg 1 L 0 ((fwdCandList I L).length - 1) 0 0 0) := by
    simp [fwdStep_some, mkFwdReg_eq, L, V, G]
  have hreg0 : fwdRegOk I (mkFwdReg 0 0 0 0 0 0 0) :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hsw_none : ∀ {r sk} (U : TypedProgTree (fun reg => fwdStep (reg, I)) r sk),
      U.alternation ≤ 1 + U.alternationAux (some true) := by
    intro r sk U
    simp only [TypedProgTree.alternation_unfold_eq]
    induction U with
    | halt _ => simp [TypedProgTree.alternationAux_halt]
    | det _ ch ih => exact ih
    | exist _ _ _ _ => simp [TypedProgTree.alternationAux_exist]
    | univ _ _ _ _ _ => simp [TypedProgTree.alternationAux_univ]
  split_ifs at hcmd_tag0 with hr0
  · have hcmd8 : fwdStep (mkFwdReg 8 0 0 0 0 0 0, I) = .halt 0 := by simp [
    fwdStep_some, mkFwdReg_eq]
    have hreg8 : fwdRegOk I (mkFwdReg 8 0 0 0 0 0 0) :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    let T : TypedProgTree (fun r => fwdStep (r, I)) none [] :=
      .det hcmd_none (.det hcmd_tag0 (.halt hcmd8))
    refine ⟨T, rfl, ⟨trivial, hreg0, hreg8⟩, ?_, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    exact max_le (by simp) (max_le (by simp; omega) (by simp [TypedProgTree.stackSize_halt]))
  · have hL_cap : L ≤ fwdCap I := by dsimp only [L, V, G]; simp only [fwdCap_eq]; omega
    have hw_pos : ∀ idx < (fwdCandList I L).length, 1 ≤ fwdCandWeight I L idx := by
      intro idx hidx
      have hmem : ((fwdCandList I L)[idx]?).getD 0 ∈ fwdCandList I L := by
        rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem _
      have hcan : fwdIsCanon I (((fwdCandList I L)[idx]?).getD 0) = true := by
        have hmem' : ((fwdCandList I L)[idx]?).getD 0 ∈
            (List.range I.csp.graph.vertices.length).filter (fwdIsRoot I) := by
          simpa [fwdCandList_eq, L, V, G] using hmem
        exact (Bool.and_eq_true_iff.1 (List.mem_filter.1 hmem').2).1
      exact fwdSubWeight_pos hF hcan
    obtain ⟨T1, t1, t2, t3, t4, t5, t6⟩ := tag1_complete_of_tag2 (I := I)
      (anc := []) (stk := [true, false]) (p := L)
      (S_st := 2 + K * (2 * B)) (S_nd := (K + 1) * B)
      (S_co_base := 3 * K + Nat.size K + Nat.size B + 3) (S_alt := 2 * K + 2)
      hL_cap (by simp) (by simp) hw_pos
      (fun idx hidx => by
        have hmem : ((fwdCandList I L)[idx]?).getD 0 ∈ fwdCandList I L := by
          rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact List.getElem_mem _
        have hrt : fwdIsRoot I (((fwdCandList I L)[idx]?).getD 0) = true := by
          have hmem' : ((fwdCandList I L)[idx]?).getD 0 ∈
              (List.range I.csp.graph.vertices.length).filter (fwdIsRoot I) := by
            simpa [fwdCandList_eq, L, V, G] using hmem
          exact (List.mem_filter.1 hmem').2
        have hcan : fwdIsCanon I (((fwdCandList I L)[idx]?).getD 0) = true :=
          (Bool.and_eq_true_iff.1 hrt).1
        obtain ⟨Tc, c1, c2, c3, c4, c5, c6⟩ := tag2_complete hF hη K (anc := [])
          (stk := [true, false]) (by simp [K]) (AncStack.empty I) (fun _ h => by simp at h)
          hcan (Or.inl ⟨rfl, hrt⟩)
        simp only [List.length_nil, Nat.sub_zero] at c4 c5 c6
        exact ⟨Tc, c1, c2, c3, c4,
          by simp only [fwdCandWeight_eq]; dsimp only [K, B] at c5 ⊢; omega, c6⟩)
      (lo := 0) (hi := (fwdCandList I L).length - 1) (Nat.zero_le _) (by omega)
    have hrw_le : rangeWeight (fwdCandWeight I L) 0 ((fwdCandList I L).length - 1) ≤ L := by
      have hsum_eq : rangeWeight (fwdCandWeight I L) 0 ((fwdCandList I L).length - 1) =
          ((fwdCandList I L).map (fwdSubWeight I)).sum := by
        simp only [rangeWeight_eq, fwdCandWeight_eq]
        have hsub : (fwdCandList I L).length - 1 + 1 - 0 = (fwdCandList I L).length := by omega
        rw [hsub]
        have hmap : ((List.range (fwdCandList I L).length).map fun k =>
            fwdSubWeight I (((fwdCandList I L)[0 + k]?).getD 0)) =
            (fwdCandList I L).map (fwdSubWeight I) := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_map, List.getElem_range, zero_add]
          rw [List.getElem?_eq_getElem (by simpa using hi2), Option.getD_some]
        rw [hmap]
      rw [hsum_eq]
      have hle := fwdCandList_weight_sum_le hF (p := L) (Or.inl rfl)
      simpa [L, V, G] using hle
    have hlg_le : Nat.log2 (rangeWeight (fwdCandWeight I L) 0 ((fwdCandList I L).length - 1)) ≤
        Nat.log2 L := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hrw_le
    let T : TypedProgTree (fun r => fwdStep (r, I)) none [] :=
      .det hcmd_none (.det hcmd_tag0 T1)
    refine ⟨T, t1, ⟨trivial, hreg0, t2⟩, ?_, t4, ?_, ?_⟩
    · exact max_le (by simp) (max_le (by simp; omega) (by dsimp only [K, B] at t3 ⊢; exact t3))
    · simp only [T, TypedProgTree.conondeterminism_det]
      dsimp only [K, B, L, V, G] at t5 hlg_le ⊢
      exact t5.trans (by omega)
    · have hsw1 := hsw_none T1
      simp only [T, TypedProgTree.alternation_unfold_eq, TypedProgTree.alternationAux_det] at hsw1 ⊢
      exact hsw1.trans (by dsimp only [K] at t6 ⊢; omega)

/-! ### Compiled unconditionally sound XSLP AROSM for `BinCSPTD` and pullback to all of `XSLP` -/

public section

/-- **`BinCSPTD` is decided by an unconditionally sound finite-state AROSM within the XSLP
resource bounds**: every accepting `∀` computation tree (even without resource bounds) witnesses
`I ∈ BinCSPTD`, and every `I ∈ BinCSPTD` has an accepting `∀` computation tree within the exact
XSLP working space, stack size, nondeterminism, conondeterminism, and alternation bounds. -/
theorem binCSPTD_decidedByXSLPAROSM_sound :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State)
      (f : ℕ → ℕ) (d : ℕ), ComputableNat f ∧
      (∀ I : BinCSPTDInstance,
        (∃ T : ForallCompTree M (encBinCSPTD I) (M.initCfg (encBinCSPTD I)), T.Accepting) →
        I ∈ BinCSPTD) ∧
      (∀ I : BinCSPTDInstance, I ∈ BinCSPTD →
        ∃ T : ForallCompTree M (encBinCSPTD I) (M.initCfg (encBinCSPTD I)), T.Accepting ∧
          T.workingSpace ≤ f I.param + d * (Nat.log2 (encBinCSPTD I).length + 1) ∧
          T.stackSize ≤ f I.param * (Nat.log2 (encBinCSPTD I).length + 1) ∧
          T.nondeterminism ≤ f I.param * (Nat.log2 (encBinCSPTD I).length + 1) ∧
          T.conondeterminism ≤ f I.param + d * (Nat.log2 (encBinCSPTD I).length + 1) ∧
          T.alternation ≤ f I.param) := by
  obtain ⟨t_step, c_step, hstep⟩ := logSpace_fwdStep
  obtain ⟨k, State, hfin, M, cC, _, hfwd, hbwd⟩ := exists_compiled_AROSM_typed
    (r₀ := (none : FwdReg)) (encOption_none (enc := encFwdPayload)) hstep
  let d : ℕ := cC * (c_step * 200 + 20) + 2500
  let f : ℕ → ℕ := fun p => 10 * p + d + 20
  have hf_comp : ComputableNat f :=
    ((ComputableNat.const 10).mul ComputableNat.id).add (ComputableNat.const (d + 20))
  refine ⟨k, State, hfin, M, f, d, hf_comp, ?_, ?_⟩
  · rintro I ⟨U, hacc⟩
    obtain ⟨T, h1, _, _, _, _, _⟩ := hbwd I U
    exact fwdTree_sound I T (h1.mpr hacc)
  · intro I hI
    obtain ⟨T, hacc, hregs, hst, hnd, hco, halt⟩ := fwdTree_complete hI
    set L := Nat.log2 (encBinCSPTD I).length + 1
    set S := f I.param + d * L
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hB_le : fwdBitWidth I ≤ L + 2 := by
      have := fwdBitWidth_le_log I; dsimp only [L]; omega
    have hV_log : Nat.log2 I.csp.graph.vertices.length ≤ L := by
      have h1 := vertices_length_le_encBinCSPTD I
      have h2 : Nat.log2 I.csp.graph.vertices.length ≤ Nat.log2 (encBinCSPTD I).length := by
        rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h1
      dsimp only [L]; omega
    have hszB : Nat.size (fwdBitWidth I) ≤ L + 2 := by
      have : Nat.size (fwdBitWidth I) ≤ fwdBitWidth I := by
        rw [Nat.size_le]; exact Nat.lt_two_pow_self
      omega
    have hszK : Nat.size I.forest.depth ≤ I.forest.depth := by
      rw [Nat.size_le]; exact Nat.lt_two_pow_self
    have hreg_bound : ∀ r : FwdReg, fwdRegOk I r →
        cC * (c_step * (Nat.log2 (encPair encFwdReg encBinCSPTD (r, I)).length + 1) + 1) ≤ S ∧
        2 * (encFwdReg r).length + 2 ≤ S ∧
        (encCmdBits encFwdReg (fwdStep (r, I))).length + 2 ≤ S := by
      intro r hr
      have hr_len := encFwdReg_length_le hr
      have hc_len := encCmdBits_fwdStep_length_le hr
      have hpair_log : Nat.log2 (encPair encFwdReg encBinCSPTD (r, I)).length + 1 ≤
          200 * L := by
        simp only [length_encPair]
        have hlt : 2 * (encFwdReg r).length + 1 + (encBinCSPTD I).length <
            2 ^ (Nat.log2 (encBinCSPTD I).length + 12) := by
          have hlog : (encBinCSPTD I).length < 2 ^ (Nat.log2 (encBinCSPTD I).length + 1) :=
            Nat.lt_log2_self
          have hL_pow : L ≤ 2 ^ L := le_of_lt Nat.lt_two_pow_self
          have hpow : 2 ^ (Nat.log2 (encBinCSPTD I).length + 12) = 2048 * 2 ^ L := by
            dsimp only [L]
            rw [show Nat.log2 (encBinCSPTD I).length + 12 =
              (Nat.log2 (encBinCSPTD I).length + 1) + 11 by omega, pow_add]; ring
          have hpos : 1 ≤ 2 ^ L := Nat.two_pow_pos _
          dsimp only [L] at hr_len hL_pow hpow hpos ⊢
          omega
        rcases Nat.eq_zero_or_pos (2 * (encFwdReg r).length + 1 + (encBinCSPTD I).length) with
          h0 | hpos
        · rw [h0]; simp; omega
        · have := (Nat.log2_lt hpos.ne').2 hlt
          dsimp only [L]; omega
      have hd_le_S : d * L ≤ S := by dsimp only [S]; omega
      have h1 : cC * (c_step * (Nat.log2 (encPair encFwdReg encBinCSPTD (r, I)).length + 1) + 1) ≤
          d * L := by
        have hm1 : c_step * (Nat.log2 (encPair encFwdReg encBinCSPTD (r, I)).length + 1) + 1 ≤
            (c_step * 200 + 20) * L := by
          calc _ ≤ c_step * (200 * L) + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left c_step hpair_log) 1
            _ ≤ c_step * (200 * L) + 20 * L := by omega
            _ = (c_step * 200 + 20) * L := by ring
        calc _ ≤ cC * ((c_step * 200 + 20) * L) := Nat.mul_le_mul_left cC hm1
          _ = (cC * (c_step * 200 + 20)) * L := by ring
          _ ≤ d * L := Nat.mul_le_mul_right L (Nat.le_add_right _ _)
      have h2500 : 2500 * L ≤ d * L := Nat.mul_le_mul_right L (Nat.le_add_left _ _)
      refine ⟨h1.trans hd_le_S, ?_, ?_⟩
      · dsimp only [L] at hr_len h2500 hd_le_S ⊢; omega
      · dsimp only [L] at hc_len h2500 hd_le_S ⊢; omega
    have hT_regs : T.AllRegs fun r =>
        cC * (c_step * (Nat.log2 (encPair encFwdReg encBinCSPTD (r, I)).length + 1) + 1) ≤ S ∧
        2 * (encFwdReg r).length + 2 ≤ S ∧
        (encCmdBits encFwdReg (fwdStep (r, I))).length + 2 ≤ S := by
      have hmono : ∀ {r sk} (V : TypedProgTree (fun x => fwdStep (x, I)) r sk),
          V.AllRegs (fwdRegOk I) →
          V.AllRegs fun x =>
            cC * (c_step * (Nat.log2 (encPair encFwdReg encBinCSPTD (x, I)).length + 1) + 1) ≤ S ∧
            2 * (encFwdReg x).length + 2 ≤ S ∧
            (encCmdBits encFwdReg (fwdStep (x, I))).length + 2 ≤ S := by
        intro r sk V
        induction V with
        | halt _ => exact hreg_bound _
        | det _ ch ih => intro ⟨h1, h2⟩; exact ⟨hreg_bound _ h1, ih h2⟩
        | exist _ b ch ih => intro ⟨h1, h2⟩; cases b <;> exact ⟨hreg_bound _ h1, ih h2⟩
        | univ _ l r' ihl ihr => intro ⟨h1, h2, h3⟩; exact ⟨hreg_bound _ h1, ihl h2, ihr h3⟩
      exact hmono T hregs
    obtain ⟨U, u1, u2, u3, u4, u5, u6, _⟩ := hfwd I S T hT_regs (by dsimp only [S, f, d]; omega)
    refine ⟨U, u1.mpr hacc, u2, ?_, ?_, ?_, ?_⟩
    · rw [u3]
      have hmul : I.forest.depth * (2 * fwdBitWidth I) ≤ 6 * I.forest.depth * L := by
        calc I.forest.depth * (2 * fwdBitWidth I)
            ≤ I.forest.depth * (6 * L) := Nat.mul_le_mul_left _ (by omega)
          _ = 6 * I.forest.depth * L := by ring
      have h6f : (6 * I.forest.depth + 2) * L ≤ f I.param * L :=
        Nat.mul_le_mul_right L (by dsimp only [f, d, BinCSPTDInstance.param_eq]; omega)
      have hdist : (6 * I.forest.depth + 2) * L = 6 * I.forest.depth * L + 2 * L := by ring
      omega
    · rw [u4]
      have hmul : (I.forest.depth + 1) * fwdBitWidth I ≤ (3 * I.forest.depth + 3) * L := by
        calc (I.forest.depth + 1) * fwdBitWidth I
            ≤ (I.forest.depth + 1) * (3 * L) := Nat.mul_le_mul_left _ (by omega)
          _ = (3 * I.forest.depth + 3) * L := by ring
      have h3f : (3 * I.forest.depth + 3) * L ≤ f I.param * L :=
        Nat.mul_le_mul_right L (by dsimp only [f, d, BinCSPTDInstance.param_eq]; omega)
      omega
    · rw [u5]
      have hdL : 2500 * L ≤ d * L := Nat.mul_le_mul_right L (Nat.le_add_left _ _)
      dsimp only [S, f, BinCSPTDInstance.param_eq]
      omega
    · rw [u6]
      dsimp only [f, d, BinCSPTDInstance.param_eq]; omega

/-- **Forward direction of Theorem `thm:machine-characterization`** (`(1) ⇒ (2)`): every
parameterized problem in `XSLP` is decided by a finite-state AROSM within the XSLP resource
bounds. -/
theorem xslp_imp_decidedByXSLPAROSM {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    (hA : A ∈ XSLP enc κ) :
    DecidedByXSLPAROSM enc κ A := by
  obtain ⟨k, State, hfin, M, f, d, hf, hsound, hcompl⟩ := binCSPTD_decidedByXSLPAROSM_sound
  exact decidedByXSLPAROSM_of_plReducible_sound hA M hf hsound hcompl

end

end Papers.arxiv_2208_12543

