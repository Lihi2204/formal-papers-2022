module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14729.ComplexityVer
public import Papers.arxiv_2208_14729.NondetRAM

/-!
# Nondeterministic `O(n (log n)^2)` RAM Membership for `nrNFAwtl` (Corollary 19)

This module proves **Corollary 19** (`CorCompl`, `main.tex:1153-1155`): for every finite-state
non-returning finite automaton with translucent letters (`nrNFAwtl`), the membership problem belongs
to `NTIME(n (log n)^2)` on Cook–Reckhow logarithmic-cost RAMs.

We establish both equivalent formulations simultaneously:
1. A direct nondeterministic logarithmic-cost RAM (`NondetRAMProgram`) taking pure input
   `Cslib.RAM.Input.encode 5 (encodeWord eα w)` and accepting `w ∈ A.language` within
   `O((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ 2)` logarithmic time.
2. A deterministic additive-fragment `Cslib.WordRAM` certificate verifier (`verifyNrNFAwtlCode`)
   whose Cook–Reckhow RAM compilation `ToRAM.preparedProgram` verifies computation certificates of
   length `O(w.length + 1)` in `O((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ 2)` logarithmic
   time.

## Main results

* `corCompl`: **Corollary 19** (`main.tex:1153-1155`).
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.WordRAM

/-! ## Corollary 19 (`CorCompl`): `NTIME(n (log n)^2)` on Logarithmic-Cost RAMs -/

private theorem corCompl_step_arith {t₀ n b h k mQ F clen : ℕ}
    (hh_le : h ≤ b) (hb1 : 1 ≤ b) (hclen : clen ≤ F * (n + 1))
    (ht₀ : t₀ ≤ 6 * h + n * (15 * h + 5 * k + 18) +
      (clen + 1) * (k * (28 * h + k + 30) + 15 * h + 9 * k + 8 * mQ + 26 + 2) + 4 * mQ + 35) :
    let stepC := k * (28 + k + 30) + 15 + 9 * k + 8 * mQ + 28
    let C₁ := 6 + (15 + 5 * k + 18) + (F + 1) * stepC + 4 * mQ + 40
    t₀ + 1 ≤ C₁ * (n + 1) * b := by
  intro stepC C₁
  have hnb : 1 ≤ (n + 1) * b := Nat.mul_pos (Nat.succ_pos n) hb1
  have hstep_le : k * (28 * h + k + 30) + 15 * h + 9 * k + 8 * mQ + 26 + 2 ≤ stepC * b := by
    have h1 : 28 * h + k + 30 ≤ (28 + k + 30) * b := by nlinarith
    have h2 : k * (28 * h + k + 30) ≤ k * ((28 + k + 30) * b) := Nat.mul_le_mul_left k h1
    dsimp only [stepC]; nlinarith
  have hmul1 : (clen + 1) *
      (k * (28 * h + k + 30) + 15 * h + 9 * k + 8 * mQ + 26 + 2) ≤
      (F + 1) * stepC * (n + 1) * b := by
    have hle1 : clen + 1 ≤ (F + 1) * (n + 1) := by nlinarith
    calc (clen + 1) * _
        ≤ ((F + 1) * (n + 1)) * (stepC * b) := Nat.mul_le_mul hle1 hstep_le
      _ = (F + 1) * stepC * (n + 1) * b := by ring
  have hmul2 : n * (15 * h + 5 * k + 18) ≤ (15 + 5 * k + 18) * (n + 1) * b := by
    have h2 : 15 * h + 5 * k + 18 ≤ (15 + 5 * k + 18) * b := by nlinarith
    have h3 : n * (15 * h + 5 * k + 18) ≤ (n + 1) * ((15 + 5 * k + 18) * b) :=
      Nat.mul_le_mul (Nat.le_succ n) h2
    linarith
  have h6 : 6 * h ≤ 6 * ((n + 1) * b) := by nlinarith
  have h4m : 4 * mQ ≤ 4 * mQ * ((n + 1) * b) := Nat.le_mul_of_pos_right _ hnb
  have h40 : 40 ≤ 40 * ((n + 1) * b) := Nat.le_mul_of_pos_right _ hnb
  have hsum : t₀ + 1 ≤ 6 * ((n + 1) * b) + (15 + 5 * k + 18) * (n + 1) * b +
      (F + 1) * stepC * (n + 1) * b + 4 * mQ * ((n + 1) * b) + 40 * ((n + 1) * b) := by
    omega
  calc t₀ + 1
      ≤ 6 * ((n + 1) * b) + (15 + 5 * k + 18) * (n + 1) * b +
          (F + 1) * stepC * (n + 1) * b + 4 * mQ * ((n + 1) * b) + 40 * ((n + 1) * b) := hsum
    _ = C₁ * (n + 1) * b := by dsimp only [C₁]; ring

private theorem corCompl_ram_arith {C_ram C₀ C₁ F t n b w len : ℕ}
    (ht : t ≤ C₁ * (n + 1) * b) (hlen : len ≤ (F + 2) * (n + 1)) (hb1 : 1 ≤ b)
    (hw : w + 1 ≤ (C₀ + 2) * b) :
    C_ram * (t + len + 1) * (w + 1) ≤ C_ram * (C₁ + F + 3) * (C₀ + 2) * (n + 1) * b ^ 2 := by
  have hnb : 1 ≤ (n + 1) * b := Nat.mul_pos (Nat.succ_pos n) hb1
  have hlenb : len ≤ (F + 2) * (n + 1) * b := by
    calc len ≤ (F + 2) * (n + 1) := hlen
      _ ≤ (F + 2) * (n + 1) * b := Nat.le_mul_of_pos_right _ hb1
  have htn : t + len + 1 ≤ (C₁ + F + 3) * (n + 1) * b := by
    calc t + len + 1
        ≤ C₁ * (n + 1) * b + (F + 2) * (n + 1) * b + (n + 1) * b := by omega
      _ = (C₁ + F + 3) * (n + 1) * b := by ring
  calc C_ram * (t + len + 1) * (w + 1)
      ≤ C_ram * ((C₁ + F + 3) * (n + 1) * b) * ((C₀ + 2) * b) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C_ram htn) hw
    _ = C_ram * (C₁ + F + 3) * (C₀ + 2) * (n + 1) * b ^ 2 := by ring

private theorem corCompl_nd_arith {C_pre C_ver C₀ n b : ℕ} (hb1 : 1 ≤ b) :
    C_pre * (n + 1) * ((C₀ + 2) * b) + C_ver * (n + 1) * b ^ 2 ≤
      (C_pre * (C₀ + 2) + C_ver) * (n + 1) * b ^ 2 := by
  have h1 : C_pre * (n + 1) * ((C₀ + 2) * b) ≤ C_pre * (C₀ + 2) * (n + 1) * b ^ 2 := by
    calc C_pre * (n + 1) * ((C₀ + 2) * b)
        ≤ C_pre * (n + 1) * ((C₀ + 2) * b) * b := Nat.le_mul_of_pos_right _ hb1
      _ = C_pre * (C₀ + 2) * (n + 1) * b ^ 2 := by ring
  calc C_pre * (n + 1) * ((C₀ + 2) * b) + C_ver * (n + 1) * b ^ 2
      ≤ C_pre * (C₀ + 2) * (n + 1) * b ^ 2 + C_ver * (n + 1) * b ^ 2 := Nat.add_le_add_right h1 _
    _ = (C_pre * (C₀ + 2) + C_ver) * (n + 1) * b ^ 2 := by ring

private theorem corCompl_mem_fits {w n h k F clen K : ℕ}
    (h2w : 4 * (n + 1) * (K + 1) < 2 ^ w)
    (hM_le : 2 ^ h ≤ 2 * n + 1)
    (hclen : clen ≤ F * (n + 1))
    (hK_ge : (4 * k + 8) + F + 15 ≤ K) :
    Fits w (2 + n + clen + 2 + 2 ^ h + 2 + (k + 1) * (2 * 2 ^ h)) := by
  rw [fits_iff]
  have hbound : 2 + n + clen + 2 + 2 ^ h + 2 + (k + 1) * (2 * 2 ^ h) ≤
      (n + 1) * ((4 * k + 8) + F) + (2 * k + 9) := by nlinarith
  nlinarith

private theorem corCompl_fits_le_K {w n K x : ℕ}
    (h2w : 4 * (n + 1) * (K + 1) < 2 ^ w) (hx : x ≤ K) : Fits w x := by
  rw [fits_iff]; nlinarith

private theorem corCompl_w_bound (a C₀ : ℕ) : (a + C₀) + 1 ≤ (C₀ + 2) * (a + 1) := by
  nlinarith

private theorem corCompl_clen_bound {n F clen : ℕ} (hclen : clen ≤ F * (n + 1)) :
    1 + n + clen ≤ (F + 2) * (n + 1) := by
  nlinarith

private theorem corCompl_tot_lt_pow {w n F k K : ℕ}
    (h2w : 4 * (n + 1) * (K + 1) < 2 ^ w) (hK_ge : (4 * k + 8) + F + 15 ≤ K) :
    7 + n + (n + 1) * F < 2 ^ w := by
  nlinarith

/-- **Corollary 19 (`CorCompl`, `main.tex:1153-1155`)**:
For every finite-state `nrNFAwtl` `A` over a finite alphabet `α` enumerated by `eα : α ≃ Fin k`,
the membership problem `w ∈ A.language` belongs to `NTIME(n · (log n)²)` under Cook–Reckhow
logarithmic cost:
1. There exists a fixed nondeterministic Cook–Reckhow RAM `p_nd : NondetRAMProgram` taking pure
   input `Cslib.RAM.Input.encode 5 (encodeWord eα w)` such that `w ∈ A.language` iff `p_nd` accepts
   in `O((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ 2)` logarithmic time.
2. Equivalently, there exists a fixed additive-fragment deterministic `Cslib.WordRAM` certificate
   verifier `p_ver : Program .standard 28` whose Cook–Reckhow RAM compilation
   `ToRAM.preparedProgram p_ver` verifies linear-length certificates in
   `O((w.length + 1) * (Nat.log 2 (w.length + 1) + 1) ^ 2)` logarithmic time. -/
theorem corCompl {Q α : Type*} [Finite Q] {k : ℕ}
    (A : NrNFAwtl Q α) (eα : α ≃ Fin k) :
    ∃ (p_nd : NondetRAMProgram) (p_ver : Cslib.WordRAM.Program .standard 28)
      (C_len C_val C_ver C_nd : ℕ),
      p_ver.IsAdditive ∧
      ∀ w : List α,
        let n := w.length
        let b := Nat.log 2 (n + 1) + 1
        (w ∈ A.language ↔
          NondetRAMAcceptsInTime p_nd (Cslib.RAM.Input.encode 5 (encodeWord eα w))
            (C_nd * (n + 1) * b ^ 2)) ∧
        (w ∈ A.language ↔
          ∃ cert : List ℕ,
            cert.length ≤ C_len * (n + 1) ∧
            (∀ v ∈ cert, v ≤ C_val) ∧
            Cslib.RAM.HaltsWithResultInTime Cslib.RAM.logCost
              (Cslib.WordRAM.ToRAM.preparedProgram p_ver)
              (Cslib.RAM.Input.encode 5 (encodeWordCert eα w cert))
              1 (C_ver * (n + 1) * b ^ 2)) := by
  classical
  obtain ⟨mQ, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Q × Set Q)
  let B := A.noLoop
  let c_ver := verifyNrNFAwtlCode B eQ eα
  let p_ver := c_ver.program sResult
  have hp_add : p_ver.IsAdditive :=
    codeIsAdditive_program (codeIsAdditive_verifyNrNFAwtl B eQ eα) sResult
  let ram_ver := Cslib.WordRAM.ToRAM.preparedProgram p_ver
  let F := Nat.card Q + 1
  have hF : 1 ≤ F := Nat.le_add_left 1 _
  let pre := guessCertPrefix mQ F
  let p_nd := pre ++ liftRAMTail pre.length ram_ver
  set K := max (max k mQ) ((4 * k + 8) + F + 15)
  let C₀ := Nat.log 2 (K + 1) + 4
  let stepC := k * (28 + k + 30) + 15 + 9 * k + 8 * mQ + 28
  let C₁ := 6 + (15 + 5 * k + 18) + (F + 1) * stepC + 4 * mQ + 40
  let R := Cslib.WordRAM.ToRAM.memoryBase 28
  let C_ram := (24 + R) * (Cslib.RAM.bitLength (R + 5) + 2) + 8 * (Cslib.RAM.bitLength R + 1)
  let C_ver := C_ram * (C₁ + F + 3) * (C₀ + 2)
  let C_pre := 14 * (F + 2) + 31
  let C_nd := C_pre * (C₀ + 2) + C_ver
  refine ⟨p_nd, p_ver, F, mQ, C_ver, C_nd, hp_add, fun word => ?_⟩
  set n := word.length
  set b := Nat.log 2 (n + 1) + 1
  set w := Nat.log 2 (n + 1) + C₀
  have hw1 : 1 ≤ w := by omega
  have hb1 : 1 ≤ b := by omega
  have hw_le : w + 1 ≤ (C₀ + 2) * b := corCompl_w_bound (Nat.log 2 (n + 1)) C₀
  have h2pow_n : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have h2pow_K : K + 1 < 2 ^ (Nat.log 2 (K + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (K + 1)
  have h2w : 4 * (n + 1) * (K + 1) < 2 ^ w := by
    have hmul : (n + 1) * (K + 1) <
        2 ^ (Nat.log 2 (n + 1) + 1) * 2 ^ (Nat.log 2 (K + 1) + 1) :=
      Nat.mul_lt_mul'' h2pow_n h2pow_K
    rw [← pow_add] at hmul
    have h4 : 4 * 2 ^ (Nat.log 2 (n + 1) + 1 + (Nat.log 2 (K + 1) + 1)) ≤ 2 ^ w := by
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc 4 * (n + 1) * (K + 1)
        = 4 * ((n + 1) * (K + 1)) := Nat.mul_assoc 4 (n + 1) (K + 1)
      _ < 4 * 2 ^ (Nat.log 2 (n + 1) + 1 + (Nat.log 2 (K + 1) + 1)) :=
          Nat.mul_lt_mul_of_pos_left hmul (by decide)
      _ ≤ 2 ^ w := h4
  have hk_le_K : k ≤ K := le_trans (le_max_left k mQ) (le_max_left _ _)
  have hmQ_le_K : mQ ≤ K := le_trans (le_max_right k mQ) (le_max_left _ _)
  have hK_ge : (4 * k + 8) + F + 15 ≤ K := le_max_right _ _
  have hfit_k : Fits w k := corCompl_fits_le_K h2w hk_le_K
  have hfit_mQ : Fits w mQ := corCompl_fits_le_K h2w hmQ_le_K
  have hM_le : 2 ^ segHeight n ≤ 2 * n + 1 := two_pow_segHeight_le n
  have hh_le : segHeight n ≤ b := segHeight_le_log n
  -- Key verifier fact: for ANY bounded `cert`, `ram_ver` halts with `1` iff `IsValidStartCert`.
  have hver_all : ∀ cert : List ℕ, cert.length ≤ F * (n + 1) → (∀ v ∈ cert, v ≤ mQ) →
      ∃ out ≤ 1, (out = 1 ↔ IsValidStartCert B eQ eα (2 ^ segHeight n) word cert) ∧
        Cslib.RAM.HaltsWithResultInTime Cslib.RAM.logCost ram_ver
          (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert))
          out (C_ver * (n + 1) * b ^ 2) := by
    intro cert hclen hcvals
    have hfit_mem : Fits w (2 + n + cert.length + 2 + 2 ^ segHeight n + 2 +
        (k + 1) * (2 * 2 ^ segHeight n)) :=
      corCompl_mem_fits h2w hM_le hclen hK_ge
    have hfit_ce : Fits w (2 + n + cert.length) :=
      hfit_mem.of_le (le_trans (le_trans (le_trans (Nat.le_add_right _ 2)
        (Nat.le_add_right _ (2 ^ segHeight n))) (Nat.le_add_right _ 2))
        (Nat.le_add_right _ ((k + 1) * (2 * 2 ^ segHeight n))))
    have hInputFits : InputFits w (encodeWordCert eα word cert) := by
      refine ⟨?_, ?_⟩
      · rw [encodeWordCert_length]
        exact hfit_ce.of_le (by dsimp only [n]; omega)
      · intro v hv
        rw [mem_encodeWordCert_iff] at hv
        rcases hv with rfl | hv | hv
        · exact hfit_ce.of_le (by dsimp only [n]; omega)
        · exact hfit_k.of_le (Nat.le_of_lt (encodeWord_lt eα word v hv))
        · exact hfit_mQ.of_le (hcvals v hv)
    obtain ⟨y, ⟨t₀, ht₀_le, hy_exec⟩, hy_le, hy_iff⟩ :=
      execWithin_verifyNrNFAwtl B eQ eα word cert hw1 hfit_k hfit_mQ hfit_mem
    have ht_bound : t₀ + 1 ≤ C₁ * (n + 1) * b :=
      corCompl_step_arith hh_le hb1 hclen ht₀_le
    have hexec : Executes w p_ver (.init (encodeWordCert eα word cert))
        (y.regs sResult) (t₀ + 1) := by
      simpa [p_ver, c_ver, B, State.init] using hy_exec.executes sResult
    have hram := Cslib.WordRAM.ToRAM.haltsWithResultInTime_prepared hp_add hInputFits hexec
    refine ⟨y.regs sResult, hy_le, hy_iff, hram.mono ?_⟩
    have hclen_le : (encodeWordCert eα word cert).length ≤ (F + 2) * (n + 1) := by
      rw [encodeWordCert_length]
      exact corCompl_clen_bound hclen
    exact corCompl_ram_arith (C_ram := C_ram) (C₀ := C₀) (C₁ := C₁) (F := F)
      ht_bound hclen_le hb1 hw_le
  -- Establish Part 2 (deterministic RAM verifier characterization).
  have hpart2 : word ∈ A.language ↔
      ∃ cert : List ℕ, cert.length ≤ F * (n + 1) ∧ (∀ v ∈ cert, v ≤ mQ) ∧
        Cslib.RAM.HaltsWithResultInTime Cslib.RAM.logCost ram_ver
          (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert))
          1 (C_ver * (n + 1) * b ^ 2) := by
    constructor
    · intro hmem
      obtain ⟨cert, hclen, hclt, hval⟩ :=
        exists_isValidStartCert_of_mem A eQ eα (le_two_pow_segHeight n) hmem
      have hclen' : cert.length ≤ F * (n + 1) := Nat.mul_comm (n + 1) F ▸ hclen
      have hcvals : ∀ v ∈ cert, v ≤ mQ := fun v hv => Nat.le_of_lt (hclt v hv)
      obtain ⟨out, _, hout_iff, hram⟩ := hver_all cert hclen' hcvals
      have hout1 : out = 1 := hout_iff.mpr hval
      rw [hout1] at hram
      exact ⟨cert, hclen', hcvals, hram⟩
    · rintro ⟨cert, hclen, hcvals, hram1⟩
      obtain ⟨out, _, hout_iff, hram_out⟩ := hver_all cert hclen hcvals
      have heq1 : Cslib.RAM.eval ram_ver (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert)) =
          .some 1 := Cslib.RAM.haltsWithResult_iff_eval.mp hram1.haltsWithResult
      have heq_out : Cslib.RAM.eval ram_ver
          (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert)) = .some out :=
        Cslib.RAM.haltsWithResult_iff_eval.mp hram_out.haltsWithResult
      rw [heq1] at heq_out
      have hout1 : out = 1 := (Part.some_inj.mp heq_out).symm
      rw [← A.noLoop_language]
      exact isValidStartCert_sound (le_two_pow_segHeight n) (hout_iff.mp hout1)
  -- Establish Part 1 (direct NondetRAM characterization on pure `encode 5 (encodeWord eα word)`).
  have hpart1 : word ∈ A.language ↔
      NondetRAMAcceptsInTime p_nd (Cslib.RAM.Input.encode 5 (encodeWord eα word))
        (C_nd * (n + 1) * b ^ 2) := by
    constructor
    · intro hmem
      obtain ⟨cert, hclen, hcvals, ⟨k_ram, hk_halt, hk_out, hk_time⟩⟩ := hpart2.mp hmem
      set B_bit := (C₀ + 2) * b
      have hB1 : 1 ≤ B_bit := Nat.mul_pos (Nat.succ_pos _) hb1
      have hBw_le : w ≤ B_bit := Nat.le_trans (Nat.le_succ w) hw_le
      have hBtot : Cslib.RAM.bitLength (7 + (encodeWord eα word).length +
          ((encodeWord eα word).length + 1) * F) ≤ B_bit := by
        rw [encodeWord_length]
        refine (Cslib.RAM.bitLength_le_iff (by omega)).mpr ?_
        exact lt_of_lt_of_le (corCompl_tot_lt_pow h2w hK_ge)
          (Nat.pow_le_pow_right (by decide) hBw_le)
      have hBval : Cslib.RAM.bitLength mQ ≤ B_bit := by
        refine (Cslib.RAM.bitLength_le_iff (by omega)).mpr ?_
        exact lt_of_lt_of_le (fits_iff.mp hfit_mQ) (Nat.pow_le_pow_right (by decide) hBw_le)
      have hBw : ∀ x ∈ encodeWord eα word, Cslib.RAM.bitLength x ≤ B_bit := by
        intro x hx
        have hxk : x < k := encodeWord_lt eα word x hx
        refine (Cslib.RAM.bitLength_le_iff (by omega)).mpr ?_
        exact lt_of_lt_of_le (lt_trans hxk (fits_iff.mp hfit_k))
          (Nat.pow_le_pow_right (by decide) hBw_le)
      obtain ⟨t_pre, ht_pre, hrun_pre⟩ := nondetRAMRun_guessCertPrefix_fwd (maxVal := mQ)
        (maxFactor := F) hF (liftRAMTail pre.length ram_ver) (encodeWord eα word) cert
        (by rw [encodeWord_length]; exact Nat.mul_comm F (n + 1) ▸ hclen)
        hcvals hB1 hBtot hBval hBw
      have hrun_tail := nondetRAMRun_of_ram_run pre ram_ver k_ram
        (Cslib.RAM.State.init (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert)))
      have hlen_pre : pre.length = 32 := length_guessCertPrefix mQ F
      have hstart_eq :
          (⟨32, (Cslib.RAM.State.init (Cslib.RAM.Input.encode 5
            ((encodeWord eα word).length :: (encodeWord eα word ++ cert)))).regs⟩ :
            Cslib.RAM.State) =
          ⟨pre.length + (Cslib.RAM.State.init
            (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert))).pc,
            (Cslib.RAM.State.init
              (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert))).regs⟩ := by
        rw [← encodeWordCert_eq_cons_append, hlen_pre]; rfl
      rw [hstart_eq] at hrun_pre
      have hrun_full := hrun_pre.trans hrun_tail
      refine ⟨t_pre + Cslib.RAM.time Cslib.RAM.logCost ram_ver k_ram _, ?_, _, hrun_full, ?_, ?_⟩
      · have ht_pre' : t_pre ≤ C_pre * (n + 1) * ((C₀ + 2) * b) := by
          rw [encodeWord_length] at ht_pre; exact ht_pre
        have hsum := Nat.add_le_add ht_pre' hk_time
        exact hsum.trans (corCompl_nd_arith (C_pre := C_pre) (C_ver := C_ver) (C₀ := C₀) hb1)
      · rw [List.length_append, length_liftRAMTail]
        exact Nat.add_le_add_left (Cslib.RAM.State.isHalted_iff.mp hk_halt) pre.length
      · exact hk_out
    · rintro ⟨t, _, s_fin, hrun, hhalt, hout⟩
      have hlen_pre : pre.length = 32 := length_guessCertPrefix mQ F
      have hfin32 : 32 ≤ s_fin.pc := by
        rw [List.length_append, hlen_pre] at hhalt; omega
      obtain ⟨cert, hclen, hcvals, t', hrun_tail⟩ :=
        nondetRAMRun_guessCertPrefix_bwd hF hrun hfin32
      have hpc_eq : (⟨32, (Cslib.RAM.State.init (Cslib.RAM.Input.encode 5
          ((encodeWord eα word).length :: (encodeWord eα word ++ cert)))).regs⟩ :
          Cslib.RAM.State).pc = pre.length + 0 := by simp [hlen_pre]
      have hhalt' : pre.length + ram_ver.length ≤ s_fin.pc := by
        rw [List.length_append, length_liftRAMTail] at hhalt; exact hhalt
      obtain ⟨k_ram, hk_halt, hk_regs⟩ :=
        ram_run_of_nondetRAMRun_tail pre ram_ver hrun_tail hpc_eq hhalt'
      have hclen' : cert.length ≤ F * (n + 1) := by
        rw [encodeWord_length] at hclen
        exact Nat.mul_comm (n + 1) F ▸ hclen
      obtain ⟨out, _, hout_iff, hram_out⟩ := hver_all cert hclen' hcvals
      have hhr1 : Cslib.RAM.HaltsWithResult ram_ver
          (Cslib.RAM.Input.encode 5 (encodeWordCert eα word cert)) 1 := by
        rw [Cslib.RAM.haltsWithResult_iff_exists_run]
        refine ⟨k_ram, ?_, ?_⟩
        · simpa [← encodeWordCert_eq_cons_append, Cslib.RAM.State.init] using hk_halt
        · rw [← hout, hk_regs]
          simp [← encodeWordCert_eq_cons_append, Cslib.RAM.State.init]
      have heq1 := Cslib.RAM.haltsWithResult_iff_eval.mp hhr1
      have heq_out := Cslib.RAM.haltsWithResult_iff_eval.mp hram_out.haltsWithResult
      rw [heq1] at heq_out
      have hout1 : out = 1 := (Part.some_inj.mp heq_out).symm
      rw [← A.noLoop_language]
      exact isValidStartCert_sound (le_two_pow_segHeight n) (hout_iff.mp hout1)
  exact ⟨hpart1, hpart2⟩

end Papers.arxiv_2208_14729
