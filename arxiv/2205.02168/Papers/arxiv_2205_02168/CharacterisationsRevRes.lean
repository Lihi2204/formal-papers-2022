module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.RevResLayerStep
public import Papers.arxiv_2205_02168.RevResPrune
public import Papers.arxiv_2205_02168.RevResSimulations
public import Papers.arxiv_2205_02168.RevResToGrid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Characterisations of `SOPL^{dt}` and `EOPL^{dt}` by `RevRes` and `RevResT` (Section 6.3)

This module completes Section 6.3 of Göös et al. (`arXiv:2205.02168`):
- Theorem (`theorem_grid_ptr_to_revres`, `theorem_sopl_to_revres`, `theorem_eopl_to_revrest`,
  `main.tex:1558-1641`): depth-`d` `SoPL_L`/`EoPL_L` formulation of `S(F)` implies width-`O(d)`
  size-`L^{O(1)} 2^{O(d)}` `RevRes`/`RevResT` refutation of `F`.
- Theorem (`theorem_revres_sopl`, `thm:revres-sopl`, `main.tex:1220-1229`) and Corollary
  (`corollary_revres_sopl`, `main.tex:1231-1233`): exact linear complexity characterisations
  `SOPL^{dt}(S(F)) = Θ(RevRes(F))` and `EOPL^{dt}(S(F)) = Θ(RevResT(F))` and polylog equivalence.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Theorem (`main.tex:1558-1641`): `SoPL_L` → `RevRes` and `EoPL_L` → `RevResT` -/

/-- **Theorem (`main.tex:1558-1641`)**: if `S(φ)` admits a depth-`d` pointer-level `SoPL_L`
(`isEoPL = false`) or `EoPL_L` (`isEoPL = true`) formulation, then `φ` admits a `RevRes`
(resp. `RevResT`) refutation of width at most `5 * d` and polynomial-in-`(L, 2^d)` size
(explicitly `≤ 500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d)`). -/
public theorem theorem_grid_ptr_to_revres {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) {L d : ℕ} [NeZero L] {isEoPL : Bool}
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L isEoPL)
    (hd : F.HasDepth d) :
    ∃ π : RevResDeriv V,
      (if isEoPL then π.IsRefutationT φ else π.IsRefutation φ) ∧
      π.width ≤ 5 * d ∧
      π.size ≤ 500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d) := by
  classical
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let zL : Fin L := ⟨0, hLpos⟩
  let lastL : Fin L := ⟨L - 1, Nat.sub_lt hLpos zero_lt_one⟩
  -- **Step C**: Iterate `gridLayerI_claim_step` backwards from `lastL` down to `zL`.
  have hiter : ∀ (k : ℕ) (hk : k < L),
      ∃ (Fall Jall : Multiset (RevClause V)) (πit : RevResDeriv V),
        (∀ D ∈ Fall, D.IsNonTaut ∧ D.card ≤ 5 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D) ∧
        (∀ D ∈ Jall, D.IsNonTaut ∧ D.card ≤ 5 * d ∧
          (isEoPL = true → ∃ c ∈ φ, c.toFinset ⊆ D)) ∧
        Fall.card ≤ (L - 1 - k) * L ^ 2 * 2 ^ (5 * d) ∧
        Jall.card ≤ (L - 1 - k) * L ^ 2 * 2 ^ (5 * d) ∧
        πit.start = gridLayerI F lastL + Fall ∧
        πit.finish = gridLayerI F ⟨k, hk⟩ + Jall ∧
        πit.width ≤ 5 * d ∧
        πit.configs.length ≤ 1 + (L - 1 - k) * (6 * L ^ 2 * 2 ^ (5 * d) + 10) ∧
        (∀ M ∈ πit.configs, M.card ≤ (L - 1 - k + 4) * (L + 1) ^ 2 * 2 ^ (5 * d)) := by
    suffices ∀ (m : ℕ) (hm : m < L),
        ∃ (Fall Jall : Multiset (RevClause V)) (πit : RevResDeriv V),
          (∀ D ∈ Fall, D.IsNonTaut ∧ D.card ≤ 5 * d ∧ ∃ c ∈ φ, c.toFinset ⊆ D) ∧
          (∀ D ∈ Jall, D.IsNonTaut ∧ D.card ≤ 5 * d ∧
            (isEoPL = true → ∃ c ∈ φ, c.toFinset ⊆ D)) ∧
          Fall.card ≤ m * L ^ 2 * 2 ^ (5 * d) ∧
          Jall.card ≤ m * L ^ 2 * 2 ^ (5 * d) ∧
          πit.start = gridLayerI F lastL + Fall ∧
          πit.finish = gridLayerI F ⟨L - 1 - m, by omega⟩ + Jall ∧
          πit.width ≤ 5 * d ∧
          πit.configs.length ≤ 1 + m * (6 * L ^ 2 * 2 ^ (5 * d) + 10) ∧
          (∀ M ∈ πit.configs, M.card ≤ (m + 4) * (L + 1) ^ 2 * 2 ^ (5 * d)) by
      intro k hk
      obtain ⟨Fall, Jall, πit, hF, hJ, hFc, hJc, hs, hf, hw, hl, hc⟩ :=
        this (L - 1 - k) (by omega)
      have hidx : (⟨L - 1 - (L - 1 - k), by omega⟩ : Fin L) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hf
      exact ⟨Fall, Jall, πit, hF, hJ, hFc, hJc, hs, hf, hw, hl, hc⟩
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨0, 0, RevResDeriv.refl (gridLayerI F lastL), by simp, by simp, by simp, by simp,
        by simp [RevResDeriv.refl_start],
        by simp [RevResDeriv.refl_finish, lastL], ?_,
        by simp [RevResDeriv.refl_configs], ?_⟩
      · rw [RevResDeriv.width_le_iff]
        intro M hM C hC
        simp only [RevResDeriv.refl_configs, List.mem_singleton] at hM; subst hM
        exact le_trans (gridLayerI_isNonTaut_width F hd lastL hC).2 (by omega)
      · intro M hM
        simp only [RevResDeriv.refl_configs, List.mem_singleton] at hM; subst hM
        have h1 := gridLayerI_card_le F hd lastL
        have h2 : 2 ^ (2 * d) ≤ 2 ^ (5 * d) := Nat.pow_le_pow_right (by decide) (by omega)
        have hL2 : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
        have h4 : (L + 1) ^ 2 * 2 ^ (5 * d) ≤ (0 + 4) * (L + 1) ^ 2 * 2 ^ (5 * d) := by
          have := Nat.le_mul_of_pos_left ((L + 1) ^ 2 * 2 ^ (5 * d)) (show 0 < 4 by decide)
          simp only [zero_add, mul_assoc] at this ⊢
          exact this
        calc (gridLayerI F lastL).card ≤ L ^ 2 * 2 ^ (2 * d) := h1
          _ ≤ (L + 1) ^ 2 * 2 ^ (5 * d) := Nat.mul_le_mul hL2 h2
          _ ≤ (0 + 4) * (L + 1) ^ 2 * 2 ^ (5 * d) := h4
    | succ m ih =>
      intro hm
      obtain ⟨Fall, Jall, πit, hF, hJ, hFc, hJc, hs, hf, hw, hl, hc⟩ := ih (by omega)
      let cur : Fin L := ⟨L - 1 - m, by omega⟩
      have hcur0 : 0 < cur.val := by dsimp [cur]; omega
      obtain ⟨Fs, Js, πs, hFs, hJs, hFsc, hJsc, hsS, hfS, hwS, hlS, hcS⟩ :=
        gridLayerI_claim_step F hd cur hcur0
      have hcur_prev : (⟨cur.val - 1, by omega⟩ : Fin L) = ⟨L - 1 - (m + 1), by omega⟩ :=
        Fin.ext (by dsimp [cur]; omega)
      rw [hcur_prev] at hfS
      let pA := πit.addRight Fs
      let pB := πs.addRight Jall
      have hlink : pA.finish = pB.start := by
        rw [RevResDeriv.finish_addRight, RevResDeriv.start_addRight, hf, hsS]; abel
      refine ⟨Fall + Fs, Jall + Js, pA.trans pB hlink, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro D hD; rcases Multiset.mem_add.mp hD with h1 | h2
        · exact hF D h1
        · exact hFs D h2
      · intro D hD; rcases Multiset.mem_add.mp hD with h1 | h2
        · exact hJ D h1
        · exact hJs D h2
      · rw [Multiset.card_add]
        have :
            (m + 1) * L ^ 2 * 2 ^ (5 * d) =
              m * L ^ 2 * 2 ^ (5 * d) + L ^ 2 * 2 ^ (5 * d) := by ring
        omega
      · rw [Multiset.card_add]
        have :
            (m + 1) * L ^ 2 * 2 ^ (5 * d) =
              m * L ^ 2 * 2 ^ (5 * d) + L ^ 2 * 2 ^ (5 * d) := by ring
        omega
      · rw [RevResDeriv.start_trans, RevResDeriv.start_addRight, hs]; abel
      · rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hfS]; abel
      · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
        · exact RevResDeriv.width_addRight_le πit Fs (5 * d) hw (fun C hC => (hFs C hC).2.1)
        · exact RevResDeriv.width_addRight_le πs Jall (5 * d) hwS (fun C hC => (hJ C hC).2.1)
      · rw [RevResDeriv.length_trans]
        have h1 : pA.configs.length = πit.configs.length := List.length_map _
        have h2 : pB.configs.length = πs.configs.length := List.length_map _
        have : (m + 1) * (6 * L ^ 2 * 2 ^ (5 * d) + 10) =
            m * (6 * L ^ 2 * 2 ^ (5 * d) + 10) + (6 * L ^ 2 * 2 ^ (5 * d) + 10) := by ring
        omega
      · intro M hM
        have hL2le : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
        have hL2mul : L ^ 2 * 2 ^ (5 * d) ≤ (L + 1) ^ 2 * 2 ^ (5 * d) :=
          Nat.mul_le_mul_right _ hL2le
        rcases List.mem_append.mp hM with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨M₀, hM₀, rfl⟩
          rw [Multiset.card_add]
          have hM0 := hc M₀ hM₀
          have hstep : (m + 1 + 4) * (L + 1) ^ 2 * 2 ^ (5 * d) =
              (m + 4) * (L + 1) ^ 2 * 2 ^ (5 * d) + (L + 1) ^ 2 * 2 ^ (5 * d) := by ring
          omega
        · rcases List.mem_map.mp (List.mem_of_mem_tail h2) with ⟨M₀, hM₀, rfl⟩
          rw [Multiset.card_add]
          have hM0 := hcS M₀ hM₀
          have hJ_le : Jall.card ≤ m * (L + 1) ^ 2 * 2 ^ (5 * d) := by
            have h1 := Nat.mul_le_mul_left m hL2mul
            calc Jall.card ≤ m * L ^ 2 * 2 ^ (5 * d) := hJc
              _ = m * (L ^ 2 * 2 ^ (5 * d)) := by ring
              _ ≤ m * ((L + 1) ^ 2 * 2 ^ (5 * d)) := h1
              _ = m * (L + 1) ^ 2 * 2 ^ (5 * d) := by ring
          have hstep : (m + 1 + 4) * (L + 1) ^ 2 * 2 ^ (5 * d) =
              4 * (L + 1) ^ 2 * 2 ^ (5 * d) + m * (L + 1) ^ 2 * 2 ^ (5 * d) +
                (L + 1) ^ 2 * 2 ^ (5 * d) := by ring
          omega
  -- **Step E**: Assemble Steps A, C, D and prepend `revRes_from_axioms_to_weakenings`.
  obtain ⟨Wlast, πlast, hWlast, hWlast_c, hsLast, hfLast, hwLast, hlLast, hcLast⟩ :=
    gridLayerI_base_last F hd
  obtain ⟨Fall, Jall, πit, hFall, hJall, hFall_c, hJall_c, hsIt, hfIt, hwIt, hlIt, hcIt⟩ :=
    hiter 0 hLpos
  obtain ⟨Wroot, Jrow0, π0, hWroot, hJrow0, hWroot_c, hJrow0_c, hs0, hf0, hw0, hl0, hc0⟩ :=
    gridLayerI_row0 F hd
  let Wall : Multiset (RevClause V) := Wlast + Fall + Wroot
  have hWall_nt : ∀ D ∈ Wall, D.IsNonTaut := fun D hD => by
    rcases Multiset.mem_add.mp hD with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h1a | h1b
      · exact (hWlast D h1a).1
      · exact (hFall D h1b).1
    · exact (hWroot D h2).1
  have hWall_w : ∀ D ∈ Wall, D.card ≤ 5 * d := fun D hD => by
    rcases Multiset.mem_add.mp hD with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h1a | h1b
      · exact le_trans (hWlast D h1a).2.1 (by omega)
      · exact (hFall D h1b).2.1
    · exact le_trans (hWroot D h2).2.1 (by omega)
  have hWall_ax : ∀ D ∈ Wall, ∃ c ∈ φ, c.toFinset ⊆ D := fun D hD => by
    rcases Multiset.mem_add.mp hD with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h1a | h1b
      · exact (hWlast D h1a).2.2
      · exact (hFall D h1b).2.2
    · exact (hWroot D h2).2.2
  obtain ⟨init, extra, πax, hinit, hextra, hsAx, hfAx, hwAx, hlAx, hcAx, hex_c⟩ :=
    revRes_from_axioms_to_weakenings Wall (5 * d) hWall_nt hWall_w hWall_ax
  let s1 := πax
  let s2 := πlast.addRight (Fall + Wroot + extra)
  let s3 := πit.addRight (Wroot + extra)
  let s4 := π0.addRight (Jall + extra)
  have hls12 : s1.finish = s2.start := by
    rw [hfAx, RevResDeriv.start_addRight, hsLast]; dsimp only [Wall]; abel
  have hls23 : (s1.trans s2 hls12).finish = s3.start := by
    rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight,
      hfLast, hsIt]; abel
  have hls34 : ((s1.trans s2 hls12).trans s3 hls23).finish = s4.start := by
    rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, RevResDeriv.start_addRight,
      hfIt, hs0]; abel
  let πfinal := ((s1.trans s2 hls12).trans s3 hls23).trans s4 hls34
  have hfinal_start : πfinal.start = init := by
    rw [RevResDeriv.start_trans, RevResDeriv.start_trans, RevResDeriv.start_trans, hsAx]
  have hfinal_finish : πfinal.finish = (∅ : RevClause V) ::ₘ (Jrow0 + Jall + extra) := by
    rw [RevResDeriv.finish_trans, RevResDeriv.finish_addRight, hf0, Multiset.cons_add, add_assoc]
  have hfinal_ref : if isEoPL then πfinal.IsRefutationT φ else πfinal.IsRefutation φ := by
    cases his : isEoPL
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun C hC => hinit C (hfinal_start ▸ hC), ?_⟩
      rw [hfinal_finish]; exact Multiset.mem_cons_self _ _
    · simp only [↓reduceIte]
      refine ⟨fun C hC => hinit C (hfinal_start ▸ hC), Jrow0 + Jall + extra, hfinal_finish, ?_⟩
      intro C hC
      rcases Multiset.mem_add.mp hC with h1 | h2
      · rcases Multiset.mem_add.mp h1 with h1a | h1b
        · exact (hJrow0 C h1a).2.2 his
        · exact (hJall C h1b).2.2 his
      · exact hextra C h2
  have hextra_w : ∀ C ∈ extra, C.card ≤ 5 * d := fun C hC => by
    have hmem : C ∈ πax.finish := by rw [hfAx]; exact Multiset.mem_add.mpr (Or.inr hC)
    exact le_trans (πax.card_le_width (List.getLast_mem πax.nonempty) hmem) hwAx
  have hfinal_width : πfinal.width ≤ 5 * d := by
    refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
    · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le ?_ ?_)
      · refine le_trans (RevResDeriv.width_trans_le _ _ _) (max_le hwAx ?_)
        refine RevResDeriv.width_addRight_le πlast _ (5 * d) (by omega) fun C hC => ?_
        rcases Multiset.mem_add.mp hC with h1 | h2
        · rcases Multiset.mem_add.mp h1 with h1a | h1b
          · exact (hFall C h1a).2.1
          · exact le_trans (hWroot C h1b).2.1 (by omega)
        · exact hextra_w C h2
      · refine RevResDeriv.width_addRight_le πit _ (5 * d) hwIt fun C hC => ?_
        rcases Multiset.mem_add.mp hC with h1 | h2
        · exact le_trans (hWroot C h1).2.1 (by omega)
        · exact hextra_w C h2
    · refine RevResDeriv.width_addRight_le π0 _ (5 * d) (by omega) fun C hC => ?_
      rcases Multiset.mem_add.mp hC with h1 | h2
      · exact (hJall C h1).2.1
      · exact hextra_w C h2
  have hL1 : 1 ≤ L := hLpos
  have hpow25 : 2 ^ (2 * d) ≤ 2 ^ (5 * d) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow35 : 2 ^ (3 * d) ≤ 2 ^ (5 * d) := Nat.pow_le_pow_right (by decide) (by omega)
  have h1pow5 : 1 ≤ 2 ^ (5 * d) := Nat.one_le_pow _ _ (by decide)
  have hWall_card : Wall.card ≤ 2 * (L + 1) ^ 3 * 2 ^ (5 * d) := by
    dsimp only [Wall]; rw [Multiset.card_add, Multiset.card_add]
    have h1 : Wlast.card ≤ L * 2 ^ (5 * d) := le_trans hWlast_c (Nat.mul_le_mul_left _ hpow25)
    have h2 : Fall.card ≤ L * L ^ 2 * 2 ^ (5 * d) :=
      le_trans hFall_c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have h3 : Wroot.card ≤ 2 ^ (5 * d) := le_trans hWroot_c hpow35
    have hL3 : L + L * L ^ 2 + 1 ≤ 2 * (L + 1) ^ 3 := by
      have hid : 2 * (L + 1) ^ 3 = (L + L * L ^ 2 + 1) + (L ^ 3 + 6 * L ^ 2 + 5 * L + 1) := by ring
      exact hid ▸ Nat.le_add_right _ _
    have hmul := Nat.mul_le_mul_right (2 ^ (5 * d)) hL3
    have hdist : (L + L * L ^ 2 + 1) * 2 ^ (5 * d) =
        L * 2 ^ (5 * d) + L * L ^ 2 * 2 ^ (5 * d) + 2 ^ (5 * d) := by ring
    omega
  have hlen_final : πfinal.configs.length ≤ 2 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d) := by
    rw [RevResDeriv.length_trans, RevResDeriv.length_trans, RevResDeriv.length_trans]
    have hl1 : s1.configs.length ≤ 1 + 2 * (L + 1) ^ 3 * 2 ^ (5 * d) * (5 * d + 1) :=
      le_trans hlAx (Nat.add_le_add_left (Nat.mul_le_mul_right _ hWall_card) 1)
    have hl2 : s2.configs.length ≤ 1 + L * 2 ^ (5 * d) := by
      have : s2.configs.length = πlast.configs.length := List.length_map _
      rw [this]; exact le_trans hlLast (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow25) 1)
    have hl3 : s3.configs.length ≤ 1 + (L - 1) * (6 * L ^ 2 * 2 ^ (5 * d) + 10) := by
      have : s3.configs.length = πit.configs.length := List.length_map _
      rw [this]; simpa using hlIt
    have hl4 : s4.configs.length ≤ 2 * (L + 1) * 2 ^ (5 * d) + 4 := by
      have : s4.configs.length = π0.configs.length := List.length_map _
      rw [this]; exact le_trans hl0 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow35) 4)
    have hD : 1 ≤ 5 * d + 1 := Nat.succ_pos _
    set U : ℕ := (5 * d + 1) * 2 ^ (5 * d)
    have hU1 : 1 ≤ U := Nat.mul_pos hD h1pow5
    have hpowU : 2 ^ (5 * d) ≤ U := by
      dsimp only [U]; exact Nat.le_mul_of_pos_left _ hD
    have h1 : 2 * (L + 1) ^ 3 * 2 ^ (5 * d) * (5 * d + 1) = 2 * (L + 1) ^ 3 * U := by
      dsimp only [U]; ring
    have h2 : L * 2 ^ (5 * d) ≤ L * U := Nat.mul_le_mul_left L hpowU
    have h3 : (L - 1) * (6 * L ^ 2 * 2 ^ (5 * d) + 10) ≤
        (6 * (L - 1) * L ^ 2 + 10 * (L - 1)) * U := by
      have ha : (L - 1) * (6 * L ^ 2 * 2 ^ (5 * d)) ≤ 6 * (L - 1) * L ^ 2 * U := by
        calc (L - 1) * (6 * L ^ 2 * 2 ^ (5 * d)) = 6 * (L - 1) * L ^ 2 * 2 ^ (5 * d) := by ring
          _ ≤ 6 * (L - 1) * L ^ 2 * U := Nat.mul_le_mul_left _ hpowU
      have hb : (L - 1) * 10 ≤ 10 * (L - 1) * U := by
        calc (L - 1) * 10 = 10 * (L - 1) * 1 := by ring
          _ ≤ 10 * (L - 1) * U := Nat.mul_le_mul_left _ hU1
      rw [mul_add, add_mul]; omega
    have h4 : 2 * (L + 1) * 2 ^ (5 * d) ≤ 2 * (L + 1) * U := Nat.mul_le_mul_left _ hpowU
    have h7 : 7 ≤ 7 * U := Nat.le_mul_of_pos_right 7 hU1
    have hpoly : 2 * (L + 1) ^ 3 + L + (6 * (L - 1) * L ^ 2 + 10 * (L - 1)) +
        2 * (L + 1) + 7 ≤ 2 * (L + 1) ^ 4 := by
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨m, hm⟩
      rw [hm, Nat.succ_sub_one]
      have hid : 2 * (m + 1 + 1) ^ 4 =
          (2 * (m + 1 + 1) ^ 3 + (m + 1) + (6 * m * (m + 1) ^ 2 + 10 * m) +
            2 * (m + 1 + 1) + 7) +
          (2 * m ^ 4 + 8 * m ^ 3 + 24 * m ^ 2 + 21 * m + 4) := by ring
      exact hid ▸ Nat.le_add_right _ _
    have hsumU : (2 * (L + 1) ^ 3 + L + (6 * (L - 1) * L ^ 2 + 10 * (L - 1)) +
        2 * (L + 1) + 7) * U ≤ 2 * (L + 1) ^ 4 * U :=
      Nat.mul_le_mul_right U hpoly
    have hexp : (2 * (L + 1) ^ 3 + L + (6 * (L - 1) * L ^ 2 + 10 * (L - 1)) +
        2 * (L + 1) + 7) * U =
        2 * (L + 1) ^ 3 * U + L * U + (6 * (L - 1) * L ^ 2 + 10 * (L - 1)) * U +
        2 * (L + 1) * U + 7 * U := by ring
    have hrhs : 2 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d) = 2 * (L + 1) ^ 4 * U := by
      dsimp only [U]; ring
    rw [hrhs]
    omega
  have hcard_final : ∀ M ∈ πfinal.configs,
      M.card ≤ 10 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d) := by
    intro M hM
    set B : ℕ := (L + 1) ^ 3 * (5 * d + 1) * 2 ^ (5 * d)
    set B4 : ℕ := (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d)
    have hD : 1 ≤ 5 * d + 1 := Nat.succ_pos _
    have hL34 : (L + 1) ^ 3 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hBB4 : B ≤ B4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL34)
    have hpow_le_B : (L + 1) ^ 3 * 2 ^ (5 * d) ≤ B := by
      dsimp only [B]
      calc (L + 1) ^ 3 * 2 ^ (5 * d) = (L + 1) ^ 3 * 1 * 2 ^ (5 * d) := by ring
        _ ≤ (L + 1) ^ 3 * (5 * d + 1) * 2 ^ (5 * d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)
    have h1_le_L3 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos L)
    have hL1_le_L3 : L + 1 ≤ (L + 1) ^ 3 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos L) (show 1 ≤ 3 by decide)
    have hL3_1 : (L - 1 - 0) * L ^ 2 ≤ (L + 1) ^ 3 := by
      have h1 : L - 1 - 0 ≤ L + 1 := by omega
      have h2 : L ^ 2 ≤ (L + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ L) 2
      have h3 : (L + 1) * (L + 1) ^ 2 = (L + 1) ^ 3 := by ring
      exact h3 ▸ Nat.mul_le_mul h1 h2
    have hEx_le : extra.card ≤ 2 * B := by
      dsimp only [B]
      calc extra.card ≤ Wall.card * (5 * d + 1) := hex_c
        _ ≤ (2 * (L + 1) ^ 3 * 2 ^ (5 * d)) * (5 * d + 1) := Nat.mul_le_mul_right _ hWall_card
        _ = 2 * ((L + 1) ^ 3 * (5 * d + 1) * 2 ^ (5 * d)) := by ring
    have hFall' : Fall.card ≤ B :=
      le_trans hFall_c (le_trans (Nat.mul_le_mul_right _ hL3_1) hpow_le_B)
    have hJall' : Jall.card ≤ B :=
      le_trans hJall_c (le_trans (Nat.mul_le_mul_right _ hL3_1) hpow_le_B)
    have hWroot' : Wroot.card ≤ B :=
      le_trans (le_trans hWroot_c hpow35)
        (le_trans (Nat.le_mul_of_pos_left _ h1_le_L3) hpow_le_B)
    have hrhs_eq : 10 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d) = 10 * B4 := by
      dsimp only [B4]; ring
    rw [hrhs_eq]
    rcases List.mem_append.mp hM with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have h0 := hcAx M h1
          have h1le : 1 ≤ (L + 1) ^ 3 * 2 ^ (5 * d) := Nat.mul_pos h1_le_L3 h1pow5
          have hW1 : Wall.card + 1 ≤ 3 * (L + 1) ^ 3 * 2 ^ (5 * d) := by
            have : 3 * (L + 1) ^ 3 * 2 ^ (5 * d) =
                2 * (L + 1) ^ 3 * 2 ^ (5 * d) + (L + 1) ^ 3 * 2 ^ (5 * d) := by ring
            omega
          have h0' : M.card ≤ 3 * B := by
            calc M.card ≤ (Wall.card + 1) * (5 * d + 1) := h0
              _ ≤ (3 * (L + 1) ^ 3 * 2 ^ (5 * d)) * (5 * d + 1) := Nat.mul_le_mul_right _ hW1
              _ = 3 * B := by dsimp only [B]; ring
          omega
        · rcases List.mem_map.mp (List.mem_of_mem_tail h2) with ⟨M₀, hM₀, rfl⟩
          rw [Multiset.card_add, Multiset.card_add, Multiset.card_add]
          have h0 : M₀.card ≤ (L * 2 ^ d + 1) * 2 ^ d := hcLast M₀ hM₀
          have hpow11 : 2 ^ d * 2 ^ d = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
          have h0' : M₀.card ≤ B := by
            rw [add_mul, one_mul, mul_assoc, hpow11] at h0
            have hd5 : 2 ^ d ≤ 2 ^ (5 * d) := Nat.pow_le_pow_right (by decide) (by omega)
            have hL25 : L * 2 ^ (2 * d) ≤ L * 2 ^ (5 * d) := Nat.mul_le_mul_left L hpow25
            have hadd : (L + 1) * 2 ^ (5 * d) = L * 2 ^ (5 * d) + 2 ^ (5 * d) := by ring
            have hM0_1 : M₀.card ≤ (L + 1) * 2 ^ (5 * d) := by omega
            exact le_trans hM0_1 (le_trans (Nat.mul_le_mul_right _ hL1_le_L3) hpow_le_B)
          omega
      · rcases List.mem_map.mp (List.mem_of_mem_tail h3) with ⟨M₀, hM₀, rfl⟩
        rw [Multiset.card_add, Multiset.card_add]
        have h0 : M₀.card ≤ (L - 1 - 0 + 4) * (L + 1) ^ 2 * 2 ^ (5 * d) := hcIt M₀ hM₀
        have h0' : (L - 1 - 0 + 4) * (L + 1) ^ 2 ≤ 5 * (L + 1) ^ 3 := by
          have h1 : L - 1 - 0 + 4 ≤ 5 * (L + 1) := by omega
          have h2 : 5 * (L + 1) * (L + 1) ^ 2 = 5 * (L + 1) ^ 3 := by ring
          exact h2 ▸ Nat.mul_le_mul_right ((L + 1) ^ 2) h1
        have h0'' : M₀.card ≤ 5 * B := by
          calc M₀.card ≤ 5 * (L + 1) ^ 3 * 2 ^ (5 * d) :=
                le_trans h0 (Nat.mul_le_mul_right _ h0')
            _ = 5 * ((L + 1) ^ 3 * 2 ^ (5 * d)) := by ring
            _ ≤ 5 * B := Nat.mul_le_mul_left 5 hpow_le_B
        omega
    · rcases List.mem_map.mp (List.mem_of_mem_tail h4) with ⟨M₀, hM₀, rfl⟩
      rw [Multiset.card_add, Multiset.card_add]
      have h0 : M₀.card ≤ 3 * B := by
        calc M₀.card ≤ 3 * (L + 1) * 2 ^ (3 * d) := hc0 M₀ hM₀
          _ ≤ 3 * (L + 1) * 2 ^ (5 * d) := Nat.mul_le_mul_left _ hpow35
          _ = 3 * ((L + 1) * 2 ^ (5 * d)) := by ring
          _ ≤ 3 * ((L + 1) ^ 3 * 2 ^ (5 * d)) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hL1_le_L3)
          _ ≤ 3 * B := Nat.mul_le_mul_left 3 hpow_le_B
      omega
  have hsum_le : ∀ (K : List (Multiset (RevClause V))) (B : ℕ),
      (∀ M ∈ K, M.card ≤ B) → (K.map Multiset.card).sum ≤ K.length * B := by
    intro K B hB
    induction K with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hB a List.mem_cons_self
      have h2 := ih (fun M hM => hB M (List.mem_cons_of_mem a hM))
      have : (tl.length + 1) * B = tl.length * B + B := Nat.succ_mul _ _
      omega
  have hsize_final : πfinal.size ≤ 500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d) := by
    have hpow55 : 2 ^ (5 * d) * 2 ^ (5 * d) = 2 ^ (10 * d) := by rw [← pow_add]; congr 1; omega
    have h5d : (5 * d + 1) * (5 * d + 1) ≤ 25 * (d + 1) ^ 2 := by
      have hid : 25 * (d + 1) ^ 2 = (5 * d + 1) * (5 * d + 1) + (40 * d + 24) := by ring
      exact hid ▸ Nat.le_add_right _ _
    have h1 := hsum_le πfinal.configs (10 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d)) hcard_final
    have h2 := Nat.mul_le_mul hlen_final (le_refl (10 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d)))
    have hmul :
        (2 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d)) *
          (10 * (L + 1) ^ 4 * (5 * d + 1) * 2 ^ (5 * d)) =
        20 * (L + 1) ^ 8 * ((5 * d + 1) * (5 * d + 1)) * 2 ^ (10 * d) := by
      calc _ = 20 * ((L + 1) ^ 4 * (L + 1) ^ 4) * ((5 * d + 1) * (5 * d + 1)) *
            (2 ^ (5 * d) * 2 ^ (5 * d)) := by ring
        _ = 20 * (L + 1) ^ 8 * ((5 * d + 1) * (5 * d + 1)) * 2 ^ (10 * d) := by
            rw [hpow55, ← pow_add]
    have h3 :
        20 * (L + 1) ^ 8 * ((5 * d + 1) * (5 * d + 1)) * 2 ^ (10 * d) ≤
        500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d) := by
      have hmid := Nat.mul_le_mul_left (20 * (L + 1) ^ 8) h5d
      have hmid2 := Nat.mul_le_mul_right (2 ^ (10 * d)) hmid
      have heq : 20 * (L + 1) ^ 8 * (25 * (d + 1) ^ 2) * 2 ^ (10 * d) =
          500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d) := by ring
      omega
    exact le_trans h1 (le_trans h2 (hmul ▸ h3))
  exact ⟨πfinal, hfinal_ref, hfinal_width, hsize_final⟩

/-- Specialization of `theorem_grid_ptr_to_revres` to `SoPL_L` → `RevRes`. -/
public theorem theorem_sopl_to_revres {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) {L d : ℕ} [NeZero L]
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L false) (hd : F.HasDepth d) :
    ∃ π : RevResDeriv V, π.IsRefutation φ ∧ π.width ≤ 5 * d ∧
      π.size ≤ 500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d) := by
  simpa using theorem_grid_ptr_to_revres hunsat F hd

/-- Specialization of `theorem_grid_ptr_to_revres` to `EoPL_L` → `RevResT`. -/
public theorem theorem_eopl_to_revrest {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) {L d : ℕ} [NeZero L]
    (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L true) (hd : F.HasDepth d) :
    ∃ π : RevResDeriv V, π.IsRefutationT φ ∧ π.width ≤ 5 * d ∧
      π.size ≤ 500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d) := by
  simpa using theorem_grid_ptr_to_revres hunsat F hd

/-- Completeness of `RevResT` (and hence `RevRes`): every unsatisfiable CNF over a finite variable
set admits a `RevResT` refutation. -/
public theorem exists_revResT_refutation {V : Type*} [Finite V] [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) :
    ∃ π : RevResDeriv V, π.IsRefutationT φ := by
  classical
  let _ := Fintype.ofFinite V
  let F0 : GridPtrFormulation (searchProblemOfCNF φ hunsat) 1 true := {
    succ := fun _ => DecisionTree.leaf none
    pred := fun _ => DecisionTree.leaf none
    sol := fun _ => DecisionTree.queryAll
      (fun x => Classical.choose ((searchProblemOfCNF φ hunsat).total x))
      Finset.univ.toList (fun _ => false)
    correct := fun x _ _ => by
      have h : (fun v => if v ∈ Finset.univ.toList then x v else false) = x := by
        funext v; simp
      rw [DecisionTree.eval_queryAll, h]
      exact Classical.choose_spec ((searchProblemOfCNF φ hunsat).total x)
  }
  have hF0 : F0.HasDepth (Fintype.card V) :=
    ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
     fun _ => by simp [F0, DecisionTree.depth_leaf],
     fun _ => le_trans (DecisionTree.depth_queryAll_le _ _ _) (by simp)⟩
  obtain ⟨π, hrefT, _, _⟩ := theorem_eopl_to_revrest hunsat F0 hF0
  exact ⟨π, hrefT⟩

/-! ## Theorem (`thm:revres-sopl`, `main.tex:1220-1229`) and Corollary (`main.tex:1231-1233`) -/

private theorem clog_le_linear (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [Nat.clog_le_iff_le_pow (by decide), pow_add]
      exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) a) (Nat.le_pow_clog (by decide) b)

private theorem clog_pow_le (a k : ℕ) : Nat.clog 2 (a ^ k) ≤ k * Nat.clog 2 a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact le_trans (clog_le_linear (a ^ k) a) (Nat.add_le_add_right ih _)

private theorem clog_le_id (n : ℕ) : Nat.clog 2 n ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    exact le_of_lt Nat.lt_two_pow_self

private theorem succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- **Theorem (`thm:revres-sopl`, `main.tex:1220-1229`)**: exact linear complexity characterisations
`SOPL^{dt}(S(F)) = Θ(RevRes(F))` and `EOPL^{dt}(S(F)) = Θ(RevResT(F))`. -/
public theorem theorem_revres_sopl {V : Type*} [Finite V] [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) :
    soplPtrComplexity (searchProblemOfCNF φ hunsat) ≤ revResComplexity φ + 1 ∧
    revResComplexity φ ≤ 20 * soplPtrComplexity (searchProblemOfCNF φ hunsat) + 30 ∧
    eoplPtrComplexity (searchProblemOfCNF φ hunsat) ≤ revResTComplexity φ + 1 ∧
    revResTComplexity φ ≤ 20 * eoplPtrComplexity (searchProblemOfCNF φ hunsat) + 30 := by
  have hexRevT : ∃ π : RevResDeriv V, π.IsRefutationT φ := exists_revResT_refutation hunsat
  have hexRev : ∃ π : RevResDeriv V, π.IsRefutation φ := by
    rcases hexRevT with ⟨π, hT⟩
    exact ⟨π, hT.1, by rcases hT.2 with ⟨r, hr, _⟩; rw [hr]; exact Multiset.mem_cons_self _ _⟩
  have hclog_size : ∀ (L d : ℕ), 1 ≤ L →
      Nat.clog 2 (500 * (L + 1) ^ 8 * (d + 1) ^ 2 * 2 ^ (10 * d)) ≤
        8 * Nat.clog 2 L + 12 * d + 25 := by
    intro L d hL
    have hL1 : L + 1 ≤ 2 * L := by omega
    have hclogL1 : Nat.clog 2 (L + 1) ≤ Nat.clog 2 L + 1 := by
      refine le_trans (Nat.clog_mono_right 2 hL1) ?_
      refine le_trans (clog_le_linear 2 L) ?_
      have : Nat.clog 2 2 = 1 := by decide
      omega
    have h500 : Nat.clog 2 500 ≤ 9 := by decide
    have h2pow : Nat.clog 2 (2 ^ (10 * d)) ≤ 10 * d := by
      rw [Nat.clog_pow _ _ (by decide)]
    have h1 := clog_le_linear (500 * (L + 1) ^ 8 * (d + 1) ^ 2) (2 ^ (10 * d))
    have h2 := clog_le_linear (500 * (L + 1) ^ 8) ((d + 1) ^ 2)
    have h3 := clog_le_linear 500 ((L + 1) ^ 8)
    have h4 := clog_pow_le (L + 1) 8
    have h5 := clog_pow_le (d + 1) 2
    have h6 := clog_le_id (d + 1)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hne : { c : ℕ | ∃ π : RevResDeriv V, π.IsRefutation φ ∧
        Nat.clog 2 π.size + π.width ≤ c }.Nonempty := by
      rcases hexRev with ⟨π, hπ⟩
      exact ⟨_, π, hπ, le_rfl⟩
    obtain ⟨π, href, hcost⟩ := Nat.sInf_mem hne
    have hpos : 0 < π.size := by
      have h1 := revRes_configs_card_pos π href (List.head_mem π.nonempty)
      have h2 : π.start.card ≤ π.size :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.mpr ⟨π.start, List.head_mem π.nonempty, rfl⟩)
      exact lt_of_lt_of_le h1 h2
    have : NeZero π.size := ⟨Nat.ne_of_gt hpos⟩
    obtain ⟨F, hF⟩ := lemma_revres_to_sopl hunsat π href le_rfl le_rfl
    change Nat.clog 2 π.size + π.width ≤ revResComplexity φ at hcost
    exact Nat.sInf_le ⟨π.size, inferInstance, π.width + 1, F, hF, by omega⟩
  · have hne : { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
        (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L false),
        F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
      rcases hexRev with ⟨π, href⟩
      have hpos : 0 < π.size := by
        have h1 := revRes_configs_card_pos π href (List.head_mem π.nonempty)
        have h2 : π.start.card ≤ π.size :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨π.start, List.head_mem π.nonempty, rfl⟩)
        exact lt_of_lt_of_le h1 h2
      have : NeZero π.size := ⟨Nat.ne_of_gt hpos⟩
      obtain ⟨F, hF⟩ := lemma_revres_to_sopl hunsat π href le_rfl le_rfl
      exact ⟨_, π.size, inferInstance, π.width + 1, F, hF, le_rfl⟩
    obtain ⟨L, hLz, d, F, hF, hcost⟩ := Nat.sInf_mem hne
    have := hLz
    obtain ⟨π, href, hw, hsz⟩ := theorem_sopl_to_revres hunsat F hF
    have hcl :=
      le_trans (Nat.clog_mono_right 2 hsz) (hclog_size L d (Nat.pos_of_ne_zero (NeZero.ne L)))
    change Nat.clog 2 L + d ≤ soplPtrComplexity (searchProblemOfCNF φ hunsat) at hcost
    exact Nat.sInf_le ⟨π, href, by omega⟩
  · have hne : { c : ℕ | ∃ π : RevResDeriv V, π.IsRefutationT φ ∧
        Nat.clog 2 π.size + π.width ≤ c }.Nonempty := by
      rcases hexRevT with ⟨π, hπ⟩
      exact ⟨_, π, hπ, le_rfl⟩
    obtain ⟨π, hrefT, hcost⟩ := Nat.sInf_mem hne
    have href : π.IsRefutation φ := ⟨hrefT.1, by
      rcases hrefT.2 with ⟨rest, hEq, _⟩; rw [hEq]; exact Multiset.mem_cons_self _ _⟩
    have hpos : 0 < π.size := by
      have h1 := revRes_configs_card_pos π href (List.head_mem π.nonempty)
      have h2 : π.start.card ≤ π.size :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map.mpr ⟨π.start, List.head_mem π.nonempty, rfl⟩)
      exact lt_of_lt_of_le h1 h2
    have : NeZero π.size := ⟨Nat.ne_of_gt hpos⟩
    obtain ⟨F, hF⟩ := lemma_revrest_to_eopl hunsat π hrefT le_rfl le_rfl
    change Nat.clog 2 π.size + π.width ≤ revResTComplexity φ at hcost
    exact Nat.sInf_le ⟨π.size, inferInstance, π.width + 1, F, hF, by omega⟩
  · have hne : { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
        (F : GridPtrFormulation (searchProblemOfCNF φ hunsat) L true),
        F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
      rcases hexRevT with ⟨π, hrefT⟩
      have href : π.IsRefutation φ := ⟨hrefT.1, by
        rcases hrefT.2 with ⟨rest, hEq, _⟩; rw [hEq]; exact Multiset.mem_cons_self _ _⟩
      have hpos : 0 < π.size := by
        have h1 := revRes_configs_card_pos π href (List.head_mem π.nonempty)
        have h2 : π.start.card ≤ π.size :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _
            (List.mem_map.mpr ⟨π.start, List.head_mem π.nonempty, rfl⟩)
        exact lt_of_lt_of_le h1 h2
      have : NeZero π.size := ⟨Nat.ne_of_gt hpos⟩
      obtain ⟨F, hF⟩ := lemma_revrest_to_eopl hunsat π hrefT le_rfl le_rfl
      exact ⟨_, π.size, inferInstance, π.width + 1, F, hF, le_rfl⟩
    obtain ⟨L, hLz, d, F, hF, hcost⟩ := Nat.sInf_mem hne
    have := hLz
    obtain ⟨π, hrefT, hw, hsz⟩ := theorem_eopl_to_revrest hunsat F hF
    have hcl :=
      le_trans (Nat.clog_mono_right 2 hsz) (hclog_size L d (Nat.pos_of_ne_zero (NeZero.ne L)))
    change Nat.clog 2 L + d ≤ eoplPtrComplexity (searchProblemOfCNF φ hunsat) at hcost
    exact Nat.sInf_le ⟨π, hrefT, by omega⟩

/-- **Corollary (`main.tex:1231-1233`)**: for any family `φ` of unsatisfiable `polylog(n)`-width
CNFs, `S(φ) ∈ SOPL^{dt}` iff `RevRes(φ) = polylog(n)`, and `S(φ) ∈ EOPL^{dt}` iff
`RevResT(φ) = polylog(n)`. -/
public theorem corollary_revres_sopl {N : ℕ → ℕ}
    (φ : ∀ n, CNF (Fin (N n))) (hφ : ∀ n, ¬ (φ n).Satisfiable)
    (hwidth : IsPolyLogIn N (fun n => maxClauseWidth (φ n))) :
    let R : QuerySearchProblemSeq := {
      inputLen := N
      Output := fun n => Fin (φ n).length
      problem := fun n => searchProblemOfCNF (φ n) (hφ n)
    }
    (SOPLdt R ↔ IsPolyLogIn N (fun n => revResComplexity (φ n))) ∧
    (EOPLdt R ↔ IsPolyLogIn N (fun n => revResTComplexity (φ n))) := by
  intro R
  have htfnp : InTFNPdt R := by
    rcases hwidth with ⟨C, k, hC⟩
    refine ⟨C, k, fun n idx => ?_⟩
    let c := (φ n).get idx
    let T : DecisionTree (Fin (N n)) Bool :=
      DecisionTree.queryAll (fun x => !c.eval x) (c.map Prod.fst).dedup (fun _ => false)
    refine ⟨T, ?_, fun x => ?_⟩
    · refine le_trans (DecisionTree.depth_queryAll_le _ _ _) ?_
      have hlen : ((c.map Prod.fst).dedup).length ≤ c.width := by
        have hsub : ((c.map Prod.fst).dedup).toFinset ⊆ c.toFinset.image Prod.fst := by
          intro v hv; simp only [List.mem_toFinset, List.mem_dedup, List.mem_map] at hv
          rcases hv with ⟨l, hl, rfl⟩
          exact Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩
        calc ((c.map Prod.fst).dedup).length = ((c.map Prod.fst).dedup).toFinset.card :=
              (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
          _ ≤ (c.toFinset.image Prod.fst).card := Finset.card_le_card hsub
          _ ≤ c.toFinset.card := Finset.card_image_le
      have hmax : ∀ (L : List (Clause (Fin (N n)))), ∀ cl ∈ L, cl.width ≤ maxClauseWidth L := by
        intro L; induction L with
        | nil => simp
        | cons a tl ih =>
          intro cl hcl
          simp only [maxClauseWidth_eq_foldr, List.foldr_cons]
          rcases List.mem_cons.mp hcl with rfl | hcl
          · exact le_max_left _ _
          · exact le_trans (ih cl hcl) (le_max_right _ _)
      exact le_trans hlen (le_trans (hmax (φ n) c (List.get_mem _ _)) (hC n))
    · simp only [T, DecisionTree.eval_queryAll, Bool.not_eq_true']
      have heq :
          c.eval (fun v => if v ∈ (c.map Prod.fst).dedup then x v else false) = c.eval x := by
        apply Bool.eq_iff_iff.mpr
        simp only [Clause.eval_eq_true_iff]
        constructor <;> rintro ⟨l, hl, hxl⟩ <;>
          have hmem : l.1 ∈ (c.map Prod.fst).dedup :=
            List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩)
        · exact ⟨l, hl, by simpa [hmem] using hxl⟩
        · exact ⟨l, hl, by simpa [hmem] using hxl⟩
      rw [heq]; rfl
  have hgrid_card_ge : ∀ (L : ℕ) [NeZero L], L ≤ Fintype.card (GridVar L) := by
    intro L hLz
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hpb : 1 ≤ ptrBits L := Nat.clog_pos (by decide) (by omega)
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith
  have hptrBits_le : ∀ L : ℕ, 1 ≤ L → ptrBits L ≤ Nat.clog 2 L + 1 := by
    intro L hL
    simp only [ptrBits_eq_clog]
    have h1 : L + 1 ≤ 2 * L := by omega
    refine le_trans (Nat.clog_mono_right 2 h1) ?_
    refine le_trans (clog_le_linear 2 L) ?_
    have : Nat.clog 2 2 = 1 := by decide
    omega
  have hclog_grid : ∀ (L : ℕ) [NeZero L],
      Nat.clog 2 (Fintype.card (GridVar L)) ≤ 3 * Nat.clog 2 L + 1 := by
    intro L hLz
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hcard : Fintype.card (GridVar L) = 2 * L * L * ptrBits L := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
    rw [hcard]
    have hLle : L ≤ 2 ^ Nat.clog 2 L := Nat.le_pow_clog (by decide) L
    have hpble : ptrBits L ≤ 2 ^ Nat.clog 2 L :=
      le_trans (hptrBits_le L hL1) (succ_le_two_pow (Nat.clog 2 L))
    have hle : 2 * L * L * ptrBits L ≤ 2 ^ (3 * Nat.clog 2 L + 1) := by
      calc 2 * L * L * ptrBits L
          ≤ 2 * (2 ^ Nat.clog 2 L) * (2 ^ Nat.clog 2 L) * (2 ^ Nat.clog 2 L) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hLle) hLle) hpble
        _ = 2 ^ (3 * Nat.clog 2 L + 1) := by
            rw [pow_succ, show 3 * Nat.clog 2 L = Nat.clog 2 L + Nat.clog 2 L + Nat.clog 2 L by
              omega, pow_add, pow_add]
            ring
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr hle
  constructor
  · -- Part 1: `SOPL^{dt} ↔ RevRes = polylog`
    constructor
    · rintro ⟨_, C, k, hC⟩
      refine ⟨20 * (2 * C * C + 5 * C + 3) + 30, 2 * k + 1, fun n => ?_⟩
      obtain ⟨m, F, hFc⟩ := exists_formulation_of_dtComplexity_le (hC n)
      let L := m + 1
      let Fbit : Formulation (R.problem n) (soplProblem L) :=
        F.comp ((soplProblem L).ofReindexFormulation (Fintype.equivFin (GridVar L)).symm)
      have hFbit_d : Fbit.HasDepth (2 * F.depth) := by
        have h1 : F.HasDepth F.depth := F.depth_le_iff.mp le_rfl
        have h2 :
            ((soplProblem L).ofReindexFormulation (Fintype.equivFin (GridVar L)).symm).HasDepth 1 :=
          ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
           fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
        simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
      let Fptr := ofSoPLFormulation Fbit
      have hFptr_d := ofSoPLFormulation_hasDepth Fbit hFbit_d
      have hlogL : Nat.clog 2 L ≤ F.complexity := by
        have h1 : Nat.clog 2 L ≤ Nat.clog 2 (Fintype.card (GridVar L)) :=
          Nat.clog_mono_right 2 (hgrid_card_ge L)
        have hcard_eq : Fintype.card (Fin (soplSeq.inputLen m)) = Fintype.card (GridVar L) := by
          simp [soplSeq_inputLen, L]
        simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
        rw [hcard_eq] at hFc ⊢
        omega
      have hpb_le : ptrBits L ≤ F.complexity + 1 :=
        le_trans (hptrBits_le L (Nat.succ_pos m)) (Nat.add_le_add_right hlogL 1)
      have hFd_le : F.depth ≤ F.complexity := by
        simp only [Formulation.complexity_eq_add_depth]; omega
      have hptr_c : soplPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
          Nat.clog 2 L + max (2 * F.depth) (ptrBits L * (2 * F.depth)) :=
        Nat.sInf_le ⟨L, inferInstance, _, Fptr, hFptr_d, le_rfl⟩
      have hthm := (theorem_revres_sopl (hφ n)).2.1
      set B := Nat.clog 2 (N n + 2)
      have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
      have hFbound : F.complexity ≤ C * B ^ k := hFc
      have hpow_le : B ^ (2 * k) ≤ B ^ (2 * k + 1) := Nat.pow_le_pow_right hB1 (by omega)
      have hpow_k : B ^ k ≤ B ^ (2 * k + 1) := Nat.pow_le_pow_right hB1 (by omega)
      have hpow_1 : 1 ≤ B ^ (2 * k + 1) := Nat.one_le_pow _ _ hB1
      have hsq : (C * B ^ k) * (C * B ^ k) = (C * C) * B ^ (2 * k) := by
        rw [two_mul, pow_add]; ring
      have hprod : ptrBits L * (2 * F.depth) ≤ (C * B ^ k + 1) * (2 * (C * B ^ k)) :=
        Nat.mul_le_mul (le_trans hpb_le (Nat.add_le_add_right hFbound 1))
          (Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound))
      have hmax_le : max (2 * F.depth) (ptrBits L * (2 * F.depth)) ≤
          (2 * C * C + 2 * C + 1) * B ^ (2 * k + 1) := by
        apply max_le
        · have : 2 * F.depth ≤ 2 * (C * B ^ k) :=
            Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound)
          nlinarith
        · calc ptrBits L * (2 * F.depth) ≤ (C * B ^ k + 1) * (2 * (C * B ^ k)) := hprod
            _ = 2 * ((C * B ^ k) * (C * B ^ k)) + 2 * C * B ^ k := by ring
            _ = 2 * ((C * C) * B ^ (2 * k)) + 2 * C * B ^ k := by rw [hsq]
            _ ≤ 2 * ((C * C) * B ^ (2 * k + 1)) + 2 * C * B ^ (2 * k + 1) := by
                have h1 := Nat.mul_le_mul_left (2 * (C * C)) hpow_le
                have h2 := Nat.mul_le_mul_left (2 * C) hpow_k
                nlinarith
            _ ≤ (2 * C * C + 2 * C + 1) * B ^ (2 * k + 1) := by nlinarith
      have htotal : Nat.clog 2 L + max (2 * F.depth) (ptrBits L * (2 * F.depth)) ≤
          (2 * C * C + 5 * C + 3) * B ^ (2 * k + 1) := by
        have h1 : Nat.clog 2 L ≤ C * B ^ (2 * k + 1) :=
          le_trans (le_trans hlogL hFbound) (Nat.mul_le_mul_left _ hpow_k)
        nlinarith
      nlinarith
    · rintro ⟨C, k, hC⟩
      refine ⟨htfnp, 3 * C + 5, k, fun n => ?_⟩
      have hthm := (theorem_revres_sopl (hφ n)).1
      have hptr_le : soplPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
          C * (Nat.clog 2 (N n + 2)) ^ k + 1 :=
        le_trans hthm (Nat.add_le_add_right (hC n) 1)
      have hnonemp :
          { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
            (F : GridPtrFormulation (searchProblemOfCNF (φ n) (hφ n)) L false),
            F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
        let F0 : GridPtrFormulation (searchProblemOfCNF (φ n) (hφ n)) 1 false := {
          succ := fun _ => DecisionTree.leaf none
          pred := fun _ => DecisionTree.leaf none
          sol := fun _ => DecisionTree.queryAll
            (fun x => Classical.choose ((searchProblemOfCNF (φ n) (hφ n)).total x))
            Finset.univ.toList (fun _ => false)
          correct := fun x _ _ => by
            have h : (fun v => if v ∈ Finset.univ.toList then x v else false) = x := by
              funext v; simp
            rw [DecisionTree.eval_queryAll, h]
            exact Classical.choose_spec ((searchProblemOfCNF (φ n) (hφ n)).total x)
        }
        exact ⟨Nat.clog 2 1 + N n, 1, inferInstance, N n, F0,
          ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
           fun _ => by simp [F0, DecisionTree.depth_leaf],
           fun _ => le_trans (DecisionTree.depth_queryAll_le _ _ _) (by simp)⟩, le_rfl⟩
      rcases Nat.sInf_mem hnonemp with ⟨L, hLz, d, Fptr, hd, hLd⟩
      have := hLz
      have hLd' : Nat.clog 2 L + d ≤ C * (Nat.clog 2 (N n + 2)) ^ k + 1 := le_trans hLd hptr_le
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨m, rfl⟩
      let Fbit : Formulation (R.problem n) (soplSeq.problem m) :=
        Fptr.toSoPLFormulation.comp
          ((soplProblem (m + 1)).toReindexFormulation (Fintype.equivFin (GridVar (m + 1))).symm)
      have hFbit_d : Fbit.HasDepth (2 * d) := by
        have h1 : Fptr.toSoPLFormulation.HasDepth d := Fptr.toSoPLFormulation_hasDepth hd
        have h2 : ((soplProblem (m + 1)).toReindexFormulation
            (Fintype.equivFin (GridVar (m + 1))).symm).HasDepth 1 :=
          ⟨fun _ => by simp [TotalSearchProblem.toReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
           fun _ => by simp [TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
        change (Fptr.toSoPLFormulation.comp
          ((soplProblem (m + 1)).toReindexFormulation
            (Fintype.equivFin (GridVar (m + 1))).symm)).HasDepth (2 * d)
        simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
      have hdt_le : dtComplexity soplSeq (R.problem n) ≤ Fbit.complexity := dtComplexity_le Fbit
      have hclog_var : Nat.clog 2 (Fintype.card (Fin (soplSeq.inputLen m))) ≤
          3 * Nat.clog 2 (m + 1) + 1 := by
        have hcard : Fintype.card (Fin (soplSeq.inputLen m)) = Fintype.card (GridVar (m + 1)) := by
          simp [soplSeq_inputLen]
        rw [hcard]; exact hclog_grid (m + 1)
      have hFbit_c : Fbit.complexity ≤ 3 * Nat.clog 2 (m + 1) + 2 * d + 1 := by
        simp only [Formulation.complexity_eq_add_depth]
        have hfd := Fbit.depth_le_iff.mpr hFbit_d
        omega
      set B := Nat.clog 2 (N n + 2)
      have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
      have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ hB1
      nlinarith
  · -- Part 2: `EOPL^{dt} ↔ RevResT = polylog`
    constructor
    · rintro ⟨_, C, k, hC⟩
      refine ⟨20 * (2 * C * C + 5 * C + 3) + 30, 2 * k + 1, fun n => ?_⟩
      obtain ⟨m, F, hFc⟩ := exists_formulation_of_dtComplexity_le (hC n)
      let L := m + 1
      let Fbit : Formulation (R.problem n) (eoplProblem L) :=
        F.comp ((eoplProblem L).ofReindexFormulation (Fintype.equivFin (GridVar L)).symm)
      have hFbit_d : Fbit.HasDepth (2 * F.depth) := by
        have h1 : F.HasDepth F.depth := F.depth_le_iff.mp le_rfl
        have h2 :
            ((eoplProblem L).ofReindexFormulation (Fintype.equivFin (GridVar L)).symm).HasDepth 1 :=
          ⟨fun _ => by simp [TotalSearchProblem.ofReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
           fun _ => by simp [TotalSearchProblem.ofReindexFormulation_g, DecisionTree.depth_leaf]⟩
        simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
      let Fptr := ofEoPLFormulation Fbit
      have hFptr_d := ofEoPLFormulation_hasDepth Fbit hFbit_d
      have hlogL : Nat.clog 2 L ≤ F.complexity := by
        have h1 : Nat.clog 2 L ≤ Nat.clog 2 (Fintype.card (GridVar L)) :=
          Nat.clog_mono_right 2 (hgrid_card_ge L)
        have hcard_eq : Fintype.card (Fin (eoplSeq.inputLen m)) = Fintype.card (GridVar L) := by
          simp [eoplSeq_inputLen, L]
        simp only [Formulation.complexity_eq_add_depth] at hFc ⊢
        rw [hcard_eq] at hFc ⊢
        omega
      have hpb_le : ptrBits L ≤ F.complexity + 1 :=
        le_trans (hptrBits_le L (Nat.succ_pos m)) (Nat.add_le_add_right hlogL 1)
      have hFd_le : F.depth ≤ F.complexity := by
        simp only [Formulation.complexity_eq_add_depth]; omega
      have hptr_c : eoplPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
          Nat.clog 2 L + max (2 * F.depth) (ptrBits L * (2 * F.depth)) :=
        Nat.sInf_le ⟨L, inferInstance, _, Fptr, hFptr_d, le_rfl⟩
      have hthm := (theorem_revres_sopl (hφ n)).2.2.2
      set B := Nat.clog 2 (N n + 2)
      have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
      have hFbound : F.complexity ≤ C * B ^ k := hFc
      have hpow_le : B ^ (2 * k) ≤ B ^ (2 * k + 1) := Nat.pow_le_pow_right hB1 (by omega)
      have hpow_k : B ^ k ≤ B ^ (2 * k + 1) := Nat.pow_le_pow_right hB1 (by omega)
      have hpow_1 : 1 ≤ B ^ (2 * k + 1) := Nat.one_le_pow _ _ hB1
      have hsq : (C * B ^ k) * (C * B ^ k) = (C * C) * B ^ (2 * k) := by
        rw [two_mul, pow_add]; ring
      have hprod : ptrBits L * (2 * F.depth) ≤ (C * B ^ k + 1) * (2 * (C * B ^ k)) :=
        Nat.mul_le_mul (le_trans hpb_le (Nat.add_le_add_right hFbound 1))
          (Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound))
      have hmax_le : max (2 * F.depth) (ptrBits L * (2 * F.depth)) ≤
          (2 * C * C + 2 * C + 1) * B ^ (2 * k + 1) := by
        apply max_le
        · have : 2 * F.depth ≤ 2 * (C * B ^ k) :=
            Nat.mul_le_mul_left 2 (le_trans hFd_le hFbound)
          nlinarith
        · calc ptrBits L * (2 * F.depth) ≤ (C * B ^ k + 1) * (2 * (C * B ^ k)) := hprod
            _ = 2 * ((C * B ^ k) * (C * B ^ k)) + 2 * C * B ^ k := by ring
            _ = 2 * ((C * C) * B ^ (2 * k)) + 2 * C * B ^ k := by rw [hsq]
            _ ≤ 2 * ((C * C) * B ^ (2 * k + 1)) + 2 * C * B ^ (2 * k + 1) := by
                have h1 := Nat.mul_le_mul_left (2 * (C * C)) hpow_le
                have h2 := Nat.mul_le_mul_left (2 * C) hpow_k
                nlinarith
            _ ≤ (2 * C * C + 2 * C + 1) * B ^ (2 * k + 1) := by nlinarith
      have htotal : Nat.clog 2 L + max (2 * F.depth) (ptrBits L * (2 * F.depth)) ≤
          (2 * C * C + 5 * C + 3) * B ^ (2 * k + 1) := by
        have h1 : Nat.clog 2 L ≤ C * B ^ (2 * k + 1) :=
          le_trans (le_trans hlogL hFbound) (Nat.mul_le_mul_left _ hpow_k)
        nlinarith
      nlinarith
    · rintro ⟨C, k, hC⟩
      refine ⟨htfnp, 3 * C + 5, k, fun n => ?_⟩
      have hthm := (theorem_revres_sopl (hφ n)).2.2.1
      have hptr_le : eoplPtrComplexity (searchProblemOfCNF (φ n) (hφ n)) ≤
          C * (Nat.clog 2 (N n + 2)) ^ k + 1 :=
        le_trans hthm (Nat.add_le_add_right (hC n) 1)
      have hnonemp :
          { c : ℕ | ∃ (L : ℕ) (_ : NeZero L) (d : ℕ)
            (F : GridPtrFormulation (searchProblemOfCNF (φ n) (hφ n)) L true),
            F.HasDepth d ∧ Nat.clog 2 L + d ≤ c }.Nonempty := by
        let F0 : GridPtrFormulation (searchProblemOfCNF (φ n) (hφ n)) 1 true := {
          succ := fun _ => DecisionTree.leaf none
          pred := fun _ => DecisionTree.leaf none
          sol := fun _ => DecisionTree.queryAll
            (fun x => Classical.choose ((searchProblemOfCNF (φ n) (hφ n)).total x))
            Finset.univ.toList (fun _ => false)
          correct := fun x _ _ => by
            have h : (fun v => if v ∈ Finset.univ.toList then x v else false) = x := by
              funext v; simp
            rw [DecisionTree.eval_queryAll, h]
            exact Classical.choose_spec ((searchProblemOfCNF (φ n) (hφ n)).total x)
        }
        exact ⟨Nat.clog 2 1 + N n, 1, inferInstance, N n, F0,
          ⟨fun _ => by simp [F0, DecisionTree.depth_leaf],
           fun _ => by simp [F0, DecisionTree.depth_leaf],
           fun _ => le_trans (DecisionTree.depth_queryAll_le _ _ _) (by simp)⟩, le_rfl⟩
      rcases Nat.sInf_mem hnonemp with ⟨L, hLz, d, Fptr, hd, hLd⟩
      have := hLz
      have hLd' : Nat.clog 2 L + d ≤ C * (Nat.clog 2 (N n + 2)) ^ k + 1 := le_trans hLd hptr_le
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨m, rfl⟩
      let Fbit : Formulation (R.problem n) (eoplSeq.problem m) :=
        Fptr.toEoPLFormulation.comp
          ((eoplProblem (m + 1)).toReindexFormulation (Fintype.equivFin (GridVar (m + 1))).symm)
      have hFbit_d : Fbit.HasDepth (2 * d) := by
        have h1 : Fptr.toEoPLFormulation.HasDepth d := Fptr.toEoPLFormulation_hasDepth hd
        have h2 : ((eoplProblem (m + 1)).toReindexFormulation
            (Fintype.equivFin (GridVar (m + 1))).symm).HasDepth 1 :=
          ⟨fun _ => by simp [TotalSearchProblem.toReindexFormulation_f,
            DecisionTree.depth_node, DecisionTree.depth_leaf],
           fun _ => by simp [TotalSearchProblem.toReindexFormulation_g, DecisionTree.depth_leaf]⟩
        change (Fptr.toEoPLFormulation.comp
          ((eoplProblem (m + 1)).toReindexFormulation
            (Fintype.equivFin (GridVar (m + 1))).symm)).HasDepth (2 * d)
        simpa [Nat.one_mul, two_mul] using Formulation.comp_hasDepth h1 h2
      have hdt_le : dtComplexity eoplSeq (R.problem n) ≤ Fbit.complexity := dtComplexity_le Fbit
      have hclog_var : Nat.clog 2 (Fintype.card (Fin (eoplSeq.inputLen m))) ≤
          3 * Nat.clog 2 (m + 1) + 1 := by
        have hcard : Fintype.card (Fin (eoplSeq.inputLen m)) = Fintype.card (GridVar (m + 1)) := by
          simp [eoplSeq_inputLen]
        rw [hcard]; exact hclog_grid (m + 1)
      have hFbit_c : Fbit.complexity ≤ 3 * Nat.clog 2 (m + 1) + 2 * d + 1 := by
        simp only [Formulation.complexity_eq_add_depth]
        have hfd := Fbit.depth_le_iff.mpr hFbit_d
        omega
      set B := Nat.clog 2 (N n + 2)
      have hB1 : 1 ≤ B := Nat.clog_pos (by decide) (by omega)
      have h1 : 1 ≤ B ^ k := Nat.one_le_pow _ _ hB1
      nlinarith

end

end Papers.arxiv_2205_02168
