module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhao Wang, Tianyuan Zheng, Lior Horesh,
   "From String Detection to Orthogonal Vector Problem", arXiv:2209.11452,
   https://arxiv.org/abs/2209.11452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.NoCloning
public import Papers.arxiv_2209_11452.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Quantum One's Complement Circuit and No-Cloning Obstruction

This module formalizes Section 4.2.3 (`Extended Version`, `main.tex:377-436`, plus Figure 7
`main.tex:470-479`) and the no-cloning discussion of Section 5 (`Conclusion`, `main.tex:439-443`)
of Yunhao Wang, Tianyuan Zheng, and Lior Horesh, *From String Detection to Orthogonal Vector
Problem* (`arXiv:2209.11452`).

## Main results

* `oneCompCircuit`: the `2n`-qubit short-depth circuit (`X` on reference qubits + `H` on testing
  qubits, parallel `CZ` gates between paired reference and testing qubits, and final `H` on testing
  qubits).
* `oneCompCircuit_run_eq` & `oneCompCircuit_solves`: for every `n : ℕ` and every `v ∈ {0, 1}^n`,
  `oneCompCircuit n` deterministically outputs `|v̄⟩ ⊗ |v̄⟩` (testing measurement yields
  `onesComplement v` with probability `1`, orthogonal to `v`).
* `oneCompCircuit_hasDepth_three` & `oneCompCircuit_depth_ge_three`: exact constant parallel depth
  `3` independent of `n` (for every `n ≥ 1`, `main.tex:411`, `main.tex:442`).
* `oneComp3_stage1_eq`, `oneComp3_stage2_eq`, `oneComp3_stage3_eq`: exact step-by-step
  verification of Equations (14)–(16) (`main.tex:388-409`) for `v = (1, 0, 1)^T`.
* `oneCompCopiesCircuit`, `oneCompCopiesCircuit_run_eq`, and `oneCompCopiesCircuit_hasDepth`:
  the `k`-copy extension on `n + k * n` qubits (`main.tex:411`) deterministically producing `k`
  copies of `|v̄⟩` in depth `k + 2` (independent of `n`).
* `oneCompCircuit_eval_superposition`, `oneCompCircuit_superposition_measureProb`, and
  `oneComp3_mixed_reference_probs`: exact output and measurement probabilities for arbitrary
  superpositions on the reference register, specializing to the 50/50 `|010⟩`/`|110⟩` example of
  Figure 4 (`main.tex:413-417`).
* `ovp_no_universal_cloner` & `ovp_no_unitary_cloning_basis_and_superposition`: direct application
  of Wootters–Zurek no-cloning from `CslibFrontier.Foundations.Quantum.NoCloning` (`main.tex:442`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_11452

open Cslib.Quantum Matrix Finset
open scoped InnerProductSpace

/-! ### Wire embeddings and the core `H · CZ · H = CNOT` identity -/

/-- Reference wire `j` (index `j`) in a `2 * n`-qubit register. -/
def refWire (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  ⟨j.1, by omega⟩

/-- Testing wire `j` (index `n + j`) in a `2 * n`-qubit register. -/
def testWire (n : ℕ) (j : Fin n) : Fin (2 * n) :=
  ⟨n + j.1, by omega⟩

/-- Reference and testing wires are always distinct. -/
theorem refWire_ne_testWire (n : ℕ) (j k : Fin n) : refWire n j ≠ testWire n k := by
  intro h
  have hval := congrArg Fin.val h
  simp only [refWire, testWire] at hval
  omega

/-- Core circuit identity: conjugating `CZ(r, t)` by `H(t)` implements `CNOT(r → t)`,
mapping `ψ(y) ↦ ψ(y[t := y t ^^ y r])`. -/
theorem eval_h_cz_h_apply {m : ℕ} {r t : Fin m} (hrt : r ≠ t) (ψ : Qubits m)
    (y : Fin m → Bool) :
    ((placedHadamard t).eval ((placedCtrlZ r t hrt).eval ((placedHadamard t).eval ψ))).ofLp y =
      ψ.ofLp (Function.update y t (y t ^^ y r)) := by
  have hinv2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [eval_placedHadamard_apply, eval_placedCtrlZ_apply, eval_placedCtrlZ_apply,
    eval_placedHadamard_apply, eval_placedHadamard_apply]
  have hu00 : Function.update (Function.update y t false) t false = Function.update y t false := by
    funext i; by_cases hi : i = t <;> simp [hi]
  have hu01 : Function.update (Function.update y t false) t true = Function.update y t true := by
    funext i; by_cases hi : i = t <;> simp [hi]
  have hu10 : Function.update (Function.update y t true) t false = Function.update y t false := by
    funext i; by_cases hi : i = t <;> simp [hi]
  have hu11 : Function.update (Function.update y t true) t true = Function.update y t true := by
    funext i; by_cases hi : i = t <;> simp [hi]
  rw [hu00, hu01, hu10, hu11]
  simp only [Function.update_self, Function.update_of_ne hrt, Bool.and_false, Bool.and_true]
  cases hyr : y r <;> cases hyt : y t
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, one_mul]
    trans 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
      ψ.ofLp (Function.update y t false)
    · ring
    · rw [hinv2]; ring
  · simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    trans 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
      ψ.ofLp (Function.update y t true)
    · ring
    · rw [hinv2]; ring
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, one_mul]
    trans 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
      ψ.ofLp (Function.update y t true)
    · ring
    · rw [hinv2]; ring
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, one_mul]
    trans 2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
      ψ.ofLp (Function.update y t false)
    · ring
    · rw [hinv2]; ring

/-! ### Constant-Depth Quantum One's Complement Circuit (`main.tex:386-411`, Fig. 7) -/

/-- Layer 1 of `oneCompCircuit n`: `X` on all `n` reference qubits and `H` on all `n` testing
qubits (`main.tex:386`, `main.tex:393`). -/
noncomputable def oneCompLayer1 (n : ℕ) : Circuit (2 * n) :=
  (List.finRange n).map (fun j => placedNot (refWire n j)) ++
    (List.finRange n).map (fun j => placedHadamard (testWire n j))

/-- Layer 2 of `oneCompCircuit n`: parallel `CZ` gates pairing each reference qubit `r_j` with
its testing qubit `t_j` (`main.tex:386`, `main.tex:398`, `main.tex:411`). -/
noncomputable def oneCompLayer2 (n : ℕ) : Circuit (2 * n) :=
  (List.finRange n).map (fun j => placedCtrlZ (refWire n j) (testWire n j)
    (refWire_ne_testWire n j j))

/-- Layer 3 of `oneCompCircuit n`: `H` on all `n` testing qubits (`main.tex:386`,
`main.tex:405`). -/
noncomputable def oneCompLayer3 (n : ℕ) : Circuit (2 * n) :=
  (List.finRange n).map (fun j => placedHadamard (testWire n j))

/-- The short-depth `2 * n`-qubit Quantum One's Complement circuit (`main.tex:386-411`, Fig. 7). -/
noncomputable def oneCompCircuit (n : ℕ) : Circuit (2 * n) :=
  oneCompLayer1 n ++ oneCompLayer2 n ++ oneCompLayer3 n

private lemma eval_placedHadamard_comm {m : ℕ} {i j : Fin m} (hij : i ≠ j) (ψ : Qubits m) :
    (placedHadamard i).eval ((placedHadamard j).eval ψ) =
      (placedHadamard j).eval ((placedHadamard i).eval ψ) := by
  ext y
  rw [eval_placedHadamard_apply, eval_placedHadamard_apply, eval_placedHadamard_apply,
    eval_placedHadamard_apply, eval_placedHadamard_apply, eval_placedHadamard_apply]
  simp only [Function.update_of_ne hij, Function.update_of_ne hij.symm,
    Function.update_comm hij.symm]
  ring

private lemma eval_placedCtrlZ_comm_hadamard {m : ℕ} {r t w : Fin m} (hrt : r ≠ t)
    (hwr : w ≠ r) (hwt : w ≠ t) (ψ : Qubits m) :
    (placedCtrlZ r t hrt).eval ((placedHadamard w).eval ψ) =
      (placedHadamard w).eval ((placedCtrlZ r t hrt).eval ψ) := by
  ext y
  rw [eval_placedCtrlZ_apply, eval_placedHadamard_apply, eval_placedHadamard_apply,
    eval_placedCtrlZ_apply, eval_placedCtrlZ_apply]
  simp only [Function.update_of_ne hwr.symm, Function.update_of_ne hwt.symm]
  ring

private lemma eval_h_cz_h_list {m : ℕ} (pairs : List (Fin m × Fin m))
    (hdisj : ∀ p ∈ pairs, p.1 ≠ p.2)
    (ht_nodup : (pairs.map Prod.snd).Nodup)
    (hcross : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2)
    (ψ : Qubits m) (y : Fin m → Bool) :
    (Circuit.eval
        (pairs.map (fun p => placedHadamard p.2) ++
          pairs.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) ++
          pairs.map (fun p => placedHadamard p.2)) ψ).ofLp y =
      ψ.ofLp (fun w =>
        if h : ∃ p ∈ pairs, p.2 = w then
          y w ^^ y (Classical.choose h).1
        else y w) := by
  classical
  induction pairs generalizing ψ y with
  | nil => simp
  | cons a rest ih =>
    have ha_ne : a.1 ≠ a.2 := hdisj a List.mem_cons_self
    have hrest_disj : ∀ p ∈ rest, p.1 ≠ p.2 :=
      fun p hp => hdisj p (List.mem_cons_of_mem a hp)
    rw [List.map_cons, List.nodup_cons] at ht_nodup
    have hrest_cross : ∀ p ∈ rest, ∀ q ∈ rest, p.1 ≠ q.2 :=
      fun p hp q hq => hcross p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq)
    have ha2_not_in_rest2 : ∀ q ∈ rest, a.2 ≠ q.2 := by
      intro q hq heq
      apply ht_nodup.1
      rw [heq]
      exact List.mem_map_of_mem hq
    have hcomm_H_list : ∀ (w : Fin m) (l : List (Fin m)), w ∉ l →
        ∀ φ : Qubits m,
          (placedHadamard w).eval (Circuit.eval (l.map placedHadamard) φ) =
            Circuit.eval (l.map placedHadamard) ((placedHadamard w).eval φ) := by
      intro w l hwl φ
      induction l generalizing φ with
      | nil => simp
      | cons b bs ihb =>
        rw [List.mem_cons, not_or] at hwl
        simp only [List.map_cons, Circuit.eval_cons]
        rw [ihb hwl.2, eval_placedHadamard_comm hwl.1]
    have hcomm_CZ_Hlist : ∀ (r t : Fin m) (hrt : r ≠ t) (l : List (Fin m)),
        r ∉ l → t ∉ l →
        ∀ φ : Qubits m,
          (placedCtrlZ r t hrt).eval (Circuit.eval (l.map placedHadamard) φ) =
            Circuit.eval (l.map placedHadamard) ((placedCtrlZ r t hrt).eval φ) := by
      intro r t hrt l hrl htl φ
      induction l generalizing φ with
      | nil => simp
      | cons b bs ihb =>
        rw [List.mem_cons, not_or] at hrl htl
        simp only [List.map_cons, Circuit.eval_cons]
        rw [ihb hrl.2 htl.2, eval_placedCtrlZ_comm_hadamard hrt (Ne.symm hrl.1) (Ne.symm htl.1)]
    have hrest_cz_map :
        List.map
            ((fun p : {x // x ∈ a :: rest} => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) ∘
              fun x : {x // x ∈ rest} => ⟨x.1, List.mem_cons_of_mem a x.2⟩)
            rest.attach =
          rest.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hrest_disj p.1 p.2)) :=
      List.map_congr_left fun _ _ => rfl
    have ha1_not_rest2 : a.1 ∉ rest.map Prod.snd := by
      intro hm
      rcases List.mem_map.mp hm with ⟨q, hq, hqeq⟩
      exact hcross a List.mem_cons_self q (List.mem_cons_of_mem a hq) hqeq.symm
    have hpull :
        Circuit.eval
            ((a :: rest).map (fun p => placedHadamard p.2) ++
              (a :: rest).attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) ++
              (a :: rest).map (fun p => placedHadamard p.2)) ψ =
        Circuit.eval
            (rest.map (fun p => placedHadamard p.2) ++
              rest.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hrest_disj p.1 p.2)) ++
              rest.map (fun p => placedHadamard p.2))
            ((placedHadamard a.2).eval ((placedCtrlZ a.1 a.2 ha_ne).eval
              ((placedHadamard a.2).eval ψ))) := by
      simp only [List.map_cons, List.attach_cons, List.map_map, hrest_cz_map,
        Circuit.eval_append, Circuit.eval_cons]
      have hM :
          (placedCtrlZ a.1 a.2 ha_ne).eval
              (Circuit.eval (rest.map fun p => placedHadamard p.2)
                ((placedHadamard a.2).eval ψ)) =
            Circuit.eval (rest.map fun p => placedHadamard p.2)
              ((placedCtrlZ a.1 a.2 ha_ne).eval ((placedHadamard a.2).eval ψ)) := by
        have hm : rest.map (fun p => placedHadamard p.2) =
            (rest.map Prod.snd).map placedHadamard := by rw [List.map_map]; rfl
        rw [hm, hcomm_CZ_Hlist a.1 a.2 ha_ne (rest.map Prod.snd) ha1_not_rest2 ht_nodup.1]
      have hR :
          (placedHadamard a.2).eval
              (Circuit.eval
                (rest.attach.map fun p => placedCtrlZ p.1.1 p.1.2 (hrest_disj p.1 p.2))
                (Circuit.eval (rest.map (fun p => placedHadamard p.2))
                  ((placedCtrlZ a.1 a.2 ha_ne).eval ((placedHadamard a.2).eval ψ)))) =
            Circuit.eval
              (rest.attach.map fun p => placedCtrlZ p.1.1 p.1.2 (hrest_disj p.1 p.2))
              (Circuit.eval (rest.map (fun p => placedHadamard p.2))
                ((placedHadamard a.2).eval
                  ((placedCtrlZ a.1 a.2 ha_ne).eval ((placedHadamard a.2).eval ψ)))) := by
        have hcomm_H_CZrest :
            ∀ (qs : List (Fin m × Fin m)) (hqs : ∀ q ∈ qs, q.1 ≠ q.2),
              (∀ q ∈ qs, a.2 ≠ q.1 ∧ a.2 ≠ q.2) →
              ∀ φ : Qubits m,
                (placedHadamard a.2).eval
                    (Circuit.eval
                      (qs.attach.map fun q => placedCtrlZ q.1.1 q.1.2 (hqs q.1 q.2)) φ) =
                  Circuit.eval (qs.attach.map fun q => placedCtrlZ q.1.1 q.1.2 (hqs q.1 q.2))
                    ((placedHadamard a.2).eval φ) := by
          intro qs hqs hqa φ
          induction qs generalizing φ with
          | nil => simp
          | cons q qs' ihq =>
            simp only [List.attach_cons, List.map_cons, List.map_map, Circuit.eval_cons]
            have hqs' : ∀ x ∈ qs', x.1 ≠ x.2 := fun x hx => hqs x (List.mem_cons_of_mem q hx)
            have hmap' :
                List.map
                    ((fun x : {x // x ∈ q :: qs'} => placedCtrlZ x.1.1 x.1.2 (hqs x.1 x.2)) ∘
                      fun x : {x // x ∈ qs'} => ⟨x.1, List.mem_cons_of_mem q x.2⟩)
                    qs'.attach =
                  qs'.attach.map (fun x => placedCtrlZ x.1.1 x.1.2 (hqs' x.1 x.2)) :=
              List.map_congr_left fun _ _ => rfl
            rw [hmap', ihq hqs' (fun x hx => hqa x (List.mem_cons_of_mem q hx)),
              ← eval_placedCtrlZ_comm_hadamard (hqs q List.mem_cons_self)
                (hqa q List.mem_cons_self).1 (hqa q List.mem_cons_self).2]
        rw [hcomm_H_CZrest rest hrest_disj (fun q hq =>
          ⟨Ne.symm (hcross q (List.mem_cons_of_mem a hq) a List.mem_cons_self),
            ha2_not_in_rest2 q hq⟩)]
        congr 1
        have hm : rest.map (fun p => placedHadamard p.2) =
            (rest.map Prod.snd).map placedHadamard := by rw [List.map_map]; rfl
        rw [hm, hcomm_H_list a.2 (rest.map Prod.snd) ht_nodup.1]
      rw [hM, hR]
    rw [hpull, ih hrest_disj ht_nodup.2 hrest_cross, eval_h_cz_h_apply]
    apply congrArg ψ.ofLp
    funext w
    by_cases hwa : w = a.2
    · subst hwa
      have hnot_rest : ¬∃ p ∈ rest, p.2 = a.2 := by
        rintro ⟨p, hp, hpeq⟩
        exact ha2_not_in_rest2 p hp hpeq.symm
      have hex : ∃ p ∈ a :: rest, p.2 = a.2 := ⟨a, List.mem_cons_self, rfl⟩
      have hch_mem := Classical.choose_spec hex
      have hch_eq : Classical.choose hex = a := by
        rcases List.mem_cons.mp hch_mem.1 with h | h
        · exact h
        · exact absurd ⟨Classical.choose hex, h, hch_mem.2⟩ hnot_rest
      have ha1_not_rest : ¬∃ p ∈ rest, p.2 = a.1 := by
        rintro ⟨p, hp, hpeq⟩
        exact hcross a List.mem_cons_self p (List.mem_cons_of_mem a hp) hpeq.symm
      simp only [Function.update_self, hnot_rest, ha1_not_rest, hex, hch_eq, ↓reduceDIte]
    · rw [Function.update_of_ne hwa]
      by_cases hrest_w : ∃ p ∈ rest, p.2 = w
      · have hex : ∃ p ∈ a :: rest, p.2 = w := by
          rcases hrest_w with ⟨p, hp, hpeq⟩
          exact ⟨p, List.mem_cons_of_mem a hp, hpeq⟩
        have hch1 := Classical.choose_spec hrest_w
        have hch2 := Classical.choose_spec hex
        have hch2_rest : Classical.choose hex ∈ rest := by
          rcases List.mem_cons.mp hch2.1 with h | h
          · rw [h] at hch2
            exact absurd hch2.2.symm hwa
          · exact h
        have hfst_eq : (Classical.choose hrest_w).1 = (Classical.choose hex).1 := by
          have : Classical.choose hrest_w = Classical.choose hex := by
            by_contra hne
            have hnd : ∀ (l : List (Fin m × Fin m)), (l.map Prod.snd).Nodup →
                ∀ p ∈ l, ∀ q ∈ l, p.2 = q.2 → p = q := by
              intro l hl
              induction l with
              | nil => intro p hp; exact absurd hp (List.not_mem_nil)
              | cons x xs ihx =>
                rw [List.map_cons, List.nodup_cons] at hl
                intro p hp q hq hpq
                rcases List.mem_cons.mp hp with rfl | hp' <;>
                  rcases List.mem_cons.mp hq with rfl | hq'
                · rfl
                · exact absurd (hpq ▸ List.mem_map_of_mem hq') hl.1
                · exact absurd (hpq.symm ▸ List.mem_map_of_mem hp') hl.1
                · exact ihx hl.2 p hp' q hq' hpq
            exact hne (hnd rest ht_nodup.2 _ hch1.1 _ hch2_rest (hch1.2.trans hch2.2.symm))
          rw [this]
        simp only [hrest_w, hex, ↓reduceDIte, hfst_eq]
      · have hnot_ex : ¬∃ p ∈ a :: rest, p.2 = w := by
          rintro ⟨p, hp, hpeq⟩
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hwa hpeq.symm
          · exact hrest_w ⟨p, hp', hpeq⟩
        simp only [hrest_w, hnot_ex, ↓reduceDIte]

private lemma eval_notRefList {n : ℕ} (l : List (Fin n)) (hl : l.Nodup) (ψ : Qubits (2 * n))
    (y : Fin (2 * n) → Bool) :
    (Circuit.eval (l.map fun j => placedNot (refWire n j)) ψ).ofLp y =
      ψ.ofLp (fun w => if h : w.1 < n then if (⟨w.1, h⟩ : Fin n) ∈ l then !y w else y w
        else y w) := by
  induction l generalizing ψ y with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.eval_cons, ih hl.2, eval_placedNot_apply]
    apply congrArg ψ.ofLp
    funext w
    by_cases hwa : w = refWire n a
    · subst hwa
      simp [refWire, a.2, hl.1]
    · rw [Function.update_of_ne hwa]
      by_cases hlt : w.1 < n
      · have hne : (⟨w.1, hlt⟩ : Fin n) ≠ a := by
          intro h
          apply hwa
          apply Fin.ext
          simpa [refWire] using congrArg Fin.val h
        simp [hlt, hne]
      · simp [hlt]

/-- **Main Theorem for Section 4.2.3 (`main.tex:386-411`)**:
for every `n : ℕ` and every `n`-bit binary vector `v ∈ {0, 1}^n`, running `oneCompCircuit n` on
`|v⟩ ⊗ |0^n⟩` deterministically produces `|v̄⟩ ⊗ |v̄⟩` (where `v̄ = onesComplement v`). -/
theorem oneCompCircuit_run_eq (n : ℕ) (v : Fin n → Bool) :
    (oneCompCircuit n).run (refTestConcat v (fun _ => false)) =
      ket (refTestConcat (onesComplement v) (onesComplement v)) := by
  let pairs : List (Fin (2 * n) × Fin (2 * n)) :=
    (List.finRange n).map fun j => (refWire n j, testWire n j)
  have hdisj : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    exact refWire_ne_testWire n j j
  have ht_nodup : (pairs.map Prod.snd).Nodup := by
    rw [List.map_map]
    refine (List.nodup_finRange n).map ?_
    intro i j hij
    apply Fin.ext
    have hval := congrArg Fin.val hij
    simp only [Function.comp_apply, testWire] at hval
    omega
  have hcross : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2 := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
    exact refWire_ne_testWire n j k
  have hH_map :
      pairs.map (fun p => placedHadamard p.2) =
        (List.finRange n).map (fun j => placedHadamard (testWire n j)) := by
    rw [List.map_map]; rfl
  have hCZ_map :
      pairs.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) =
        oneCompLayer2 n := by
    dsimp only [oneCompLayer2, pairs]
    refine List.ext_getElem (by simp) ?_
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_attach, List.getElem_finRange]
  have hcirc :
      oneCompCircuit n =
        ((List.finRange n).map fun j => placedNot (refWire n j)) ++
          (pairs.map (fun p => placedHadamard p.2) ++
            pairs.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) ++
            pairs.map (fun p => placedHadamard p.2)) := by
    simp only [oneCompCircuit, oneCompLayer1, oneCompLayer3, hH_map, hCZ_map, List.append_assoc]
  ext y
  rw [Circuit.run, hcirc, Circuit.eval_append, eval_h_cz_h_list pairs hdisj ht_nodup hcross,
    eval_notRefList _ (List.nodup_finRange n), ket_apply, ket_apply]
  classical
  have hiff :
      (fun w : Fin (2 * n) =>
          if h : w.1 < n then
            if (⟨w.1, h⟩ : Fin n) ∈ List.finRange n then
              !(if h' : ∃ p ∈ pairs, p.2 = w then y w ^^ y (Classical.choose h').1 else y w)
            else if h' : ∃ p ∈ pairs, p.2 = w then y w ^^ y (Classical.choose h').1 else y w
          else
            if h' : ∃ p ∈ pairs, p.2 = w then y w ^^ y (Classical.choose h').1 else y w) =
        refTestConcat v (fun _ => false) ↔
      y = refTestConcat (onesComplement v) (onesComplement v) := by
    constructor
    · intro h
      funext w
      have hw := congrFun h w
      by_cases hlt : w.1 < n
      · have hnot : ¬∃ p ∈ pairs, p.2 = w := by
          rintro ⟨p, hp, hpeq⟩
          rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
          have hval := congrArg Fin.val hpeq
          simp only [testWire] at hval
          omega
        simp only [hlt, List.mem_finRange, ↓reduceDIte, ↓reduceIte, hnot] at hw
        rw [refTestConcat_apply_lt v _ w hlt] at hw
        rw [refTestConcat_apply_lt _ _ w hlt, onesComplement_apply]
        have := congrArg Bool.not hw
        simpa using this
      · have hex : ∃ p ∈ pairs, p.2 = w := by
          refine ⟨(refWire n ⟨w.1 - n, by omega⟩, testWire n ⟨w.1 - n, by omega⟩), ?_, ?_⟩
          · exact List.mem_map_of_mem (List.mem_finRange _)
          · apply Fin.ext; simp only [testWire]; omega
        have hch := Classical.choose_spec hex
        rcases List.mem_map.mp hch.1 with ⟨j, _, hj⟩
        have hj_val : j.1 = w.1 - n := by
          have hval := congrArg Fin.val hch.2
          rw [← hj] at hval
          simp only [testWire] at hval
          omega
        have hch_fst : (Classical.choose hex).1 = refWire n ⟨w.1 - n, by omega⟩ := by
          rw [← hj]
          apply Fin.ext
          simp [refWire, hj_val]
        simp only [hlt, ↓reduceDIte, hex, hch_fst] at hw
        rw [refTestConcat_apply_ge v _ w hlt] at hw
        have href_eq : y (refWire n ⟨w.1 - n, by omega⟩) = !v ⟨w.1 - n, by omega⟩ := by
          have hr := congrFun h (refWire n ⟨w.1 - n, by omega⟩)
          have hr_lt : (refWire n ⟨w.1 - n, by omega⟩).1 < n := by simp [refWire]; omega
          have hr_not : ¬∃ p ∈ pairs, p.2 = refWire n ⟨w.1 - n, by omega⟩ := by
            rintro ⟨p, hp, hpeq⟩
            rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
            exact refWire_ne_testWire n ⟨w.1 - n, by omega⟩ k hpeq.symm
          simp only [hr_lt, List.mem_finRange, ↓reduceDIte, ↓reduceIte, hr_not] at hr
          rw [refTestConcat_apply_lt v _ _ hr_lt] at hr
          have := congrArg Bool.not hr
          simpa [refWire] using this
        rw [href_eq] at hw
        rw [refTestConcat_apply_ge _ _ w hlt, onesComplement_apply]
        cases hyw : y w <;> cases hvw : v ⟨w.1 - n, by omega⟩ <;> simp_all
    · rintro rfl
      funext w
      by_cases hlt : w.1 < n
      · have hnot : ¬∃ p ∈ pairs, p.2 = w := by
          rintro ⟨p, hp, hpeq⟩
          rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
          have hval := congrArg Fin.val hpeq
          simp only [testWire] at hval
          omega
        simp only [hlt, List.mem_finRange, ↓reduceDIte, ↓reduceIte, hnot]
        rw [refTestConcat_apply_lt _ _ w hlt, refTestConcat_apply_lt _ _ w hlt,
          onesComplement_apply, Bool.not_not]
      · have hex : ∃ p ∈ pairs, p.2 = w := by
          refine ⟨(refWire n ⟨w.1 - n, by omega⟩, testWire n ⟨w.1 - n, by omega⟩), ?_, ?_⟩
          · exact List.mem_map_of_mem (List.mem_finRange _)
          · apply Fin.ext; simp only [testWire]; omega
        have hch := Classical.choose_spec hex
        rcases List.mem_map.mp hch.1 with ⟨j, _, hj⟩
        have hj_val : j.1 = w.1 - n := by
          have hval := congrArg Fin.val hch.2
          rw [← hj] at hval
          simp only [testWire] at hval
          omega
        have hch_fst : (Classical.choose hex).1 = refWire n ⟨w.1 - n, by omega⟩ := by
          rw [← hj]
          apply Fin.ext
          simp [refWire, hj_val]
        simp only [hlt, ↓reduceDIte, hex, hch_fst]
        have hr_lt : (refWire n ⟨w.1 - n, by omega⟩).1 < n := by simp [refWire]; omega
        rw [refTestConcat_apply_ge _ _ w hlt, refTestConcat_apply_lt _ _ _ hr_lt,
          refTestConcat_apply_ge _ _ w hlt, onesComplement_apply, onesComplement_apply]
        have heq_idx : (⟨(refWire n ⟨w.1 - n, by omega⟩).1, hr_lt⟩ : Fin n) =
            ⟨w.1 - n, by omega⟩ := by
          apply Fin.ext; rfl
        rw [heq_idx]
        cases v ⟨w.1 - n, by omega⟩ <;> rfl
  by_cases hy : y = refTestConcat (onesComplement v) (onesComplement v)
  · simp only [eq_true hy, eq_true (hiff.mpr hy), ↓reduceIte]
  · simp only [eq_false hy, eq_false (mt hiff.mp hy), ↓reduceIte]

/-- `oneCompCircuit n` solves the Quantum One's Complement problem (Definition 5, `def:one_comp`,
`main.tex:380-382`) with probability `1` for every `n : ℕ`. -/
theorem oneCompCircuit_solves (n : ℕ) : SolvesQuantumOnesComplement n (oneCompCircuit n) := by
  rw [solvesQuantumOnesComplement_iff]
  intro v
  rw [oneCompCircuit_run_eq, measureProb_ket]
  simp [testingBits_refTestConcat]

/-- Constant parallel circuit depth (`main.tex:411`, `main.tex:442`): `oneCompCircuit n` has
parallel depth `3` for every `n : ℕ`, independent of the vector dimension `n`. -/
theorem oneCompCircuit_hasDepth_three (n : ℕ) : HasDepth (oneCompCircuit n) 3 := by
  rw [hasDepth_iff]
  refine ⟨[oneCompLayer1 n, oneCompLayer2 n, oneCompLayer3 n], rfl, ?_, ?_⟩
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    · rw [isParallelLayer_iff, oneCompLayer1, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine (List.nodup_finRange n).imp ?_
        intro i j hij
        rw [gateWires_placedNot, gateWires_placedNot, Finset.disjoint_singleton]
        intro h
        exact hij (Fin.ext (by simpa [refWire] using congrArg Fin.val h))
      · rw [List.pairwise_map]
        refine (List.nodup_finRange n).imp ?_
        intro i j hij
        rw [gateWires_placedHadamard, gateWires_placedHadamard, Finset.disjoint_singleton]
        intro h
        have hval := congrArg Fin.val h
        simp only [testWire] at hval
        exact hij (Fin.ext (by omega))
      · intro g1 hg1 g2 hg2
        rcases List.mem_map.mp hg1 with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hg2 with ⟨j, _, rfl⟩
        rw [gateWires_placedNot, gateWires_placedHadamard, Finset.disjoint_singleton]
        exact refWire_ne_testWire n i j
    · rw [isParallelLayer_iff, oneCompLayer2, List.pairwise_map]
      refine (List.nodup_finRange n).imp ?_
      intro i j hij
      rw [gateWires_placedCtrlZ, gateWires_placedCtrlZ, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact hij (Fin.ext (by simpa [refWire] using congrArg Fin.val h))
      · exact refWire_ne_testWire n i j h
      · exact refWire_ne_testWire n j i h.symm
      · have hval := congrArg Fin.val h
        simp only [testWire] at hval
        exact hij (Fin.ext (by omega))
    · rw [isParallelLayer_iff, oneCompLayer3, List.pairwise_map]
      refine (List.nodup_finRange n).imp ?_
      intro i j hij
      rw [gateWires_placedHadamard, gateWires_placedHadamard, Finset.disjoint_singleton]
      intro h
      have hval := congrArg Fin.val h
      simp only [testWire] at hval
      exact hij (Fin.ext (by omega))
  · simp [oneCompCircuit, List.append_assoc]

/-- Exact depth optimality: for every `n ≥ 1`, `oneCompCircuit n` touches each testing wire
3 times (`H`, `CZ`, `H`), so no valid layered decomposition can have depth `< 3`. -/
theorem oneCompCircuit_depth_ge_three {n : ℕ} (hn : 0 < n) {d : ℕ}
    (hd : HasDepth (oneCompCircuit n) d) : 3 ≤ d := by
  let w : Fin (2 * n) := testWire n ⟨0, hn⟩
  have hlb := wire_gate_count_le_depth hd w
  have h1 : 1 ≤ ((oneCompLayer1 n).filter fun g => decide (w ∈ gateWires g)).length := by
    refine List.length_pos_of_mem (a := placedHadamard w) ?_
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange ⟨0, hn⟩))
    · simp [gateWires_placedHadamard]
  have h2 : 1 ≤ ((oneCompLayer2 n).filter fun g => decide (w ∈ gateWires g)).length := by
    refine List.length_pos_of_mem
      (a := placedCtrlZ (refWire n ⟨0, hn⟩) w (refWire_ne_testWire n ⟨0, hn⟩ ⟨0, hn⟩)) ?_
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · exact List.mem_map_of_mem (List.mem_finRange ⟨0, hn⟩)
    · simp [gateWires_placedCtrlZ]
  have h3 : 1 ≤ ((oneCompLayer3 n).filter fun g => decide (w ∈ gateWires g)).length := by
    refine List.length_pos_of_mem (a := placedHadamard w) ?_
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · exact List.mem_map_of_mem (List.mem_finRange ⟨0, hn⟩)
    · simp [gateWires_placedHadamard]
  simp only [oneCompCircuit, List.filter_append, List.length_append] at hlb
  omega

/-! ### 3-qubit Step-by-Step Analysis for `v = (1, 0, 1)^T` (Eqs. (14)–(16), `main.tex:388-409`) -/

/-- The 3-bit reference vector `101` analyzed in `main.tex:388-409`. -/
def vec101 : Fin 3 → Bool := ![true, false, true]

/-- The 3-bit one's complement `010` of `101`. -/
def vec010 : Fin 3 → Bool := ![false, true, false]

private lemma eval_hadamardTestList {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (ψ : Qubits (2 * n)) (y : Fin (2 * n) → Bool) :
    (Circuit.eval (l.map fun j => placedHadamard (testWire n j)) ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ l.length *
        ∑ x ∈ Finset.univ.filter
          (fun x : Fin (2 * n) → Bool => ∀ w, (∀ j ∈ l, testWire n j ≠ w) → x w = y w),
          (-1 : ℂ) ^ ((l.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card) *
            ψ.ofLp x := by
  induction l generalizing ψ y with
  | nil =>
    have hfilt : (Finset.univ.filter fun x : Fin (2 * n) → Bool => ∀ w, x w = y w) = {y} := by
      ext x
      simp [funext_iff]
    simp [hfilt]
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.eval_cons, ih hl.2]
    set S : Finset (Fin (2 * n) → Bool) :=
      Finset.univ.filter fun x => ∀ w, (∀ j ∈ t, testWire n j ≠ w) → x w = y w
    set T : Finset (Fin (2 * n) → Bool) :=
      Finset.univ.filter fun x => ∀ w, (∀ j ∈ a :: t, testWire n j ≠ w) → x w = y w
    have hta_ne : ∀ j ∈ t, testWire n j ≠ testWire n a := by
      intro j hj hEq
      have : j = a := Fin.ext (by have := congrArg Fin.val hEq; simp only [testWire] at this; omega)
      exact hl.1 (this ▸ hj)
    have hT0 :
        Finset.image (fun x => Function.update x (testWire n a) false) S =
          T.filter (fun x => x (testWire n a) = false) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, T,
        List.mem_cons]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun w hw => ?_, by simp⟩
        rw [Function.update_of_ne (Ne.symm (hw a (Or.inl rfl)))]
        exact hx w (fun j hj => hw j (Or.inr hj))
      · rintro ⟨hz, hza⟩
        refine ⟨Function.update z (testWire n a) (y (testWire n a)), fun w hw => ?_, ?_⟩
        · by_cases hwa : w = testWire n a
          · subst hwa; simp
          · rw [Function.update_of_ne hwa]
            refine hz w (fun j hj => ?_)
            rcases hj with rfl | hj'
            · exact Ne.symm hwa
            · exact hw j hj'
        · funext w
          by_cases hwa : w = testWire n a
          · subst hwa; simp [hza]
          · simp [Function.update_of_ne hwa]
    have hT1 :
        Finset.image (fun x => Function.update x (testWire n a) true) S =
          T.filter (fun x => x (testWire n a) = true) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, T,
        List.mem_cons]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun w hw => ?_, by simp⟩
        rw [Function.update_of_ne (Ne.symm (hw a (Or.inl rfl)))]
        exact hx w (fun j hj => hw j (Or.inr hj))
      · rintro ⟨hz, hza⟩
        refine ⟨Function.update z (testWire n a) (y (testWire n a)), fun w hw => ?_, ?_⟩
        · by_cases hwa : w = testWire n a
          · subst hwa; simp
          · rw [Function.update_of_ne hwa]
            refine hz w (fun j hj => ?_)
            rcases hj with rfl | hj'
            · exact Ne.symm hwa
            · exact hw j hj'
        · funext w
          by_cases hwa : w = testWire n a
          · subst hwa; simp [hza]
          · simp [Function.update_of_ne hwa]
    have hinj : ∀ b : Bool,
        Set.InjOn (fun x : Fin (2 * n) → Bool => Function.update x (testWire n a) b) ↑S := by
      intro b x1 hx1 x2 hx2 hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hx1 hx2
      funext w
      by_cases hwa : w = testWire n a
      · subst hwa
        rw [hx1 _ hta_ne, hx2 _ hta_ne]
      · have := congrFun hEq w
        simpa [Function.update_of_ne hwa] using this
    have hcard_upd : ∀ (x : Fin (2 * n) → Bool) (b : Bool),
        ((a :: t).toFinset.filter fun j =>
            y (testWire n j) && Function.update x (testWire n a) b (testWire n j)).card =
          (if y (testWire n a) && b then 1 else 0) +
            (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card := by
      intro x b
      have hmem : a ∉ t.toFinset := by simpa using hl.1
      have hfilter_t :
          (t.toFinset.filter fun j =>
              y (testWire n j) && Function.update x (testWire n a) b (testWire n j)) =
            (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)) := by
        refine Finset.filter_congr ?_
        intro j hj
        have hj' : j ∈ t := List.mem_toFinset.mp hj
        simp [Function.update_of_ne (hta_ne j hj')]
      rw [List.toFinset_cons, Finset.filter_insert]
      by_cases hab : y (testWire n a) && b
      · have hab' :
            (y (testWire n a) && Function.update x (testWire n a) b (testWire n a)) = true := by
          simpa using hab
        simp only [hab', hab, ↓reduceIte, hfilter_t,
          Finset.card_insert_of_notMem (fun h => hmem (Finset.mem_of_mem_filter a h))]
        omega
      · have hab' :
            (y (testWire n a) && Function.update x (testWire n a) b (testWire n a)) ≠ true := by
          simpa using hab
        simp only [eq_false hab', eq_false hab, ↓reduceIte, hfilter_t, zero_add]
    have hsplit :
        ∑ x ∈ S, (-1 : ℂ) ^ (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card *
            ((placedHadamard (testWire n a)).eval ψ).ofLp x =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((∑ x ∈ S, (-1 : ℂ) ^
              (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card *
              ψ.ofLp (Function.update x (testWire n a) false)) +
           (∑ x ∈ S, (-1 : ℂ) ^
              (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card *
              (if y (testWire n a) then (-1 : ℂ) else 1) *
              ψ.ofLp (Function.update x (testWire n a) true))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x hx
      have hxa : x (testWire n a) = y (testWire n a) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx
        exact hx _ hta_ne
      rw [eval_placedHadamard_apply, hxa]
      ring
    have hsum0 :
        ∑ x ∈ S, (-1 : ℂ) ^
            (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card *
            ψ.ofLp (Function.update x (testWire n a) false) =
        ∑ z ∈ T.filter (fun z => z (testWire n a) = false),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun j => y (testWire n j) && z (testWire n j)).card *
            ψ.ofLp z := by
      rw [← hT0, Finset.sum_image (hinj false)]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hcard_upd x false]
      simp
    have hsum1 :
        ∑ x ∈ S, (-1 : ℂ) ^
            (t.toFinset.filter fun j => y (testWire n j) && x (testWire n j)).card *
            (if y (testWire n a) then (-1 : ℂ) else 1) *
            ψ.ofLp (Function.update x (testWire n a) true) =
        ∑ z ∈ T.filter (fun z => z (testWire n a) = true),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun j => y (testWire n j) && z (testWire n j)).card *
            ψ.ofLp z := by
      rw [← hT1, Finset.sum_image (hinj true)]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hcard_upd x true]
      cases hya : y (testWire n a) <;> simp [pow_add]
    have hpart :
        (∑ z ∈ T.filter (fun z => z (testWire n a) = false),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun j => y (testWire n j) && z (testWire n j)).card *
            ψ.ofLp z) +
        (∑ z ∈ T.filter (fun z => z (testWire n a) = true),
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun j => y (testWire n j) && z (testWire n j)).card *
            ψ.ofLp z) =
        ∑ z ∈ T,
          (-1 : ℂ) ^ ((a :: t).toFinset.filter fun j => y (testWire n j) && z (testWire n j)).card *
            ψ.ofLp z := by
      rw [← Finset.sum_union]
      · congr 1
        ext z
        simp only [Finset.mem_union, Finset.mem_filter]
        cases hz : z (testWire n a) <;> simp
      · rw [Finset.disjoint_filter]
        intro z _ h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
    rw [hsplit, hsum0, hsum1, hpart, List.length_cons, pow_succ]
    ring

/-- Exact state after Layer 1 of `oneCompCircuit n` on `|v⟩ ⊗ |0^n⟩` (generalizing Eq. (14),
`main.tex:393-396`): reference qubits are in `|v̄⟩` and testing qubits are in uniform
superposition. -/
theorem oneCompLayer1_eval_ket (n : ℕ) (v : Fin n → Bool) (y : Fin (2 * n) → Bool) :
    ((oneCompLayer1 n).eval (ket (refTestConcat v (fun _ => false)))).ofLp y =
      if referenceBits y = onesComplement v then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n else 0 := by
  rw [oneCompLayer1, Circuit.eval_append, eval_hadamardTestList _ (List.nodup_finRange n)]
  have hlen : (List.finRange n).length = n := List.length_finRange
  rw [hlen]
  have hnot_ket :
      Circuit.eval ((List.finRange n).map fun j => placedNot (refWire n j))
          (ket (refTestConcat v (fun _ => false))) =
        ket (refTestConcat (onesComplement v) (fun _ => false)) := by
    ext x
    rw [eval_notRefList _ (List.nodup_finRange n), ket_apply, ket_apply]
    have hiff :
        (fun w : Fin (2 * n) =>
            if h : w.1 < n then if (⟨w.1, h⟩ : Fin n) ∈ List.finRange n then !x w else x w
            else x w) =
          refTestConcat v (fun _ => false) ↔
        x = refTestConcat (onesComplement v) (fun _ => false) := by
      constructor
      · intro h
        funext w
        have hw := congrFun h w
        by_cases hlt : w.1 < n
        · simp only [hlt, List.mem_finRange, ↓reduceDIte, ↓reduceIte] at hw
          rw [refTestConcat_apply_lt v _ w hlt] at hw
          rw [refTestConcat_apply_lt _ _ w hlt, onesComplement_apply]
          have := congrArg Bool.not hw
          simpa using this
        · simp only [hlt, ↓reduceDIte] at hw
          rw [refTestConcat_apply_ge v _ w hlt] at hw
          rw [refTestConcat_apply_ge _ _ w hlt]
          exact hw
      · rintro rfl
        funext w
        by_cases hlt : w.1 < n
        · simp only [hlt, List.mem_finRange, ↓reduceDIte, ↓reduceIte]
          rw [refTestConcat_apply_lt _ _ w hlt, refTestConcat_apply_lt _ _ w hlt,
            onesComplement_apply, Bool.not_not]
        · simp only [hlt, ↓reduceDIte]
          rw [refTestConcat_apply_ge _ _ w hlt, refTestConcat_apply_ge _ _ w hlt]
    by_cases hx : x = refTestConcat (onesComplement v) (fun _ => false)
    · simp only [eq_true hx, eq_true (hiff.mpr hx), ↓reduceIte]
    · simp only [eq_false hx, eq_false (mt hiff.mp hx), ↓reduceIte]
  rw [hnot_ket]
  set tgt := refTestConcat (onesComplement v) (fun _ => false)
  have hmem_iff :
      tgt ∈ Finset.univ.filter
          (fun x : Fin (2 * n) → Bool => ∀ w, (∀ j ∈ List.finRange n, testWire n j ≠ w) →
            x w = y w) ↔
        referenceBits y = onesComplement v := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_finRange, true_implies]
    constructor
    · intro h
      funext j
      have hj := h (refWire n j) (fun k => (refWire_ne_testWire n j k).symm)
      rw [referenceBits_apply]
      have hlt : (refWire n j).1 < n := j.2
      have h1 : tgt (refWire n j) = onesComplement v j := by
        simpa [tgt, refWire] using refTestConcat_apply_lt (onesComplement v) _ (refWire n j) hlt
      exact hj.symm.trans h1
    · intro h w hw
      have hlt : w.1 < n := by
        by_contra hge
        have hlt' : w.1 - n < n := by omega
        exact hw ⟨w.1 - n, hlt'⟩ (Fin.ext (by simp only [testWire]; omega))
      have hj := congrFun h ⟨w.1, hlt⟩
      rw [referenceBits_apply] at hj
      dsimp only [tgt]
      rw [refTestConcat_apply_lt _ _ w hlt]
      exact hj.symm
  have hsum :
      ∑ x ∈ Finset.univ.filter
          (fun x : Fin (2 * n) → Bool => ∀ w, (∀ j ∈ List.finRange n, testWire n j ≠ w) →
            x w = y w),
        (-1 : ℂ) ^ ((List.finRange n).toFinset.filter fun j =>
            y (testWire n j) && x (testWire n j)).card * (ket tgt).ofLp x =
      if referenceBits y = onesComplement v then 1 else 0 := by
    have hket_zero : ∀ j : Fin n, tgt (testWire n j) = false := by
      intro j
      have hge : ¬(testWire n j).1 < n := by simp [testWire]
      dsimp only [tgt]
      rw [refTestConcat_apply_ge _ _ _ hge]
    have hcard0 :
        ((List.finRange n).toFinset.filter fun j => y (testWire n j) && tgt (testWire n j)).card =
          0 := by
      simp [hket_zero]
    rw [Finset.sum_congr rfl (fun x _ => by rw [ket_apply])]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    by_cases hy : referenceBits y = onesComplement v
    · simp only [eq_true hy, eq_true (hmem_iff.mpr hy), ↓reduceIte, hcard0, pow_zero]
    · simp only [eq_false hy, eq_false (mt hmem_iff.mp hy), ↓reduceIte]
  rw [hsum]
  by_cases hy : referenceBits y = onesComplement v <;> simp [hy]

/-- Verification of Equation (14) (`main.tex:393-396`): for `v = (1, 0, 1)^T`, after Layer 1
the reference qubits are in `|010⟩` and the testing qubits are in uniform superposition
`(1/(2√2)) ∑_{x ∈ {0,1}^3} |x⟩`. -/
theorem oneComp3_stage1_eq (y : Fin 6 → Bool) :
    ((oneCompLayer1 3).eval (ket (refTestConcat vec101 (fun _ => false)))).ofLp y =
      if referenceBits y = vec010 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 else 0 := by
  have hcomp : onesComplement vec101 = vec010 := by
    funext i; rw [onesComplement_apply]; fin_cases i <;> rfl
  simpa [hcomp] using oneCompLayer1_eval_ket 3 vec101 y

private lemma eval_czList_apply {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (ψ : Qubits (2 * n)) (y : Fin (2 * n) → Bool) :
    (Circuit.eval (l.map fun j => placedCtrlZ (refWire n j) (testWire n j)
        (refWire_ne_testWire n j j)) ψ).ofLp y =
      (-1 : ℂ) ^ ((l.toFinset.filter fun j => y (refWire n j) && y (testWire n j)).card) *
        ψ.ofLp y := by
  induction l generalizing ψ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, Circuit.eval_cons, ih hl.2, eval_placedCtrlZ_apply]
    have hmem : a ∉ t.toFinset := by simpa using hl.1
    rw [List.toFinset_cons, Finset.filter_insert]
    by_cases ha : (y (refWire n a) && y (testWire n a)) = true
    · simp only [ha, ↓reduceIte,
        Finset.card_insert_of_notMem (fun h => hmem (Finset.mem_of_mem_filter a h)), pow_succ]
      ring
    · simp only [eq_false ha, ↓reduceIte, one_mul]

/-- Verification of Equation (15) (`main.tex:398-403`): after applying `CZ` gates between `(q_3,
q_0), (q_4, q_1), (q_5, q_2)` on `v = (1, 0, 1)^T`, the testing register is in
`(1/(2√2))(|0⟩ + |1⟩) ⊗ (|0⟩ - |1⟩) ⊗ (|0⟩ + |1⟩)`. -/
theorem oneComp3_stage2_eq (y : Fin 6 → Bool) :
    (Circuit.eval (oneCompLayer1 3 ++ oneCompLayer2 3)
        (ket (refTestConcat vec101 (fun _ => false)))).ofLp y =
      if referenceBits (n := 3) y = vec010 then
        (if testingBits (n := 3) y 1 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3
      else 0 := by
  rw [Circuit.eval_append, oneCompLayer2, eval_czList_apply _ (List.nodup_finRange 3),
    oneComp3_stage1_eq]
  by_cases hy : referenceBits y = vec010
  · simp only [hy, ↓reduceIte]
    have h0 : y (refWire 3 0) = false := by
      have := congrFun hy 0; rw [referenceBits_apply] at this; exact this
    have h1 : y (refWire 3 1) = true := by
      have := congrFun hy 1; rw [referenceBits_apply] at this; exact this
    have h2 : y (refWire 3 2) = false := by
      have := congrFun hy 2; rw [referenceBits_apply] at this; exact this
    have hto : (List.finRange 3).toFinset = {0, 1, 2} := by decide
    rw [hto]
    have ht1 : y (testWire 3 1) = testingBits (n := 3) y 1 :=
      (testingBits_apply (n := 3) y 1).symm
    cases hb : testingBits (n := 3) y 1
    · have hcard : (({0, 1, 2} : Finset (Fin 3)).filter fun j =>
          y (refWire 3 j) && y (testWire 3 j)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        fin_cases j
        · simp [h0]
        · simp [h1, ht1, hb]
        · simp [h2]
      rw [hcard]
      simp
    · have hfilt : (({0, 1, 2} : Finset (Fin 3)).filter fun j =>
          y (refWire 3 j) && y (testWire 3 j)) = {1} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j
        · simp [h0]
        · simp [h1, ht1, hb]
        · simp [h2]
      rw [hfilt]
      simp
  · simp [hy]

/-- Verification of Equation (16) (`main.tex:405-408`): for `v = (1, 0, 1)^T`, after Layer 3
the output is deterministically `|010⟩ ⊗ |010⟩`. -/
theorem oneComp3_stage3_eq :
    (oneCompCircuit 3).run (refTestConcat vec101 (fun _ => false)) =
      ket (refTestConcat vec010 vec010) := by
  have hcomp : onesComplement vec101 = vec010 := by
    funext i; rw [onesComplement_apply]; fin_cases i <;> rfl
  simpa [hcomp] using oneCompCircuit_run_eq 3 vec101

/-! ### `k`-Copy Extension (`main.tex:411`) -/

/-- Reference wire `j` in an `(n + k * n)`-qubit `k`-copy register. -/
def copyRefWire (n k : ℕ) (j : Fin n) : Fin (n + k * n) :=
  ⟨j.1, by omega⟩

/-- Testing wire `(m, j)` (copy `m`, bit `j`) in an `(n + k * n)`-qubit register. -/
def copyTestWire (n k : ℕ) (m : Fin k) (j : Fin n) : Fin (n + k * n) :=
  ⟨n + m.1 * n + j.1, by
    have hm : m.1 + 1 ≤ k := m.2
    have hmul : (m.1 + 1) * n ≤ k * n := Nat.mul_le_mul_right n hm
    linarith [j.2]⟩

/-- Reference and copy-testing wires are always distinct. -/
theorem copyRefWire_ne_copyTestWire (n k : ℕ) (j : Fin n) (m : Fin k) (l : Fin n) :
    copyRefWire n k j ≠ copyTestWire n k m l := by
  intro h
  have hval := congrArg Fin.val h
  simp only [copyRefWire, copyTestWire] at hval
  omega

/-- Distinct `(m, j)` indices address distinct testing wires in the `k`-copy register. -/
theorem copyTestWire_injective (n k : ℕ) {m1 m2 : Fin k} {j1 j2 : Fin n}
    (h : copyTestWire n k m1 j1 = copyTestWire n k m2 j2) : m1 = m2 ∧ j1 = j2 := by
  have hval := congrArg Fin.val h
  simp only [copyTestWire] at hval
  have hlin : m1.1 * n + j1.1 = m2.1 * n + j2.1 := by omega
  have hm_eq : m1.1 = m2.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (m1.1 + 1) * n ≤ m2.1 * n := Nat.mul_le_mul_right n hlt
      linarith [j1.2]
    · have hstep : (m2.1 + 1) * n ≤ m1.1 * n := Nat.mul_le_mul_right n hgt
      linarith [j2.2]
  have hj_eq : j1.1 = j2.1 := by rw [hm_eq] at hlin; omega
  exact ⟨Fin.ext hm_eq, Fin.ext hj_eq⟩

/-- Basis string placing `r` on the `n` reference qubits and `t` on all `k` testing blocks. -/
def copyConcat {n k : ℕ} (r : Fin n → Bool) (t : Fin k → Fin n → Bool) :
    Fin (n + k * n) → Bool :=
  fun w =>
    if h : w.1 < n then r ⟨w.1, h⟩
    else
      have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have hw : w.1 < 0 := by simpa using w.2
        exact Nat.not_lt_zero _ hw
      have hq : (w.1 - n) / n < k := by
        rw [Nat.div_lt_iff_lt_mul hn]
        omega
      t ⟨(w.1 - n) / n, hq⟩ ⟨(w.1 - n) % n, Nat.mod_lt _ hn⟩

/-- The `k`-copy Quantum One's Complement circuit on `n + k * n` qubits (`main.tex:411`):
Layer 0 prepares `X` on reference qubits and `H` on all `k * n` testing qubits;
Layers `1 .. k` apply parallel `CZ` gates from reference qubits to copy `m`;
Layer `k + 1` applies `H` to all `k * n` testing qubits. -/
noncomputable def oneCompCopiesCircuit (n k : ℕ) : Circuit (n + k * n) :=
  let refNotLayer := (List.finRange n).map fun j => placedNot (copyRefWire n k j)
  let testPairs := (List.finRange k).flatMap fun m => (List.finRange n).map fun j => (m, j)
  let testHLayer := testPairs.map fun p => placedHadamard (copyTestWire n k p.1 p.2)
  let czLayers := (List.finRange k).flatMap fun m =>
    (List.finRange n).map fun j =>
      placedCtrlZ (copyRefWire n k j) (copyTestWire n k m j)
        (copyRefWire_ne_copyTestWire n k j m j)
  (refNotLayer ++ testHLayer) ++ czLayers ++ testHLayer

/-- Correctness of the `k`-copy extension (`main.tex:411`):
starting from `|v⟩ ⊗ |0^{kn}⟩`, `oneCompCopiesCircuit n k` deterministically outputs
`|v̄⟩ ⊗ |v̄⟩^{\otimes k}` (making `k` simultaneous copies of the one's complement). -/
theorem oneCompCopiesCircuit_run_eq (n k : ℕ) (v : Fin n → Bool) :
    (oneCompCopiesCircuit n k).run (copyConcat v (fun _ _ => false)) =
      ket (copyConcat (onesComplement v) (fun _ => onesComplement v)) := by
  let testPairs : List (Fin k × Fin n) :=
    (List.finRange k).flatMap fun m => (List.finRange n).map fun j => (m, j)
  let pairs : List (Fin (n + k * n) × Fin (n + k * n)) :=
    testPairs.map fun p => (copyRefWire n k p.2, copyTestWire n k p.1 p.2)
  have hdisj : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨⟨m, j⟩, _, rfl⟩
    exact copyRefWire_ne_copyTestWire n k j m j
  have htp_nodup : testPairs.Nodup := by
    dsimp only [testPairs]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro m _
      exact (List.nodup_finRange n).map fun _ _ h => (Prod.mk.inj h).2
    · refine (List.nodup_finRange k).imp ?_
      intro m1 m2 hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨j1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨j2, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have ht_nodup : (pairs.map Prod.snd).Nodup := by
    rw [List.map_map]
    refine htp_nodup.map ?_
    intro ⟨m1, j1⟩ ⟨m2, j2⟩ hEq
    rcases copyTestWire_injective n k hEq with ⟨rfl, rfl⟩
    rfl
  have hcross : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2 := by
    intro p hp q hq
    rcases List.mem_map.mp hp with ⟨⟨_, j⟩, _, rfl⟩
    rcases List.mem_map.mp hq with ⟨⟨m, l⟩, _, rfl⟩
    exact copyRefWire_ne_copyTestWire n k j m l
  have hH_map :
      pairs.map (fun p => placedHadamard p.2) =
        testPairs.map (fun p => placedHadamard (copyTestWire n k p.1 p.2)) := by
    rw [List.map_map]; rfl
  have hCZ_map :
      pairs.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) =
        (List.finRange k).flatMap (fun m =>
          (List.finRange n).map fun j =>
            placedCtrlZ (copyRefWire n k j) (copyTestWire n k m j)
              (copyRefWire_ne_copyTestWire n k j m j)) := by
    have h2 :
        (List.finRange k).flatMap (fun m =>
          (List.finRange n).map fun j =>
            placedCtrlZ (copyRefWire n k j) (copyTestWire n k m j)
              (copyRefWire_ne_copyTestWire n k j m j)) =
        testPairs.map (fun p =>
          placedCtrlZ (copyRefWire n k p.2) (copyTestWire n k p.1 p.2)
            (copyRefWire_ne_copyTestWire n k p.2 p.1 p.2)) := by
      simp only [testPairs, List.map_flatMap, List.map_map]
      rfl
    rw [h2]
    dsimp only [pairs]
    refine List.ext_getElem (by simp) ?_
    intro idx h1 h2
    simp only [List.getElem_map, List.getElem_attach]
  have hcirc :
      oneCompCopiesCircuit n k =
        ((List.finRange n).map fun j => placedNot (copyRefWire n k j)) ++
          (pairs.map (fun p => placedHadamard p.2) ++
            pairs.attach.map (fun p => placedCtrlZ p.1.1 p.1.2 (hdisj p.1 p.2)) ++
            pairs.map (fun p => placedHadamard p.2)) := by
    rw [hH_map, hCZ_map]
    dsimp only [oneCompCopiesCircuit, testPairs]
    simp only [List.append_assoc]
  have hnot_ref : ∀ (l : List (Fin n)), l.Nodup →
      ∀ (ψ : Qubits (n + k * n)) (y : Fin (n + k * n) → Bool),
        (Circuit.eval (l.map fun j => placedNot (copyRefWire n k j)) ψ).ofLp y =
          ψ.ofLp (fun w =>
            if h : w.1 < n then if (⟨w.1, h⟩ : Fin n) ∈ l then !y w else y w else y w) := by
    intro l hl
    induction l with
    | nil => intro ψ y; simp
    | cons a t ih =>
      intro ψ y
      rw [List.nodup_cons] at hl
      rw [List.map_cons, Circuit.eval_cons, ih hl.2, eval_placedNot_apply]
      apply congrArg ψ.ofLp
      funext w
      by_cases hwa : w = copyRefWire n k a
      · subst hwa
        simp [copyRefWire, a.2, hl.1]
      · rw [Function.update_of_ne hwa]
        by_cases hlt : w.1 < n
        · have hne : (⟨w.1, hlt⟩ : Fin n) ≠ a := by
            intro h; apply hwa; apply Fin.ext
            simpa [copyRefWire] using congrArg Fin.val h
          simp [hlt, hne]
        · simp [hlt]
  ext y
  rw [Circuit.run, hcirc, Circuit.eval_append, eval_h_cz_h_list pairs hdisj ht_nodup hcross,
    hnot_ref _ (List.nodup_finRange n), ket_apply, ket_apply]
  classical
  have hmem_tp : ∀ (m : Fin k) (j : Fin n), (m, j) ∈ testPairs := by
    intro m j
    exact List.mem_flatMap.mpr ⟨m, List.mem_finRange m, List.mem_map_of_mem (List.mem_finRange j)⟩
  have hiff :
      (fun w : Fin (n + k * n) =>
          if h : w.1 < n then
            if (⟨w.1, h⟩ : Fin n) ∈ List.finRange n then
              !(if h' : ∃ p ∈ pairs, p.2 = w then y w ^^ y (Classical.choose h').1 else y w)
            else if h' : ∃ p ∈ pairs, p.2 = w then y w ^^ y (Classical.choose h').1 else y w
          else
            if h' : ∃ p ∈ pairs, p.2 = w then y w ^^ y (Classical.choose h').1 else y w) =
        copyConcat v (fun _ _ => false) ↔
      y = copyConcat (onesComplement v) (fun _ => onesComplement v) := by
    constructor
    · intro h
      funext w
      have hw := congrFun h w
      by_cases hlt : w.1 < n
      · have hnot : ¬∃ p ∈ pairs, p.2 = w := by
          rintro ⟨p, hp, hpeq⟩
          rcases List.mem_map.mp hp with ⟨⟨m, j⟩, _, rfl⟩
          have hval := congrArg Fin.val hpeq
          simp only [copyTestWire] at hval
          omega
        simp only [hlt, List.mem_finRange, ↓reduceDIte, ↓reduceIte, hnot, copyConcat] at hw
        simp only [copyConcat, hlt, ↓reduceDIte, onesComplement_apply]
        have := congrArg Bool.not hw
        simpa using this
      · have hn : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          have hw0 : w.1 < 0 := by simpa using w.2
          exact Nat.not_lt_zero _ hw0
        have hq : (w.1 - n) / n < k := by rw [Nat.div_lt_iff_lt_mul hn]; omega
        let m0 : Fin k := ⟨(w.1 - n) / n, hq⟩
        let j0 : Fin n := ⟨(w.1 - n) % n, Nat.mod_lt _ hn⟩
        have hw_eq : copyTestWire n k m0 j0 = w := by
          apply Fin.ext
          simp only [copyTestWire, m0, j0]
          have hdiv := Nat.div_add_mod (w.1 - n) n
          rw [mul_comm] at hdiv
          omega
        have hex : ∃ p ∈ pairs, p.2 = w :=
          ⟨(copyRefWire n k j0, copyTestWire n k m0 j0),
            List.mem_map_of_mem (hmem_tp m0 j0), hw_eq⟩
        have hch := Classical.choose_spec hex
        rcases List.mem_map.mp hch.1 with ⟨⟨m', j'⟩, _, hmj⟩
        have hpair_eq : m' = m0 ∧ j' = j0 := by
          apply copyTestWire_injective n k
          have : (Classical.choose hex).2 = copyTestWire n k m0 j0 := hch.2.trans hw_eq.symm
          rw [← hmj] at this
          exact this
        have hch_fst : (Classical.choose hex).1 = copyRefWire n k j0 := by
          rw [← hmj, hpair_eq.2]
        simp only [hlt, ↓reduceDIte, hex, hch_fst, copyConcat] at hw
        have href_eq : y (copyRefWire n k j0) = !v j0 := by
          have hr := congrFun h (copyRefWire n k j0)
          have hr_lt : (copyRefWire n k j0).1 < n := j0.2
          have hr_not : ¬∃ p ∈ pairs, p.2 = copyRefWire n k j0 := by
            rintro ⟨p, hp, hpeq⟩
            rcases List.mem_map.mp hp with ⟨⟨m, j⟩, _, rfl⟩
            exact copyRefWire_ne_copyTestWire n k j0 m j hpeq.symm
          simp only [hr_lt, List.mem_finRange, ↓reduceDIte, ↓reduceIte, hr_not, copyConcat] at hr
          have := congrArg Bool.not hr
          simpa [copyRefWire] using this
        rw [href_eq] at hw
        simp only [copyConcat, hlt, ↓reduceDIte, onesComplement_apply]
        change y w = !v j0
        cases hyw : y w <;> cases hvj : v j0 <;> simp_all
    · rintro rfl
      funext w
      by_cases hlt : w.1 < n
      · have hnot : ¬∃ p ∈ pairs, p.2 = w := by
          rintro ⟨p, hp, hpeq⟩
          rcases List.mem_map.mp hp with ⟨⟨m, j⟩, _, rfl⟩
          have hval := congrArg Fin.val hpeq
          simp only [copyTestWire] at hval
          omega
        simp [hlt, hnot, copyConcat, onesComplement_apply]
      · have hn : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := by omega
          subst hn0
          have hw0 : w.1 < 0 := by simpa using w.2
          exact Nat.not_lt_zero _ hw0
        have hq : (w.1 - n) / n < k := by rw [Nat.div_lt_iff_lt_mul hn]; omega
        let m0 : Fin k := ⟨(w.1 - n) / n, hq⟩
        let j0 : Fin n := ⟨(w.1 - n) % n, Nat.mod_lt _ hn⟩
        have hw_eq : copyTestWire n k m0 j0 = w := by
          apply Fin.ext
          simp only [copyTestWire, m0, j0]
          have hdiv := Nat.div_add_mod (w.1 - n) n
          rw [mul_comm] at hdiv
          omega
        have hex : ∃ p ∈ pairs, p.2 = w :=
          ⟨(copyRefWire n k j0, copyTestWire n k m0 j0),
            List.mem_map_of_mem (hmem_tp m0 j0), hw_eq⟩
        have hch := Classical.choose_spec hex
        rcases List.mem_map.mp hch.1 with ⟨⟨m', j'⟩, _, hmj⟩
        have hpair_eq : m' = m0 ∧ j' = j0 := by
          apply copyTestWire_injective n k
          have : (Classical.choose hex).2 = copyTestWire n k m0 j0 := hch.2.trans hw_eq.symm
          rw [← hmj] at this
          exact this
        have hch_fst : (Classical.choose hex).1 = copyRefWire n k j0 := by
          rw [← hmj, hpair_eq.2]
        simp only [hlt, ↓reduceDIte, hex, hch_fst, copyConcat, onesComplement_apply]
        have hr_lt : (copyRefWire n k j0).1 < n := j0.2
        simp only [hr_lt, ↓reduceDIte]
        have heq_j : (⟨(copyRefWire n k j0).1, hr_lt⟩ : Fin n) = j0 := by apply Fin.ext; rfl
        rw [heq_j]
        change (!v j0 ^^ !v j0) = false
        cases v j0 <;> rfl
  by_cases hy : y = copyConcat (onesComplement v) (fun _ => onesComplement v)
  · simp only [eq_true hy, eq_true (hiff.mpr hy), ↓reduceIte]
  · simp only [eq_false hy, eq_false (mt hiff.mp hy), ↓reduceIte]

/-- Parallel depth of the `k`-copy circuit (`main.tex:411`): `oneCompCopiesCircuit n k` has
depth `k + 2`, completely independent of the vector dimension `n`. -/
theorem oneCompCopiesCircuit_hasDepth (n k : ℕ) :
    HasDepth (oneCompCopiesCircuit n k) (k + 2) := by
  let testPairs := (List.finRange k).flatMap fun m => (List.finRange n).map fun j => (m, j)
  let layer0 := ((List.finRange n).map fun j => placedNot (copyRefWire n k j)) ++
    (testPairs.map fun p => placedHadamard (copyTestWire n k p.1 p.2))
  let czLayer : Fin k → List (PlacedGate (n + k * n)) := fun m =>
    (List.finRange n).map fun j =>
      placedCtrlZ (copyRefWire n k j) (copyTestWire n k m j)
        (copyRefWire_ne_copyTestWire n k j m j)
  let layerLast := testPairs.map fun p => placedHadamard (copyTestWire n k p.1 p.2)
  have htp_nodup : testPairs.Nodup := by
    dsimp only [testPairs]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro m _
      exact (List.nodup_finRange n).map fun _ _ h => (Prod.mk.inj h).2
    · refine (List.nodup_finRange k).imp ?_
      intro m1 m2 hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨j1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨j2, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hH_valid : IsParallelLayer layerLast := by
    rw [isParallelLayer_iff, List.pairwise_map]
    refine htp_nodup.imp ?_
    intro ⟨m1, j1⟩ ⟨m2, j2⟩ hne
    rw [gateWires_placedHadamard, gateWires_placedHadamard, Finset.disjoint_singleton]
    intro hEq
    rcases copyTestWire_injective n k hEq with ⟨rfl, rfl⟩
    exact hne rfl
  rw [hasDepth_iff]
  refine ⟨[layer0] ++ ((List.finRange k).map czLayer) ++ [layerLast], ?_, ?_, ?_⟩
  · simp
  · intro L hL
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hL
    rcases hL with (rfl | ⟨m, _, rfl⟩) | rfl
    · rw [isParallelLayer_iff, List.pairwise_append]
      refine ⟨?_, (isParallelLayer_iff _).mp hH_valid, ?_⟩
      · rw [List.pairwise_map]
        refine (List.nodup_finRange n).imp ?_
        intro i j hij
        rw [gateWires_placedNot, gateWires_placedNot, Finset.disjoint_singleton]
        intro h
        exact hij (Fin.ext (by simpa [copyRefWire] using congrArg Fin.val h))
      · intro g1 hg1 g2 hg2
        rcases List.mem_map.mp hg1 with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hg2 with ⟨⟨m, j⟩, _, rfl⟩
        rw [gateWires_placedNot, gateWires_placedHadamard, Finset.disjoint_singleton]
        exact copyRefWire_ne_copyTestWire n k i m j
    · rw [isParallelLayer_iff, List.pairwise_map]
      refine (List.nodup_finRange n).imp ?_
      intro i j hij
      rw [gateWires_placedCtrlZ, gateWires_placedCtrlZ, Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
      · exact hij (Fin.ext (by simpa [copyRefWire] using congrArg Fin.val h))
      · exact copyRefWire_ne_copyTestWire n k i m j h
      · exact copyRefWire_ne_copyTestWire n k j m i h.symm
      · exact hij (copyTestWire_injective n k h).2
    · exact hH_valid
  · have hflat : ∀ (l : List (Fin k)) (f : Fin k → List (PlacedGate (n + k * n))),
        (l.map f).flatten = l.flatMap f := fun l f => by induction l <;> simp [*]
    simp [oneCompCopiesCircuit, List.flatten_append, hflat, layer0, czLayer, layerLast, testPairs]

/-! ### Superposition Reference Register Extension (`main.tex:413-417`, Fig. 4) -/

/-- Linearity on arbitrary reference-register superpositions (`main.tex:413-417`):
if the reference register is initialized in `∑_v α_v |v⟩` and the testing register in `|0^n⟩`,
`oneCompCircuit n` maps the state to `∑_v α_v |v̄⟩ ⊗ |v̄⟩`. -/
theorem oneCompCircuit_eval_superposition (n : ℕ) (α : (Fin n → Bool) → ℂ) :
    (oneCompCircuit n).eval (∑ v : Fin n → Bool, α v • ket (refTestConcat v (fun _ => false))) =
      ∑ v : Fin n → Bool, α v • ket (refTestConcat (onesComplement v) (onesComplement v)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [map_smul]
  exact congrArg (α v • ·) (oneCompCircuit_run_eq n v)

private lemma qubits_sum_ofLp {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Qubits m)
    (y : Fin m → Bool) :
    (∑ u ∈ s, f u).ofLp y = ∑ u ∈ s, (f u).ofLp y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For an arbitrary reference superposition `∑_v α_v |v⟩`, measuring the testing register after
`oneCompCircuit n` yields `onesComplement v` with probability `‖α v‖²`. -/
theorem oneCompCircuit_superposition_measureProb (n : ℕ) (α : (Fin n → Bool) → ℂ)
    (v : Fin n → Bool) :
    measureProb
        ((oneCompCircuit n).eval
          (∑ u : Fin n → Bool, α u • ket (refTestConcat u (fun _ => false))))
        (Finset.univ.filter fun y => testingBits y = onesComplement v) =
      ‖α v‖ ^ 2 := by
  rw [oneCompCircuit_eval_superposition, measureProb]
  set target : Fin (2 * n) → Bool := refTestConcat (onesComplement v) (onesComplement v)
  have hcoord : ∀ y : Fin (2 * n) → Bool,
      (∑ u : Fin n → Bool, α u • ket (refTestConcat (onesComplement u) (onesComplement u))).ofLp y =
        if y = refTestConcat (testingBits y) (testingBits y) then
          α (onesComplement (testingBits y))
        else 0 := by
    intro y
    rw [qubits_sum_ofLp]
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
    by_cases hy : y = refTestConcat (testingBits y) (testingBits y)
    · rw [ite_eq_left_iff.mpr (fun h => absurd hy h)]
      have huniq : ∀ u : Fin n → Bool,
          y = refTestConcat (onesComplement u) (onesComplement u) ↔
            u = onesComplement (testingBits y) := by
        intro u
        constructor
        · intro hu
          have ht := congrArg testingBits hu
          rw [testingBits_refTestConcat] at ht
          have h1 := congrArg onesComplement ht
          rw [onesComplement_involutive n u] at h1
          exact h1.symm
        · rintro rfl
          rw [onesComplement_involutive n (testingBits y)]
          exact hy
      simp [huniq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hy)]
      refine Finset.sum_eq_zero ?_
      intro u _
      have hne : y ≠ refTestConcat (onesComplement u) (onesComplement u) := by
        intro hu
        apply hy
        have ht := congrArg testingBits hu
        rw [testingBits_refTestConcat] at ht
        rw [ht]
        exact hu
      simp [hne]
  have hmem_t : target ∈ Finset.univ.filter (fun y => testingBits y = onesComplement v) := by
    simp [target, testingBits_refTestConcat]
  rw [Finset.sum_eq_single target]
  · rw [hcoord target]
    have ht_eq : target = refTestConcat (testingBits target) (testingBits target) := by
      simp [target, testingBits_refTestConcat]
    rw [ite_eq_left_iff.mpr (fun h => absurd ht_eq h)]
    have htb : testingBits target = onesComplement v := testingBits_refTestConcat _ _
    rw [htb, onesComplement_involutive n v]
  · intro y hy hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [hcoord y]
    have hny : y ≠ refTestConcat (testingBits y) (testingBits y) := by
      intro heq
      apply hne
      rw [heq, hy]
    simp [hny]
  · intro hnot
    exact absurd hmem_t hnot

/-- Concrete 3-qubit superposition example (Fig. 4, `main.tex:413-417`):
initializing the reference register in `(1/√2)(|101⟩ + |001⟩)` and running `oneCompCircuit 3`
yields testing measurement probabilities `1/2` on `|010⟩` and `1/2` on `|110⟩`. -/
theorem oneComp3_mixed_reference_probs :
    let vec001 : Fin 3 → Bool := ![false, false, true]
    let vec110 : Fin 3 → Bool := ![true, true, false]
    let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let ψIn : Qubits 6 :=
      c • ket (refTestConcat vec101 (fun _ => false)) +
        c • ket (refTestConcat vec001 (fun _ => false))
    measureProb ((oneCompCircuit 3).eval ψIn)
        (Finset.univ.filter fun y => testingBits y = vec010) = 1 / 2 ∧
      measureProb ((oneCompCircuit 3).eval ψIn)
        (Finset.univ.filter fun y => testingBits y = vec110) = 1 / 2 := by
  dsimp only
  let vec001 : Fin 3 → Bool := ![false, false, true]
  let vec110 : Fin 3 → Bool := ![true, true, false]
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let α : (Fin 3 → Bool) → ℂ := fun u => if u = vec101 ∨ u = vec001 then c else 0
  have hne : vec101 ≠ vec001 := by
    intro h; have := congrFun h 0; simp [vec101, vec001] at this
  have hsum_eq :
      ∑ u : Fin 3 → Bool, α u • ket (refTestConcat u (fun _ => false)) =
        c • ket (refTestConcat vec101 (fun _ => false)) +
          c • ket (refTestConcat vec001 (fun _ => false)) := by
    have hsub : ({vec101, vec001} : Finset (Fin 3 → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne]
      simp [α]
    · intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [α, hu.1, hu.2]
  have hc010 : onesComplement vec101 = vec010 := by
    funext i; rw [onesComplement_apply]; fin_cases i <;> rfl
  have hc110 : onesComplement vec001 = vec110 := by
    funext i; rw [onesComplement_apply]; fin_cases i <;> rfl
  have hnorm_half : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← hsum_eq]
  constructor
  · rw [← hc010, oneCompCircuit_superposition_measureProb]
    simp [α, hnorm_half]
  · change measureProb _ (Finset.univ.filter fun y => testingBits y = vec110) = 1 / 2
    rw [← hc110, oneCompCircuit_superposition_measureProb]
    simp [α, hnorm_half]

/-! ### Section 5: No-Cloning Obstruction for OVP Reference Qubits (`main.tex:442`) -/

/-- No-cloning obstruction (`main.tex:442`, citing Wootters–Zurek 1982):
no linear/unitary operator can clone an arbitrary single-qubit reference state `|v_r⟩` without
disturbing it, directly instantiated from `CslibFrontier.Foundations.Quantum.NoCloning`. -/
theorem ovp_no_universal_cloner (e : Qubits 1) :
    ¬ ∃ U : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ,
      ∀ ψ : Qubits 1, ‖ψ‖ = 1 → U *ᵥ (prodState ψ e).ofLp = (prodState ψ ψ).ofLp :=
  Cslib.Quantum.not_exists_matrix_clone e

/-- Concrete OVP no-cloning corollary (`main.tex:442`):
no unitary matrix can clone both the encoded OVP reference states `|v_r⟩ = |0⟩` (for `(1, 0)`) and
`|v_r⟩ = |+⟩` (for `(1, 1)`), since they are neither orthogonal nor equal. -/
theorem ovp_no_unitary_cloning_basis_and_superposition (e : Qubits 1) (he : ‖e‖ = 1) :
    let ψ0 : Qubits 1 := encodeTwoBitQubit ![true, false]
    let ψp : Qubits 1 := encodeTwoBitQubit ![true, true]
    ¬ ∃ U : Matrix ((Fin 1 → Bool) × (Fin 1 → Bool)) ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ,
      U ∈ unitaryGroup ((Fin 1 → Bool) × (Fin 1 → Bool)) ℂ ∧
      U *ᵥ (prodState ψ0 e).ofLp = (prodState ψ0 ψ0).ofLp ∧
      U *ᵥ (prodState ψp e).ofLp = (prodState ψp ψp).ofLp := by
  dsimp only
  rintro ⟨U, hU, h0, hp⟩
  have hnorm0 : ‖encodeTwoBitQubit ![true, false]‖ = 1 :=
    norm_encodeTwoBitQubit (by intro h; have := congrFun h 0; simp at this)
  have hnormp : ‖encodeTwoBitQubit ![true, true]‖ = 1 :=
    norm_encodeTwoBitQubit (by intro h; have := congrFun h 0; simp at this)
  have hor := Cslib.Quantum.inner_eq_zero_or_eq_of_unitary_clone hU hnorm0 hnormp he h0 hp
  rcases hor with horth | heq
  · have hbin := (inner_encodeTwoBitQubit_eq_zero_iff
      (by intro h; have := congrFun h 0; simp at this)
      (by intro h; have := congrFun h 0; simp at this)).mp horth
    have hcoord := (areOrthogonalBinVec_iff _ _).mp hbin 0
    simp at hcoord
  · have hval := congrArg (fun q : Qubits 1 => q.ofLp (fun _ => true)) heq
    rw [encodeTwoBitQubit_apply, encodeTwoBitQubit_apply] at hval
    have hre := congrArg Complex.re hval
    have hpos : (0 : ℝ) < (Real.sqrt (1 + 1))⁻¹ := by positivity
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Bool.false_eq_true, mul_zero, mul_one, Complex.zero_re, Complex.ofReal_re] at hre
    linarith

end Papers.arxiv_2209_11452
