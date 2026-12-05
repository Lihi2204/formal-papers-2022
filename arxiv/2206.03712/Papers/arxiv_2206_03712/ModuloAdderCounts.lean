module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shin Nishio, Nicolò Lo Piparo, Michael
   Hanks, William John Munro, Kae Nemoto, "Resource Reduction in Multiplexed High-Dimensional
   Quantum Reed-Solomon Codes", arXiv:2206.03712 (v1), https://arxiv.org/abs/2206.03712, DOI:
   https://doi.org/10.1103/PhysRevA.107.032620. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.QuantumReedSolomon
public import Papers.arxiv_2206_03712.ModuloAdder

/-!
# Appendix A (Gate Counts & Witnesses): Exact Gate Complexity of the Qubit Modulo Adder

This module proves exact gate-count formulas (`modRCACircuit_countToffoli`, `modRCACircuit_countCX`,
`modCheckIfCircuit_ck1xCount`, `modCheckIfCircuit_ckxCount`, `modConversionCircuit_countCX`,
`sum_bitHammingDist_Icc_eq`, `moduloAdder_sum_natHammingDist_eq`), verifies the $d = 5$ and
$d = 7$ modulo-adder circuit witnesses (`moduloAdder_five_witness`, `moduloAdder_seven_witness`),
and provides explicit counterexamples (`erratum_sec2_checkIfQubitCount_seven`,
`erratum_table1_boundary_five`) for the Section 2 ancilla count and Table I boundary discrepancies
in `arXiv:2206.03712v1`.

## Main declarations

* `Papers.arxiv_2206_03712.countControlledX`,
  `Papers.arxiv_2206_03712.countControlledX_nil`,
  `Papers.arxiv_2206_03712.countControlledX_append`,
  `Papers.arxiv_2206_03712.mcxTargetFinset`,
  `Papers.arxiv_2206_03712.modRCACircuit_countToffoli`,
  `Papers.arxiv_2206_03712.modRCACircuit_countCX`,
  `Papers.arxiv_2206_03712.modCheckIfCircuit_ck1xCount`,
  `Papers.arxiv_2206_03712.modCheckIfCircuit_ckxCount`,
  `Papers.arxiv_2206_03712.modConversionCircuit_countCX`,
  `Papers.arxiv_2206_03712.sum_bitHammingDist_Icc_eq`,
  `Papers.arxiv_2206_03712.moduloAdder_sum_natHammingDist_eq`.
* `Papers.arxiv_2206_03712.moduloAdder_five_witness`,
  `Papers.arxiv_2206_03712.moduloAdder_seven_witness`.
* `Papers.arxiv_2206_03712.erratum_sec2_checkIfQubitCount_seven`,
  `Papers.arxiv_2206_03712.erratum_table1_boundary_five`.

## Source correspondence

* `arXiv:2206.03712v1`, Section 2, Table 1,
  Appendix A, Figure 7, and Figure 8.

## Formalization Notes

* `erratum_sec2_checkIfQubitCount_seven`: at prime $d = 7, k = 3$ ($2^2 < 7 \le 2^3$,
  $2(d - 1) = 12 > 8$), Stage 2 (`modCheckIfCircuit 7 3`) contains $(2 \cdot 7 - 2^3 - 1) +
  (2^3 - 7) = 5 + 1 = 6 \ne 7 - 2$ check-if gates targeting $6 \ne 7 - 2$ distinct check-if
  ancilla qubits (`nQubits 7 3 = 15 ≠ 3 * 3 + (7 - 2)`), because $\mathrm{Carry}_8 = 1$ holds
  across all five sums $8, 9, 10, 11, 12$ and cannot isolate $8$ without corrupting $9, \dots, 12$.
* `erratum_table1_boundary_five`: at prime $d = 5, k = 3$ ($2(d - 1) = 8 = 2^3$), the circuit uses
  $d - 2 = 3$ gates of type $\mathrm{C}_3 X$ and $9$ conversion $\mathrm{CX}$ gates rather than
  Table I's $d - 1 = 4$ and $\sum_{i=5}^8 H_D(i, i \bmod 5) = 10$.
-/

@[expose] public section

namespace Papers.arxiv_2206_03712

section ModuloAdderCounts

/-- Number of multi-controlled-$X$ gates `.mcx pos neg t _ _` in a circuit having exactly $m$
control qubits (`(pos ∪ neg).card = m`). -/
def countControlledX {n : ℕ} (m : ℕ) : List (QuantumInformation.QuantumGateOp n) → ℕ
  | [] => 0
  | .mcx pos neg _ _ _ :: gs => countControlledX m gs + if (pos ∪ neg).card = m then 1 else 0
  | _ :: gs => countControlledX m gs

/-- `countControlledX m` on the empty gate list is $0$. -/
@[simp] theorem countControlledX_nil (n m : ℕ) :
    countControlledX m ([] : List (QuantumInformation.QuantumGateOp n)) = 0 := (rfl)

/-- `countControlledX m` is additive under list concatenation. -/
@[simp] theorem countControlledX_append {n : ℕ} (m : ℕ)
    (gs₁ gs₂ : List (QuantumInformation.QuantumGateOp n)) :
    countControlledX m (gs₁ ++ gs₂) = countControlledX m gs₁ + countControlledX m gs₂ := by
  induction gs₁ with | nil => simp | cons g gs₁ ih => cases g <;> simp [countControlledX, ih]; omega

/-- Set of distinct target qubits written by multi-controlled-$X$ (`.mcx`) gates in a circuit. -/
def mcxTargetFinset {n : ℕ} : List (QuantumInformation.QuantumGateOp n) → Finset (Fin n)
  | [] => ∅
  | .mcx _ _ t _ _ :: gs => insert t (mcxTargetFinset gs)
  | _ :: gs => mcxTargetFinset gs

/-- Definitional expansion of `mcxTargetFinset` on the empty list. -/
@[simp] theorem mcxTargetFinset_nil (n : ℕ) :
    mcxTargetFinset ([] : List (QuantumInformation.QuantumGateOp n)) = ∅ := (rfl)

/-- `mcxTargetFinset` distributes over list concatenation as finite-set union. -/
@[simp] theorem mcxTargetFinset_append {n : ℕ}
    (gs₁ gs₂ : List (QuantumInformation.QuantumGateOp n)) :
    mcxTargetFinset (gs₁ ++ gs₂) = mcxTargetFinset gs₁ ∪ mcxTargetFinset gs₂ := by
  induction gs₁ with
  | nil => simp
  | cons g gs₁ ih =>
    cases g <;> simp [mcxTargetFinset, ih, Finset.insert_union]

private lemma countToffoli_map_embedGate {n m : ℕ} (hnm : n ≤ m)
    (gs : List (QuantumInformation.QuantumGateOp n)) :
    QuantumInformation.countToffoli (gs.map (embedGate hnm)) =
      QuantumInformation.countToffoli gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [embedGate_def, ih]

private lemma countCX_map_embedGate {n m : ℕ} (hnm : n ≤ m)
    (gs : List (QuantumInformation.QuantumGateOp n)) :
    QuantumInformation.countCX (gs.map (embedGate hnm)) = QuantumInformation.countCX gs := by
  induction gs with | nil => simp | cons g gs ih => cases g <;> simp [embedGate_def, ih]

/-- Exact Toffoli ($\mathrm{CCX}$) gate count of Stage 1 (`modRCACircuit d k`) for $k \ge 1$:
$3k - 2$. -/
theorem modRCACircuit_countToffoli (d k : ℕ) (hk : 1 ≤ k) :
    QuantumInformation.countToffoli (modRCACircuit d k) = 3 * k - 2 := by
  rw [modRCACircuit_def, countToffoli_map_embedGate,
    QuantumInformation.rcaCircuit_countToffoli k hk]

/-- Exact $\mathrm{CX}$ gate count of Stage 1 (`modRCACircuit d k`) for $k \ge 1$: $2k - 1$. -/
theorem modRCACircuit_countCX (d k : ℕ) (hk : 1 ≤ k) :
    QuantumInformation.countCX (modRCACircuit d k) = 2 * k - 1 := by
  rw [modRCACircuit_def, countCX_map_embedGate, QuantumInformation.rcaCircuit_countCX k hk]

private lemma card_image_modB_partition (d k : ℕ) (p : Fin k → Bool) :
    let A := (Finset.univ.filter fun j : Fin k ↦ p j = true).image (modB d k)
    let B := (Finset.univ.filter fun j : Fin k ↦ p j = false).image (modB d k)
    Disjoint A B ∧ A.card + B.card = k := by
  intro A B; refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro q h1 h2
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp h2
    obtain rfl := modB_inj d k heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    rw [hj₁] at hj₂; exact Bool.noConfusion hj₂
  · rw [Finset.card_image_of_injective _ (modB_inj d k),
      Finset.card_image_of_injective _ (modB_inj d k)]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun j : Fin k ↦ p j = true)
    have hneg : (Finset.univ.filter fun j : Fin k ↦ ¬ p j = true) =
        Finset.univ.filter fun j : Fin k ↦ p j = false := by ext j; simp
    rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart; exact hpart

private lemma countControlledX_lowList (d k m : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    countControlledX m (modCheckIfLowList d k hk hd1) =
      if k = m then min (2 ^ k) (2 * d - 1) - d else 0 := by
  rw [modCheckIfLowList_def]
  have hgen : ∀ L : List (Fin (min (2 ^ k) (2 * d - 1) - d)),
      countControlledX m (L.map fun t ↦ checkIfLowGate d k (d + t.1)
        (by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t)) =
      if k = m then L.length else 0 := fun L ↦ by
    induction L with
    | nil => simp
    | cons t L ih =>
      obtain ⟨hdisj, hsum⟩ :=
        card_image_modB_partition d k (fun j : Fin k ↦ (d + t.1).testBit j.1)
      have hcard :
          ((Finset.univ.filter fun j : Fin k ↦ (d + t.1).testBit j.1 = true).image (modB d k) ∪
            (Finset.univ.filter fun j : Fin k ↦
              (d + t.1).testBit j.1 = false).image (modB d k)).card = k := by
        rw [Finset.card_union_of_disjoint hdisj]; exact hsum
      rw [List.map_cons, checkIfLowGate_def, countControlledX, hcard, ih]; split_ifs <;> simp
  simpa using hgen (List.finRange (min (2 ^ k) (2 * d - 1) - d))

private lemma countControlledX_highList (d k m : ℕ) (hk : 1 ≤ k)
    (hgt : 2 ^ k < 2 * (d - 1)) :
    countControlledX m ((List.finRange (2 * (d - 1) + 1 - 2 ^ k)).map fun t ↦
        checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)) =
      if k + 1 = m then 2 * (d - 1) + 1 - 2 ^ k else 0 := by
  have hgen : ∀ L : List (Fin (2 * (d - 1) + 1 - 2 ^ k)),
      countControlledX m (L.map fun t ↦
        checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)) =
      if k + 1 = m then L.length else 0 := fun L ↦ by
    induction L with
    | nil => simp
    | cons t L ih =>
      obtain ⟨hdisj, hsum⟩ :=
        card_image_modB_partition d k (fun j : Fin k ↦ ((2 ^ k + t.1) % 2 ^ k).testBit j.1)
      let c := modCarry d k ⟨k - 1, Nat.sub_lt hk (by decide)⟩
      let A := (Finset.univ.filter fun j : Fin k ↦
        ((2 ^ k + t.1) % 2 ^ k).testBit j.1 = true).image (modB d k)
      let B := (Finset.univ.filter fun j : Fin k ↦
        ((2 ^ k + t.1) % 2 ^ k).testBit j.1 = false).image (modB d k)
      have hnotA : c ∉ A := by
        simp only [c, A, Finset.mem_image, not_exists, not_and]
        intro j _; exact modB_ne_modCarry d k j _
      have hnotB : c ∉ B := by
        simp only [c, B, Finset.mem_image, not_exists, not_and]
        intro j _; exact modB_ne_modCarry d k j _
      have hcard : (insert c A ∪ B).card = k + 1 := by
        rw [Finset.insert_union,
          Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨hnotA, hnotB⟩),
          Finset.card_union_of_disjoint hdisj, hsum]
      rw [List.map_cons, checkIfHighGate_def, countControlledX]
      change countControlledX m _ + (if (insert c A ∪ B).card = m then 1 else 0) = _
      rw [hcard, ih]; split_ifs <;> simp
  simpa using hgen (List.finRange (2 * (d - 1) + 1 - 2 ^ k))

/-- Exact $\mathrm{C}_{k+1}X$ gate count of Stage 2 (`modCheckIfCircuit d k`): $0$ when
$2(d - 1) \le 2^k$, and $2d - 2^k - 1$ when $2(d - 1) > 2^k$. -/
theorem modCheckIfCircuit_ck1xCount (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) :
    countControlledX (k + 1) (modCheckIfCircuit d k) =
      if 2 * (d - 1) ≤ 2 ^ k then 0 else 2 * d - 2 ^ k - 1 := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [modCheckIfCircuit_def d k hk hd1, countControlledX_append,
    countControlledX_lowList d k (k + 1) hk hd1,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add, modCheckIfHighList_def]
  split_ifs with hgt hle hle
  · omega
  · rw [countControlledX_highList d k (k + 1) hk hgt, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    omega
  · rfl
  · omega

/-- Exact $\mathrm{C}_k X$ gate count of Stage 2 (`modCheckIfCircuit d k`): $d - 2$ when
$2(d - 1) \le 2^k$, and $2^k - d$ when $2(d - 1) > 2^k$. -/
theorem modCheckIfCircuit_ckxCount (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) :
    countControlledX k (modCheckIfCircuit d k) =
      if 2 * (d - 1) ≤ 2 ^ k then d - 2 else 2 ^ k - d := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [modCheckIfCircuit_def d k hk hd1, countControlledX_append,
    countControlledX_lowList d k k hk hd1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    modCheckIfHighList_def]
  split_ifs with hgt hle hle
  · omega
  · rw [countControlledX_highList d k k hk hgt,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]; omega
  · simp; omega
  · omega

private lemma countCX_flatMap {n : ℕ} {α : Type*} (L : List α)
    (f : α → List (QuantumInformation.QuantumGateOp n)) :
    QuantumInformation.countCX (L.flatMap f) =
      (L.map (fun a ↦ QuantumInformation.countCX (f a))).sum := by
  induction L with | nil => simp | cons a L ih => simp [ih]

private lemma countCX_map_cx {n : ℕ} {α : Type*} (L : List α)
    (f : α → QuantumInformation.QuantumGateOp n)
    (hf : ∀ a ∈ L, ∃ c t h, f a = QuantumInformation.QuantumGateOp.cx c t h) :
    QuantumInformation.countCX (L.map f) = L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨c, t, h, hfa⟩ := hf a (by simp)
    rw [List.map_cons, hfa, QuantumInformation.countCX_cons_cx, ih (fun x hx ↦ hf x (by simp [hx]))]
    simp

private lemma countCX_convGatesForIndex (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (t : Fin (2 * (d - 1) + 1 - d)) :
    QuantumInformation.countCX (convGatesForIndex d k hk hd1 t) =
      InformationTheory.bitHammingDist k ((d + t.1) % 2 ^ k) ((d + t.1) % d) := by
  rw [convGatesForIndex_def, countCX_map_cx _ _ (fun j _ ↦ ⟨_, _, _, rfl⟩),
    InformationTheory.bitHammingDist_eq_sum]
  have hcard :
      ((List.finRange k).filter fun j : Fin k ↦
        decide (((d + t.1) % 2 ^ k).testBit j.1 ≠ ((d + t.1) % d).testBit j.1)).length =
      (Finset.univ.filter fun j : Fin k ↦
        ((d + t.1) % 2 ^ k).testBit j.1 ≠ ((d + t.1) % d).testBit j.1).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]; congr 1; ext j; simp
  rw [hcard, Finset.card_filter]

/-- Exact $\mathrm{CX}$ gate count of Stage 3 (`modConversionCircuit d k`):
$\sum_{i=d}^{2(d - 1)} d_H^{(k)}(i \bmod 2^k, i \bmod d)$. -/
theorem modConversionCircuit_countCX (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    QuantumInformation.countCX (modConversionCircuit d k) =
      ∑ i ∈ Finset.Icc d (2 * (d - 1)), InformationTheory.bitHammingDist k (i % 2 ^ k) (i % d) := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; have hd1' : 1 ≤ d := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [modConversionCircuit_def d k hk hd1, countCX_flatMap]; simp_rw [countCX_convGatesForIndex]
  have hsum :
      ((List.finRange (2 * (d - 1) + 1 - d)).map fun t : Fin (2 * (d - 1) + 1 - d) ↦
        InformationTheory.bitHammingDist k ((d + t.1) % 2 ^ k) ((d + t.1) % d)).sum =
      ∑ t : Fin (2 * (d - 1) + 1 - d),
        InformationTheory.bitHammingDist k ((d + t.1) % 2 ^ k) ((d + t.1) % d) := by
    rw [← Fin.sum_univ_def]
  rw [hsum]
  refine Finset.sum_bij (fun (t : Fin (2 * (d - 1) + 1 - d)) _ ↦ d + t.1)
    (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega, by have ht := t.isLt; omega⟩)
    (fun t₁ _ t₂ _ h ↦ Fin.ext (by omega))
    (fun i hi ↦ ⟨⟨i - d, by rw [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hi; dsimp only; omega⟩)
    (fun _ _ ↦ rfl)

/-- Across the overflow interval `Finset.Icc d (2 * (d - 1))` for `2 ^ (k - 1) < d ≤ 2 ^ k`, the
sum of `Nat.bitHammingDist i (i % d)` equals the `k`-bit truncated sum of
`InformationTheory.bitHammingDist k (i % 2 ^ k) (i % d)` plus the count `2 * d - 2 ^ k - 1` of
indices `i ≥ 2 ^ k` (which equals `1` when `2 * (d - 1) = 2 ^ k`). -/
theorem sum_bitHammingDist_Icc_eq {d k : ℕ} (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) :
    (∑ i ∈ Finset.Icc d (2 * (d - 1)), Nat.bitHammingDist i (i % d)) =
      (∑ i ∈ Finset.Icc d (2 * (d - 1)),
        InformationTheory.bitHammingDist k (i % 2 ^ k) (i % d)) + (2 * d - 2 ^ k - 1) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hd1 hd2
    omega
  have hk_pow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm
    conv_lhs => rw [hk_eq, pow_succ']
  have h1_le_pow : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hd2_ge : 2 ≤ d := by omega
  have hpow_le_end : 2 ^ k ≤ 2 * (d - 1) := by omega
  have hend_lt : 2 * (d - 1) < 2 * 2 ^ k := by omega
  have hterm :
      ∀ i ∈ Finset.Icc d (2 * (d - 1)),
        Nat.bitHammingDist i (i % d) =
          InformationTheory.bitHammingDist k (i % 2 ^ k) (i % d) +
            if 2 ^ k ≤ i then 1 else 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hmod_d : i % d < 2 ^ k := (Nat.mod_lt i (by omega)).trans_le hd2
    by_cases hge : 2 ^ k ≤ i
    · have hir : i % 2 ^ k < 2 ^ k := Nat.mod_lt i (by positivity)
      have hi_decomp : 2 ^ k + i % 2 ^ k = i := by
        have hdiv : i / 2 ^ k = 1 := by
          have hlo : 1 ≤ i / 2 ^ k :=
            (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hge)
          have hhi : i / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hdm := Nat.div_add_mod i (2 ^ k)
        rw [hdiv, mul_one] at hdm
        exact hdm
      split_ifs
      conv_lhs =>
        arg 1
        rw [← hi_decomp]
      exact InformationTheory.natBitHammingDist_add_pow_two hir hmod_d
    · have hlt : i < 2 ^ k := Nat.lt_of_not_ge hge
      split_ifs
      rw [add_zero, Nat.mod_eq_of_lt hlt]
      exact InformationTheory.natBitHammingDist_eq_bitHammingDist hlt hmod_d
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have hfilt :
      (∑ i ∈ Finset.Icc d (2 * (d - 1)), if 2 ^ k ≤ i then 1 else 0) =
        ((Finset.Icc d (2 * (d - 1))).filter (fun i ↦ 2 ^ k ≤ i)).card := by
    rw [Finset.card_filter]
  have hset :
      (Finset.Icc d (2 * (d - 1))).filter (fun i ↦ 2 ^ k ≤ i) =
        Finset.Icc (2 ^ k) (2 * (d - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, hset, Nat.card_Icc]
  omega

/-- Bridge between the Stage 3 conversion $\mathrm{CX}$ count and the intrinsic binary Hamming
distance sum $\sum_{i=d}^{2(d - 1)} H_D(i, i \bmod d)$ (`Nat.bitHammingDist`). -/
theorem moduloAdder_sum_natHammingDist_eq (d k : ℕ) (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) :
    (∑ i ∈ Finset.Icc d (2 * (d - 1)), Nat.bitHammingDist i (i % d)) =
      QuantumInformation.countCX (modConversionCircuit d k) + (2 * d - 2 ^ k - 1) := by
  rw [modConversionCircuit_countCX d k hk hd1]
  exact sum_bitHammingDist_Icc_eq hd1 hd2

/-- Concrete modulo adder gate-count witness for $d = 5, k = 3$: $3$ $\mathrm{C}_3 X$ gates,
$0$ $\mathrm{C}_4 X$ gates, $9$ conversion $\mathrm{CX}$ gates, $7$ RCA Toffoli gates, and $5$ RCA
$\mathrm{CX}$ gates. -/
theorem moduloAdder_five_witness :
    countControlledX 3 (modCheckIfCircuit 5 3) = 3 ∧
      countControlledX 4 (modCheckIfCircuit 5 3) = 0 ∧
      QuantumInformation.countCX (modConversionCircuit 5 3) = 9 ∧
      QuantumInformation.countToffoli (modRCACircuit 5 3) = 7 ∧
      QuantumInformation.countCX (modRCACircuit 5 3) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [modCheckIfCircuit_ckxCount 5 3 (by decide) (by decide) (by decide)]; decide
  · rw [modCheckIfCircuit_ck1xCount 5 3 (by decide) (by decide) (by decide)]; decide
  · rw [modConversionCircuit_countCX 5 3 (by decide) (by decide),
      show Finset.Icc 5 (2 * (5 - 1)) = {5, 6, 7, 8} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, InformationTheory.bitHammingDist_eq_sum,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.testBit_succ,
      Nat.testBit_zero]
    decide
  · rw [modRCACircuit_countToffoli 5 3 (by decide)]
  · rw [modRCACircuit_countCX 5 3 (by decide)]

/-- Concrete modulo adder gate-count witness for $d = 7, k = 3$: $1$ $\mathrm{C}_3 X$ gate,
$5$ $\mathrm{C}_4 X$ gates, $11$ conversion $\mathrm{CX}$ gates, $7$ RCA Toffoli gates, and $5$ RCA
$\mathrm{CX}$ gates. -/
theorem moduloAdder_seven_witness :
    countControlledX 3 (modCheckIfCircuit 7 3) = 1 ∧
      countControlledX 4 (modCheckIfCircuit 7 3) = 5 ∧
      QuantumInformation.countCX (modConversionCircuit 7 3) = 11 ∧
      QuantumInformation.countToffoli (modRCACircuit 7 3) = 7 ∧
      QuantumInformation.countCX (modRCACircuit 7 3) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [modCheckIfCircuit_ckxCount 7 3 (by decide) (by decide) (by decide)]; decide
  · rw [modCheckIfCircuit_ck1xCount 7 3 (by decide) (by decide) (by decide)]; decide
  · rw [modConversionCircuit_countCX 7 3 (by decide) (by decide),
      show Finset.Icc 7 (2 * (7 - 1)) = {7, 8, 9, 10, 11, 12} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_singleton, InformationTheory.bitHammingDist_eq_sum,
      Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.testBit_succ,
      Nat.testBit_zero]
    decide
  · rw [modRCACircuit_countToffoli 7 3 (by decide)]
  · rw [modRCACircuit_countCX 7 3 (by decide)]

/-- Non-tautological counterexample to Section 2 (`arXiv:2206.03712v1`, line 120) stating that
$d - 2$ check-if qubits ($3k + d - 2$ total qubits) suffice in general: for prime $d = 7$ and
$k = 3$ ($2^2 < 7 \le 2^3$, $2(d - 1) = 12 > 8$), Stage 2 (`modCheckIfCircuit 7 3`) has
`countControlledX 3 + countControlledX 4 = 1 + 5 = 6 ≠ 7 - 2` check-if gates (matching Table I's
`(2 * 7 - 2 ^ 3 - 1) + (2 ^ 3 - 7) = 6`), targeting `6 ≠ 7 - 2` distinct check-if ancilla qubits
`(mcxTargetFinset (modCheckIfCircuit 7 3)).card = 6` (`nQubits 7 3 = 15 ≠ 3 * 3 + (7 - 2)`). -/
theorem erratum_sec2_checkIfQubitCount_seven :
    Nat.Prime 7 ∧ 2 ^ (3 - 1) < 7 ∧ 7 ≤ 2 ^ 3 ∧ 2 ^ 3 < 2 * (7 - 1) ∧
      countControlledX 3 (modCheckIfCircuit 7 3) +
        countControlledX 4 (modCheckIfCircuit 7 3) = 6 ∧
      countControlledX 3 (modCheckIfCircuit 7 3) +
        countControlledX 4 (modCheckIfCircuit 7 3) ≠ 7 - 2 ∧
      (mcxTargetFinset (modCheckIfCircuit 7 3)).card = 6 ∧
      (mcxTargetFinset (modCheckIfCircuit 7 3)).card ≠ 7 - 2 ∧
      checkIfQubitCount 7 3 = 6 ∧ nQubits 7 3 = 15 ∧ nQubits 7 3 ≠ 3 * 3 + (7 - 2) := by
  have h3 := moduloAdder_seven_witness.1
  have h4 := moduloAdder_seven_witness.2.1
  refine ⟨Nat.prime_seven, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3, h4]
  · rw [h3, h4]; decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Counterexample to Table I (`arXiv:2206.03712v1`, line 129) in the boundary case
$2(d - 1) \le 2^k$: for prime $d = 5$ and $k = 3$ ($2^2 < 5 \le 2^3$, $2(5 - 1) = 8 \le 8$), the
circuit uses $3 = d - 2$ gates of type $\mathrm{C}_3 X$ (not $d - 1 = 4$) and $9$ conversion
$\mathrm{CX}$ gates (not $\sum_{i=5}^8 H_D(i, i \bmod 5) = 10$). -/
theorem erratum_table1_boundary_five :
    Nat.Prime 5 ∧ 2 ^ (3 - 1) < 5 ∧ 5 ≤ 2 ^ 3 ∧ 2 * (5 - 1) ≤ 2 ^ 3 ∧
      countControlledX 3 (modCheckIfCircuit 5 3) = 3 ∧
      countControlledX 3 (modCheckIfCircuit 5 3) ≠ 5 - 1 ∧
      QuantumInformation.countCX (modConversionCircuit 5 3) = 9 ∧
      (∑ i ∈ Finset.Icc 5 (2 * (5 - 1)), Nat.bitHammingDist i (i % 5)) = 10 := by
  refine ⟨Nat.prime_five, by decide, by decide, by decide,
    moduloAdder_five_witness.1, ?_, moduloAdder_five_witness.2.2.1, ?_⟩
  · rw [moduloAdder_five_witness.1]; decide
  · rw [moduloAdder_sum_natHammingDist_eq 5 3 (by decide) (by decide) (by decide),
      moduloAdder_five_witness.2.2.1]
    decide

end ModuloAdderCounts

end Papers.arxiv_2206_03712
