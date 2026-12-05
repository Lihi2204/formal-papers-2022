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
public import Papers.arxiv_2206_03712.ModuloAdderCircuit

/-!
# Appendix A (Semantics): Unitary Correctness of the Qubit Modulo Adder

This module proves full computational-basis unitary correctness (`moduloAdderCircuit_ket`) and
output decoding (`moduloAdderOut_natOfBitVec_modB`, `moduloAdderOut_modA_eq_init`) for the
three-stage $k$-qubit modulo-$d$ adder circuit from Section 2 and Appendix A of Nishio, Lo Piparo,
Hanks, Munro, and Nemoto (`arXiv:2206.03712v1`).

## Main declarations

* `Papers.arxiv_2206_03712.moduloAdderCircuit_ket`: for all $d \ge 2$, $2^{k-1} < d \le 2^k$, and
  $a, b < d$, executing `moduloAdderCircuit d k` on `|moduloAdderInit d k a b⟩` yields
  `|moduloAdderOut d k a b⟩`.
* `Papers.arxiv_2206_03712.moduloAdderOut_natOfBitVec_modB`: decoding output register $B$
  recovers $(a + b) \bmod d$.
* `Papers.arxiv_2206_03712.moduloAdderOut_modA_eq_init`: input register $A$ is preserved
  identically.

## Source correspondence

* `arXiv:2206.03712v1`, Section 2, Appendix A, Figure 6, Figure 7, and Figure 8.

## Formalization Notes

None in the unitary semantics of the three-stage modulo adder circuit; see
`README.md#formalization-notes` for the check-if qubit count and Table I boundary formulas.
-/

@[expose] public section

namespace Papers.arxiv_2206_03712

section ModuloAdderSemantics

private def topCarry (k : ℕ) (hk : 1 ≤ k) : Fin k := ⟨k - 1, Nat.sub_lt hk (by decide)⟩

private def gateTarget {n : ℕ} : QuantumInformation.QuantumGateOp n → Fin n
  | .cx _ t _ | .zeroCx _ t _ | .toffoli _ _ t _ _ | .mcx _ _ t _ _ => t

private def gateCond {n : ℕ} (x : Fin n → Bool) : QuantumInformation.QuantumGateOp n → Bool
  | .cx c _ _ => x c
  | .zeroCx c _ _ => !x c
  | .toffoli c₁ c₂ _ _ _ => x c₁ && x c₂
  | .mcx pos neg _ _ _ => QuantumInformation.ctrlCond pos neg x

private lemma ket_injective {n : ℕ} : Function.Injective (@QuantumInformation.ket n) := by
  intro x y h
  have hval := congr_arg (fun ψ : QuantumInformation.QubitSpace n ↦ ψ.ofLp x) h
  simp only [QuantumInformation.ket_apply, ↓reduceIte] at hval
  by_cases hxy : x = y
  · exact hxy
  · simp [hxy] at hval

private lemma gateOpEquiv_eq_ite {n : ℕ} (g : QuantumInformation.QuantumGateOp n)
    (x : Fin n → Bool) :
    QuantumInformation.gateOpEquiv g x =
      if gateCond x g then QuantumInformation.bitFlip (gateTarget g) x else x := by
  apply ket_injective
  rw [← QuantumInformation.gateOpUnitary_ket]
  cases g with
  | cx c t h =>
    rw [QuantumInformation.gateOpUnitary_cx, QuantumInformation.cnotOp_ket]
    dsimp only [gateCond, gateTarget]; congr 1
  | zeroCx c t h =>
    rw [QuantumInformation.gateOpUnitary_zeroCx, QuantumInformation.zeroCnotOp_ket]
    dsimp only [gateCond, gateTarget]; congr 1
  | toffoli c₁ c₂ t h₁ h₂ =>
    rw [QuantumInformation.gateOpUnitary_toffoli, QuantumInformation.toffoliOp_ket]
    dsimp only [gateCond, gateTarget]; congr 1
  | mcx pos neg t hp hn =>
    rw [QuantumInformation.gateOpUnitary_mcx, QuantumInformation.multiControlledX_ket,
      QuantumInformation.ctrlFlipEquiv_apply]
    dsimp only [gateCond, gateTarget]; congr 1

private lemma gateTarget_embedGate {n m : ℕ} (hnm : n ≤ m)
    (g : QuantumInformation.QuantumGateOp n) :
    gateTarget (embedGate hnm g) = Fin.castLEEmb hnm (gateTarget g) := by cases g <;> rfl

private lemma gateCond_embedGate {n m : ℕ} (hnm : n ≤ m)
    (g : QuantumInformation.QuantumGateOp n) (x : Fin m → Bool) :
    gateCond x (embedGate hnm g) =
      gateCond (fun j : Fin n ↦ x (Fin.castLEEmb hnm j)) g := by
  cases g with
  | cx | zeroCx | toffoli => rfl
  | mcx pos neg _ _ _ =>
    simp only [embedGate_def, gateCond, QuantumInformation.ctrlCond_def, Finset.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private lemma gateOpEquiv_embedGate_castLE {n m : ℕ} (hnm : n ≤ m)
    (g : QuantumInformation.QuantumGateOp n) (x : Fin m → Bool) (i : Fin n) :
    QuantumInformation.gateOpEquiv (embedGate hnm g) x (Fin.castLEEmb hnm i) =
      QuantumInformation.gateOpEquiv g (fun j : Fin n ↦ x (Fin.castLEEmb hnm j)) i := by
  rw [gateOpEquiv_eq_ite, gateOpEquiv_eq_ite, gateTarget_embedGate, gateCond_embedGate]
  split_ifs
  · by_cases hit : i = gateTarget g
    · subst hit; simp
    · rw [QuantumInformation.bitFlip_ne _ hit,
        QuantumInformation.bitFlip_ne _ ((Fin.castLEEmb hnm).injective.ne hit)]
  · rfl

private lemma gateOpEquiv_embedGate_ge {n m : ℕ} (hnm : n ≤ m)
    (g : QuantumInformation.QuantumGateOp n) (x : Fin m → Bool) (q : Fin m) (hq : n ≤ q.1) :
    QuantumInformation.gateOpEquiv (embedGate hnm g) x q = x q := by
  rw [gateOpEquiv_eq_ite, gateTarget_embedGate]
  have hne : q ≠ Fin.castLEEmb hnm (gateTarget g) := fun h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hv; omega
  split_ifs
  · exact QuantumInformation.bitFlip_ne x hne
  · rfl

private lemma circuitEquiv_map_embedGate {n m : ℕ} (hnm : n ≤ m)
    (gs : List (QuantumInformation.QuantumGateOp n)) (x : Fin m → Bool) :
    (∀ i : Fin n, QuantumInformation.circuitEquiv (gs.map (embedGate hnm)) x
        (Fin.castLEEmb hnm i) =
      QuantumInformation.circuitEquiv gs (fun j : Fin n ↦ x (Fin.castLEEmb hnm j)) i) ∧
    (∀ q : Fin m, n ≤ q.1 →
      QuantumInformation.circuitEquiv (gs.map (embedGate hnm)) x q = x q) := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, QuantumInformation.circuitEquiv_cons, Equiv.coe_trans,
      Function.comp_apply]
    obtain ⟨ih₁, ih₂⟩ := ih (QuantumInformation.gateOpEquiv (embedGate hnm g) x)
    exact ⟨fun i ↦ by rw [ih₁ i, funext (gateOpEquiv_embedGate_castLE hnm g x)],
      fun q hq ↦ by rw [ih₂ q hq]; exact gateOpEquiv_embedGate_ge hnm g x q hq⟩

private lemma circuitEquiv_modRCACircuit {d k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    let x₁ := QuantumInformation.circuitEquiv (modRCACircuit d k) (moduloAdderInit d k a b)
    (∀ j : Fin k, x₁ (modA d k j) = a.testBit j.1) ∧
      (∀ j : Fin k, x₁ (modB d k j) = (a + b).testBit j.1) ∧
      (∀ j : Fin k, x₁ (modCarry d k j) =
        decide (2 ^ (j.1 + 1) ≤ a % 2 ^ (j.1 + 1) + b % 2 ^ (j.1 + 1))) ∧
      (∀ m : Fin (checkIfQubitCount d k), x₁ (modCheckIf d k m) = false) := by
  dsimp only; rw [modRCACircuit_def]
  obtain ⟨hlow, hhi⟩ := circuitEquiv_map_embedGate (by rw [nQubits_def]; omega)
    (QuantumInformation.rcaCircuit k) (moduloAdderInit d k a b)
  have hinit :
      (fun j : Fin (3 * k) ↦
        moduloAdderInit d k a b (Fin.castLEEmb (by rw [nQubits_def]; omega) j)) =
        QuantumInformation.rcaInitBits k a b := by
    ext j; simp [moduloAdderInit_def, QuantumInformation.rcaInitBits_def]
  have hrca : QuantumInformation.circuitEquiv (QuantumInformation.rcaCircuit k)
      (QuantumInformation.rcaInitBits k a b) = QuantumInformation.rcaOutBits k a b :=
    ket_injective (by
      rw [← QuantumInformation.circuitUnitary_ket]
      exact QuantumInformation.rcaCircuit_ket k hk a b)
  rw [hinit, hrca] at hlow
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun m ↦ ?_⟩
  · simpa [show Fin.castLEEmb (by rw [nQubits_def]; omega) (QuantumInformation.rcaA k j.1 j.isLt) =
      modA d k j from Fin.ext (by simp [QuantumInformation.rcaA_def, modA_def])]
      using hlow (QuantumInformation.rcaA k j.1 j.isLt)
  · simpa [show Fin.castLEEmb (by rw [nQubits_def]; omega) (QuantumInformation.rcaB k j.1 j.isLt) =
      modB d k j from Fin.ext (by simp [QuantumInformation.rcaB_def, modB_def])]
      using hlow (QuantumInformation.rcaB k j.1 j.isLt)
  · simpa [show Fin.castLEEmb (by rw [nQubits_def]; omega)
      (QuantumInformation.rcaCarry k j.1 j.isLt) =
      modCarry d k j from Fin.ext (by simp [QuantumInformation.rcaCarry_def, modCarry_def])]
      using hlow (QuantumInformation.rcaCarry k j.1 j.isLt)
  · simpa using hhi (modCheckIf d k m) (by simp [modCheckIf_def])

private def gateControlsIn {n : ℕ} (C : Finset (Fin n)) :
    QuantumInformation.QuantumGateOp n → Prop
  | .cx c t _ | .zeroCx c t _ => c ∈ C ∧ t ∉ C
  | .toffoli c₁ c₂ t _ _ => c₁ ∈ C ∧ c₂ ∈ C ∧ t ∉ C
  | .mcx pos neg t _ _ => pos ⊆ C ∧ neg ⊆ C ∧ t ∉ C

private def gateFiresAt {n : ℕ} (q : Fin n) (x : Fin n → Bool)
    (g : QuantumInformation.QuantumGateOp n) : Bool :=
  decide (gateTarget g = q) && gateCond x g

private lemma gateCond_congr_of_gateControlsIn {n : ℕ} {C : Finset (Fin n)}
    {g : QuantumInformation.QuantumGateOp n} (hg : gateControlsIn C g)
    {x y : Fin n → Bool} (hxy : ∀ c ∈ C, y c = x c) :
    gateCond y g = gateCond x g := by
  cases g with
  | cx c _ _ => exact hxy c hg.1
  | zeroCx c _ _ => simp [gateCond, hxy c hg.1]
  | toffoli c₁ c₂ _ _ _ => simp [gateCond, hxy c₁ hg.1, hxy c₂ hg.2.1]
  | mcx pos neg _ _ _ =>
    simp only [gateCond, QuantumInformation.ctrlCond_def]
    refine decide_eq_decide.mpr (and_congr ?_ ?_)
    · exact forall₂_congr fun c hc ↦ by rw [hxy c (hg.1 hc)]
    · exact forall₂_congr fun c hc ↦ by rw [hxy c (hg.2.1 hc)]

private lemma gateTarget_notMem_of_gateControlsIn {n : ℕ} {C : Finset (Fin n)}
    {g : QuantumInformation.QuantumGateOp n} (hg : gateControlsIn C g) : gateTarget g ∉ C := by
  cases g with
  | cx => exact hg.2 | zeroCx => exact hg.2 | toffoli => exact hg.2.2 | mcx => exact hg.2.2

private lemma gateOpEquiv_of_gateControlsIn {n : ℕ} {C : Finset (Fin n)}
    {g : QuantumInformation.QuantumGateOp n} (hg : gateControlsIn C g)
    {x y : Fin n → Bool} (hxy : ∀ c ∈ C, y c = x c) :
    (∀ c ∈ C, QuantumInformation.gateOpEquiv g y c = x c) ∧
      (∀ q : Fin n, QuantumInformation.gateOpEquiv g y q = xor (y q) (gateFiresAt q x g)) := by
  have ht : gateTarget g ∉ C := gateTarget_notMem_of_gateControlsIn hg
  rw [gateOpEquiv_eq_ite, gateCond_congr_of_gateControlsIn hg hxy]
  refine ⟨fun c hc ↦ ?_, fun q ↦ ?_⟩
  · split_ifs
    · have hne : c ≠ gateTarget g := fun h ↦ ht (h ▸ hc)
      rw [QuantumInformation.bitFlip_ne y hne, hxy c hc]
    · exact hxy c hc
  · by_cases hqt : q = gateTarget g
    · subst hqt; cases hc : gateCond x g <;> simp [gateFiresAt, hc]
    · cases hc : gateCond x g <;>
        simp [gateFiresAt, hc, Ne.symm hqt, QuantumInformation.bitFlip_ne y hqt]

private lemma circuitEquiv_of_gateControlsIn {n : ℕ} {C : Finset (Fin n)}
    {gs : List (QuantumInformation.QuantumGateOp n)}
    (hgs : ∀ g ∈ gs, gateControlsIn C g) (x : Fin n → Bool) :
    (∀ c ∈ C, QuantumInformation.circuitEquiv gs x c = x c) ∧
      (∀ q : Fin n, QuantumInformation.circuitEquiv gs x q =
        xor (x q) (gs.foldr (fun g b ↦ xor (gateFiresAt q x g) b) false)) := by
  have hgen :
      ∀ y : Fin n → Bool, (∀ c ∈ C, y c = x c) →
        (∀ c ∈ C, QuantumInformation.circuitEquiv gs y c = x c) ∧
          (∀ q : Fin n, QuantumInformation.circuitEquiv gs y q =
            xor (y q) (gs.foldr (fun g b ↦ xor (gateFiresAt q x g) b) false)) := by
    induction gs with
    | nil => intro y hy; exact ⟨hy, fun q ↦ by simp⟩
    | cons g gs ih =>
      intro y hy
      obtain ⟨hy1, hy2⟩ := gateOpEquiv_of_gateControlsIn (hgs g (by simp)) hy
      obtain ⟨ih1, ih2⟩ :=
        ih (fun g' hg' ↦ hgs g' (by simp [hg'])) (QuantumInformation.gateOpEquiv g y) hy1
      refine ⟨ih1, fun q ↦ ?_⟩
      simp only [QuantumInformation.circuitEquiv_cons, Equiv.coe_trans, Function.comp_apply,
        List.foldr_cons]
      rw [ih2 q, hy2 q, Bool.xor_assoc]
  exact hgen x (fun _ _ ↦ rfl)

private lemma foldr_xor_eq_false {α : Type*} (L : List α) (f : α → Bool)
    (hf : ∀ a ∈ L, f a = false) : L.foldr (fun a b ↦ xor (f a) b) false = false := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.foldr_cons, hf a (by simp), Bool.false_xor]
    exact ih (fun x hx ↦ hf x (by simp [hx]))

private lemma foldr_xor_acc {α : Type*} (L : List α) (f : α → Bool) (acc : Bool) :
    L.foldr (fun a b ↦ xor (f a) b) acc = xor (L.foldr (fun a b ↦ xor (f a) b) false) acc := by
  induction L generalizing acc with
  | nil => simp | cons a L ih => simp only [List.foldr_cons]; rw [ih acc, ih false]; simp

private lemma foldr_xor_flatMap {α β : Type*} (L : List α) (ψ : α → List β) (f : β → Bool) :
    (L.flatMap ψ).foldr (fun b acc ↦ xor (f b) acc) false =
      L.foldr (fun a acc ↦ xor ((ψ a).foldr (fun b acc' ↦ xor (f b) acc') false) acc) false := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.flatMap_cons, List.foldr_append, foldr_xor_acc (ψ a), ih]; rfl

private lemma foldr_xor_unique {α : Type*} (L : List α) (hL : L.Nodup) (f : α → Bool) (a₀ : α)
    (ha₀ : a₀ ∈ L) (huniq : ∀ a ∈ L, a ≠ a₀ → f a = false) :
    L.foldr (fun a b ↦ xor (f a) b) false = f a₀ := by
  induction L with
  | nil => simp at ha₀
  | cons a L ih =>
    obtain ⟨hna, hL'⟩ := List.nodup_cons.mp hL; simp only [List.foldr_cons]
    by_cases ha : a = a₀
    · subst ha
      rw [foldr_xor_eq_false L f (fun x hx ↦ huniq x (by simp [hx]) (fun hxa ↦ hna (hxa ▸ hx))),
        Bool.xor_false]
    · rw [huniq a (by simp) ha, Bool.false_xor]
      exact ih hL' ((List.mem_cons.mp ha₀).resolve_left (Ne.symm ha))
        (fun x hx hne ↦ huniq x (by simp [hx]) hne)

private lemma testBit_eq_iff_mod_two_pow {k a b : ℕ} :
    (∀ j : Fin k, a.testBit j.1 = b.testBit j.1) ↔ a % 2 ^ k = b % 2 ^ k := by
  constructor
  · intro h
    have hv : InformationTheory.bitVecOfNat k a = InformationTheory.bitVecOfNat k b := by
      ext j; simp only [InformationTheory.bitVecOfNat_apply]; exact h j
    have hn := congrArg InformationTheory.natOfBitVec hv
    rwa [InformationTheory.natOfBitVec_bitVecOfNat,
      InformationTheory.natOfBitVec_bitVecOfNat] at hn
  · intro h j
    have ha := Nat.testBit_mod_two_pow a k j.1; have hb := Nat.testBit_mod_two_pow b k j.1
    rw [decide_eq_true j.isLt, Bool.true_and] at ha hb; rw [← ha, ← hb, h]

private lemma checkIfLow_ctrlCond {d k : ℕ} (hd2 : d ≤ 2 ^ k)
    (i : ℕ) (hi_lo : d ≤ i) (hi_hi : i < 2 ^ k) (hlt : i - d < checkIfQubitCount d k)
    (s : ℕ) (hs : s ≤ 2 * (d - 1))
    (x : Fin (nQubits d k) → Bool) (hxB : ∀ j : Fin k, x (modB d k j) = s.testBit j.1) :
    gateCond x (checkIfLowGate d k i hlt) = decide (s = i) := by
  simp only [checkIfLowGate_def, gateCond, QuantumInformation.ctrlCond_def, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hiff : ((∀ j : Fin k, i.testBit j.1 = true → x (modB d k j) = true) ∧
      (∀ j : Fin k, i.testBit j.1 = false → x (modB d k j) = false)) ↔ s = i := by
    have hbits : ((∀ j : Fin k, i.testBit j.1 = true → s.testBit j.1 = true) ∧
        (∀ j : Fin k, i.testBit j.1 = false → s.testBit j.1 = false)) ↔
        ∀ j : Fin k, s.testBit j.1 = i.testBit j.1 := by
      refine ⟨fun ⟨h1, h0⟩ j ↦ ?_, fun h ↦ ⟨fun j hj ↦ (h j).trans hj, fun j hj ↦ (h j).trans hj⟩⟩
      cases hij : i.testBit j.1
      · exact h0 j hij
      · exact h1 j hij
    simp_rw [hxB]; rw [hbits, testBit_eq_iff_mod_two_pow, Nat.mod_eq_of_lt hi_hi]
    constructor
    · intro hmod
      by_cases hs_lt : s < 2 ^ k
      · rwa [Nat.mod_eq_of_lt hs_lt] at hmod
      · have hs_ge : 2 ^ k ≤ s := Nat.le_of_not_lt hs_lt
        have hlt2 : s - 2 ^ k < 2 ^ k := by omega
        have hmod' : s % 2 ^ k = s - 2 ^ k := by
          conv_lhs => rw [show s = 2 ^ k + (s - 2 ^ k) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
        rw [hmod'] at hmod; omega
    · rintro rfl; exact Nat.mod_eq_of_lt hi_hi
  exact decide_eq_decide.mpr hiff

private lemma checkIfHigh_ctrlCond {d k : ℕ} (hk : 1 ≤ k) (hd2 : d ≤ 2 ^ k)
    (i : ℕ) (hi_lo : 2 ^ k ≤ i) (hi_hi : i ≤ 2 * (d - 1)) (hlt : i - d < checkIfQubitCount d k)
    (s : ℕ) (hs : s ≤ 2 * (d - 1))
    (x : Fin (nQubits d k) → Bool)
    (hxB : ∀ j : Fin k, x (modB d k j) = s.testBit j.1)
    (hxC : x (modCarry d k (topCarry k hk)) = decide (2 ^ k ≤ s)) :
    gateCond x (checkIfHighGate d k hk i hlt) = decide (s = i) := by
  simp only [checkIfHighGate_def, gateCond, QuantumInformation.ctrlCond_def, Finset.mem_insert,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff :
      ((∀ c, c = modCarry d k (topCarry k hk) ∨
          (∃ j : Fin k, (i % 2 ^ k).testBit j.1 = true ∧ modB d k j = c) → x c = true) ∧
        (∀ c, (∃ j : Fin k, (i % 2 ^ k).testBit j.1 = false ∧ modB d k j = c) →
          x c = false)) ↔ s = i := by
    have hbits :
        ((∀ c, c = modCarry d k (topCarry k hk) ∨
            (∃ j : Fin k, (i % 2 ^ k).testBit j.1 = true ∧ modB d k j = c) → x c = true) ∧
          (∀ c, (∃ j : Fin k, (i % 2 ^ k).testBit j.1 = false ∧ modB d k j = c) →
            x c = false)) ↔
          (2 ^ k ≤ s ∧ ∀ j : Fin k, s.testBit j.1 = (i % 2 ^ k).testBit j.1) := by
      constructor
      · rintro ⟨h1, h0⟩
        have hc : x (modCarry d k (topCarry k hk)) = true := h1 _ (Or.inl rfl)
        rw [hxC, decide_eq_true_iff] at hc; refine ⟨hc, fun j ↦ ?_⟩; rw [← hxB j]
        cases hij : (i % 2 ^ k).testBit j.1
        · exact h0 _ ⟨j, hij, rfl⟩
        · exact h1 _ (Or.inr ⟨j, hij, rfl⟩)
      · rintro ⟨h2k, hj⟩; refine ⟨?_, ?_⟩
        · rintro c (rfl | ⟨j, hij, rfl⟩)
          · simp [hxC, h2k]
          · rw [hxB j, hj j, hij]
        · rintro c ⟨j, hij, rfl⟩; rw [hxB j, hj j, hij]
    rw [hbits, testBit_eq_iff_mod_two_pow]
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2d : 2 * (d - 1) < 2 * 2 ^ k := by omega
    have hi_lt2 : i - 2 ^ k < 2 ^ k := by omega
    have hi_mod : i % 2 ^ k = i - 2 ^ k := by
      conv_lhs => rw [show i = 2 ^ k + (i - 2 ^ k) by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi_lt2]
    constructor
    · rintro ⟨h2k, hmod⟩
      have hs_lt2 : s - 2 ^ k < 2 ^ k := by omega
      have hs_mod : s % 2 ^ k = s - 2 ^ k := by
        conv_lhs => rw [show s = 2 ^ k + (s - 2 ^ k) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs_lt2]
      rw [hs_mod, hi_mod, Nat.mod_eq_of_lt hi_lt2] at hmod; omega
    · rintro rfl; exact ⟨hi_lo, (Nat.mod_mod _ (2 ^ k)).symm⟩
  exact decide_eq_decide.mpr hiff

private lemma modCheckIfCircuit_gateControlsIn {d k : ℕ} (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d) :
    let C₂ := Finset.univ.image (modB d k) ∪ Finset.univ.image (modCarry d k)
    ∀ g ∈ modCheckIfCircuit d k, gateControlsIn C₂ g := by
  intro C₂ g hg
  rw [modCheckIfCircuit_def d k hk hd1, List.mem_append] at hg
  rcases hg with hg | hg
  · rw [modCheckIfLowList_def, List.mem_map] at hg
    obtain ⟨t, _, rfl⟩ := hg; rw [checkIfLowGate_def]
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · simp only [C₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
        not_exists]
      exact ⟨fun j h ↦ modB_ne_modCheckIf d k j _ h, fun j h ↦ modCarry_ne_modCheckIf d k j _ h⟩
  · rw [modCheckIfHighList_def] at hg
    split_ifs at hg
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg; rw [checkIfHighGate_def]
      refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · simp only [C₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists]
        exact ⟨fun j h ↦ modB_ne_modCheckIf d k j _ h, fun j h ↦ modCarry_ne_modCheckIf d k j _ h⟩
    · simp at hg

private lemma foldr_modCheckIfLowList {d k : ℕ} (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) (s : ℕ) (hs : s ≤ 2 * (d - 1))
    (x : Fin (nQubits d k) → Bool) (hxB : ∀ j : Fin k, x (modB d k j) = s.testBit j.1)
    (m : Fin (checkIfQubitCount d k)) :
    (modCheckIfLowList d k hk hd1).foldr (fun g c ↦ xor (gateFiresAt (modCheckIf d k m) x g) c)
        false =
      if d + m.1 < 2 ^ k then decide (s = d + m.1) else false := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [modCheckIfLowList_def]
  by_cases hm : d + m.1 < 2 ^ k
  · simp only [hm, ↓reduceIte]
    have hnodup : ((List.finRange (min (2 ^ k) (2 * d - 1) - d)).map fun t : Fin _ ↦
        checkIfLowGate d k (d + t.1)
          (by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t)).Nodup := by
      refine (List.nodup_finRange _).map fun t₁ t₂ h ↦ ?_
      have ht := congrArg (fun g ↦ (gateTarget g).1) h
      simp only [checkIfLowGate_def, gateTarget, modCheckIf_def] at ht; exact Fin.ext (by omega)
    let t₀ : Fin (min (2 ^ k) (2 * d - 1) - d) := ⟨m.1, by omega⟩
    let hlt₀ : (d + t₀.1) - d < checkIfQubitCount d k :=
      by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t₀
    rw [foldr_xor_unique _ hnodup _ (checkIfLowGate d k (d + t₀.1) hlt₀)
      (List.mem_map.mpr ⟨t₀, List.mem_finRange t₀, rfl⟩)]
    · have htarg : gateTarget (checkIfLowGate d k (d + t₀.1) hlt₀) = modCheckIf d k m := by
        simp only [checkIfLowGate_def, gateTarget]; congr 1; ext; simp [t₀]
      simp only [gateFiresAt, htarg, decide_true, Bool.true_and]
      have hcc := checkIfLow_ctrlCond hd2 (d + t₀.1) (by omega) hm hlt₀ s hs x hxB
      have heq : d + t₀.1 = d + m.1 := rfl; simpa [heq] using hcc
    · intro g hg hne
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
      have htne : t ≠ t₀ := fun h ↦ hne (by subst h; rfl)
      let hlt : (d + t.1) - d < checkIfQubitCount d k :=
        by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t
      have hmne : (⟨(d + t.1) - d, hlt⟩ : Fin (checkIfQubitCount d k)) ≠ m := fun h ↦ by
        apply htne; apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [Nat.add_sub_cancel_left] at hv; exact hv
      have htarg' : gateTarget (checkIfLowGate d k (d + t.1) hlt) ≠ modCheckIf d k m :=
        (modCheckIf_inj d k).ne hmne
      simp [gateFiresAt, htarg']
  · simp only [hm, ↓reduceIte]
    refine foldr_xor_eq_false _ _ fun g hg ↦ ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    have ht : t.1 < min (2 ^ k) (2 * d - 1) - d := t.isLt
    have hmin1 : min (2 ^ k) (2 * d - 1) ≤ 2 ^ k := Nat.min_le_left _ _
    let hlt : (d + t.1) - d < checkIfQubitCount d k :=
      by simpa only [Nat.add_sub_cancel_left] using checkIfLow_lt d k hk hd1 t
    have hmne : (⟨(d + t.1) - d, hlt⟩ : Fin (checkIfQubitCount d k)) ≠ m := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [Nat.add_sub_cancel_left] at hv; omega
    have htarg' : gateTarget (checkIfLowGate d k (d + t.1) hlt) ≠ modCheckIf d k m :=
      (modCheckIf_inj d k).ne hmne
    simp [gateFiresAt, htarg']

private lemma foldr_modCheckIfHighList {d k : ℕ} (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) (s : ℕ) (hs : s ≤ 2 * (d - 1))
    (x : Fin (nQubits d k) → Bool) (hxB : ∀ j : Fin k, x (modB d k j) = s.testBit j.1)
    (hxC : x (modCarry d k (topCarry k hk)) = decide (2 ^ k ≤ s))
    (m : Fin (checkIfQubitCount d k)) :
    (modCheckIfHighList d k hk).foldr (fun g c ↦ xor (gateFiresAt (modCheckIf d k m) x g) c)
        false =
      if 2 ^ k ≤ d + m.1 then decide (s = d + m.1) else false := by
  have h1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow; have hd2' : 2 ≤ d := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [(Nat.sub_add_cancel hk).symm, pow_succ']
  rw [modCheckIfHighList_def]
  split_ifs with hgt hm hm
  · have hnodup : ((List.finRange (2 * (d - 1) + 1 - 2 ^ k)).map fun t : Fin _ ↦
        checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)).Nodup := by
      refine (List.nodup_finRange _).map fun t₁ t₂ h ↦ ?_
      have ht := congrArg (fun g ↦ (gateTarget g).1) h
      simp only [checkIfHighGate_def, gateTarget, modCheckIf_def] at ht; exact Fin.ext (by omega)
    have hm_lt : m.1 < d - 1 := (checkIfQubitCount_of_gt hgt) ▸ m.isLt
    let t₀ : Fin (2 * (d - 1) + 1 - 2 ^ k) := ⟨d + m.1 - 2 ^ k, by omega⟩
    let hlt₀ : (2 ^ k + t₀.1) - d < checkIfQubitCount d k := checkIfHigh_lt d k hgt t₀
    rw [foldr_xor_unique _ hnodup _ (checkIfHighGate d k hk (2 ^ k + t₀.1) hlt₀)
      (List.mem_map.mpr ⟨t₀, List.mem_finRange t₀, rfl⟩)]
    · have htarg : gateTarget (checkIfHighGate d k hk (2 ^ k + t₀.1) hlt₀) = modCheckIf d k m := by
        simp only [checkIfHighGate_def, gateTarget]; congr 1; ext; simp only [t₀]; omega
      have heq : 2 ^ k + t₀.1 = d + m.1 := by simp only [t₀]; omega
      simp only [gateFiresAt, htarg, decide_true, Bool.true_and]
      have hcc := checkIfHigh_ctrlCond hk hd2 (2 ^ k + t₀.1) (by omega) (by omega) hlt₀ s hs x
        hxB hxC
      simpa [heq] using hcc
    · intro g hg hne
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
      have htne : t ≠ t₀ := fun h ↦ hne (by subst h; rfl)
      have hmne : (⟨(2 ^ k + t.1) - d, checkIfHigh_lt d k hgt t⟩ :
          Fin (checkIfQubitCount d k)) ≠ m := fun h ↦ by
        apply htne; apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [t₀] at hv ⊢; omega
      have htarg' :
          gateTarget (checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)) ≠
            modCheckIf d k m := (modCheckIf_inj d k).ne hmne
      simp [gateFiresAt, htarg']
  · refine foldr_xor_eq_false _ _ fun g hg ↦ ?_
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
    have hmne : (⟨(2 ^ k + t.1) - d, checkIfHigh_lt d k hgt t⟩ :
        Fin (checkIfQubitCount d k)) ≠ m := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only at hv; omega
    have htarg' :
        gateTarget (checkIfHighGate d k hk (2 ^ k + t.1) (checkIfHigh_lt d k hgt t)) ≠
          modCheckIf d k m := (modCheckIf_inj d k).ne hmne
    simp [gateFiresAt, htarg']
  · have hm_lt : m.1 < d - 2 := (checkIfQubitCount_of_le (Nat.le_of_not_lt hgt)) ▸ m.isLt; omega
  · rfl

private lemma circuitEquiv_modCheckIfCircuit {d k : ℕ} (hk : 1 ≤ k)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) (a b : ℕ) (ha : a < d) (hb : b < d) :
    let x₁ := QuantumInformation.circuitEquiv (modRCACircuit d k) (moduloAdderInit d k a b)
    let x₂ := QuantumInformation.circuitEquiv (modCheckIfCircuit d k) x₁
    (∀ j : Fin k, x₂ (modA d k j) = a.testBit j.1) ∧
      (∀ j : Fin k, x₂ (modB d k j) = (a + b).testBit j.1) ∧
      (∀ j : Fin k, x₂ (modCarry d k j) =
        decide (2 ^ (j.1 + 1) ≤ a % 2 ^ (j.1 + 1) + b % 2 ^ (j.1 + 1))) ∧
      (∀ m : Fin (checkIfQubitCount d k), x₂ (modCheckIf d k m) = decide (a + b = d + m.1)) := by
  intro x₁ x₂
  obtain ⟨hx1A, hx1B, hx1C, hx1M⟩ := circuitEquiv_modRCACircuit (d := d) hk a b
  have hx1A' : ∀ j : Fin k, x₁ (modA d k j) = a.testBit j.1 := hx1A
  have hx1B' : ∀ j : Fin k, x₁ (modB d k j) = (a + b).testBit j.1 := hx1B
  have hx1C' : ∀ j : Fin k, x₁ (modCarry d k j) =
      decide (2 ^ (j.1 + 1) ≤ a % 2 ^ (j.1 + 1) + b % 2 ^ (j.1 + 1)) := hx1C
  have hx1M' : ∀ m : Fin (checkIfQubitCount d k), x₁ (modCheckIf d k m) = false := hx1M
  obtain ⟨hpres, hxor⟩ :=
    circuitEquiv_of_gateControlsIn (modCheckIfCircuit_gateControlsIn hk hd1) x₁
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun m ↦ ?_⟩
  · change QuantumInformation.circuitEquiv (modCheckIfCircuit d k) x₁ (modA d k j) = _
    rw [hxor (modA d k j), hx1A' j]
    have hfold : (modCheckIfCircuit d k).foldr (fun g c ↦ xor (gateFiresAt (modA d k j) x₁ g) c)
        false = false := by
      refine foldr_xor_eq_false _ _ fun g hg ↦ ?_
      rw [modCheckIfCircuit_def d k hk hd1, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [modCheckIfLowList_def, List.mem_map] at hg; obtain ⟨t, _, rfl⟩ := hg
        simp [gateFiresAt, gateTarget, checkIfLowGate_def, (modA_ne_modCheckIf d k j _).symm]
      · rw [modCheckIfHighList_def] at hg; split_ifs at hg
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
          simp [gateFiresAt, gateTarget, checkIfHighGate_def, (modA_ne_modCheckIf d k j _).symm]
        · simp at hg
    rw [hfold, Bool.xor_false]
  · change QuantumInformation.circuitEquiv (modCheckIfCircuit d k) x₁ (modB d k j) = _
    rw [← hx1B' j]
    exact hpres _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · change QuantumInformation.circuitEquiv (modCheckIfCircuit d k) x₁ (modCarry d k j) = _
    rw [← hx1C' j]
    exact hpres _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · change QuantumInformation.circuitEquiv (modCheckIfCircuit d k) x₁ (modCheckIf d k m) = _
    rw [hxor (modCheckIf d k m), hx1M' m, Bool.false_xor, modCheckIfCircuit_def d k hk hd1,
      List.foldr_append, foldr_xor_acc (modCheckIfLowList d k hk hd1)]
    have hs : a + b ≤ 2 * (d - 1) := by omega
    have hx1C_hi : x₁ (modCarry d k (topCarry k hk)) = decide (2 ^ k ≤ a + b) := by
      rw [hx1C' (topCarry k hk)]
      have hk1 : (topCarry k hk).1 + 1 = k := Nat.sub_add_cancel hk
      simp only [hk1, Nat.mod_eq_of_lt (ha.trans_le hd2), Nat.mod_eq_of_lt (hb.trans_le hd2)]
    rw [foldr_modCheckIfLowList hk hd1 hd2 (a + b) hs x₁ hx1B' m,
      foldr_modCheckIfHighList hk hd1 hd2 (a + b) hs x₁ hx1B' hx1C_hi m]
    by_cases hm : d + m.1 < 2 ^ k
    · simp [hm, Nat.not_le.mpr hm]
    · have hm' : 2 ^ k ≤ d + m.1 := Nat.le_of_not_lt hm; simp [hm, hm']

private lemma modConversionCircuit_gateControlsIn {d k : ℕ} (hk : 1 ≤ k)
    (hd1 : 2 ^ (k - 1) < d) :
    let C₃ := Finset.univ.image (modCarry d k) ∪ Finset.univ.image (modCheckIf d k)
    ∀ g ∈ modConversionCircuit d k, gateControlsIn C₃ g := by
  intro C₃ g hg
  rw [modConversionCircuit_def d k hk hd1, List.mem_flatMap] at hg
  obtain ⟨t, _, hg⟩ := hg; rw [convGatesForIndex_def, List.mem_map] at hg
  obtain ⟨j, _, rfl⟩ := hg
  refine ⟨?_, ?_⟩
  · rw [convFlagQubit_def]; split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  · simp only [C₃, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨fun j' h ↦ modB_ne_modCarry d k j j' h.symm,
      fun m h ↦ modB_ne_modCheckIf d k j m h.symm⟩

private lemma convFlagQubit_eval {d k : ℕ} (hk : 1 ≤ k) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) (a b : ℕ) (ha : a < d) (hb : b < d)
    (x₂ : Fin (nQubits d k) → Bool)
    (hx2C : ∀ j : Fin k, x₂ (modCarry d k j) =
      decide (2 ^ (j.1 + 1) ≤ a % 2 ^ (j.1 + 1) + b % 2 ^ (j.1 + 1)))
    (hx2M : ∀ m : Fin (checkIfQubitCount d k), x₂ (modCheckIf d k m) = decide (a + b = d + m.1))
    (t : Fin (2 * (d - 1) + 1 - d)) :
    x₂ (convFlagQubit d k hk hd1 t) = decide (a + b = d + t.1) := by
  rw [convFlagQubit_def]; split_ifs with h
  · obtain ⟨h2d, hdt⟩ := h
    have htop : (⟨k - 1, Nat.sub_lt hk (by decide)⟩ : Fin k) = topCarry k hk := rfl
    rw [htop, hx2C (topCarry k hk)]
    have hk1 : (topCarry k hk).1 + 1 = k := Nat.sub_add_cancel hk
    simp only [hk1, Nat.mod_eq_of_lt (ha.trans_le hd2), Nat.mod_eq_of_lt (hb.trans_le hd2)]
    have hab : a + b ≤ 2 * (d - 1) := by omega
    exact decide_eq_decide.mpr (by omega)
  · rw [hx2M]

private lemma fin_nQubits_cases {d k : ℕ} (q : Fin (nQubits d k)) :
    (∃ j : Fin k, q = modA d k j) ∨ (∃ j : Fin k, q = modB d k j) ∨
      (∃ j : Fin k, q = modCarry d k j) ∨
      (∃ m : Fin (checkIfQubitCount d k), q = modCheckIf d k m) := by
  by_cases h1 : q.1 < k
  · exact Or.inl ⟨⟨q.1, h1⟩, Fin.ext (by simp [modA_def])⟩
  · by_cases h2 : q.1 < 2 * k
    · exact Or.inr (Or.inl ⟨⟨q.1 - k, by omega⟩, Fin.ext (by simp [modB_def]; omega)⟩)
    · by_cases h3 : q.1 < 3 * k
      · exact Or.inr (Or.inr (Or.inl
          ⟨⟨q.1 - 2 * k, by omega⟩, Fin.ext (by simp [modCarry_def]; omega)⟩))
      · have hq : q.1 < 3 * k + checkIfQubitCount d k := q.isLt
        exact Or.inr (Or.inr (Or.inr
          ⟨⟨q.1 - 3 * k, by omega⟩, Fin.ext (by simp [modCheckIf_def]; omega)⟩))

private lemma circuitEquiv_modConversionCircuit {d k : ℕ} (hk : 1 ≤ k)
    (hd1 : 2 ^ (k - 1) < d) (hd2 : d ≤ 2 ^ k) (a b : ℕ) (ha : a < d) (hb : b < d) :
    let x₁ := QuantumInformation.circuitEquiv (modRCACircuit d k) (moduloAdderInit d k a b)
    let x₂ := QuantumInformation.circuitEquiv (modCheckIfCircuit d k) x₁
    let x₃ := QuantumInformation.circuitEquiv (modConversionCircuit d k) x₂
    x₃ = moduloAdderOut d k a b := by
  intro x₁ x₂ x₃
  obtain ⟨hx2A, hx2B, hx2C, hx2M⟩ := circuitEquiv_modCheckIfCircuit hk hd1 hd2 a b ha hb
  have hx2A' : ∀ j : Fin k, x₂ (modA d k j) = a.testBit j.1 := hx2A
  have hx2B' : ∀ j : Fin k, x₂ (modB d k j) = (a + b).testBit j.1 := hx2B
  have hx2C' : ∀ j : Fin k, x₂ (modCarry d k j) =
      decide (2 ^ (j.1 + 1) ≤ a % 2 ^ (j.1 + 1) + b % 2 ^ (j.1 + 1)) := hx2C
  have hx2M' : ∀ m : Fin (checkIfQubitCount d k),
      x₂ (modCheckIf d k m) = decide (a + b = d + m.1) := hx2M
  obtain ⟨hpres, hxor⟩ :=
    circuitEquiv_of_gateControlsIn (modConversionCircuit_gateControlsIn hk hd1) x₂
  ext q
  rcases fin_nQubits_cases q with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨m, rfl⟩
  · change QuantumInformation.circuitEquiv (modConversionCircuit d k) x₂ (modA d k j) = _
    rw [moduloAdderOut_modA, hxor (modA d k j), hx2A' j]
    have hfold : (modConversionCircuit d k).foldr
        (fun g c ↦ xor (gateFiresAt (modA d k j) x₂ g) c) false = false := by
      refine foldr_xor_eq_false _ _ fun g hg ↦ ?_
      rw [modConversionCircuit_def d k hk hd1, List.mem_flatMap] at hg; obtain ⟨t, _, hg⟩ := hg
      rw [convGatesForIndex_def, List.mem_map] at hg; obtain ⟨j', _, rfl⟩ := hg
      simp [gateFiresAt, gateTarget, (modA_ne_modB d k j j').symm]
    rw [hfold, Bool.xor_false]
  · change QuantumInformation.circuitEquiv (modConversionCircuit d k) x₂ (modB d k j) = _
    rw [moduloAdderOut_modB, hxor (modB d k j), hx2B' j, modConversionCircuit_def d k hk hd1,
      foldr_xor_flatMap]
    have hbit_mod : (a + b).testBit j.1 = ((a + b) % 2 ^ k).testBit j.1 := by
      have h := Nat.testBit_mod_two_pow (a + b) k j.1
      rw [decide_eq_true j.isLt, Bool.true_and] at h; exact h.symm
    have hzero_of_ne : ∀ t : Fin (2 * (d - 1) + 1 - d), a + b ≠ d + t.1 →
        (convGatesForIndex d k hk hd1 t).foldr
          (fun g acc ↦ xor (gateFiresAt (modB d k j) x₂ g) acc) false = false := fun t hne ↦
      foldr_xor_eq_false _ _ fun g hg ↦ by
        rw [convGatesForIndex_def, List.mem_map] at hg; obtain ⟨j', _, rfl⟩ := hg
        have hflag : x₂ (convFlagQubit d k hk hd1 t) = false := by
          rw [convFlagQubit_eval hk hd1 hd2 a b ha hb x₂ hx2C' hx2M' t]; simp [hne]
        simp [gateFiresAt, gateCond, hflag]
    by_cases hab_lt : a + b < d
    · rw [foldr_xor_eq_false _ _ (fun t _ ↦ hzero_of_ne t (by omega)), Bool.xor_false,
        Nat.mod_eq_of_lt hab_lt]
    · have hab_ge : d ≤ a + b := Nat.le_of_not_lt hab_lt
      have hab_le : a + b ≤ 2 * (d - 1) := by omega
      let t₀ : Fin (2 * (d - 1) + 1 - d) := ⟨a + b - d, by omega⟩
      have hdt₀ : d + t₀.1 = a + b := by simp only [t₀]; omega
      rw [foldr_xor_unique _ (List.nodup_finRange _) _ t₀ (List.mem_finRange t₀)
        (fun t _ ht ↦ hzero_of_ne t (fun h ↦ ht (Fin.ext (by simp only [t₀]; omega))))]
      by_cases hbit_eq : ((a + b) % 2 ^ k).testBit j.1 = ((a + b) % d).testBit j.1
      · have hzero0 : (convGatesForIndex d k hk hd1 t₀).foldr
            (fun g acc ↦ xor (gateFiresAt (modB d k j) x₂ g) acc) false = false :=
          foldr_xor_eq_false _ _ fun g hg ↦ by
            rw [convGatesForIndex_def, List.mem_map] at hg; obtain ⟨j', hj', rfl⟩ := hg
            simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and] at hj'
            rw [hdt₀] at hj'
            have hj_ne : j' ≠ j := fun h ↦ hj' (h ▸ hbit_eq)
            have hb_ne : modB d k j' ≠ modB d k j := (modB_inj d k).ne hj_ne
            simp [gateFiresAt, gateTarget, hb_ne]
        rw [hzero0, Bool.xor_false, hbit_mod, hbit_eq]
      · let g₀ : QuantumInformation.QuantumGateOp (nQubits d k) :=
          .cx (convFlagQubit d k hk hd1 t₀) (modB d k j) (convFlagQubit_ne_modB d k hk hd1 t₀ j)
        have hnodup₀ : (convGatesForIndex d k hk hd1 t₀).Nodup := by
          rw [convGatesForIndex_def]
          exact ((List.nodup_finRange k).filter _).map fun j₁ j₂ h ↦
            modB_inj d k (congrArg gateTarget h)
        have hg₀_mem : g₀ ∈ convGatesForIndex d k hk hd1 t₀ := by
          rw [convGatesForIndex_def]; refine List.mem_map.mpr ⟨j, ?_, rfl⟩
          simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, hdt₀]
          exact hbit_eq
        have huniq₀ : ∀ g ∈ convGatesForIndex d k hk hd1 t₀, g ≠ g₀ →
            gateFiresAt (modB d k j) x₂ g = false := fun g hg hne ↦ by
          rw [convGatesForIndex_def, List.mem_map] at hg; obtain ⟨j', _, rfl⟩ := hg
          have hj_ne : j' ≠ j := fun h ↦ hne (by subst h; rfl)
          have hb_ne : modB d k j' ≠ modB d k j := (modB_inj d k).ne hj_ne
          simp [gateFiresAt, gateTarget, hb_ne]
        rw [foldr_xor_unique _ hnodup₀ _ g₀ hg₀_mem huniq₀]
        have hfire : gateFiresAt (modB d k j) x₂ g₀ = true := by
          simp only [g₀, gateFiresAt, gateTarget, gateCond, decide_true, Bool.true_and]
          rw [convFlagQubit_eval hk hd1 hd2 a b ha hb x₂ hx2C' hx2M' t₀, hdt₀]; simp
        rw [hfire, Bool.xor_true, hbit_mod]
        cases h1 : ((a + b) % 2 ^ k).testBit j.1 <;> cases h2 : ((a + b) % d).testBit j.1
        · exact absurd (h1.trans h2.symm) hbit_eq
        · rfl
        · rfl
        · exact absurd (h1.trans h2.symm) hbit_eq
  · rw [moduloAdderOut_modCarry, ← hx2C' j]
    exact hpres _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · rw [moduloAdderOut_modCheckIf, ← hx2M' m]
    exact hpres _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))

/-- **Computational-Basis Unitary Correctness of the Qubit Modulo Adder**: for all $d \ge 2$ and
$k$ with $2^{k-1} < d \le 2^k$, and all $a, b < d$, executing `moduloAdderCircuit d k` on
$| \mathrm{moduloAdderInit}(d, k, a, b) \rangle$ yields
$| \mathrm{moduloAdderOut}(d, k, a, b) \rangle$. -/
theorem moduloAdderCircuit_ket (d k : ℕ) (hd : 2 ≤ d) (hd1 : 2 ^ (k - 1) < d)
    (hd2 : d ≤ 2 ^ k) (a b : ℕ) (ha : a < d) (hb : b < d) :
    QuantumInformation.circuitUnitary (moduloAdderCircuit d k)
        (QuantumInformation.ket (moduloAdderInit d k a b)) =
      QuantumInformation.ket (moduloAdderOut d k a b) := by
  have hk : 1 ≤ k := by
    by_contra h; obtain rfl : k = 0 := by omega
    simp only [pow_zero] at hd2; omega
  rw [moduloAdderCircuit_def, QuantumInformation.circuitUnitary_append,
    QuantumInformation.circuitUnitary_append, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, QuantumInformation.circuitUnitary_ket,
    QuantumInformation.circuitUnitary_ket, QuantumInformation.circuitUnitary_ket,
    circuitEquiv_modConversionCircuit hk hd1 hd2 a b ha hb]

/-- Decoding the output register $B$ of `moduloAdderOut d k a b` via
`InformationTheory.natOfBitVec` recovers $(a + b) \bmod d$ whenever $2 \le d \le 2^k$. -/
theorem moduloAdderOut_natOfBitVec_modB (d k a b : ℕ) (hd : 2 ≤ d) (hd2 : d ≤ 2 ^ k) :
    InformationTheory.natOfBitVec (fun j : Fin k ↦ moduloAdderOut d k a b (modB d k j)) =
      (a + b) % d := by
  have hvec : (fun j : Fin k ↦ moduloAdderOut d k a b (modB d k j)) =
      InformationTheory.bitVecOfNat k ((a + b) % d) := by ext j; simp
  rw [hvec, InformationTheory.natOfBitVec_bitVecOfNat]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt (a + b) (by omega)).trans_le hd2)

/-- Register $A$ is preserved identically between `moduloAdderInit d k a b` and
`moduloAdderOut d k a b`. -/
theorem moduloAdderOut_modA_eq_init (d k a b : ℕ) (j : Fin k) :
    moduloAdderOut d k a b (modA d k j) = moduloAdderInit d k a b (modA d k j) := by simp

end ModuloAdderSemantics

end Papers.arxiv_2206_03712
