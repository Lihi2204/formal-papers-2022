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

public import Papers.arxiv_2211_07691.LargeDegreeSML
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP

/-!
# Ripple-Carry Binary Horner Witness Circuit for Appendix E

Supporting binary arithmetic, ripple-carry adder indicators, and polynomial-size arithmetic circuit
synthesis for the `VNP K` membership proof of Appendix E (`app_sml.tex:9-21`) of
`arXiv:2211.07691` over **every** field `K` (including characteristic
`2`):

- `bitMatch`, `fullAdderIndicator`, `bitsToNat`, `ripple_adder_spec`, `exists_ripple_adder`:
  binary representation and exact ripple-carry adder specification.
- `SMLWitnessIdx`, `smlVNPWitnessFun`, `smlVNPWitnessPoly`, `smlWitnessCost`: the witness
  polynomial checking `rank_A(m_+) = rank_B(m_-)` via ripple-carry binary Horner evaluation over
  `{0, 1}` witnesses.
- `synth_smlVNPWitnessFun` and `totalDegree_smlVNPWitnessPoly_le`: polynomial synthesis cost and
  total-degree bounds for `VP.of_synthesis`.
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Arithmetic-circuit synthesis helpers over `Cslib.Circuits.arithSignature K` -/

section SynthesisHelpers

variable {K : Type*} [Field K]

private theorem synth_const_poly {m : ℕ} (a : K) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) (inputs m)
      {fun _ => C a} 1 :=
  Synthesis.arith_const a

private theorem synth_input_poly {m : ℕ} (i : Fin m) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)) (inputs m)
      {fun x => x i} 0 :=
  Synthesis.of_mem ⟨i, rfl⟩

private theorem synth_add_poly {m c₁ c₂ : ℕ}
    {f g : (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K}
    (hf : Synthesis (arithInterpretationWith K C) (inputs m) {f} c₁)
    (hg : Synthesis (arithInterpretationWith K C) (inputs m) {g} c₂) :
    Synthesis (arithInterpretationWith K C) (inputs m) {fun x => f x + g x} (c₁ + c₂ + 1) := by
  have h1 := hf.union hg
  have h2 : Synthesis (arithInterpretationWith K C) (inputs m ∪ ({f} ∪ {g}))
      {fun x => f x + g x} 1 :=
    Synthesis.arith_add (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
  exact h1.trans h2

private theorem synth_mul_poly {m c₁ c₂ : ℕ}
    {f g : (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K}
    (hf : Synthesis (arithInterpretationWith K C) (inputs m) {f} c₁)
    (hg : Synthesis (arithInterpretationWith K C) (inputs m) {g} c₂) :
    Synthesis (arithInterpretationWith K C) (inputs m) {fun x => f x * g x} (c₁ + c₂ + 1) := by
  have h1 := hf.union hg
  have h2 : Synthesis (arithInterpretationWith K C) (inputs m ∪ ({f} ∪ {g}))
      {fun x => f x * g x} 1 :=
    Synthesis.arith_mul (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      (Set.mem_union_right _ (Set.mem_union_right _ rfl))
  exact h1.trans h2

private theorem synth_sub_one_poly {m c : ℕ}
    {f : (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K}
    (hf : Synthesis (arithInterpretationWith K C) (inputs m) {f} c) :
    Synthesis (arithInterpretationWith K C) (inputs m) {fun x => 1 - f x} (c + 4) := by
  have hneg := synth_mul_poly (synth_const_poly (K := K) (m := m) (-1)) hf
  have hadd := synth_add_poly (synth_const_poly (K := K) (m := m) 1) hneg
  have heq : (fun x : Fin m → MvPolynomial (Fin m) K => C (1 : K) + C (-1 : K) * f x) =
      fun x => 1 - f x := funext fun x => by simp [sub_eq_add_neg]
  rw [heq] at hadd
  exact hadd.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem synth_finset_sum_poly {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K) (cost : ι → ℕ)
    (hf : ∀ i ∈ s, Synthesis (arithInterpretationWith K C) (inputs m) {f i} (cost i)) :
    Synthesis (arithInterpretationWith K C) (inputs m)
      {fun x => ∑ i ∈ s, f i x} (1 + ∑ i ∈ s, (cost i + 1)) := by
  have h0 : Synthesis (arithInterpretationWith K C) (inputs m)
      {fun _ : Fin m → MvPolynomial (Fin m) K => (0 : MvPolynomial (Fin m) K)} 1 := by
    simpa using synth_const_poly (K := K) (m := m) 0
  refine h0.trans ?_
  exact Synthesis.arith_sum s f cost (Set.mem_union_right _ rfl) fun i hi =>
    (hf i hi).mono Set.subset_union_left Set.Subset.rfl le_rfl

private theorem synth_finset_prod_poly {ι : Type*} {m : ℕ} (s : Finset ι)
    (f : ι → (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K) (cost : ι → ℕ)
    (hf : ∀ i ∈ s, Synthesis (arithInterpretationWith K C) (inputs m) {f i} (cost i)) :
    Synthesis (arithInterpretationWith K C) (inputs m)
      {fun x => ∏ i ∈ s, f i x} (1 + ∑ i ∈ s, (cost i + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using synth_const_poly (K := K) (m := m) 1
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := synth_mul_poly h1 h2
    have heq : (fun x : Fin m → MvPolynomial (Fin m) K => f a x * ∏ i ∈ s, f i x) =
        fun x => ∏ i ∈ insert a s, f i x :=
      funext fun x => (Finset.prod_insert (f := fun i => f i x) ha).symm
    rw [heq] at hmul
    rw [Finset.sum_insert ha]
    exact hmul.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem totalDegree_finset_sum_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (totalDegree_add _ _).trans (max_le_max le_rfl ih)

private theorem totalDegree_finset_prod_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

end SynthesisHelpers

/-! ### Binary arithmetic and ripple-carry adder indicators -/

section BinaryRippleAdder

variable {K : Type*} [Field K]

/-- Indicator `bitMatch b u`: `u` if `b = true`, `1 - u` if `b = false`. -/
@[expose]
def bitMatch {R : Type*} [Ring R] (b : Bool) (u : R) : R :=
  if b then u else 1 - u

theorem bitMatch_bool {R : Type*} [Ring R] (b c : Bool) :
    bitMatch b (if c then (1 : R) else 0) = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [bitMatch]

theorem bitMatch_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (b : Bool) (u : R) :
    f (bitMatch b u) = bitMatch b (f u) := by
  cases b <;> simp [bitMatch]

private theorem synth_bitMatch {m c : ℕ} (b : Bool)
    {f : (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K}
    (hf : Synthesis (arithInterpretationWith K C) (inputs m) {f} c) :
    Synthesis (arithInterpretationWith K C) (inputs m)
      {fun x => bitMatch b (f x)} (c + 4) := by
  cases b
  · exact synth_sub_one_poly hf
  · exact hf.mono Set.Subset.rfl Set.Subset.rfl (by omega)

private theorem totalDegree_bitMatch_le {σ : Type*} (b : Bool) (p : MvPolynomial σ K) :
    (bitMatch b p).totalDegree ≤ max p.totalDegree 0 := by
  cases b
  · dsimp only [bitMatch]
    have hneg : (-p).totalDegree = p.totalDegree := by
      classical
      simp only [totalDegree]
      congr 1
      ext m
      simp
    calc (1 - p).totalDegree = (1 + (-p)).totalDegree := by rw [sub_eq_add_neg]
      _ ≤ max (1 : MvPolynomial σ K).totalDegree (-p).totalDegree := totalDegree_add _ _
      _ ≤ max 0 p.totalDegree := by rw [totalDegree_one, hneg]
      _ = max p.totalDegree 0 := max_comm _ _
  · simp [bitMatch]

/-- Full-adder 5-bit indicator polynomial: evaluates to `1` on Boolean inputs iff
`x + y + cin = z + 2 * cout`, and `0` otherwise (valid in every commutative ring `R`). -/
@[expose]
def fullAdderIndicator {R : Type*} [Ring R] (x y cin z cout : R) : R :=
  ∑ a : Bool × Bool × Bool,
    let sum := a.1.toNat + a.2.1.toNat + a.2.2.toNat
    bitMatch a.1 x * bitMatch a.2.1 y * bitMatch a.2.2 cin *
      bitMatch (sum % 2 == 1) z * bitMatch (sum / 2 == 1) cout

theorem fullAdderIndicator_bool {R : Type*} [Ring R] (x y cin z cout : Bool) :
    fullAdderIndicator (if x then (1 : R) else 0) (if y then 1 else 0)
      (if cin then 1 else 0) (if z then 1 else 0) (if cout then 1 else 0) =
      if x.toNat + y.toNat + cin.toNat = z.toNat + 2 * cout.toNat then 1 else 0 := by
  dsimp only [fullAdderIndicator]
  rw [Finset.sum_eq_single (x, y, cin)]
  · simp only [bitMatch_bool, ↓reduceIte, one_mul]
    cases x <;> cases y <;> cases cin <;> cases z <;> cases cout <;> simp
  · rintro ⟨a1, a2, a3⟩ _ hne
    simp only [bitMatch_bool]
    have hnot : ¬ (a1 = x ∧ a2 = y ∧ a3 = cin) := fun ⟨h1, h2, h3⟩ =>
      hne (by subst h1 h2 h3; rfl)
    by_cases h1 : a1 = x <;> by_cases h2 : a2 = y <;> by_cases h3 : a3 = cin <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fullAdderIndicator_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (x y cin z cout : R) :
    f (fullAdderIndicator x y cin z cout) =
      fullAdderIndicator (f x) (f y) (f cin) (f z) (f cout) := by
  unfold fullAdderIndicator
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [map_mul, bitMatch_map]

private theorem synth_fullAdderIndicator {m : ℕ}
    {fx fy fcin fz fcout : (Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K}
    (hx : Synthesis (arithInterpretationWith K C) (inputs m) {fx} 1)
    (hy : Synthesis (arithInterpretationWith K C) (inputs m) {fy} 1)
    (hcin : Synthesis (arithInterpretationWith K C) (inputs m) {fcin} 1)
    (hz : Synthesis (arithInterpretationWith K C) (inputs m) {fz} 1)
    (hcout : Synthesis (arithInterpretationWith K C) (inputs m) {fcout} 1) :
    Synthesis (arithInterpretationWith K C) (inputs m)
      {fun v => fullAdderIndicator (fx v) (fy v) (fcin v) (fz v) (fcout v)} 241 := by
  have hterm : ∀ a ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
      Synthesis (arithInterpretationWith K C) (inputs m)
        {fun v =>
          let sum := a.1.toNat + a.2.1.toNat + a.2.2.toNat
          bitMatch a.1 (fx v) * bitMatch a.2.1 (fy v) * bitMatch a.2.2 (fcin v) *
            bitMatch (sum % 2 == 1) (fz v) * bitMatch (sum / 2 == 1) (fcout v)} 29 := by
    intro a _
    have h1 := synth_mul_poly (synth_bitMatch a.1 hx) (synth_bitMatch a.2.1 hy)
    have h2 := synth_mul_poly h1 (synth_bitMatch a.2.2 hcin)
    have h3 := synth_mul_poly h2
      (synth_bitMatch ((a.1.toNat + a.2.1.toNat + a.2.2.toNat) % 2 == 1) hz)
    have h4 := synth_mul_poly h3
      (synth_bitMatch ((a.1.toNat + a.2.1.toNat + a.2.2.toNat) / 2 == 1) hcout)
    exact h4.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hsum := synth_finset_sum_poly (Finset.univ : Finset (Bool × Bool × Bool))
    (fun a v =>
      let sum := a.1.toNat + a.2.1.toNat + a.2.2.toNat
      bitMatch a.1 (fx v) * bitMatch a.2.1 (fy v) * bitMatch a.2.2 (fcin v) *
        bitMatch (sum % 2 == 1) (fz v) * bitMatch (sum / 2 == 1) (fcout v))
    (fun _ => 29) hterm
  exact hsum.mono Set.Subset.rfl Set.Subset.rfl (by decide)

private theorem totalDegree_fullAdderIndicator_le {σ : Type*}
    {x y cin z cout : MvPolynomial σ K}
    (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) (hcin : cin.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) (hcout : cout.totalDegree ≤ 1) :
    (fullAdderIndicator x y cin z cout).totalDegree ≤ 5 := by
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun a _ => ?_)
  dsimp only
  have hb1 : (bitMatch a.1 x).totalDegree ≤ 1 := (totalDegree_bitMatch_le _ _).trans (by omega)
  have hb2 : (bitMatch a.2.1 y).totalDegree ≤ 1 := (totalDegree_bitMatch_le _ _).trans (by omega)
  have hb3 : (bitMatch a.2.2 cin).totalDegree ≤ 1 := (totalDegree_bitMatch_le _ _).trans (by omega)
  have hb4 : (bitMatch ((a.1.toNat + a.2.1.toNat + a.2.2.toNat) % 2 == 1) z).totalDegree ≤ 1 :=
    (totalDegree_bitMatch_le _ _).trans (by omega)
  have hb5 : (bitMatch ((a.1.toNat + a.2.1.toNat + a.2.2.toNat) / 2 == 1) cout).totalDegree ≤ 1 :=
    (totalDegree_bitMatch_le _ _).trans (by omega)
  exact (totalDegree_mul _ _).trans <| Nat.add_le_add
    ((totalDegree_mul _ _).trans <| Nat.add_le_add
      ((totalDegree_mul _ _).trans <| Nat.add_le_add
        ((totalDegree_mul _ _).trans <| Nat.add_le_add hb1 hb2) hb3) hb4) hb5

theorem finset_prod_ite_one_zero {ι R : Type*} [CommRing R] (s : Finset ι)
    (P : ι → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : R) else 0) = if ∀ i ∈ s, P i then 1 else 0 := by
  classical
  split_ifs with hall
  · exact Finset.prod_eq_one fun i hi => by simp [hall i hi]
  · push Not at hall
    obtain ⟨i, hi, hni⟩ := hall
    exact Finset.prod_eq_zero hi (by simp [hni])

/-- Witness-bit index type for the ripple-carry Horner verification of `rankA(m_+) = rankB(m_-)`. -/
abbrev SMLWitnessIdx (h a b : ℕ) : Type :=
  Fin (a * h) ⊕ (Fin b × Fin h) ⊕ (Fin b × Fin (h + 1) × Fin (a * h)) ⊕
    (Fin b × Fin (h + 1) × Fin (a * h))

theorem card_smlWitnessIdx (h a b : ℕ) :
    Fintype.card (SMLWitnessIdx h a b) =
      a * h + (b * h + (b * ((h + 1) * (a * h)) + b * ((h + 1) * (a * h)))) := by
  simp [SMLWitnessIdx]

/-- Natural number represented by a bit vector `bits : Fin L → Bool` (LSB first). -/
@[expose]
def bitsToNat {L : ℕ} (bits : Fin L → Bool) : ℕ :=
  ∑ t : Fin L, if bits t then 2 ^ t.1 else 0

theorem bitsToNat_eq_sum {L : ℕ} (bits : Fin L → Bool) :
    bitsToNat bits = ∑ t : Fin L, if bits t then 2 ^ t.1 else 0 := rfl

theorem bitsToNat_false {L : ℕ} : bitsToNat (fun _ : Fin L => false) = 0 := by
  simp [bitsToNat]

theorem bitsToNat_lt {L : ℕ} (bits : Fin L → Bool) : bitsToNat bits < 2 ^ L := by
  induction L with
  | zero => simp [bitsToNat]
  | succ L ih =>
    rw [bitsToNat, Fin.sum_univ_castSucc, pow_succ]
    have h1 := ih (fun t : Fin L => bits t.castSucc)
    simp only [bitsToNat, Fin.val_castSucc, Fin.val_last] at h1 ⊢
    split_ifs <;> omega

theorem bitsToNat_nat_testBit {L m : ℕ} (hm : m < 2 ^ L) :
    bitsToNat (fun t : Fin L => m.testBit t.1) = m := by
  induction L generalizing m with
  | zero => simp [bitsToNat]; omega
  | succ L ih =>
    rw [bitsToNat, Fin.sum_univ_succ]
    have hdiv : m / 2 < 2 ^ L := by rw [pow_succ'] at hm; omega
    have hih := ih hdiv
    simp only [bitsToNat, Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_succ,
      pow_succ'] at hih ⊢
    have hmul : ∑ x : Fin L, (if (m / 2).testBit x.1 then 2 * 2 ^ x.1 else 0) =
        2 * ∑ x : Fin L, if (m / 2).testBit x.1 then 2 ^ x.1 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hmul, hih, Nat.testBit_zero]
    have hmod := Nat.div_add_mod m 2
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem bitsToNat_injective {L : ℕ} : Function.Injective (@bitsToNat L) := by
  intro f g h
  induction L with
  | zero => funext i; exact i.elim0
  | succ L ih =>
    simp only [bitsToNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ,
      pow_succ'] at h
    have hsum2 : ∀ u : Fin (L + 1) → Bool,
        ∑ x : Fin L, (if u x.succ then 2 * 2 ^ x.1 else 0) =
          2 * bitsToNat (fun x : Fin L => u x.succ) := fun u => by
      rw [bitsToNat, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hsum2 f, hsum2 g] at h
    have h0 : f 0 = g 0 := by
      cases hf : f 0 <;> cases hg : g 0 <;> simp [hf, hg] at h
      · rfl
      · omega
      · omega
      · rfl
    have hrest : bitsToNat (fun x : Fin L => f x.succ) =
        bitsToNat (fun x : Fin L => g x.succ) := by
      rw [h0] at h; omega
    have hsuff := ih hrest
    funext i
    refine Fin.cases h0 (fun j => congrFun hsuff j) i

theorem ripple_adder_spec {L : ℕ} (x y z c : Fin L → Bool)
    (hc0 : ∀ h0 : 0 < L, c ⟨0, h0⟩ = false)
    (hstep : ∀ t : Fin L,
      (x t).toNat + (y t).toNat + (c t).toNat =
        (z t).toNat + 2 * (if ht : t.1 + 1 < L then (c ⟨t.1 + 1, ht⟩).toNat else 0)) :
    bitsToNat z = bitsToNat x + bitsToNat y ∧
    ∀ t : Fin L, (c t).toNat =
      ((∑ u : Fin t.1, if x ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) +
        (∑ u : Fin t.1, if y ⟨u.1, by omega⟩ then 2 ^ u.1 else 0)) / 2 ^ t.1 := by
  have hprefix : ∀ k (hk : k ≤ L),
      (∑ u : Fin k, if z ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) +
        (if hlt : k < L then (c ⟨k, hlt⟩).toNat else 0) * 2 ^ k =
      (∑ u : Fin k, if x ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) +
        (∑ u : Fin k, if y ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      by_cases h0 : 0 < L
      · simp [hc0 h0]
      · simp [h0]
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hlt_k : k < L := by omega
      simp only [hlt_k, ↓reduceDIte] at hih
      have hst := hstep ⟨k, hlt_k⟩
      have hmul := congrArg (· * 2 ^ k) hst
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hbit : ∀ b : Bool, (if b then 2 ^ k else 0) = b.toNat * 2 ^ k := fun b => by
        cases b <;> simp
      rw [hbit (z ⟨k, hlt_k⟩), hbit (x ⟨k, hlt_k⟩), hbit (y ⟨k, hlt_k⟩), pow_succ']
      linarith
  have hfull := hprefix L le_rfl
  simp only [lt_irrefl, ↓reduceDIte, zero_mul, add_zero] at hfull
  refine ⟨hfull, fun t => ?_⟩
  have ht := hprefix t.1 t.2.le
  simp only [t.2, ↓reduceDIte] at ht
  have hlt_z : (∑ u : Fin t.1, if z ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) < 2 ^ t.1 :=
    bitsToNat_lt (fun u : Fin t.1 => z ⟨u.1, by omega⟩)
  rw [← ht, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t.1), Nat.div_eq_of_lt hlt_z, zero_add]

theorem exists_ripple_adder {L : ℕ} (x y : Fin L → Bool)
    (hsum_lt : bitsToNat x + bitsToNat y < 2 ^ L) :
    let z : Fin L → Bool := fun t => (bitsToNat x + bitsToNat y).testBit t.1
    let c : Fin L → Bool := fun t =>
      decide (0 < ((∑ u : Fin t.1, if x ⟨u.1, by omega⟩ then 2 ^ u.1 else 0) +
        (∑ u : Fin t.1, if y ⟨u.1, by omega⟩ then 2 ^ u.1 else 0)) / 2 ^ t.1)
    (∀ h0 : 0 < L, c ⟨0, h0⟩ = false) ∧
    ∀ t : Fin L,
      (x t).toNat + (y t).toNat + (c t).toNat =
        (z t).toNat + 2 * (if ht : t.1 + 1 < L then (c ⟨t.1 + 1, ht⟩).toNat else 0) := by
  dsimp only
  set S := bitsToNat x + bitsToNat y
  let prefX (k : ℕ) (hk : k ≤ L) : ℕ :=
    ∑ u : Fin k, if x ⟨u.1, by omega⟩ then 2 ^ u.1 else 0
  let prefY (k : ℕ) (hk : k ≤ L) : ℕ :=
    ∑ u : Fin k, if y ⟨u.1, by omega⟩ then 2 ^ u.1 else 0
  have hcarry_le1 : ∀ k (hk : k ≤ L), (prefX k hk + prefY k hk) / 2 ^ k ≤ 1 := fun k hk => by
    have hx := bitsToNat_lt (fun u : Fin k => x ⟨u.1, by omega⟩)
    have hy := bitsToNat_lt (fun u : Fin k => y ⟨u.1, by omega⟩)
    have hlt : prefX k hk + prefY k hk < 2 * 2 ^ k := by
      dsimp only [prefX, prefY, bitsToNat] at *; omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr hlt)
  have hmod_S : ∀ k (hk : k ≤ L), S % 2 ^ k = (prefX k hk + prefY k hk) % 2 ^ k := by
    intro k hk
    have hsplit : ∀ (u : Fin L → Bool), bitsToNat u =
        (∑ i : Fin k, if u ⟨i.1, by omega⟩ then 2 ^ i.1 else 0) +
        2 ^ k * (∑ i : Fin (L - k), if u ⟨k + i.1, by omega⟩ then 2 ^ i.1 else 0) := fun u => by
      dsimp only [bitsToNat]
      have h1 : Finset.univ = (Finset.univ.filter fun i : Fin L => i.1 < k) ∪
          (Finset.univ.filter fun i : Fin L => ¬ i.1 < k) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      rw [h1, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      · symm
        refine Finset.sum_nbij (fun i : Fin k => (⟨i.1, by omega⟩ : Fin L))
          (fun i _ => by simp [i.2])
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin L → ℕ) h))
          (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      · symm
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun i : Fin (L - k) => (⟨k + i.1, by omega⟩ : Fin L))
          (fun i _ => by simp)
          (fun a _ b _ h => Fin.ext (by
            have hv := congrArg (Fin.val : Fin L → ℕ) h
            dsimp only at hv
            omega))
          (fun j hj => by
            have hge : k ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun i _ => by
            by_cases hu : u ⟨k + i.1, by omega⟩ = true
            · simp [hu, pow_add]
            · simp [hu])
    rw [show S = bitsToNat x + bitsToNat y from rfl, hsplit x, hsplit y]
    have hrew : (prefX k hk +
          2 ^ k * ∑ i : Fin (L - k), if x ⟨k + i.1, by omega⟩ then 2 ^ i.1 else 0) +
        (prefY k hk +
          2 ^ k * ∑ i : Fin (L - k), if y ⟨k + i.1, by omega⟩ then 2 ^ i.1 else 0) =
        (prefX k hk + prefY k hk) + 2 ^ k *
          ((∑ i : Fin (L - k), if x ⟨k + i.1, by omega⟩ then 2 ^ i.1 else 0) +
            (∑ i : Fin (L - k), if y ⟨k + i.1, by omega⟩ then 2 ^ i.1 else 0)) := by ring
    rw [hrew, Nat.add_mul_mod_self_left]
  refine ⟨fun h0 => by simp, fun t => ?_⟩
  have hc_val : ∀ k (hk : k ≤ L),
      (decide (0 < (prefX k hk + prefY k hk) / 2 ^ k)).toNat =
        (prefX k hk + prefY k hk) / 2 ^ k := by
    intro k hk
    have hle := hcarry_le1 k hk
    by_cases h0 : (prefX k hk + prefY k hk) / 2 ^ k = 0
    · simp [h0]
    · have hpos : 0 < (prefX k hk + prefY k hk) / 2 ^ k := Nat.pos_of_ne_zero h0
      simp [hpos]; omega
  have hstep_pref : prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2 =
      (prefX t.1 t.2.le + prefY t.1 t.2.le) + ((x t).toNat + (y t).toNat) * 2 ^ t.1 := by
    dsimp only [prefX, prefY]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hbit : ∀ b : Bool, (if b then 2 ^ t.1 else 0) = b.toNat * 2 ^ t.1 := fun b => by
      cases b <;> simp
    rw [hbit (x t), hbit (y t)]
    ring
  have hdiv_step : (prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ t.1 =
      (prefX t.1 t.2.le + prefY t.1 t.2.le) / 2 ^ t.1 + (x t).toNat + (y t).toNat := by
    rw [hstep_pref, Nat.add_mul_div_right _ _ (Nat.two_pow_pos t.1)]; omega
  have hbit_S : (S.testBit t.1).toNat =
      ((prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ t.1) % 2 := by
    have h1 := hmod_S (t.1 + 1) t.2
    have h2 : S / 2 ^ t.1 % 2 = (S % 2 ^ (t.1 + 1)) / 2 ^ t.1 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have h3 : ((prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) % 2 ^ (t.1 + 1)) / 2 ^ t.1 =
        ((prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ t.1) % 2 := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have htb : (S.testBit t.1).toNat = S / 2 ^ t.1 % 2 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ t.1) with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htb, h2, h1, h3]
  have hcarry_next : (if ht : t.1 + 1 < L then
        (decide (0 < (prefX (t.1 + 1) (by omega) +
          prefY (t.1 + 1) (by omega)) / 2 ^ (t.1 + 1))).toNat
      else 0) = (prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ (t.1 + 1) := by
    split_ifs with ht
    · exact hc_val (t.1 + 1) ht.le
    · have hEq : t.1 + 1 = L := by omega
      have hpx : prefX (t.1 + 1) t.2 = bitsToNat x := by
        dsimp only [prefX, bitsToNat]
        exact Fintype.sum_equiv (finCongr hEq) _ _ fun _ => rfl
      have hpy : prefY (t.1 + 1) t.2 = bitsToNat y := by
        dsimp only [prefY, bitsToNat]
        exact Fintype.sum_equiv (finCongr hEq) _ _ fun _ => rfl
      have hlt : prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2 < 2 ^ (t.1 + 1) := by
        rw [hpx, hpy, hEq]; exact hsum_lt
      exact (Nat.div_eq_of_lt hlt).symm
  have hdiv2 : (prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ (t.1 + 1) =
      ((prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ t.1) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hc_val t.1 t.2.le, hbit_S, hcarry_next, hdiv2]
  have hdm := Nat.div_add_mod ((prefX (t.1 + 1) t.2 + prefY (t.1 + 1) t.2) / 2 ^ t.1) 2
  omega

end BinaryRippleAdder

/-! ### Witness polynomial, Boolean sum identity, synthesis, and `VNP K` membership -/

section WitnessAndVNP

/-- Functional witness polynomial evaluator `smlVNPWitnessFun` taking input variables `v`;
applying to `X` produces `smlVNPWitnessPoly`. -/
@[expose]
noncomputable def smlVNPWitnessFun (K : Type*) [Field K] (h d : ℕ)
    (eX : SMLVar h d ≃ Fin (Fintype.card (SMLVar h d)))
    (eW : SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card ≃
      Fin (Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card)))
    (v : Fin (Fintype.card (SMLVar h d) +
      Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card)) →
      MvPolynomial (Fin (Fintype.card (SMLVar h d) +
        Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) K) :
    MvPolynomial (Fin (Fintype.card (SMLVar h d) +
      Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) K :=
  let a := (smlPosBlocks h d).card
  let b := (smlNegBlocks h d).card
  let L := a * h
  let n₀ := smlNegSize h d
  let N := Fintype.card (SMLVar h d)
  let xVar (u : SMLVar h d) := v (Fin.castAdd _ (eX u))
  let wVar (idx : SMLWitnessIdx h a b) := v (Fin.natAdd N (eW idx))
  let eBit (t : Fin L) := wVar (Sum.inl t)
  let vBit (q : Fin b) (t : Fin h) := wVar (Sum.inr (Sum.inl (q, t)))
  let tBit (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
    wVar (Sum.inr (Sum.inr (Sum.inl (q, j, t))))
  let cBit (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
    wVar (Sum.inr (Sum.inr (Sum.inr (q, j, t))))
  let sBit (q : ℕ) (hq : q ≤ b) (t : Fin L) :=
    if hq0 : q = 0 then (0 : MvPolynomial (Fin (N + _)) K)
    else tBit ⟨q - 1, by omega⟩ ⟨h, Nat.lt_succ_self h⟩ t
  let op1 (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
    if hj0 : j.1 = 0 then
      if ht : t.1 < h then vBit q ⟨t.1, ht⟩ else 0
    else tBit q ⟨j.1 - 1, by omega⟩ t
  let op2 (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
    if n₀.testBit j.1 then
      if htj : j.1 ≤ t.1 then sBit q.1 q.2.le ⟨t.1 - j.1, by omega⟩ else 0
    else 0
  let posFactor :=
    ∏ p : Fin a,
      ∑ x : Fin (2 ^ h),
        xVar ⟨(posBlockOrder h d p).1,
          x.cast (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩ *
        ∏ t : Fin h, bitMatch (x.1.testBit t.1)
          (eBit ⟨(a - 1 - p.1) * h + t.1, by
            have h1 : a - 1 - p.1 + 1 ≤ a := by omega
            have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
              rw [add_mul, one_mul]; omega
            exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)
  let negFactor :=
    ∏ q : Fin b,
      ∑ y : Fin n₀,
        xVar ⟨(negBlockOrder h d q).1,
          y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩ *
        ∏ t : Fin h, bitMatch (y.1.testBit t.1) (vBit q t)
  let addFactor :=
    ∏ q : Fin b, ∏ j : Fin (h + 1),
      (if hL0 : 0 < L then bitMatch false (cBit q j ⟨0, hL0⟩) else 1) *
      ∏ t : Fin L,
        fullAdderIndicator (op1 q j t) (op2 q j t) (cBit q j t) (tBit q j t)
          (if ht : t.1 + 1 < L then cBit q j ⟨t.1 + 1, ht⟩ else 0)
  let noOvFactor :=
    ∏ q : Fin b, ∏ j : Fin (h + 1), ∏ t : Fin L,
      if n₀.testBit j.1 ∧ L ≤ t.1 + j.1 then bitMatch false (sBit q.1 q.2.le t) else 1
  let eqFactor :=
    ∏ t : Fin L, (sBit b le_rfl t * eBit t + (1 - sBit b le_rfl t) * (1 - eBit t))
  posFactor * negFactor * addFactor * noOvFactor * eqFactor

/-- Witness polynomial `smlVNPWitnessFun K h d eX eW X` whose Boolean sum over witness variables
equals `rename eX (smlHardPoly K h d)` (`app_sml.tex:9-21`). -/
@[expose]
noncomputable def smlVNPWitnessPoly (K : Type*) [Field K] (h d : ℕ)
    (eX : SMLVar h d ≃ Fin (Fintype.card (SMLVar h d)))
    (eW : SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card ≃
      Fin (Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) :
    MvPolynomial (Fin (Fintype.card (SMLVar h d) +
      Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) K :=
  smlVNPWitnessFun K h d eX eW X

theorem smlVNPWitnessPoly_eq_prod (K : Type*) [Field K] (h d : ℕ)
    (eX : SMLVar h d ≃ Fin (Fintype.card (SMLVar h d)))
    (eW : SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card ≃
      Fin (Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) :
    smlVNPWitnessPoly K h d eX eW =
      let a := (smlPosBlocks h d).card
      let b := (smlNegBlocks h d).card
      let L := a * h
      let n₀ := smlNegSize h d
      let N := Fintype.card (SMLVar h d)
      let xVar (u : SMLVar h d) :=
        (X (Fin.castAdd _ (eX u)) : MvPolynomial (Fin (N + Fintype.card (SMLWitnessIdx h a b))) K)
      let wVar (idx : SMLWitnessIdx h a b) :=
        (X (Fin.natAdd N (eW idx)) : MvPolynomial (Fin (N + Fintype.card (SMLWitnessIdx h a b))) K)
      let eBit (t : Fin L) := wVar (Sum.inl t)
      let vBit (q : Fin b) (t : Fin h) := wVar (Sum.inr (Sum.inl (q, t)))
      let tBit (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
        wVar (Sum.inr (Sum.inr (Sum.inl (q, j, t))))
      let cBit (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
        wVar (Sum.inr (Sum.inr (Sum.inr (q, j, t))))
      let sBit (q : ℕ) (hq : q ≤ b) (t : Fin L) :=
        if hq0 : q = 0 then (0 : MvPolynomial (Fin (N + _)) K)
        else tBit ⟨q - 1, by omega⟩ ⟨h, Nat.lt_succ_self h⟩ t
      let op1 (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
        if _hj0 : j.1 = 0 then
          if ht : t.1 < h then vBit q ⟨t.1, ht⟩ else 0
        else tBit q ⟨j.1 - 1, by omega⟩ t
      let op2 (q : Fin b) (j : Fin (h + 1)) (t : Fin L) :=
        if n₀.testBit j.1 then
          if htj : j.1 ≤ t.1 then sBit q.1 q.2.le ⟨t.1 - j.1, by omega⟩ else 0
        else 0
      (∏ p : Fin a,
        ∑ x : Fin (2 ^ h),
          xVar ⟨(posBlockOrder h d p).1,
            x.cast (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩ *
          ∏ t : Fin h, bitMatch (x.1.testBit t.1)
            (eBit ⟨(a - 1 - p.1) * h + t.1, by
              have h1 : a - 1 - p.1 + 1 ≤ a := by omega
              have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                rw [add_mul, one_mul]; omega
              exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩)) *
      (∏ q : Fin b,
        ∑ y : Fin n₀,
          xVar ⟨(negBlockOrder h d q).1,
            y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩ *
          ∏ t : Fin h, bitMatch (y.1.testBit t.1) (vBit q t)) *
      (∏ q : Fin b, ∏ j : Fin (h + 1),
        (if hL0 : 0 < L then bitMatch false (cBit q j ⟨0, hL0⟩) else 1) *
        ∏ t : Fin L,
          fullAdderIndicator (op1 q j t) (op2 q j t) (cBit q j t) (tBit q j t)
            (if ht : t.1 + 1 < L then cBit q j ⟨t.1 + 1, ht⟩ else 0)) *
      (∏ q : Fin b, ∏ j : Fin (h + 1), ∏ t : Fin L,
        if n₀.testBit j.1 ∧ L ≤ t.1 + j.1 then bitMatch false (sBit q.1 q.2.le t) else 1) *
      (∏ t : Fin L, (sBit b le_rfl t * eBit t + (1 - sBit b le_rfl t) * (1 - eBit t))) := rfl

/-- Explicit polynomial upper bound on the circuit synthesis cost of `smlVNPWitnessFun`. -/
@[expose]
def smlWitnessCost (h d : ℕ) : ℕ :=
  let L := d * h
  (1 + d * (2 + 2 ^ h * (3 + 5 * h))) +
  (1 + d * (2 + 2 ^ h * (3 + 5 * h))) +
  (1 + d * (2 + (h + 1) * (8 + L * 242))) +
  (1 + d * (2 + (h + 1) * (2 + L * 6))) +
  (1 + L * 16) + 4

variable {K : Type*} [Field K]

theorem synth_smlVNPWitnessFun {h d : ℕ} (hh : 15 ≤ h) (hd1 : 1 ≤ d) (hdn : d ≤ 2 ^ h)
    (eX : SMLVar h d ≃ Fin (Fintype.card (SMLVar h d)))
    (eW : SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card ≃
      Fin (Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) :
    Synthesis (arithInterpretationWith K C)
      (inputs (Fintype.card (SMLVar h d) +
        Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card)))
      {smlVNPWitnessFun K h d eX eW} (smlWitnessCost h d) := by
  obtain ⟨_, _, _, hn0_le⟩ := smlNegSize_spec hh hd1 hdn
  let a := (smlPosBlocks h d).card
  let b := (smlNegBlocks h d).card
  let L := a * h
  let n₀ := smlNegSize h d
  let N := Fintype.card (SMLVar h d)
  let M := Fintype.card (SMLWitnessIdx h a b)
  have ha_le : a ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hb_le : b ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hL_le : L ≤ d * h := Nat.mul_le_mul_right h ha_le
  have hzero1 : Synthesis (arithInterpretationWith K C) (inputs (N + M))
      {fun _ => (0 : MvPolynomial (Fin (N + M)) K)} 1 := by
    simpa using synth_const_poly (K := K) (m := N + M) 0
  have hone1 : Synthesis (arithInterpretationWith K C) (inputs (N + M))
      {fun _ => (1 : MvPolynomial (Fin (N + M)) K)} 1 := by
    simpa using synth_const_poly (K := K) (m := N + M) 1
  have hin1 : ∀ i : Fin (N + M),
      Synthesis (arithInterpretationWith K C) (inputs (N + M)) {fun v => v i} 1 := fun i =>
    (synth_input_poly (K := K) i).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  -- Factor 1: `posFactor`
  have hpos : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
      (inputs (N + M))
      {fun v : Fin (N + M) → MvPolynomial (Fin (N + M)) K => ∏ p : Fin a, ∑ x : Fin (2 ^ h),
        v (Fin.castAdd M (eX ⟨(posBlockOrder h d p).1,
          x.cast (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩)) *
        ∏ t : Fin h, bitMatch (x.1.testBit t.1)
          (v (Fin.natAdd N (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
            have h1 : a - 1 - p.1 + 1 ≤ a := by omega
            have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
              rw [add_mul, one_mul]; omega
            exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩))))}
      (1 + d * (2 + 2 ^ h * (3 + 5 * h))) := by
    refine (synth_finset_prod_poly (Finset.univ : Finset (Fin a)) _
      (fun _ => 1 + 2 ^ h * (3 + 5 * h)) fun p _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · refine (synth_finset_sum_poly (Finset.univ : Finset (Fin (2 ^ h))) _
        (fun _ => 2 + 5 * h) fun x _ => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
      refine (synth_mul_poly (c₂ := 1 + h * 5) (synth_input_poly (K := K) _) ?_).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
      exact (synth_finset_prod_poly (Finset.univ : Finset (Fin h)) _
        (fun _ => 4) fun t _ => synth_bitMatch _ (synth_input_poly (K := K) _)).mono
        Set.Subset.rfl Set.Subset.rfl (by simp)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [show 1 + 2 ^ h * (3 + 5 * h) + 1 = 2 + 2 ^ h * (3 + 5 * h) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ha_le) 1
  -- Factor 2: `negFactor`
  have hneg : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
      (inputs (N + M))
      {fun v : Fin (N + M) → MvPolynomial (Fin (N + M)) K => ∏ q : Fin b, ∑ y : Fin n₀,
        v (Fin.castAdd M (eX ⟨(negBlockOrder h d q).1,
          y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩)) *
        ∏ t : Fin h, bitMatch (y.1.testBit t.1)
          (v (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t))))))}
      (1 + d * (2 + 2 ^ h * (3 + 5 * h))) := by
    refine (synth_finset_prod_poly (Finset.univ : Finset (Fin b)) _
      (fun _ => 1 + 2 ^ h * (3 + 5 * h)) fun q _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · refine (synth_finset_sum_poly (Finset.univ : Finset (Fin n₀)) _
        (fun _ => 2 + 5 * h) fun y _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
      · refine (synth_mul_poly (c₂ := 1 + h * 5) (synth_input_poly (K := K) _) ?_).mono
          Set.Subset.rfl Set.Subset.rfl (by omega)
        exact (synth_finset_prod_poly (Finset.univ : Finset (Fin h)) _
          (fun _ => 4) fun t _ => synth_bitMatch _ (synth_input_poly (K := K) _)).mono
          Set.Subset.rfl Set.Subset.rfl (by simp)
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [show 2 + 5 * h + 1 = 3 + 5 * h by omega]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hn0_le) 1
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [show 1 + 2 ^ h * (3 + 5 * h) + 1 = 2 + 2 ^ h * (3 + 5 * h) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb_le) 1
  -- Factor 3: `addFactor`
  have hadd : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
      (inputs (N + M))
      {fun v : Fin (N + M) → MvPolynomial (Fin (N + M)) K => ∏ q : Fin b, ∏ j : Fin (h + 1),
        (if hL0 : 0 < L then bitMatch false (v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr
          (q, j, ⟨0, hL0⟩))))))) else 1) *
        ∏ t : Fin L,
          fullAdderIndicator
            (if hj0 : j.1 = 0 then
              if ht : t.1 < h then v (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩))))) else 0
             else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, ⟨j.1 - 1, by omega⟩, t)))))))
            (if n₀.testBit j.1 then
              if htj : j.1 ≤ t.1 then
                (if hq0 : q.1 = 0 then 0
                 else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                   ⟨h, Nat.lt_succ_self h⟩, ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
              else 0
             else 0)
            (v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t)))))))
            (v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, j, t)))))))
            (if ht : t.1 + 1 < L then
              v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
             else 0)}
      (1 + d * (2 + (h + 1) * (8 + d * h * 242))) := by
    refine (synth_finset_prod_poly (Finset.univ : Finset (Fin b)) _
      (fun _ => 1 + (h + 1) * (8 + d * h * 242)) fun q _ => ?_).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    · refine (synth_finset_prod_poly (Finset.univ : Finset (Fin (h + 1))) _
        (fun _ => 7 + d * h * 242) fun j _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
      · have hc0 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
            (inputs (N + M))
            {fun v => if hL0 : 0 < L then
              bitMatch false (v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr
                (q, j, ⟨0, hL0⟩))))))) else 1} 5 := by
          by_cases hL0 : 0 < L
          · simp only [hL0, ↓reduceDIte]
            exact (synth_bitMatch false (hin1 _)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
          · simp only [hL0, ↓reduceDIte]
            exact hone1.mono Set.Subset.rfl Set.Subset.rfl (by omega)
        refine (synth_mul_poly (c₂ := 1 + L * 242) hc0 ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
        · refine (synth_finset_prod_poly (Finset.univ : Finset (Fin L)) _
            (fun _ => 241) fun t _ => ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
          have hop1 :
              Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
              (inputs (N + M))
              {fun v => if hj0 : j.1 = 0 then
                if ht : t.1 < h then v (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩)))))
                else 0
               else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl
                 (q, ⟨j.1 - 1, by omega⟩, t))))))} 1 := by
            split_ifs
            · exact hin1 _
            · exact hzero1
            · exact hin1 _
          have hop2 :
              Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
              (inputs (N + M))
              {fun v => if n₀.testBit j.1 then
                if htj : j.1 ≤ t.1 then
                  (if hq0 : q.1 = 0 then 0
                   else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                     ⟨h, Nat.lt_succ_self h⟩,
                     ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
                else 0
               else 0} 1 := by
            split_ifs
            · exact hzero1
            · exact hin1 _
            · exact hzero1
            · exact hzero1
          have hcout :
              Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
              (inputs (N + M))
              {fun v => if ht : t.1 + 1 < L then
                v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
               else 0} 1 := by
            split_ifs
            · exact hin1 _
            · exact hzero1
          exact synth_fullAdderIndicator hop1 hop2 (hin1 _) (hin1 _) hcout
        · have := Nat.mul_le_mul_right 242 hL_le
          omega
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [show 7 + d * h * 242 + 1 = 8 + d * h * 242 by omega]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [show 1 + (h + 1) * (8 + d * h * 242) + 1 = 2 + (h + 1) * (8 + d * h * 242) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb_le) 1
  -- Factor 4: `noOvFactor`
  have hnoOv : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
      (inputs (N + M))
      {fun v : Fin (N + M) → MvPolynomial (Fin (N + M)) K => ∏ q : Fin b, ∏ j : Fin (h + 1),
        ∏ t : Fin L,
        if n₀.testBit j.1 ∧ L ≤ t.1 + j.1 then
          bitMatch false (if hq0 : q.1 = 0 then 0
            else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
              ⟨h, Nat.lt_succ_self h⟩, t)))))))
        else 1}
      (1 + d * (2 + (h + 1) * (2 + d * h * 6))) := by
    refine (synth_finset_prod_poly (Finset.univ : Finset (Fin b)) _
      (fun _ => 1 + (h + 1) * (2 + d * h * 6)) fun q _ => ?_).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    · refine (synth_finset_prod_poly (Finset.univ : Finset (Fin (h + 1))) _
        (fun _ => 1 + d * h * 6) fun j _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
      · refine (synth_finset_prod_poly (Finset.univ : Finset (Fin L)) _
          (fun _ => 5) fun t _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
        · split_ifs
          · exact synth_bitMatch false hzero1
          · exact synth_bitMatch false (hin1 _)
          · exact hone1.mono Set.Subset.rfl Set.Subset.rfl (by omega)
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have := Nat.mul_le_mul_right 6 hL_le
          omega
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [show 1 + d * h * 6 + 1 = 2 + d * h * 6 by omega]
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [show 1 + (h + 1) * (2 + d * h * 6) + 1 = 2 + (h + 1) * (2 + d * h * 6) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb_le) 1
  -- Factor 5: `eqFactor`
  have heq : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
      (inputs (N + M))
      {fun v : Fin (N + M) → MvPolynomial (Fin (N + M)) K => ∏ t : Fin L,
        ((if hq0 : b = 0 then 0
          else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
            ⟨h, Nat.lt_succ_self h⟩, t))))))) * v (Fin.natAdd N (eW (Sum.inl t))) +
         (1 - (if hq0 : b = 0 then 0
          else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
            ⟨h, Nat.lt_succ_self h⟩, t)))))))) * (1 - v (Fin.natAdd N (eW (Sum.inl t)))))}
      (1 + d * h * 16) := by
    refine (synth_finset_prod_poly (Finset.univ : Finset (Fin L)) _
      (fun _ => 15) fun t _ => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · have hs : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
          (inputs (N + M))
          {fun v => if hq0 : b = 0 then 0
            else v (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
              ⟨h, Nat.lt_succ_self h⟩, t))))))} 1 := by
        split_ifs
        · exact hzero1
        · exact hin1 _
      have he : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (N + M)) K))
          (inputs (N + M))
          {fun v => v (Fin.natAdd N (eW (Sum.inl t)))} 1 := hin1 _
      have hm1 := synth_mul_poly hs he
      have hm2 := synth_mul_poly (synth_sub_one_poly hs) (synth_sub_one_poly he)
      exact (synth_add_poly hm1 hm2).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have := Nat.mul_le_mul_right 16 hL_le
      omega
  have hm1 := synth_mul_poly hpos hneg
  have hm2 := synth_mul_poly hm1 hadd
  have hm3 := synth_mul_poly hm2 hnoOv
  have hm4 := synth_mul_poly hm3 heq
  exact hm4.mono Set.Subset.rfl Set.Subset.rfl (by dsimp only [smlWitnessCost]; omega)

theorem totalDegree_smlVNPWitnessPoly_le {h d : ℕ}
    (eX : SMLVar h d ≃ Fin (Fintype.card (SMLVar h d)))
    (eW : SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card ≃
      Fin (Fintype.card (SMLWitnessIdx h (smlPosBlocks h d).card (smlNegBlocks h d).card))) :
    (smlVNPWitnessPoly K h d eX eW).totalDegree ≤
      2 * d * (h + 1) + d * (h + 1) * (1 + 6 * (d * h)) + 2 * (d * h) := by
  dsimp only [smlVNPWitnessPoly, smlVNPWitnessFun]
  let a := (smlPosBlocks h d).card
  let b := (smlNegBlocks h d).card
  let L := a * h
  let n₀ := smlNegSize h d
  let N := Fintype.card (SMLVar h d)
  let M := Fintype.card (SMLWitnessIdx h a b)
  have ha_le : a ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hb_le : b ≤ d := (Finset.card_le_univ _).trans (by simp)
  have hL_le : L ≤ d * h := Nat.mul_le_mul_right h ha_le
  have hdegX : ∀ i : Fin (N + M), (X i : MvPolynomial (Fin (N + M)) K).totalDegree ≤ 1 :=
    fun i => (totalDegree_X (R := K) i).le
  have hdeg0 : (0 : MvPolynomial (Fin (N + M)) K).totalDegree ≤ 1 := by simp
  have hdeg1 : (1 : MvPolynomial (Fin (N + M)) K).totalDegree ≤ 1 := by simp
  have hdegBM : ∀ (bit : Bool) (p : MvPolynomial (Fin (N + M)) K),
      p.totalDegree ≤ 1 → (bitMatch bit p).totalDegree ≤ 1 := fun bit p hp =>
    (totalDegree_bitMatch_le bit p).trans (by omega)
  have hd1 : (∏ p : Fin a, ∑ x : Fin (2 ^ h),
      (X (Fin.castAdd M (eX ⟨(posBlockOrder h d p).1,
        x.cast (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩)) :
        MvPolynomial (Fin (N + M)) K) *
      ∏ t : Fin h, bitMatch (x.1.testBit t.1)
        (X (Fin.natAdd N (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
          have h1 : a - 1 - p.1 + 1 ≤ a := by omega
          have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
            rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩))))).totalDegree ≤ d * (h + 1) := by
    refine (totalDegree_finset_prod_le _ _).trans ?_
    calc ∑ p : Fin a, _ ≤ ∑ _p : Fin a, (h + 1) := Finset.sum_le_sum fun p _ =>
          (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun x _ => by
            refine (totalDegree_mul _ _).trans ?_
            have h1 := hdegX (Fin.castAdd M (eX ⟨(posBlockOrder h d p).1,
              x.cast (smlBlockSize_eq_of_mem_pos (posBlockOrder h d p).2).symm⟩))
            have h2 : (∏ t : Fin h, bitMatch (x.1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inl ⟨(a - 1 - p.1) * h + t.1, by
                  have h1 : a - 1 - p.1 + 1 ≤ a := by omega
                  have h2 : (a - 1 - p.1) * h + t.1 < (a - 1 - p.1 + 1) * h := by
                    rw [add_mul, one_mul]; omega
                  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right h h1)⟩))) :
                MvPolynomial (Fin (N + M)) K)).totalDegree ≤ h := by
              refine (totalDegree_finset_prod_le _ _).trans ?_
              calc ∑ t : Fin h, _ ≤ ∑ _t : Fin h, 1 := Finset.sum_le_sum fun t _ =>
                    hdegBM _ _ (hdegX _)
                _ = h := by simp
            omega)
      _ = a * (h + 1) := by simp
      _ ≤ d * (h + 1) := Nat.mul_le_mul_right _ ha_le
  have hd2 : (∏ q : Fin b, ∑ y : Fin n₀,
      (X (Fin.castAdd M (eX ⟨(negBlockOrder h d q).1,
        y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩)) :
        MvPolynomial (Fin (N + M)) K) *
      ∏ t : Fin h, bitMatch (y.1.testBit t.1)
        (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t))))))).totalDegree ≤ d * (h + 1) := by
    refine (totalDegree_finset_prod_le _ _).trans ?_
    calc ∑ q : Fin b, _ ≤ ∑ _q : Fin b, (h + 1) := Finset.sum_le_sum fun q _ =>
          (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun y _ => by
            refine (totalDegree_mul _ _).trans ?_
            have h1 := hdegX (Fin.castAdd M (eX ⟨(negBlockOrder h d q).1,
              y.cast (smlBlockSize_eq_of_mem_neg (negBlockOrder h d q).2).symm⟩))
            have h2 : (∏ t : Fin h, bitMatch (y.1.testBit t.1)
                (X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, t))))) :
                  MvPolynomial (Fin (N + M)) K)).totalDegree ≤ h := by
              refine (totalDegree_finset_prod_le _ _).trans ?_
              calc ∑ t : Fin h, _ ≤ ∑ _t : Fin h, 1 := Finset.sum_le_sum fun t _ =>
                    hdegBM _ _ (hdegX _)
                _ = h := by simp
            omega)
      _ = b * (h + 1) := by simp
      _ ≤ d * (h + 1) := Nat.mul_le_mul_right _ hb_le
  have hd3 : (∏ q : Fin b, ∏ j : Fin (h + 1),
      (if hL0 : 0 < L then bitMatch false (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr
        (q, j, ⟨0, hL0⟩))))))) else (1 : MvPolynomial (Fin (N + M)) K)) *
      ∏ t : Fin L,
        fullAdderIndicator
          (if hj0 : j.1 = 0 then
            if ht : t.1 < h then X (Fin.natAdd N (eW (Sum.inr (Sum.inl (q, ⟨t.1, ht⟩))))) else 0
           else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, ⟨j.1 - 1, by omega⟩, t)))))))
          (if n₀.testBit j.1 then
            if htj : j.1 ≤ t.1 then
              (if hq0 : q.1 = 0 then 0
               else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
                 ⟨h, Nat.lt_succ_self h⟩, ⟨t.1 - j.1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩)))))))
            else 0
           else 0)
          (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, t)))))))
          (X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (q, j, t)))))))
          (if ht : t.1 + 1 < L then
            X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inr (q, j, ⟨t.1 + 1, ht⟩))))))
           else 0)).totalDegree ≤ d * (h + 1) * (1 + 5 * (d * h)) := by
    refine (totalDegree_finset_prod_le _ _).trans ?_
    calc ∑ q : Fin b, _ ≤ ∑ _q : Fin b, (h + 1) * (1 + 5 * (d * h)) :=
          Finset.sum_le_sum fun q _ => (totalDegree_finset_prod_le _ _).trans <| by
            calc ∑ j : Fin (h + 1), _ ≤ ∑ _j : Fin (h + 1), (1 + 5 * (d * h)) :=
                  Finset.sum_le_sum fun j _ => by
                    refine (totalDegree_mul _ _).trans ?_
                    refine Nat.add_le_add ?_ ((totalDegree_finset_prod_le _ _).trans ?_)
                    · split_ifs
                      · exact hdegBM false _ (hdegX _)
                      · exact hdeg1
                    · calc ∑ t : Fin L, _ ≤ ∑ _t : Fin L, 5 := Finset.sum_le_sum fun t _ =>
                            totalDegree_fullAdderIndicator_le
                              (by split_ifs <;> first | exact hdegX _ | exact hdeg0)
                              (by split_ifs <;> first | exact hdegX _ | exact hdeg0)
                              (hdegX _) (hdegX _)
                              (by split_ifs <;> first | exact hdegX _ | exact hdeg0)
                        _ = L * 5 := by simp
                        _ ≤ (d * h) * 5 := Nat.mul_le_mul_right 5 hL_le
                        _ = 5 * (d * h) := mul_comm _ _
              _ = (h + 1) * (1 + 5 * (d * h)) := by simp
      _ = b * ((h + 1) * (1 + 5 * (d * h))) := by simp
      _ ≤ d * ((h + 1) * (1 + 5 * (d * h))) := Nat.mul_le_mul_right _ hb_le
      _ = d * (h + 1) * (1 + 5 * (d * h)) := by ring
  have hd4 : (∏ q : Fin b, ∏ j : Fin (h + 1), ∏ t : Fin L,
      if n₀.testBit j.1 ∧ L ≤ t.1 + j.1 then
        bitMatch false (if hq0 : q.1 = 0 then (0 : MvPolynomial (Fin (N + M)) K)
          else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨q.1 - 1, by omega⟩,
            ⟨h, Nat.lt_succ_self h⟩, t)))))))
      else 1).totalDegree ≤ d * (h + 1) * (d * h) := by
    refine (totalDegree_finset_prod_le _ _).trans ?_
    calc ∑ q : Fin b, _ ≤ ∑ _q : Fin b, (h + 1) * (d * h) := Finset.sum_le_sum fun q _ =>
          (totalDegree_finset_prod_le _ _).trans <| by
            calc ∑ j : Fin (h + 1), _ ≤ ∑ _j : Fin (h + 1), (d * h) := Finset.sum_le_sum fun j _ =>
                  (totalDegree_finset_prod_le _ _).trans <| by
                    calc ∑ t : Fin L, _ ≤ ∑ _t : Fin L, 1 := Finset.sum_le_sum fun t _ => by
                          split_ifs
                          · exact hdegBM false _ hdeg0
                          · exact hdegBM false _ (hdegX _)
                          · exact hdeg1
                      _ = L := by simp
                      _ ≤ d * h := hL_le
              _ = (h + 1) * (d * h) := by simp
      _ = b * ((h + 1) * (d * h)) := by simp
      _ ≤ d * ((h + 1) * (d * h)) := Nat.mul_le_mul_right _ hb_le
      _ = d * (h + 1) * (d * h) := by ring
  have hd5 : (∏ t : Fin L,
      ((if hq0 : b = 0 then (0 : MvPolynomial (Fin (N + M)) K)
        else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
          ⟨h, Nat.lt_succ_self h⟩, t))))))) * X (Fin.natAdd N (eW (Sum.inl t))) +
       (1 - (if hq0 : b = 0 then 0
        else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
          ⟨h, Nat.lt_succ_self h⟩, t)))))))) *
        (1 - X (Fin.natAdd N (eW (Sum.inl t)))))).totalDegree ≤ 2 * (d * h) := by
    refine (totalDegree_finset_prod_le _ _).trans ?_
    calc ∑ t : Fin L, _ ≤ ∑ _t : Fin L, 2 := Finset.sum_le_sum fun t _ => by
          have hs : (if hq0 : b = 0 then (0 : MvPolynomial (Fin (N + M)) K)
            else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
              ⟨h, Nat.lt_succ_self h⟩, t))))))).totalDegree ≤ 1 := by
            split_ifs
            · exact hdeg0
            · exact hdegX _
          have he := hdegX (Fin.natAdd N (eW (Sum.inl t)))
          have h1s : (1 - (if hq0 : b = 0 then (0 : MvPolynomial (Fin (N + M)) K)
            else X (Fin.natAdd N (eW (Sum.inr (Sum.inr (Sum.inl (⟨b - 1, by omega⟩,
              ⟨h, Nat.lt_succ_self h⟩, t)))))))).totalDegree ≤ 1 :=
            hdegBM false _ hs
          have h1e : (1 - (X (Fin.natAdd N (eW (Sum.inl t))) :
              MvPolynomial (Fin (N + M)) K)).totalDegree ≤ 1 :=
            hdegBM false _ he
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · exact (totalDegree_mul _ _).trans (by omega)
          · exact (totalDegree_mul _ _).trans (by omega)
      _ = L * 2 := by simp
      _ ≤ (d * h) * 2 := Nat.mul_le_mul_right 2 hL_le
      _ = 2 * (d * h) := mul_comm _ _
  have hcomb : d * (h + 1) + d * (h + 1) + d * (h + 1) * (1 + 5 * (d * h)) +
      d * (h + 1) * (d * h) + 2 * (d * h) =
      2 * d * (h + 1) + d * (h + 1) * (1 + 6 * (d * h)) + 2 * (d * h) := by ring
  rw [← hcomb]
  exact (totalDegree_mul _ _).trans <| Nat.add_le_add
    ((totalDegree_mul _ _).trans <| Nat.add_le_add
      ((totalDegree_mul _ _).trans <| Nat.add_le_add
        ((totalDegree_mul _ _).trans <| Nat.add_le_add hd1 hd2) hd3) hd4) hd5

end WitnessAndVNP

end Papers.arxiv_2211_07691
