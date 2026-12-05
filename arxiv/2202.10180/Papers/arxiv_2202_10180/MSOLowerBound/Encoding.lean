module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2202_10180.MSOLowerBound.Levels

/-!
# Forward Satisfaction of $\phi_i$ on `encodeUniverse i`

This module proves that `encodeUniverse i` satisfies $\phi_i(0, |\mathrm{enc}_i(V_i)| - 1)$
(`encodeUniverse_satisfiesPhi`, Section 5 of `arXiv:2202.10180v1`) via subword-isomorphism
invariance of $\set_k$, $\sim_k$, $\add_k$, and $V_k$.

## Main declarations

- `Papers.«arxiv-2202.10180».isSetPair_lt_and_mem`
- `Papers.«arxiv-2202.10180».SubwordIso`
- `Papers.«arxiv-2202.10180».subwordIso_isSetPair`
- `Papers.«arxiv-2202.10180».subwordIso_univPair`
- `Papers.«arxiv-2202.10180».SatisfiesPhi`
- `Papers.«arxiv-2202.10180».encodeUniverse_satisfiesPhi`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 5 (`\label{mso}`), lines 446–487: semantics of $\set_i$, $\sim_i$, $\add_i$, $V_i$,
    and $\phi_i(0, |w| - 1)$ on the canonical encoding of $V_i$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Subword Isomorphism and Forward Satisfaction of `msoPhi` on `encodeUniverse` -/

theorem isSetPair_lt_and_mem {w : Word} :
    ∀ {k : ℕ} {L : Fin (k + 1) → Set (Fin w.len)} {x₁ x₂ : Fin w.len},
      IsSetPair w k L x₁ x₂ → x₁ < x₂ ∧ x₁ ∈ L (Fin.last k) ∧ x₂ ∈ L (Fin.last k)
  | 0, _, _, _, h =>
    have h' := (isSetPair_zero _ _ _ _).mp h
    ⟨h'.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
  | _ + 1, _, _, _, h =>
    have h' := (isSetPair_succ _ _ _ _ _).mp h
    ⟨h'.1, h'.2.2.2.1, h'.2.2.2.2.1⟩

private theorem simPair_refl (w : Word) :
    ∀ (k : ℕ) (L : Fin (k + 1) → Set (Fin w.len)) (x₁ x₂ : Fin w.len),
      SimPair w k L x₁ x₂ x₁ x₂
  | 0, _, _, _ => (simPair_zero _ _ _ _ _ _).mpr trivial
  | k + 1, _, _, _ =>
    (simPair_succ _ _ _ _ _ _ _).mpr fun a₁ a₂ ha ↦
      ⟨a₁, a₂, ha, fun h ↦ h, fun h ↦ h, simPair_refl w k _ a₁ a₂⟩

/-- Level-preserving contiguous subword embedding of `(v, Lv)` onto `[x₁, x₂]` of `(w, Lw)`. -/
@[expose] def SubwordIso (v w : Word) (j : ℕ) (Lv : Fin (j + 1) → Set (Fin v.len))
    (Lw : Fin (j + 1) → Set (Fin w.len)) (x₁ x₂ : Fin w.len)
    (hlen : x₁.val + v.len = x₂.val + 1) : Prop :=
  (∀ (p : Fin v.len),
    w.charAt ⟨x₁.val + p.val, by have := x₂.isLt; have := p.isLt; omega⟩ = v.charAt p) ∧
  (∀ (m : Fin (j + 1)) (p : Fin v.len),
    p ∈ Lv m ↔ ⟨x₁.val + p.val, by have := x₂.isLt; have := p.isLt; omega⟩ ∈ Lw m) ∧
  (∀ (m : Fin (j + 1)) (q : Fin w.len),
    x₁.val ≤ q.val → q.val ≤ x₂.val → q ∈ Lw m → ∃ p : Fin v.len, x₁.val + p.val = q.val)

private theorem subwordIso_comp {u v w : Word} {i j : ℕ} (hij : i ≤ j)
    {Lu : Fin (i + 1) → Set (Fin u.len)} {Lv : Fin (j + 1) → Set (Fin v.len)}
    {Lw : Fin (j + 1) → Set (Fin w.len)}
    {p₁ p₂ : Fin v.len} {hp : p₁.val + u.len = p₂.val + 1}
    {x₁ x₂ : Fin w.len} {hx : x₁.val + v.len = x₂.val + 1}
    (h1 : SubwordIso u v i Lu
      (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hij)⟩) p₁ p₂ hp)
    (h2 : SubwordIso v w j Lv Lw x₁ x₂ hx) :
    SubwordIso u w i Lu
      (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hij)⟩)
      ⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩
      ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩
      (by dsimp only; omega) := by
  refine ⟨fun q ↦ ?_, fun m q ↦ ?_, fun m z hz1 hz2 hzm ↦ ?_⟩
  · have hfin : (⟨(⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩ :
        Fin w.len).val + q.val,
        by have := x₂.isLt; have := p₂.isLt; have := q.isLt; dsimp only; omega⟩ : Fin w.len) =
      ⟨x₁.val + (⟨p₁.val + q.val, by have := p₂.isLt; have := q.isLt; omega⟩ : Fin v.len).val,
        by have := x₂.isLt; have := p₂.isLt; have := q.isLt; dsimp only; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin, h2.1, h1.1]
  · have hfin : (⟨(⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩ :
        Fin w.len).val + q.val,
        by have := x₂.isLt; have := p₂.isLt; have := q.isLt; dsimp only; omega⟩ : Fin w.len) =
      ⟨x₁.val + (⟨p₁.val + q.val, by have := p₂.isLt; have := q.isLt; omega⟩ : Fin v.len).val,
        by have := x₂.isLt; have := p₂.isLt; have := q.isLt; dsimp only; omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin, ← h2.2.1, ← h1.2.1]
  · dsimp only at hz1 hz2
    obtain ⟨r, hr⟩ := h2.2.2 ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ hij)⟩ z
      (by omega) (by omega) hzm
    have hr_eq : (⟨x₁.val + r.val, by have := x₂.isLt; have := r.isLt; omega⟩ : Fin w.len) = z :=
      Fin.ext hr
    rw [← hr_eq, ← h2.2.1] at hzm
    obtain ⟨q, hq⟩ := h1.2.2 m r (by omega) (by omega) hzm
    exact ⟨q, by dsimp only; omega⟩

private theorem subwordIso_encodeSet_elem {j : ℕ} {A : HFSet (j + 2)} {a : HFSet (j + 1)}
    (ha : a ∈ A) :
    SubwordIso (encodeSet j a) (encodeSet (j + 1) A) j (canonLevels j a)
      (fun m ↦ canonLevels (j + 1) A m.castSucc)
      ⟨elemStartPos j A a, by
        have hb := elemPos_bounds ha
        have hlt := (Nat.sub_lt (encodeSet (j + 1) A).len_pos Nat.zero_lt_one)
        omega⟩
      ⟨elemEndPos j A a, (elemPos_bounds ha).2.2.trans
        (Nat.sub_lt (encodeSet (j + 1) A).len_pos Nat.zero_lt_one)⟩
      (by
        have hsub := elemEndPos_sub_elemStartPos A a
        have hlen := two_le_len_encodeSet j a
        dsimp only; omega) := by
  have hb := elemPos_bounds ha
  have hsub := elemEndPos_sub_elemStartPos A a
  refine ⟨fun p ↦ charAt_encodeSet_elem ha p, fun m p ↦ ?_, fun m q hq1 hq2 hqm ↦ ?_⟩
  · constructor
    · intro hp
      exact canonLevels_succ_castSucc_mem ha m p hp
    · intro hq
      rw [canonLevels_succ_castSucc] at hq
      obtain ⟨b, hb', k, heq, hk⟩ := hq
      obtain ⟨hab, hpk⟩ := elem_pos_inj ha hb' heq
      subst hab
      have hpk' : p = k := Fin.ext hpk
      rwa [hpk']
  · rw [canonLevels_succ_castSucc] at hqm
    obtain ⟨b, hb', k, heq, _⟩ := hqm
    dsimp only at hq1 hq2
    have hab : a = b := by
      rcases hfSet_lt_trichotomy a b with hlt | rfl | hgt
      · have hsep := elemEndPos_lt_elemStartPos ha hb' hlt; omega
      · rfl
      · have hsep := elemEndPos_lt_elemStartPos hb' ha hgt
        have hsub_b := elemEndPos_sub_elemStartPos A b
        have hlen_b := two_le_len_encodeSet j b
        have hk := k.isLt; omega
    subst hab
    exact ⟨k, heq.symm⟩

theorem subwordIso_isSetPair {v w : Word} {j : ℕ}
    {Lv : Fin (j + 1) → Set (Fin v.len)} {Lw : Fin (j + 1) → Set (Fin w.len)}
    {x₁ x₂ : Fin w.len} {hlen : x₁.val + v.len = x₂.val + 1}
    (hiso : SubwordIso v w j Lv Lw x₁ x₂ hlen) :
    ∀ (k : ℕ) (hk : k < j + 1) (p₁ p₂ : Fin v.len),
      IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩) p₁ p₂ ↔
        IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)
          ⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩
          ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩
  | 0, hk, p₁, p₂ => by
    obtain ⟨hchar, hmem, _⟩ := hiso
    simp only [isSetPair_zero]
    constructor
    · rintro ⟨hlt, hno, hc1, hc2, hm1, hm2⟩
      refine ⟨by change x₁.val + p₁.val < x₁.val + p₂.val; change p₁.val < p₂.val at hlt; omega,
        ?_, (hchar p₁).trans hc1, (hchar p₂).trans hc2, (hmem _ p₁).mp hm1, (hmem _ p₂).mp hm2⟩
      intro z ⟨hz1, hz2⟩
      change x₁.val + p₁.val < z.val at hz1; change z.val < x₁.val + p₂.val at hz2
      let q : Fin v.len := ⟨z.val - x₁.val, by omega⟩
      exact hno q ⟨by change p₁.val < q.val; dsimp only [q]; omega,
        by change q.val < p₂.val; dsimp only [q]; omega⟩
    · rintro ⟨hlt, hno, hc1, hc2, hm1, hm2⟩
      refine ⟨by change p₁.val < p₂.val; change x₁.val + p₁.val < x₁.val + p₂.val at hlt; omega,
        ?_, (hchar p₁).symm.trans hc1, (hchar p₂).symm.trans hc2,
        (hmem _ p₁).mpr hm1, (hmem _ p₂).mpr hm2⟩
      intro q ⟨hq1, hq2⟩
      let z : Fin w.len := ⟨x₁.val + q.val, by have := x₂.isLt; have := q.isLt; omega⟩
      refine hno z ⟨?_, ?_⟩
      · change x₁.val + p₁.val < z.val; dsimp only [z]; change p₁.val < q.val at hq1; omega
      · change z.val < x₁.val + p₂.val; dsimp only [z]; change q.val < p₂.val at hq2; omega
  | k + 1, hk, p₁, p₂ => by
    obtain ⟨hchar, hmem, hall⟩ := hiso
    simp only [isSetPair_succ]
    constructor
    · rintro ⟨hlt, hc1, hc2, hm1, hm2, hno⟩
      refine ⟨by change x₁.val + p₁.val < x₁.val + p₂.val; change p₁.val < p₂.val at hlt; omega,
        (hchar p₁).trans hc1, (hchar p₂).trans hc2, (hmem _ p₁).mp hm1, (hmem _ p₂).mp hm2, ?_⟩
      intro y hy1 hy2 hym
      change x₁.val + p₁.val < y.val at hy1; change y.val < x₁.val + p₂.val at hy2
      obtain ⟨q, hq⟩ := hall _ y (by omega) (by omega) hym
      have hq_eq : (⟨x₁.val + q.val, by have := x₂.isLt; have := q.isLt; omega⟩ : Fin w.len) = y :=
        Fin.ext hq
      rw [← hq_eq, ← hmem] at hym
      exact hno q (by change p₁.val < q.val; omega) (by change q.val < p₂.val; omega) hym
    · rintro ⟨hlt, hc1, hc2, hm1, hm2, hno⟩
      refine ⟨by change p₁.val < p₂.val; change x₁.val + p₁.val < x₁.val + p₂.val at hlt; omega,
        (hchar p₁).symm.trans hc1, (hchar p₂).symm.trans hc2,
        (hmem _ p₁).mpr hm1, (hmem _ p₂).mpr hm2, ?_⟩
      intro q hq1 hq2 hqm
      let y : Fin w.len := ⟨x₁.val + q.val, by have := x₂.isLt; have := q.isLt; omega⟩
      refine hno y ?_ ?_ ((hmem _ q).mp hqm)
      · change x₁.val + p₁.val < y.val; dsimp only [y]; change p₁.val < q.val at hq1; omega
      · change y.val < x₁.val + p₂.val; dsimp only [y]; change q.val < p₂.val at hq2; omega

private theorem subwordIso_simPair {v w : Word} {j : ℕ}
    {Lv : Fin (j + 1) → Set (Fin v.len)} {Lw : Fin (j + 1) → Set (Fin w.len)}
    {x₁ x₂ : Fin w.len} {hlen : x₁.val + v.len = x₂.val + 1}
    (hiso : SubwordIso v w j Lv Lw x₁ x₂ hlen) :
    ∀ (k : ℕ) (hk : k < j + 1) (p₁ p₂ q₁ q₂ : Fin v.len),
      SimPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩) p₁ p₂ q₁ q₂ ↔
        SimPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)
          ⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩
          ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩
          ⟨x₁.val + q₁.val, by have := x₂.isLt; have := q₁.isLt; omega⟩
          ⟨x₁.val + q₂.val, by have := x₂.isLt; have := q₂.isLt; omega⟩
  | 0, _, _, _, _, _ => by simp only [simPair_zero]
  | k + 1, hk, p₁, p₂, q₁, q₂ => by
    have hk' : k < j + 1 := Nat.lt_of_succ_lt hk
    simp only [simPair_succ]
    constructor
    · intro hsim a₁ a₂ ha
      obtain ⟨halt, ha1_mem, ha2_mem⟩ := isSetPair_lt_and_mem ha
      change a₁.val < a₂.val at halt
      by_cases ha_in : x₁.val ≤ a₁.val ∧ a₂.val ≤ x₂.val
      · obtain ⟨pa₁, hpa₁⟩ := hiso.2.2 ⟨k, hk'⟩ a₁ ha_in.1 (by omega) ha1_mem
        obtain ⟨pa₂, hpa₂⟩ := hiso.2.2 ⟨k, hk'⟩ a₂ (by omega) ha_in.2 ha2_mem
        have ha_eq1 : (⟨x₁.val + pa₁.val, by have := x₂.isLt; have := pa₁.isLt; omega⟩ :
            Fin w.len) = a₁ := Fin.ext hpa₁
        have ha_eq2 : (⟨x₁.val + pa₂.val, by have := x₂.isLt; have := pa₂.isLt; omega⟩ :
            Fin w.len) = a₂ := Fin.ext hpa₂
        have hpa : IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pa₁ pa₂ := by
          rw [subwordIso_isSetPair hiso k hk' pa₁ pa₂, ha_eq1, ha_eq2]; exact ha
        obtain ⟨pb₁, pb₂, hpb, hpq, hqp, hsubsim⟩ := hsim pa₁ pa₂ hpa
        refine ⟨⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩,
          ⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩,
          (subwordIso_isSetPair hiso k hk' pb₁ pb₂).mp hpb, ?_, ?_, ?_⟩
        · intro hin
          have h1 : x₁.val + p₁.val < a₁.val := hin.1
          have h2 : a₂.val < x₁.val + p₂.val := hin.2
          obtain ⟨hb1, hb2⟩ := hpq ⟨by change p₁.val < pa₁.val; omega,
            by change pa₂.val < p₂.val; omega⟩
          exact ⟨by change x₁.val + q₁.val < x₁.val + pb₁.val
                    change q₁.val < pb₁.val at hb1; omega,
            by change x₁.val + pb₂.val < x₁.val + q₂.val
               change pb₂.val < q₂.val at hb2; omega⟩
        · intro hin
          have h1 : x₁.val + q₁.val < a₁.val := hin.1
          have h2 : a₂.val < x₁.val + q₂.val := hin.2
          obtain ⟨hb1, hb2⟩ := hqp ⟨by change q₁.val < pa₁.val; omega,
            by change pa₂.val < q₂.val; omega⟩
          exact ⟨by change x₁.val + p₁.val < x₁.val + pb₁.val
                    change p₁.val < pb₁.val at hb1; omega,
            by change x₁.val + pb₂.val < x₁.val + p₂.val
               change pb₂.val < p₂.val at hb2; omega⟩
        · have hsubsim' := (subwordIso_simPair hiso k hk' pa₁ pa₂ pb₁ pb₂).mp hsubsim
          rwa [ha_eq1, ha_eq2] at hsubsim'
      · refine ⟨a₁, a₂, ha, ?_, ?_, simPair_refl w k _ a₁ a₂⟩
        · intro hin
          have h1 : x₁.val + p₁.val < a₁.val := hin.1
          have h2 : a₂.val < x₁.val + p₂.val := hin.2
          exfalso; apply ha_in; exact ⟨by omega, by have := p₂.isLt; omega⟩
        · intro hin
          have h1 : x₁.val + q₁.val < a₁.val := hin.1
          have h2 : a₂.val < x₁.val + q₂.val := hin.2
          exfalso; apply ha_in; exact ⟨by omega, by have := q₂.isLt; omega⟩
    · intro hsim pa₁ pa₂ hpa
      let a₁ : Fin w.len := ⟨x₁.val + pa₁.val, by have := x₂.isLt; have := pa₁.isLt; omega⟩
      let a₂ : Fin w.len := ⟨x₁.val + pa₂.val, by have := x₂.isLt; have := pa₂.isLt; omega⟩
      obtain ⟨b₁, b₂, hb, hpq, hqp, hsubsim⟩ :=
        hsim a₁ a₂ ((subwordIso_isSetPair hiso k hk' pa₁ pa₂).mp hpa)
      by_cases hinside : (p₁ < pa₁ ∧ pa₂ < p₂) ∨ (q₁ < pa₁ ∧ pa₂ < q₂)
      · have hb_in : x₁.val ≤ b₁.val ∧ b₂.val ≤ x₂.val := by
          rcases hinside with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain ⟨hb1, hb2⟩ := hpq
              ⟨by change x₁.val + p₁.val < x₁.val + pa₁.val; change p₁.val < pa₁.val at h1; omega,
               by change x₁.val + pa₂.val < x₁.val + p₂.val; change pa₂.val < p₂.val at h2; omega⟩
            change x₁.val + q₁.val < b₁.val at hb1; change b₂.val < x₁.val + q₂.val at hb2
            exact ⟨by omega, by have := q₂.isLt; omega⟩
          · obtain ⟨hb1, hb2⟩ := hqp
              ⟨by change x₁.val + q₁.val < x₁.val + pa₁.val; change q₁.val < pa₁.val at h1; omega,
               by change x₁.val + pa₂.val < x₁.val + q₂.val; change pa₂.val < q₂.val at h2; omega⟩
            change x₁.val + p₁.val < b₁.val at hb1; change b₂.val < x₁.val + p₂.val at hb2
            exact ⟨by omega, by have := p₂.isLt; omega⟩
        obtain ⟨hblt, hb1_mem, hb2_mem⟩ := isSetPair_lt_and_mem hb
        change b₁.val < b₂.val at hblt
        obtain ⟨pb₁, hpb₁⟩ := hiso.2.2 ⟨k, hk'⟩ b₁ hb_in.1 (by omega) hb1_mem
        obtain ⟨pb₂, hpb₂⟩ := hiso.2.2 ⟨k, hk'⟩ b₂ (by omega) hb_in.2 hb2_mem
        have hb_eq1 : (⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩ :
            Fin w.len) = b₁ := Fin.ext hpb₁
        have hb_eq2 : (⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩ :
            Fin w.len) = b₂ := Fin.ext hpb₂
        refine ⟨pb₁, pb₂, ?_, ?_, ?_, ?_⟩
        · exact (subwordIso_isSetPair hiso k hk' pb₁ pb₂).mpr (by rwa [hb_eq1, hb_eq2])
        · intro hin
          have h1 : p₁.val < pa₁.val := hin.1; have h2 : pa₂.val < p₂.val := hin.2
          obtain ⟨hb1, hb2⟩ := hpq
            ⟨by change x₁.val + p₁.val < x₁.val + pa₁.val; omega,
             by change x₁.val + pa₂.val < x₁.val + p₂.val; omega⟩
          change x₁.val + q₁.val < b₁.val at hb1; change b₂.val < x₁.val + q₂.val at hb2
          exact ⟨by change q₁.val < pb₁.val; omega, by change pb₂.val < q₂.val; omega⟩
        · intro hin
          have h1 : q₁.val < pa₁.val := hin.1; have h2 : pa₂.val < q₂.val := hin.2
          obtain ⟨hb1, hb2⟩ := hqp
            ⟨by change x₁.val + q₁.val < x₁.val + pa₁.val; omega,
             by change x₁.val + pa₂.val < x₁.val + q₂.val; omega⟩
          change x₁.val + p₁.val < b₁.val at hb1; change b₂.val < x₁.val + p₂.val at hb2
          exact ⟨by change p₁.val < pb₁.val; omega, by change pb₂.val < p₂.val; omega⟩
        · exact (subwordIso_simPair hiso k hk' pa₁ pa₂ pb₁ pb₂).mpr (by rwa [hb_eq1, hb_eq2])
      · refine ⟨pa₁, pa₂, hpa, fun h ↦ absurd (Or.inl h) hinside,
          fun h ↦ absurd (Or.inr h) hinside, simPair_refl v k _ pa₁ pa₂⟩

private theorem subwordIso_addPair {v w : Word} {j : ℕ}
    {Lv : Fin (j + 1) → Set (Fin v.len)} {Lw : Fin (j + 1) → Set (Fin w.len)}
    {x₁ x₂ : Fin w.len} {hlen : x₁.val + v.len = x₂.val + 1}
    (hiso : SubwordIso v w j Lv Lw x₁ x₂ hlen) :
    ∀ (k : ℕ) (hk : k < j + 1) (p₁ p₂ q₁ q₂ r₁ r₂ : Fin v.len),
      AddPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩) p₁ p₂ q₁ q₂ r₁ r₂ ↔
        AddPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)
          ⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩
          ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩
          ⟨x₁.val + q₁.val, by have := x₂.isLt; have := q₁.isLt; omega⟩
          ⟨x₁.val + q₂.val, by have := x₂.isLt; have := q₂.isLt; omega⟩
          ⟨x₁.val + r₁.val, by have := x₂.isLt; have := r₁.isLt; omega⟩
          ⟨x₁.val + r₂.val, by have := x₂.isLt; have := r₂.isLt; omega⟩
  | 0, _, _, _, _, _, _, _ => by simp only [addPair_zero]
  | k + 1, hk, p₁, p₂, q₁, q₂, r₁, r₂ => by
    have hk' : k < j + 1 := Nat.lt_of_succ_lt hk
    simp only [addPair_succ, Fin.val_castSucc]
    refine and_congr ?_ ?_
    · constructor
      · intro h a₁ a₂ ha hin
        have h1 : x₁.val + q₁.val < a₁.val := hin.1
        have h2 : a₂.val < x₁.val + q₂.val := hin.2
        obtain ⟨halt, ha1m, ha2m⟩ := isSetPair_lt_and_mem ha
        change a₁.val < a₂.val at halt
        obtain ⟨pa₁, hpa₁⟩ := hiso.2.2 ⟨k, hk'⟩ a₁ (by omega) (by have := q₂.isLt; omega) ha1m
        obtain ⟨pa₂, hpa₂⟩ := hiso.2.2 ⟨k, hk'⟩ a₂ (by omega) (by have := q₂.isLt; omega) ha2m
        have ha_eq1 : (⟨x₁.val + pa₁.val, by have := x₂.isLt; have := pa₁.isLt; omega⟩ :
            Fin w.len) = a₁ := Fin.ext hpa₁
        have ha_eq2 : (⟨x₁.val + pa₂.val, by have := x₂.isLt; have := pa₂.isLt; omega⟩ :
            Fin w.len) = a₂ := Fin.ext hpa₂
        have hpa : IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pa₁ pa₂ :=
          (subwordIso_isSetPair hiso k hk' pa₁ pa₂).mpr (by rwa [ha_eq1, ha_eq2])
        obtain ⟨pb₁, pb₂, hpb, hb1, hb2, hsim⟩ := h pa₁ pa₂ hpa
          ⟨by change q₁.val < pa₁.val; omega, by change pa₂.val < q₂.val; omega⟩
        change p₁.val < pb₁.val at hb1; change pb₂.val < p₂.val at hb2
        refine ⟨⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩,
          ⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩,
          (subwordIso_isSetPair hiso k hk' pb₁ pb₂).mp hpb,
          by change x₁.val + p₁.val < x₁.val + pb₁.val; omega,
          by change x₁.val + pb₂.val < x₁.val + p₂.val; omega, ?_⟩
        have hsim' := (subwordIso_simPair hiso k hk' pa₁ pa₂ pb₁ pb₂).mp hsim
        rwa [ha_eq1, ha_eq2] at hsim'
      · intro h pa₁ pa₂ hpa hin
        have h1 : q₁.val < pa₁.val := hin.1; have h2 : pa₂.val < q₂.val := hin.2
        obtain ⟨b₁, b₂, hb, hb1, hb2, hsim⟩ := h
          ⟨x₁.val + pa₁.val, by have := x₂.isLt; have := pa₁.isLt; omega⟩
          ⟨x₁.val + pa₂.val, by have := x₂.isLt; have := pa₂.isLt; omega⟩
          ((subwordIso_isSetPair hiso k hk' pa₁ pa₂).mp hpa)
          ⟨by change x₁.val + q₁.val < x₁.val + pa₁.val; omega,
           by change x₁.val + pa₂.val < x₁.val + q₂.val; omega⟩
        change x₁.val + p₁.val < b₁.val at hb1; change b₂.val < x₁.val + p₂.val at hb2
        obtain ⟨hblt, hb1m, hb2m⟩ := isSetPair_lt_and_mem hb
        change b₁.val < b₂.val at hblt
        obtain ⟨pb₁, hpb₁⟩ := hiso.2.2 ⟨k, hk'⟩ b₁ (by omega) (by have := p₂.isLt; omega) hb1m
        obtain ⟨pb₂, hpb₂⟩ := hiso.2.2 ⟨k, hk'⟩ b₂ (by omega) (by have := p₂.isLt; omega) hb2m
        have hb_eq1 : (⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩ :
            Fin w.len) = b₁ := Fin.ext hpb₁
        have hb_eq2 : (⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩ :
            Fin w.len) = b₂ := Fin.ext hpb₂
        exact ⟨pb₁, pb₂, (subwordIso_isSetPair hiso k hk' pb₁ pb₂).mpr (by rwa [hb_eq1, hb_eq2]),
          by change p₁.val < pb₁.val; omega, by change pb₂.val < p₂.val; omega,
          (subwordIso_simPair hiso k hk' pa₁ pa₂ pb₁ pb₂).mpr (by rwa [hb_eq1, hb_eq2])⟩
    · have hbody : ∀ (c₁ c₂ : Fin v.len),
          (IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) c₁ c₂ ∧
            p₁ < c₁ ∧ c₂ < p₂ ∧
            SimPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) c₁ c₂ r₁ r₂ ∧
            ∀ (d₁ d₂ : Fin v.len),
              IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) d₁ d₂ →
                p₁ < d₁ ∧ d₂ < p₂ → d₁ ≠ c₁ →
                  ∃ e₁ e₂,
                    IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) e₁ e₂ ∧
                      q₁ < e₁ ∧ e₂ < q₂ ∧
                      SimPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩)
                        e₁ e₂ d₁ d₂) ↔
          (IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩)
              ⟨x₁.val + c₁.val, by have := x₂.isLt; have := c₁.isLt; omega⟩
              ⟨x₁.val + c₂.val, by have := x₂.isLt; have := c₂.isLt; omega⟩ ∧
            (⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩ : Fin w.len) <
              ⟨x₁.val + c₁.val, by have := x₂.isLt; have := c₁.isLt; omega⟩ ∧
            (⟨x₁.val + c₂.val, by have := x₂.isLt; have := c₂.isLt; omega⟩ : Fin w.len) <
              ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩ ∧
            SimPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩)
              ⟨x₁.val + c₁.val, by have := x₂.isLt; have := c₁.isLt; omega⟩
              ⟨x₁.val + c₂.val, by have := x₂.isLt; have := c₂.isLt; omega⟩
              ⟨x₁.val + r₁.val, by have := x₂.isLt; have := r₁.isLt; omega⟩
              ⟨x₁.val + r₂.val, by have := x₂.isLt; have := r₂.isLt; omega⟩ ∧
            ∀ (d₁ d₂ : Fin w.len),
              IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) d₁ d₂ →
                (⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩ : Fin w.len) < d₁ ∧
                  d₂ < ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩ →
                  d₁ ≠ ⟨x₁.val + c₁.val, by have := x₂.isLt; have := c₁.isLt; omega⟩ →
                    ∃ e₁ e₂,
                      IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) e₁ e₂ ∧
                        (⟨x₁.val + q₁.val, by have := x₂.isLt; have := q₁.isLt; omega⟩ :
                          Fin w.len) < e₁ ∧
                        e₂ < ⟨x₁.val + q₂.val, by have := x₂.isLt; have := q₂.isLt; omega⟩ ∧
                        SimPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩)
                          e₁ e₂ d₁ d₂) := by
        intro c₁ c₂
        refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
        · exact subwordIso_isSetPair hiso k hk' c₁ c₂
        · constructor <;> intro h
          · change x₁.val + p₁.val < x₁.val + c₁.val; change p₁.val < c₁.val at h; omega
          · change p₁.val < c₁.val; change x₁.val + p₁.val < x₁.val + c₁.val at h; omega
        · constructor <;> intro h
          · change x₁.val + c₂.val < x₁.val + p₂.val; change c₂.val < p₂.val at h; omega
          · change c₂.val < p₂.val; change x₁.val + c₂.val < x₁.val + p₂.val at h; omega
        · exact subwordIso_simPair hiso k hk' c₁ c₂ r₁ r₂
        · constructor
          · intro h d₁ d₂ hd hdin hdne
            have hd1 : x₁.val + p₁.val < d₁.val := hdin.1
            have hd2 : d₂.val < x₁.val + p₂.val := hdin.2
            obtain ⟨hdlt, hd1m, hd2m⟩ := isSetPair_lt_and_mem hd
            change d₁.val < d₂.val at hdlt
            obtain ⟨pd₁, hpd₁⟩ := hiso.2.2 ⟨k, hk'⟩ d₁ (by omega) (by have := p₂.isLt; omega) hd1m
            obtain ⟨pd₂, hpd₂⟩ := hiso.2.2 ⟨k, hk'⟩ d₂ (by omega) (by have := p₂.isLt; omega) hd2m
            have hd_eq1 : (⟨x₁.val + pd₁.val, by have := x₂.isLt; have := pd₁.isLt; omega⟩ :
                Fin w.len) = d₁ := Fin.ext hpd₁
            have hd_eq2 : (⟨x₁.val + pd₂.val, by have := x₂.isLt; have := pd₂.isLt; omega⟩ :
                Fin w.len) = d₂ := Fin.ext hpd₂
            have hpd : IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pd₁ pd₂ :=
              (subwordIso_isSetPair hiso k hk' pd₁ pd₂).mpr (by rwa [hd_eq1, hd_eq2])
            have hpdne : pd₁ ≠ c₁ := fun heq ↦
              hdne (Fin.ext (by dsimp only; have := congrArg Fin.val heq; omega))
            obtain ⟨pe₁, pe₂, hpe, he1, he2, hsim⟩ := h pd₁ pd₂ hpd
              ⟨by change p₁.val < pd₁.val; omega, by change pd₂.val < p₂.val; omega⟩ hpdne
            change q₁.val < pe₁.val at he1; change pe₂.val < q₂.val at he2
            refine ⟨⟨x₁.val + pe₁.val, by have := x₂.isLt; have := pe₁.isLt; omega⟩,
              ⟨x₁.val + pe₂.val, by have := x₂.isLt; have := pe₂.isLt; omega⟩,
              (subwordIso_isSetPair hiso k hk' pe₁ pe₂).mp hpe,
              by change x₁.val + q₁.val < x₁.val + pe₁.val; omega,
              by change x₁.val + pe₂.val < x₁.val + q₂.val; omega, ?_⟩
            have hsim' := (subwordIso_simPair hiso k hk' pe₁ pe₂ pd₁ pd₂).mp hsim
            rwa [hd_eq1, hd_eq2] at hsim'
          · intro h pd₁ pd₂ hpd hdin hpdne
            have hd1 : p₁.val < pd₁.val := hdin.1; have hd2 : pd₂.val < p₂.val := hdin.2
            obtain ⟨e₁, e₂, he, he1, he2, hsim⟩ := h
              ⟨x₁.val + pd₁.val, by have := x₂.isLt; have := pd₁.isLt; omega⟩
              ⟨x₁.val + pd₂.val, by have := x₂.isLt; have := pd₂.isLt; omega⟩
              ((subwordIso_isSetPair hiso k hk' pd₁ pd₂).mp hpd)
              ⟨by change x₁.val + p₁.val < x₁.val + pd₁.val; omega,
               by change x₁.val + pd₂.val < x₁.val + p₂.val; omega⟩
              (fun heq ↦ hpdne (Fin.ext (by
                have hv : x₁.val + pd₁.val = x₁.val + c₁.val := congrArg Fin.val heq; omega)))
            change x₁.val + q₁.val < e₁.val at he1; change e₂.val < x₁.val + q₂.val at he2
            obtain ⟨helt, he1m, he2m⟩ := isSetPair_lt_and_mem he
            change e₁.val < e₂.val at helt
            obtain ⟨pe₁, hpe₁⟩ := hiso.2.2 ⟨k, hk'⟩ e₁ (by omega) (by have := q₂.isLt; omega) he1m
            obtain ⟨pe₂, hpe₂⟩ := hiso.2.2 ⟨k, hk'⟩ e₂ (by omega) (by have := q₂.isLt; omega) he2m
            have he_eq1 : (⟨x₁.val + pe₁.val, by have := x₂.isLt; have := pe₁.isLt; omega⟩ :
                Fin w.len) = e₁ := Fin.ext hpe₁
            have he_eq2 : (⟨x₁.val + pe₂.val, by have := x₂.isLt; have := pe₂.isLt; omega⟩ :
                Fin w.len) = e₂ := Fin.ext hpe₂
            exact ⟨pe₁, pe₂,
              (subwordIso_isSetPair hiso k hk' pe₁ pe₂).mpr (by rwa [he_eq1, he_eq2]),
              by change q₁.val < pe₁.val; omega, by change pe₂.val < q₂.val; omega,
              (subwordIso_simPair hiso k hk' pe₁ pe₂ pd₁ pd₂).mpr
                (by rw [he_eq1, he_eq2]; exact hsim)⟩
      constructor
      · rintro ⟨c₁, c₂, hc⟩
        exact ⟨⟨x₁.val + c₁.val, by have := x₂.isLt; have := c₁.isLt; omega⟩,
          ⟨x₁.val + c₂.val, by have := x₂.isLt; have := c₂.isLt; omega⟩,
          (hbody c₁ c₂).mp hc⟩
      · rintro ⟨c₁, c₂, hc, hc1, hc2, hsim, hall⟩
        change x₁.val + p₁.val < c₁.val at hc1; change c₂.val < x₁.val + p₂.val at hc2
        obtain ⟨hclt, hc1m, hc2m⟩ := isSetPair_lt_and_mem hc
        change c₁.val < c₂.val at hclt
        obtain ⟨pc₁, hpc₁⟩ := hiso.2.2 ⟨k, hk'⟩ c₁ (by omega) (by have := p₂.isLt; omega) hc1m
        obtain ⟨pc₂, hpc₂⟩ := hiso.2.2 ⟨k, hk'⟩ c₂ (by omega) (by have := p₂.isLt; omega) hc2m
        have hc_eq1 : (⟨x₁.val + pc₁.val, by have := x₂.isLt; have := pc₁.isLt; omega⟩ :
            Fin w.len) = c₁ := Fin.ext hpc₁
        have hc_eq2 : (⟨x₁.val + pc₂.val, by have := x₂.isLt; have := pc₂.isLt; omega⟩ :
            Fin w.len) = c₂ := Fin.ext hpc₂
        refine ⟨pc₁, pc₂, (hbody pc₁ pc₂).mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
        · rwa [hc_eq1, hc_eq2]
        · rwa [hc_eq1]
        · rwa [hc_eq2]
        · rwa [hc_eq1, hc_eq2]
        · exact fun d₁ d₂ hd hdin hdne ↦ hall d₁ d₂ hd hdin (fun heq ↦ hdne (heq.trans hc_eq1.symm))

theorem subwordIso_univPair {v w : Word} {j : ℕ}
    {Lv : Fin (j + 1) → Set (Fin v.len)} {Lw : Fin (j + 1) → Set (Fin w.len)}
    {x₁ x₂ : Fin w.len} {hlen : x₁.val + v.len = x₂.val + 1}
    (hiso : SubwordIso v w j Lv Lw x₁ x₂ hlen) :
    ∀ (k : ℕ) (hk : k < j + 1) (p₁ p₂ : Fin v.len),
      UnivPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩) p₁ p₂ ↔
        UnivPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩)
          ⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩
          ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩
  | 0, hk, p₁, p₂ => by
    simp only [univPair_zero]
    exact subwordIso_isSetPair hiso 0 hk p₁ p₂
  | k + 1, hk, p₁, p₂ => by
    have hk' : k < j + 1 := Nat.lt_of_succ_lt hk
    simp only [univPair_succ]
    refine and_congr (subwordIso_isSetPair hiso (k + 1) hk p₁ p₂) (and_congr ?_ ?_)
    · constructor
      · rintro ⟨pa₁, pa₂, hpa, ha1, ha2, hlt, hno⟩
        change p₁.val < pa₁.val at ha1; change pa₂.val < p₂.val at ha2
        change pa₁.val < pa₂.val at hlt
        refine ⟨⟨x₁.val + pa₁.val, by have := x₂.isLt; have := pa₁.isLt; omega⟩,
          ⟨x₁.val + pa₂.val, by have := x₂.isLt; have := pa₂.isLt; omega⟩,
          (subwordIso_isSetPair hiso k hk' pa₁ pa₂).mp hpa,
          by change x₁.val + p₁.val < x₁.val + pa₁.val; omega,
          by change x₁.val + pa₂.val < x₁.val + p₂.val; omega,
          by change x₁.val + pa₁.val < x₁.val + pa₂.val; omega, ?_⟩
        rintro ⟨z, hz1, hz2⟩
        change x₁.val + pa₁.val < z.val at hz1; change z.val < x₁.val + pa₂.val at hz2
        let q : Fin v.len := ⟨z.val - x₁.val, by omega⟩
        exact hno ⟨q, by change pa₁.val < q.val; dsimp only [q]; omega,
          by change q.val < pa₂.val; dsimp only [q]; omega⟩
      · rintro ⟨a₁, a₂, ha, ha1, ha2, hlt, hno⟩
        change x₁.val + p₁.val < a₁.val at ha1; change a₂.val < x₁.val + p₂.val at ha2
        change a₁.val < a₂.val at hlt
        obtain ⟨_, ha1m, ha2m⟩ := isSetPair_lt_and_mem ha
        obtain ⟨pa₁, hpa₁⟩ := hiso.2.2 ⟨k, hk'⟩ a₁ (by omega) (by have := p₂.isLt; omega) ha1m
        obtain ⟨pa₂, hpa₂⟩ := hiso.2.2 ⟨k, hk'⟩ a₂ (by omega) (by have := p₂.isLt; omega) ha2m
        have ha_eq1 : (⟨x₁.val + pa₁.val, by have := x₂.isLt; have := pa₁.isLt; omega⟩ :
            Fin w.len) = a₁ := Fin.ext hpa₁
        have ha_eq2 : (⟨x₁.val + pa₂.val, by have := x₂.isLt; have := pa₂.isLt; omega⟩ :
            Fin w.len) = a₂ := Fin.ext hpa₂
        refine ⟨pa₁, pa₂, (subwordIso_isSetPair hiso k hk' pa₁ pa₂).mpr (by rwa [ha_eq1, ha_eq2]),
          by change p₁.val < pa₁.val; omega, by change pa₂.val < p₂.val; omega,
          by change pa₁.val < pa₂.val; omega, ?_⟩
        rintro ⟨q, hq1, hq2⟩
        let z : Fin w.len := ⟨x₁.val + q.val, by have := x₂.isLt; have := q.isLt; omega⟩
        have ha1v : x₁.val + pa₁.val = a₁.val := congrArg Fin.val ha_eq1
        have ha2v : x₁.val + pa₂.val = a₂.val := congrArg Fin.val ha_eq2
        exact hno ⟨z,
          by change a₁.val < z.val; dsimp only [z]; change pa₁.val < q.val at hq1; omega,
          by change z.val < a₂.val; dsimp only [z]; change q.val < pa₂.val at hq2; omega⟩
    · have hkm1 : k - 1 < j + 1 := Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk'
      have hbody : ∀ (pb₁ pb₂ : Fin v.len),
          (∀ pc₁ pc₂ pd₁ pd₂,
            IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pc₁ pc₂ →
            p₁ < pc₁ ∧ pc₂ < p₂ →
            IsSetPair v (k - 1) (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hkm1⟩) pd₁ pd₂ →
            pb₁ < pd₁ ∧ pd₂ < pb₂ →
            ∃ pe₁ pe₂, IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pe₁ pe₂ ∧
              p₁ < pe₁ ∧ pe₂ < p₂ ∧
              AddPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩)
                pe₁ pe₂ pc₁ pc₂ pd₁ pd₂) ↔
          (∀ c₁ c₂ d₁ d₂,
            IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) c₁ c₂ →
            (⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩ : Fin w.len) < c₁ ∧
              c₂ < ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩ →
            IsSetPair w (k - 1) (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hkm1⟩) d₁ d₂ →
            (⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩ : Fin w.len) < d₁ ∧
              d₂ < ⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩ →
            ∃ e₁ e₂, IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) e₁ e₂ ∧
              (⟨x₁.val + p₁.val, by have := x₂.isLt; have := p₁.isLt; omega⟩ : Fin w.len) < e₁ ∧
              e₂ < ⟨x₁.val + p₂.val, by have := x₂.isLt; have := p₂.isLt; omega⟩ ∧
              AddPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩)
                e₁ e₂ c₁ c₂ d₁ d₂) := by
        intro pb₁ pb₂
        constructor
        · intro h c₁ c₂ d₁ d₂ hc hcin hd hdin
          have hc1 : x₁.val + p₁.val < c₁.val := hcin.1
          have hc2 : c₂.val < x₁.val + p₂.val := hcin.2
          have hd1 : x₁.val + pb₁.val < d₁.val := hdin.1
          have hd2 : d₂.val < x₁.val + pb₂.val := hdin.2
          obtain ⟨hclt, hc1m, hc2m⟩ := isSetPair_lt_and_mem hc
          obtain ⟨hdlt, hd1m, hd2m⟩ := isSetPair_lt_and_mem hd
          change c₁.val < c₂.val at hclt; change d₁.val < d₂.val at hdlt
          obtain ⟨pc₁, hpc₁⟩ := hiso.2.2 ⟨k, hk'⟩ c₁ (by omega) (by have := p₂.isLt; omega) hc1m
          obtain ⟨pc₂, hpc₂⟩ := hiso.2.2 ⟨k, hk'⟩ c₂ (by omega) (by have := p₂.isLt; omega) hc2m
          obtain ⟨pd₁, hpd₁⟩ :=
            hiso.2.2 ⟨k - 1, hkm1⟩ d₁ (by omega) (by have := pb₂.isLt; omega) hd1m
          obtain ⟨pd₂, hpd₂⟩ :=
            hiso.2.2 ⟨k - 1, hkm1⟩ d₂ (by omega) (by have := pb₂.isLt; omega) hd2m
          have hc_eq1 : (⟨x₁.val + pc₁.val, by have := x₂.isLt; have := pc₁.isLt; omega⟩ :
              Fin w.len) = c₁ := Fin.ext hpc₁
          have hc_eq2 : (⟨x₁.val + pc₂.val, by have := x₂.isLt; have := pc₂.isLt; omega⟩ :
              Fin w.len) = c₂ := Fin.ext hpc₂
          have hd_eq1 : (⟨x₁.val + pd₁.val, by have := x₂.isLt; have := pd₁.isLt; omega⟩ :
              Fin w.len) = d₁ := Fin.ext hpd₁
          have hd_eq2 : (⟨x₁.val + pd₂.val, by have := x₂.isLt; have := pd₂.isLt; omega⟩ :
            Fin w.len) = d₂ := Fin.ext hpd₂
          have hpc : IsSetPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pc₁ pc₂ :=
            (subwordIso_isSetPair hiso k hk' pc₁ pc₂).mpr (by rwa [hc_eq1, hc_eq2])
          have hpd : IsSetPair v (k - 1) (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hkm1⟩)
              pd₁ pd₂ :=
            (subwordIso_isSetPair hiso (k - 1) hkm1 pd₁ pd₂).mpr (by rwa [hd_eq1, hd_eq2])
          obtain ⟨pe₁, pe₂, hpe, he1, he2, hadd⟩ := h pc₁ pc₂ pd₁ pd₂ hpc
            ⟨by change p₁.val < pc₁.val; omega, by change pc₂.val < p₂.val; omega⟩ hpd
            ⟨by change pb₁.val < pd₁.val; omega, by change pd₂.val < pb₂.val; omega⟩
          change p₁.val < pe₁.val at he1; change pe₂.val < p₂.val at he2
          refine ⟨⟨x₁.val + pe₁.val, by have := x₂.isLt; have := pe₁.isLt; omega⟩,
            ⟨x₁.val + pe₂.val, by have := x₂.isLt; have := pe₂.isLt; omega⟩,
            (subwordIso_isSetPair hiso k hk' pe₁ pe₂).mp hpe,
            by change x₁.val + p₁.val < x₁.val + pe₁.val; omega,
            by change x₁.val + pe₂.val < x₁.val + p₂.val; omega, ?_⟩
          have hadd' := (subwordIso_addPair hiso k hk' pe₁ pe₂ pc₁ pc₂ pd₁ pd₂).mp hadd
          rwa [hc_eq1, hc_eq2, hd_eq1, hd_eq2] at hadd'
        · intro h pc₁ pc₂ pd₁ pd₂ hpc hcin hpd hdin
          have hc1 : p₁.val < pc₁.val := hcin.1; have hc2 : pc₂.val < p₂.val := hcin.2
          have hd1 : pb₁.val < pd₁.val := hdin.1; have hd2 : pd₂.val < pb₂.val := hdin.2
          obtain ⟨e₁, e₂, he, he1, he2, hadd⟩ := h
            ⟨x₁.val + pc₁.val, by have := x₂.isLt; have := pc₁.isLt; omega⟩
            ⟨x₁.val + pc₂.val, by have := x₂.isLt; have := pc₂.isLt; omega⟩
            ⟨x₁.val + pd₁.val, by have := x₂.isLt; have := pd₁.isLt; omega⟩
            ⟨x₁.val + pd₂.val, by have := x₂.isLt; have := pd₂.isLt; omega⟩
            ((subwordIso_isSetPair hiso k hk' pc₁ pc₂).mp hpc)
            ⟨by change x₁.val + p₁.val < x₁.val + pc₁.val; omega,
             by change x₁.val + pc₂.val < x₁.val + p₂.val; omega⟩
            ((subwordIso_isSetPair hiso (k - 1) hkm1 pd₁ pd₂).mp hpd)
            ⟨by change x₁.val + pb₁.val < x₁.val + pd₁.val; omega,
             by change x₁.val + pd₂.val < x₁.val + pb₂.val; omega⟩
          change x₁.val + p₁.val < e₁.val at he1; change e₂.val < x₁.val + p₂.val at he2
          obtain ⟨helt, he1m, he2m⟩ := isSetPair_lt_and_mem he
          change e₁.val < e₂.val at helt
          obtain ⟨pe₁, hpe₁⟩ := hiso.2.2 ⟨k, hk'⟩ e₁ (by omega) (by have := p₂.isLt; omega) he1m
          obtain ⟨pe₂, hpe₂⟩ := hiso.2.2 ⟨k, hk'⟩ e₂ (by omega) (by have := p₂.isLt; omega) he2m
          have he_eq1 : (⟨x₁.val + pe₁.val, by have := x₂.isLt; have := pe₁.isLt; omega⟩ :
              Fin w.len) = e₁ := Fin.ext hpe₁
          have he_eq2 : (⟨x₁.val + pe₂.val, by have := x₂.isLt; have := pe₂.isLt; omega⟩ :
              Fin w.len) = e₂ := Fin.ext hpe₂
          exact ⟨pe₁, pe₂, (subwordIso_isSetPair hiso k hk' pe₁ pe₂).mpr (by rwa [he_eq1, he_eq2]),
            by change p₁.val < pe₁.val; omega, by change pe₂.val < p₂.val; omega,
            (subwordIso_addPair hiso k hk' pe₁ pe₂ pc₁ pc₂ pd₁ pd₂).mpr
              (by rwa [he_eq1, he_eq2])⟩
      constructor
      · rintro ⟨pb₁, pb₂, hpb, hb1, hb2, hrest⟩
        change p₁.val < pb₁.val at hb1; change pb₂.val < p₂.val at hb2
        exact ⟨⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩,
          ⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩,
          (subwordIso_univPair hiso k hk' pb₁ pb₂).mp hpb,
          by change x₁.val + p₁.val < x₁.val + pb₁.val; omega,
          by change x₁.val + pb₂.val < x₁.val + p₂.val; omega,
          (hbody pb₁ pb₂).mp hrest⟩
      · rintro ⟨b₁, b₂, hb, hb1, hb2, hrest⟩
        change x₁.val + p₁.val < b₁.val at hb1; change b₂.val < x₁.val + p₂.val at hb2
        have hbset : IsSetPair w k (fun m ↦ Lw ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) b₁ b₂ := by
          cases k with
          | zero => exact (univPair_zero _ _ _ _).mp hb
          | succ m => exact ((univPair_succ _ _ _ _ _).mp hb).1
        obtain ⟨hblt, hb1m, hb2m⟩ := isSetPair_lt_and_mem hbset
        change b₁.val < b₂.val at hblt
        obtain ⟨pb₁, hpb₁⟩ := hiso.2.2 ⟨k, hk'⟩ b₁ (by omega) (by have := p₂.isLt; omega) hb1m
        obtain ⟨pb₂, hpb₂⟩ := hiso.2.2 ⟨k, hk'⟩ b₂ (by omega) (by have := p₂.isLt; omega) hb2m
        have hb_eq1 : (⟨x₁.val + pb₁.val, by have := x₂.isLt; have := pb₁.isLt; omega⟩ :
            Fin w.len) = b₁ := Fin.ext hpb₁
        have hb_eq2 : (⟨x₁.val + pb₂.val, by have := x₂.isLt; have := pb₂.isLt; omega⟩ :
            Fin w.len) = b₂ := Fin.ext hpb₂
        have hpb : UnivPair v k (fun m ↦ Lv ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk'⟩) pb₁ pb₂ :=
          (subwordIso_univPair hiso k hk' pb₁ pb₂).mpr (by rwa [hb_eq1, hb_eq2])
        refine ⟨pb₁, pb₂, hpb,
          by change p₁.val < pb₁.val; omega, by change pb₂.val < p₂.val; omega,
          (hbody pb₁ pb₂).mpr ?_⟩
        rwa [hb_eq1, hb_eq2]

private theorem len_encodeSet_empty : ∀ (i : ℕ), (encodeSet i (∅ : HFSet (i + 1))).len = 2
  | 0 => len_encodeSet_zero _
  | k + 1 => by
    change (encodeSet (k + 1) (∅ : HFSet (k + 2))).letters.length = 2
    rw [letters_encodeSet_succ]
    simp

private theorem isSetPair_canonLevels_castSucc_fun_iff {k : ℕ} (A' : HFSet (k + 2))
    (x₁ x₂ : Fin (encodeSet (k + 1) A').len) :
    IsSetPair (encodeSet (k + 1) A') k (fun m ↦ canonLevels (k + 1) A' m.castSucc) x₁ x₂ ↔
      ∃ (a : HFSet (k + 1)) (_ : a ∈ A'),
        x₁.val = elemStartPos k A' a ∧ x₂.val = elemEndPos k A' a := by
  have h := isSetPair_canonLevels_castSucc_iff (canonLevels_isLevelPartition k) A'
    ⟨k, Nat.lt_succ_self k⟩ x₁ x₂
  dsimp only at h
  rw [show restrictLevels (canonLevels (k + 1) A') (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc
      = fun m ↦ canonLevels (k + 1) A' m.castSucc from
    funext fun m ↦ restrictLevels_apply (canonLevels (k + 1) A')
      (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc m] at h
  refine h.trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, y₁, y₂, hx1, hx2, hy⟩
    have hy' := (isSetPair_canonLevels_last_iff k a y₁ y₂).mp hy
    have hsub := elemEndPos_sub_elemStartPos A' a
    have hlen := two_le_len_encodeSet k a
    exact ⟨a, ha, by omega, by omega⟩
  · rintro ⟨a, ha, hx1, hx2⟩
    have hsub := elemEndPos_sub_elemStartPos A' a
    have hlen := two_le_len_encodeSet k a
    refine ⟨a, ha, ⟨0, (encodeSet k a).len_pos⟩,
      ⟨(encodeSet k a).len - 1, Nat.sub_lt (encodeSet k a).len_pos Nat.zero_lt_one⟩,
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    exact (isSetPair_canonLevels_last_iff k a _ _).mpr ⟨rfl, rfl⟩

private theorem simPair_of_subwordIso_eq {w : Word} :
    ∀ (k : ℕ) {Lw : Fin (k + 1) → Set (Fin w.len)} {x : HFSet (k + 1)}
      {u₁ u₂ v₁ v₂ : Fin w.len} {hu : u₁.val + (encodeSet k x).len = u₂.val + 1}
      {hv : v₁.val + (encodeSet k x).len = v₂.val + 1},
      SubwordIso (encodeSet k x) w k (canonLevels k x) Lw u₁ u₂ hu →
      SubwordIso (encodeSet k x) w k (canonLevels k x) Lw v₁ v₂ hv →
      SimPair w k Lw u₁ u₂ v₁ v₂
  | 0, _, _, _, _, _, _, _, _, _, _ => (simPair_zero _ _ _ _ _ _).mpr trivial
  | k + 1, Lw, x, u₁, u₂, v₁, v₂, hu, hv, hiso1, hiso2 => by
    have hk_lt : k < k + 1 + 1 := Nat.lt_succ_of_lt (Nat.lt_succ_self k)
    simp only [simPair_succ]
    intro a₁ a₂ ha
    obtain ⟨halt, ha1m, ha2m⟩ := isSetPair_lt_and_mem ha
    change a₁.val < a₂.val at halt
    by_cases ha_in1 : u₁ < a₁ ∧ a₂ < u₂
    · by_cases ha_in2 : v₁ < a₁ ∧ a₂ < v₂
      · exact ⟨a₁, a₂, ha, fun _ ↦ ha_in2, fun _ ↦ ha_in1, simPair_refl w k _ a₁ a₂⟩
      · have h1 : u₁.val < a₁.val := ha_in1.1; have h2 : a₂.val < u₂.val := ha_in1.2
        obtain ⟨pa₁, hpa₁⟩ := hiso1.2.2 ⟨k, hk_lt⟩ a₁ (by omega) (by omega) ha1m
        obtain ⟨pa₂, hpa₂⟩ := hiso1.2.2 ⟨k, hk_lt⟩ a₂ (by omega) (by omega) ha2m
        have ha_eq1 : (⟨u₁.val + pa₁.val, by have := u₂.isLt; have := pa₁.isLt; omega⟩ :
            Fin w.len) = a₁ := Fin.ext hpa₁
        have ha_eq2 : (⟨u₁.val + pa₂.val, by have := u₂.isLt; have := pa₂.isLt; omega⟩ :
            Fin w.len) = a₂ := Fin.ext hpa₂
        have hpa : IsSetPair (encodeSet (k + 1) x) k (fun m ↦ canonLevels (k + 1) x m.castSucc)
            pa₁ pa₂ := (subwordIso_isSetPair hiso1 k hk_lt pa₁ pa₂).mpr (by rwa [ha_eq1, ha_eq2])
        obtain ⟨z, hz, hpa1_eq, hpa2_eq⟩ :=
          (isSetPair_canonLevels_castSucc_fun_iff x pa₁ pa₂).mp hpa
        have hpa_sub := subwordIso_encodeSet_elem hz
        have hcomp1 := subwordIso_comp (Nat.le_succ k) hpa_sub hiso1
        have hcomp2 := subwordIso_comp (Nat.le_succ k) hpa_sub hiso2
        let b₁ : Fin w.len := ⟨v₁.val + pa₁.val, by have := v₂.isLt; have := pa₁.isLt; omega⟩
        let b₂ : Fin w.len := ⟨v₁.val + pa₂.val, by have := v₂.isLt; have := pa₂.isLt; omega⟩
        have hb : IsSetPair w k (fun m ↦ Lw m.castSucc) b₁ b₂ :=
          (subwordIso_isSetPair hiso2 k hk_lt pa₁ pa₂).mp hpa
        refine ⟨b₁, b₂, hb, ?_, fun h ↦ absurd h ha_in2, ?_⟩
        · intro _
          exact ⟨by change v₁.val < b₁.val; dsimp only [b₁]; omega,
            by change b₂.val < v₂.val; dsimp only [b₂]; omega⟩
        · have hsim := simPair_of_subwordIso_eq k hcomp1 hcomp2
          have ha1' : (⟨u₁.val + elemStartPos k x z, by
              have := u₂.isLt; have := (elemPos_bounds hz).1; have := (elemPos_bounds hz).2.2
              omega⟩ : Fin w.len) = a₁ := by
            apply Fin.ext; dsimp only; omega
          have ha2' : (⟨u₁.val + elemEndPos k x z, by
              have := u₂.isLt; have := (elemPos_bounds hz).2.2; omega⟩ : Fin w.len) = a₂ := by
            apply Fin.ext; dsimp only; omega
          have hb1' : (⟨v₁.val + elemStartPos k x z, by
              have := b₁.isLt; dsimp only [b₁] at this; rwa [hpa1_eq] at this⟩ :
              Fin w.len) = b₁ := by
            apply Fin.ext; dsimp only [b₁]; omega
          have hb2' : (⟨v₁.val + elemEndPos k x z, by
              have := b₂.isLt; dsimp only [b₂] at this; rwa [hpa2_eq] at this⟩ :
              Fin w.len) = b₂ := by
            apply Fin.ext; dsimp only [b₂]; omega
          rwa [ha1', ha2', hb1', hb2'] at hsim
    · by_cases ha_in2 : v₁ < a₁ ∧ a₂ < v₂
      · have h1 : v₁.val < a₁.val := ha_in2.1; have h2 : a₂.val < v₂.val := ha_in2.2
        obtain ⟨pa₁, hpa₁⟩ := hiso2.2.2 ⟨k, hk_lt⟩ a₁ (by omega) (by omega) ha1m
        obtain ⟨pa₂, hpa₂⟩ := hiso2.2.2 ⟨k, hk_lt⟩ a₂ (by omega) (by omega) ha2m
        have ha_eq1 : (⟨v₁.val + pa₁.val, by have := v₂.isLt; have := pa₁.isLt; omega⟩ :
            Fin w.len) = a₁ := Fin.ext hpa₁
        have ha_eq2 : (⟨v₁.val + pa₂.val, by have := v₂.isLt; have := pa₂.isLt; omega⟩ :
            Fin w.len) = a₂ := Fin.ext hpa₂
        have hpa : IsSetPair (encodeSet (k + 1) x) k (fun m ↦ canonLevels (k + 1) x m.castSucc)
            pa₁ pa₂ := (subwordIso_isSetPair hiso2 k hk_lt pa₁ pa₂).mpr (by rwa [ha_eq1, ha_eq2])
        obtain ⟨z, hz, hpa1_eq, hpa2_eq⟩ :=
          (isSetPair_canonLevels_castSucc_fun_iff x pa₁ pa₂).mp hpa
        have hpa_sub := subwordIso_encodeSet_elem hz
        have hcomp1 := subwordIso_comp (Nat.le_succ k) hpa_sub hiso2
        have hcomp2 := subwordIso_comp (Nat.le_succ k) hpa_sub hiso1
        let b₁ : Fin w.len := ⟨u₁.val + pa₁.val, by have := u₂.isLt; have := pa₁.isLt; omega⟩
        let b₂ : Fin w.len := ⟨u₁.val + pa₂.val, by have := u₂.isLt; have := pa₂.isLt; omega⟩
        have hb : IsSetPair w k (fun m ↦ Lw m.castSucc) b₁ b₂ :=
          (subwordIso_isSetPair hiso1 k hk_lt pa₁ pa₂).mp hpa
        refine ⟨b₁, b₂, hb, fun h ↦ absurd h ha_in1, ?_, ?_⟩
        · intro _
          exact ⟨by change u₁.val < b₁.val; dsimp only [b₁]; omega,
            by change b₂.val < u₂.val; dsimp only [b₂]; omega⟩
        · have hsim := simPair_of_subwordIso_eq k hcomp1 hcomp2
          have ha1' : (⟨v₁.val + elemStartPos k x z, by
              have := v₂.isLt; have := (elemPos_bounds hz).1; have := (elemPos_bounds hz).2.2
              omega⟩ : Fin w.len) = a₁ := by
            apply Fin.ext; dsimp only; omega
          have ha2' : (⟨v₁.val + elemEndPos k x z, by
              have := v₂.isLt; have := (elemPos_bounds hz).2.2; omega⟩ : Fin w.len) = a₂ := by
            apply Fin.ext; dsimp only; omega
          have hb1' : (⟨u₁.val + elemStartPos k x z, by
              have := b₁.isLt; dsimp only [b₁] at this; rwa [hpa1_eq] at this⟩ :
              Fin w.len) = b₁ := by
            apply Fin.ext; dsimp only [b₁]; omega
          have hb2' : (⟨u₁.val + elemEndPos k x z, by
              have := b₂.isLt; dsimp only [b₂] at this; rwa [hpa2_eq] at this⟩ :
              Fin w.len) = b₂ := by
            apply Fin.ext; dsimp only [b₂]; omega
          rwa [ha1', ha2', hb1', hb2'] at hsim
      · exact ⟨a₁, a₂, ha, fun h ↦ absurd h ha_in1, fun h ↦ absurd h ha_in2,
          simPair_refl w k _ a₁ a₂⟩

private theorem univPair_canonLevels :
    ∀ (i : ℕ),
      UnivPair (encodeUniverse i) i (canonLevels i (Finset.univ : HFSet (i + 1)))
        ⟨0, (encodeUniverse i).len_pos⟩
        ⟨(encodeUniverse i).len - 1, Nat.sub_lt (encodeUniverse i).len_pos Nat.zero_lt_one⟩
  | 0 => by
    change UnivPair (encodeSet 0 (Finset.univ : HFSet 1)) 0 (canonLevels 0 (Finset.univ : HFSet 1))
      ⟨0, (encodeSet 0 (Finset.univ : HFSet 1)).len_pos⟩
      ⟨(encodeSet 0 (Finset.univ : HFSet 1)).len - 1,
        Nat.sub_lt (encodeSet 0 (Finset.univ : HFSet 1)).len_pos Nat.zero_lt_one⟩
    simp only [univPair_zero]
    have hcanon : canonLevels 0 (Finset.univ : HFSet 1) =
        restrictLevels (canonLevels 0 (Finset.univ : HFSet 1)) (Fin.last 0) :=
      funext fun m ↦ by rw [restrictLevels_apply]
    rw [hcanon, isSetPair_canonLevels_last_iff]
    exact ⟨rfl, rfl⟩
  | i + 1 => by
    change UnivPair (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))) (i + 1)
      (canonLevels (i + 1) (Finset.univ : HFSet (i + 2)))
      ⟨0, (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos⟩
      ⟨(encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len - 1,
        Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos Nat.zero_lt_one⟩
    simp only [univPair_succ]
    refine ⟨?_, ?_, ?_⟩
    · have hcanon : canonLevels (i + 1) (Finset.univ : HFSet (i + 2)) =
          restrictLevels (canonLevels (i + 1) (Finset.univ : HFSet (i + 2))) (Fin.last (i + 1)) :=
        funext fun m ↦ by rw [restrictLevels_apply]
      rw [hcanon, isSetPair_canonLevels_last_iff]
      exact ⟨rfl, rfl⟩
    · have hemp : (∅ : HFSet (i + 1)) ∈ (Finset.univ : HFSet (i + 2)) := Finset.mem_univ _
      have hb := elemPos_bounds hemp
      have hsub := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (i + 2)) (∅ : HFSet (i + 1))
      have hlen0 := len_encodeSet_empty i
      let a₁ : Fin (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len :=
        ⟨elemStartPos i (Finset.univ : HFSet (i + 2)) (∅ : HFSet (i + 1)),
          by have := Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos
               Nat.zero_lt_one; omega⟩
      let a₂ : Fin (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len :=
        ⟨elemEndPos i (Finset.univ : HFSet (i + 2)) (∅ : HFSet (i + 1)),
          hb.2.2.trans (Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos
            Nat.zero_lt_one)⟩
      refine ⟨a₁, a₂,
        (isSetPair_canonLevels_castSucc_fun_iff (Finset.univ : HFSet (i + 2)) a₁ a₂).mpr
          ⟨∅, hemp, rfl, rfl⟩,
        by change 0 < a₁.val; dsimp only [a₁]; omega,
        by change a₂.val < (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len - 1
           dsimp only [a₂]; omega,
        by change a₁.val < a₂.val; dsimp only [a₁, a₂]; omega, ?_⟩
      rintro ⟨z, hz1, hz2⟩
      change a₁.val < z.val at hz1; change z.val < a₂.val at hz2
      dsimp only [a₁, a₂] at hz1 hz2; omega
    · have huniv : (Finset.univ : HFSet (i + 1)) ∈ (Finset.univ : HFSet (i + 2)) :=
        Finset.mem_univ _
      have hb := elemPos_bounds huniv
      have hiso_b := subwordIso_encodeSet_elem huniv
      let b₁ : Fin (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len :=
        ⟨elemStartPos i (Finset.univ : HFSet (i + 2)) (Finset.univ : HFSet (i + 1)),
          by have := Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos
               Nat.zero_lt_one; omega⟩
      let b₂ : Fin (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len :=
        ⟨elemEndPos i (Finset.univ : HFSet (i + 2)) (Finset.univ : HFSet (i + 1)),
          hb.2.2.trans (Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos
            Nat.zero_lt_one)⟩
      have hub := (subwordIso_univPair hiso_b i (Nat.lt_succ_self i)
        ⟨0, (encodeUniverse i).len_pos⟩
        ⟨(encodeUniverse i).len - 1, Nat.sub_lt (encodeUniverse i).len_pos Nat.zero_lt_one⟩).mp
        (univPair_canonLevels i)
      have hb1_eq :
          (⟨elemStartPos i (Finset.univ : HFSet (i + 2)) (Finset.univ : HFSet (i + 1)) + 0, by
            have := Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos
              Nat.zero_lt_one; omega⟩ :
            Fin (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len) = b₁ := by
        apply Fin.ext; dsimp only [b₁]; omega
      have hb2_eq :
          (⟨elemStartPos i (Finset.univ : HFSet (i + 2)) (Finset.univ : HFSet (i + 1)) +
              ((encodeUniverse i).len - 1),
            by have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (i + 2))
                 (Finset.univ : HFSet (i + 1))
               have := two_le_len_encodeSet i (Finset.univ : HFSet (i + 1))
               have := Nat.sub_lt (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len_pos
                 Nat.zero_lt_one
               dsimp only [encodeUniverse]; omega⟩ :
            Fin (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len) = b₂ := by
        have hsub := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (i + 2))
          (Finset.univ : HFSet (i + 1))
        have hlen := two_le_len_encodeSet i (Finset.univ : HFSet (i + 1))
        apply Fin.ext; dsimp only [b₂, encodeUniverse]; omega
      rw [hb1_eq, hb2_eq] at hub
      refine ⟨b₁, b₂, hub,
        by change 0 < b₁.val; dsimp only [b₁]; omega,
        by change b₂.val < (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len - 1
           dsimp only [b₂]; omega, ?_⟩
      intro c₁ c₂ d₁ d₂ hc _ hd hdin
      have hd1 : b₁.val < d₁.val := hdin.1; have hd2 : d₂.val < b₂.val := hdin.2
      obtain ⟨c, hc_mem, hc1_eq, hc2_eq⟩ :=
        (isSetPair_canonLevels_castSucc_fun_iff (Finset.univ : HFSet (i + 2)) c₁ c₂).mp hc
      cases i with
      | zero =>
        exfalso
        have hsub := elemEndPos_sub_elemStartPos (Finset.univ : HFSet 2) (Finset.univ : HFSet 1)
        have hlen0 := len_encodeSet_zero (Finset.univ : HFSet 1)
        have hdlt := (isSetPair_lt_and_mem hd).1; change d₁.val < d₂.val at hdlt
        dsimp only [b₁, b₂] at hd1 hd2; omega
      | succ k =>
        have hk2 : k < k + 1 + 1 := Nat.lt_succ_of_lt (Nat.lt_succ_self k)
        obtain ⟨hdlt, hd1m, hd2m⟩ := isSetPair_lt_and_mem hd
        change d₁.val < d₂.val at hdlt
        obtain ⟨pd₁, hpd₁⟩ := hiso_b.2.2 ⟨k, hk2⟩ d₁
          (by dsimp only [b₁] at hd1; omega) (by dsimp only [b₂] at hd2; omega) hd1m
        obtain ⟨pd₂, hpd₂⟩ := hiso_b.2.2 ⟨k, hk2⟩ d₂
          (by dsimp only [b₁] at hd1; omega) (by dsimp only [b₂] at hd2; omega) hd2m
        have hd_eq1 : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3))
            (Finset.univ : HFSet (k + 2)) + pd₁.val, by
            change elemStartPos (k + 1) (Finset.univ : HFSet (k + 3))
              (Finset.univ : HFSet (k + 2)) + pd₁.val <
              (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len
            have := hpd₁; have := d₁.isLt; dsimp only at *; omega⟩ :
            Fin (encodeSet (k + 2) (Finset.univ : HFSet (k + 3))).len) = d₁ := Fin.ext hpd₁
        have hd_eq2 : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3))
            (Finset.univ : HFSet (k + 2)) + pd₂.val, by
            change elemStartPos (k + 1) (Finset.univ : HFSet (k + 3))
              (Finset.univ : HFSet (k + 2)) + pd₂.val <
              (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len
            have := hpd₂; have := d₂.isLt; dsimp only at *; omega⟩ :
            Fin (encodeSet (k + 2) (Finset.univ : HFSet (k + 3))).len) = d₂ := Fin.ext hpd₂
        have hpd : IsSetPair (encodeSet (k + 1) (Finset.univ : HFSet (k + 2))) k
            (fun m ↦ canonLevels (k + 1) (Finset.univ : HFSet (k + 2)) m.castSucc) pd₁ pd₂ :=
          (subwordIso_isSetPair hiso_b k hk2 pd₁ pd₂).mpr (by rwa [hd_eq1, hd_eq2])
        obtain ⟨d, _, hpd1_eq, hpd2_eq⟩ :=
          (isSetPair_canonLevels_castSucc_fun_iff (Finset.univ : HFSet (k + 2)) pd₁ pd₂).mp hpd
        let e : HFSet (k + 2) := insert d c
        have he_mem : e ∈ (Finset.univ : HFSet (k + 3)) := Finset.mem_univ _
        have he_bounds := elemPos_bounds he_mem
        let e₁ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
          ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e,
            by have := Nat.sub_lt
                 (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
               omega⟩
        let e₂ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
          ⟨elemEndPos (k + 1) (Finset.univ : HFSet (k + 3)) e,
            he_bounds.2.2.trans (Nat.sub_lt
              (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one)⟩
        refine ⟨e₁, e₂,
          (isSetPair_canonLevels_castSucc_fun_iff (Finset.univ : HFSet (k + 3)) e₁ e₂).mpr
            ⟨e, he_mem, rfl, rfl⟩,
          by change 0 < e₁.val; dsimp only [e₁]; omega,
          by change e₂.val < (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len - 1
             dsimp only [e₂]; omega, ?_⟩
        rw [addPair_succ]
        have hiso_c := subwordIso_encodeSet_elem hc_mem
        have hiso_e := subwordIso_encodeSet_elem he_mem
        constructor
        · intro u₁ u₂ hu huin
          have hu1 : c₁.val < u₁.val := huin.1; have hu2 : u₂.val < c₂.val := huin.2
          obtain ⟨hult, hu1m, hu2m⟩ := isSetPair_lt_and_mem hu
          change u₁.val < u₂.val at hult
          obtain ⟨pu₁, hpu₁⟩ :=
            hiso_c.2.2 ⟨k, hk2⟩ u₁ (by dsimp only; omega) (by dsimp only; omega) hu1m
          obtain ⟨pu₂, hpu₂⟩ :=
            hiso_c.2.2 ⟨k, hk2⟩ u₂ (by dsimp only; omega) (by dsimp only; omega) hu2m
          have hu_eq1 : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) c + pu₁.val, by
              have := hpu₁; have := u₁.isLt; dsimp only at *; omega⟩ :
              Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₁ := Fin.ext hpu₁
          have hu_eq2 : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) c + pu₂.val, by
              have := hpu₂; have := u₂.isLt; dsimp only at *; omega⟩ :
              Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₂ := Fin.ext hpu₂
          have hpu : IsSetPair (encodeSet (k + 1) c) k
              (fun m ↦ canonLevels (k + 1) c m.castSucc) pu₁ pu₂ :=
            (subwordIso_isSetPair hiso_c k hk2 pu₁ pu₂).mpr (by rwa [hu_eq1, hu_eq2])
          obtain ⟨z, hz_c, hpu1_eq, hpu2_eq⟩ :=
            (isSetPair_canonLevels_castSucc_fun_iff c pu₁ pu₂).mp hpu
          have hz_e : z ∈ e := Finset.mem_insert_of_mem hz_c
          have hz_b := elemPos_bounds hz_e
          let v₁ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
            ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e + elemStartPos k e z, by
              have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) e
              have := two_le_len_encodeSet (k + 1) e
              have := Nat.sub_lt
                (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
              omega⟩
          let v₂ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
            ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e + elemEndPos k e z, by
              have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) e
              have := two_le_len_encodeSet (k + 1) e
              have := Nat.sub_lt
                (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
              omega⟩
          have hpv : IsSetPair (encodeSet (k + 1) e) k
              (fun m ↦ canonLevels (k + 1) e m.castSucc)
              ⟨elemStartPos k e z, by
                have := Nat.sub_lt (encodeSet (k + 1) e).len_pos Nat.zero_lt_one; omega⟩
              ⟨elemEndPos k e z, hz_b.2.2.trans
                (Nat.sub_lt (encodeSet (k + 1) e).len_pos Nat.zero_lt_one)⟩ :=
            (isSetPair_canonLevels_castSucc_fun_iff e _ _).mpr ⟨z, hz_e, rfl, rfl⟩
          have hv := (subwordIso_isSetPair hiso_e k hk2 _ _).mp hpv
          have hcomp_u := subwordIso_comp (Nat.le_succ k) (subwordIso_encodeSet_elem hz_c) hiso_c
          have hcomp_v := subwordIso_comp (Nat.le_succ k) (subwordIso_encodeSet_elem hz_e) hiso_e
          have hsim := simPair_of_subwordIso_eq k hcomp_u hcomp_v
          have hu1' : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) c +
              elemStartPos k c z, by
              dsimp only at hpu₁ hpu1_eq
              have := hpu₁; have := hpu1_eq; have := u₁.isLt; omega⟩ :
              Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₁ := by
            apply Fin.ext; dsimp only at hpu₁ hpu1_eq ⊢; omega
          have hu2' : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) c +
              elemEndPos k c z, by
              dsimp only at hpu₂ hpu2_eq
              have := hpu₂; have := hpu2_eq; have := u₂.isLt; omega⟩ :
              Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₂ := by
            apply Fin.ext; dsimp only at hpu₂ hpu2_eq ⊢; omega
          rw [hu1', hu2'] at hsim
          refine ⟨v₁, v₂, hv, ?_, ?_, hsim⟩
          · change e₁.val < v₁.val; dsimp only [e₁, v₁]; omega
          · change v₂.val < e₂.val
            have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) e
            have := two_le_len_encodeSet (k + 1) e
            dsimp only [e₂, v₂]; omega
        · have hd_e : d ∈ e := Finset.mem_insert_self d c
          have hd_eb := elemPos_bounds hd_e
          let g₁ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
            ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e + elemStartPos k e d, by
              have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) e
              have := two_le_len_encodeSet (k + 1) e
              have := Nat.sub_lt
                (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
              omega⟩
          let g₂ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
            ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e + elemEndPos k e d, by
              have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) e
              have := two_le_len_encodeSet (k + 1) e
              have := Nat.sub_lt
                (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
              omega⟩
          have hpg : IsSetPair (encodeSet (k + 1) e) k
              (fun m ↦ canonLevels (k + 1) e m.castSucc)
              ⟨elemStartPos k e d, by
                have := Nat.sub_lt (encodeSet (k + 1) e).len_pos Nat.zero_lt_one; omega⟩
              ⟨elemEndPos k e d, hd_eb.2.2.trans
                (Nat.sub_lt (encodeSet (k + 1) e).len_pos Nat.zero_lt_one)⟩ :=
            (isSetPair_canonLevels_castSucc_fun_iff e _ _).mpr ⟨d, hd_e, rfl, rfl⟩
          have hcomp_g := subwordIso_comp (Nat.le_succ k) (subwordIso_encodeSet_elem hd_e) hiso_e
          have hcomp_d := subwordIso_comp (Nat.le_succ k)
            (subwordIso_encodeSet_elem (Finset.mem_univ d)) hiso_b
          have hsimgd := simPair_of_subwordIso_eq k hcomp_g hcomp_d
          have hd1' : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3))
              (Finset.univ : HFSet (k + 2)) + elemStartPos k (Finset.univ : HFSet (k + 2)) d, by
              dsimp only at hpd₁ hpd1_eq
              have := hpd₁; have := hpd1_eq; have := d₁.isLt; omega⟩ :
              Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = d₁ := by
            apply Fin.ext; dsimp only at hpd₁ hpd1_eq ⊢; omega
          have hd2' : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3))
              (Finset.univ : HFSet (k + 2)) + elemEndPos k (Finset.univ : HFSet (k + 2)) d, by
              dsimp only at hpd₂ hpd2_eq
              have := hpd₂; have := hpd2_eq; have := d₂.isLt; omega⟩ :
              Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = d₂ := by
            apply Fin.ext; dsimp only at hpd₂ hpd2_eq ⊢; omega
          rw [hd1', hd2'] at hsimgd
          refine ⟨g₁, g₂, (subwordIso_isSetPair hiso_e k hk2 _ _).mp hpg, ?_, ?_, hsimgd, ?_⟩
          · change e₁.val < g₁.val; dsimp only [e₁, g₁]; omega
          · change g₂.val < e₂.val
            have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) e
            have := two_le_len_encodeSet (k + 1) e
            dsimp only [e₂, g₂]; omega
          · intro u₁ u₂ hu huin hune
            have hu1 : e₁.val < u₁.val := huin.1; have hu2 : u₂.val < e₂.val := huin.2
            obtain ⟨hult, hu1m, hu2m⟩ := isSetPair_lt_and_mem hu
            change u₁.val < u₂.val at hult
            obtain ⟨pu₁, hpu₁⟩ := hiso_e.2.2 ⟨k, hk2⟩ u₁
              (by dsimp only [e₁] at hu1; omega) (by dsimp only [e₂] at hu2; omega) hu1m
            obtain ⟨pu₂, hpu₂⟩ := hiso_e.2.2 ⟨k, hk2⟩ u₂
              (by dsimp only [e₁] at hu1; omega) (by dsimp only [e₂] at hu2; omega) hu2m
            have hu_eq1 : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e + pu₁.val, by
                have := hpu₁; have := u₁.isLt; dsimp only at *; omega⟩ :
                Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₁ := Fin.ext hpu₁
            have hu_eq2 : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e + pu₂.val, by
                have := hpu₂; have := u₂.isLt; dsimp only at *; omega⟩ :
                Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₂ := Fin.ext hpu₂
            have hpu : IsSetPair (encodeSet (k + 1) e) k
                (fun m ↦ canonLevels (k + 1) e m.castSucc) pu₁ pu₂ :=
              (subwordIso_isSetPair hiso_e k hk2 pu₁ pu₂).mpr (by rwa [hu_eq1, hu_eq2])
            obtain ⟨z, hz_e, hpu1_eq, hpu2_eq⟩ :=
              (isSetPair_canonLevels_castSucc_fun_iff e pu₁ pu₂).mp hpu
            have hzd : z ≠ d := by
              intro heq; subst heq; apply hune; rw [← hu_eq1]; ext; dsimp only [g₁]; omega
            have hz_c : z ∈ c := (Finset.mem_insert.mp hz_e).resolve_left hzd
            have hz_cb := elemPos_bounds hz_c
            let v₁ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
              ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) c + elemStartPos k c z, by
                have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) c
                have := two_le_len_encodeSet (k + 1) c
                have := Nat.sub_lt
                  (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
                omega⟩
            let v₂ : Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len :=
              ⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) c + elemEndPos k c z, by
                have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) c
                have := two_le_len_encodeSet (k + 1) c
                have := Nat.sub_lt
                  (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len_pos Nat.zero_lt_one
                omega⟩
            have hpv : IsSetPair (encodeSet (k + 1) c) k
                (fun m ↦ canonLevels (k + 1) c m.castSucc)
                ⟨elemStartPos k c z, by
                  have := Nat.sub_lt (encodeSet (k + 1) c).len_pos Nat.zero_lt_one; omega⟩
                ⟨elemEndPos k c z, hz_cb.2.2.trans
                  (Nat.sub_lt (encodeSet (k + 1) c).len_pos Nat.zero_lt_one)⟩ :=
              (isSetPair_canonLevels_castSucc_fun_iff c _ _).mpr ⟨z, hz_c, rfl, rfl⟩
            have hcomp_v := subwordIso_comp (Nat.le_succ k) (subwordIso_encodeSet_elem hz_c) hiso_c
            have hcomp_u := subwordIso_comp (Nat.le_succ k) (subwordIso_encodeSet_elem hz_e) hiso_e
            have hsim := simPair_of_subwordIso_eq k hcomp_v hcomp_u
            have hu1' : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e +
                elemStartPos k e z, by
                dsimp only at hpu₁ hpu1_eq
                have := hpu₁; have := hpu1_eq; have := u₁.isLt; omega⟩ :
                Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₁ := by
              apply Fin.ext; dsimp only at hpu₁ hpu1_eq ⊢; omega
            have hu2' : (⟨elemStartPos (k + 1) (Finset.univ : HFSet (k + 3)) e +
                elemEndPos k e z, by
                dsimp only at hpu₂ hpu2_eq
                have := hpu₂; have := hpu2_eq; have := u₂.isLt; omega⟩ :
                Fin (encodeSet (k + 1 + 1) (Finset.univ : HFSet (k + 3))).len) = u₂ := by
              apply Fin.ext; dsimp only at hpu₂ hpu2_eq ⊢; omega
            rw [hu1', hu2'] at hsim
            refine ⟨v₁, v₂, (subwordIso_isSetPair hiso_c k hk2 _ _).mp hpv, ?_, ?_, hsim⟩
            · change c₁.val < v₁.val; dsimp only [v₁]; omega
            · change v₂.val < c₂.val
              have := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (k + 3)) c
              have := two_le_len_encodeSet (k + 1) c
              dsimp only [v₂]; omega

/-- `SatisfiesPhi i w` means the full span `[0, w.len - 1]` of `w` satisfies $\phi_i$. -/
def SatisfiesPhi (i : ℕ) (w : Word) : Prop :=
  ∃ L : Fin (i + 1) → Set (Fin w.len),
    IsLevelPartition w i L ∧
      UnivPair w i L ⟨0, w.len_pos⟩ ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩

/-- Unfolding characterization of `SatisfiesPhi`. -/
theorem satisfiesPhi_iff (i : ℕ) (w : Word) :
    SatisfiesPhi i w ↔
      ∃ L : Fin (i + 1) → Set (Fin w.len),
        IsLevelPartition w i L ∧
          UnivPair w i L ⟨0, w.len_pos⟩ ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩ :=
  Iff.rfl

/-- The canonical encoding `encodeUniverse i` satisfies $\phi_i(0, |\mathrm{enc}_i(V_i)| - 1)$. -/
theorem encodeUniverse_satisfiesPhi (i : ℕ) : SatisfiesPhi i (encodeUniverse i) :=
  ⟨canonLevels i (Finset.univ : HFSet (i + 1)),
    canonLevels_isLevelPartition i (Finset.univ : HFSet (i + 1)),
    univPair_canonLevels i⟩

end Papers.arxiv_2202_10180
