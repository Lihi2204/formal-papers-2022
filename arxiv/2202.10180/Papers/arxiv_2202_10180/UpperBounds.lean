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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import «Papers».arxiv_2202_10180.UpperBounds.HintikkaFO
public import «Papers».arxiv_2202_10180.UpperBounds.HintikkaMSO
public import «Papers».arxiv_2202_10180.UpperBounds.RankBounds
public import «Papers».arxiv_2202_10180.UpperBounds.RankBoundsMSO
public import «Papers».arxiv_2202_10180.UpperBounds.SmallFragments

/-!
# Upper Bounds on the Number of Types and Definable Word Lengths

This module completes the formalization of Section 3 (`\label{upper}`) and Section 6 (Appendix)
of Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO*
(`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».numInterpTypesMSO_zero_le`,
  `Papers.«arxiv-2202.10180».numInterpTypesFO_zero_le` (**Lemma 2**, `\label{zero-types}`)
- `Papers.«arxiv-2202.10180».numInterpTypesMSO_succ_le`,
  `Papers.«arxiv-2202.10180».numInterpTypesFO_succ_le` (**Lemma 3**, `\label{k-types}`)
- `Papers.«arxiv-2202.10180».numTypesFO_forankFragment_le_tower`,
  `Papers.«arxiv-2202.10180».numTypesMSO_msorankFragment_le_tower` (**Theorem 2**)
- `Papers.«arxiv-2202.10180».defNumFO_forankFragment_le_tower`,
  `Papers.«arxiv-2202.10180».lsNumFO_forankFragment_le_tower`,
  `Papers.«arxiv-2202.10180».hanfNumFO_forankFragment_le_tower`,
  `Papers.«arxiv-2202.10180».defNumMSO_msorankFragment_le_tower`,
  `Papers.«arxiv-2202.10180».lsNumMSO_msorankFragment_le_tower`,
  `Papers.«arxiv-2202.10180».hanfNumMSO_msorankFragment_le_tower` (**Corollary 3**)
- `Papers.«arxiv-2202.10180».defNumFO_foFragment_le_tower`,
  `Papers.«arxiv-2202.10180».lsNumFO_foFragment_le_tower`,
  `Papers.«arxiv-2202.10180».hanfNumFO_foFragment_le_tower`,
  `Papers.«arxiv-2202.10180».defNumMSO_msoFragment_le_tower`,
  `Papers.«arxiv-2202.10180».lsNumMSO_msoFragment_le_tower`,
  `Papers.«arxiv-2202.10180».hanfNumMSO_msoFragment_le_tower` (**Corollary 4**)

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 2.1 (`\label{DNvsLS}`): Proposition 1 (re-exported from `UpperBounds.HintikkaFO`).
  - Section 3.1 (`\label{preservation}`, `\label{mlm-bound}`, `\label{DNLleNL}`, `\label{2n-lemma}`,
    `\label{sizeNL}`): Theorem 1, Proposition 2, Corollary 1, Lemma 1, Corollary 2 (re-exported
    from `UpperBounds.*`).
  - Section 3.2 (`\label{number-of-types}`) and Section 6 (Appendix, `\label{zero-types}`,
    `\label{k-types}`): Lemma 2, Lemma 3, Theorem 2, Corollary 3, Corollary 4.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Quantifier-Free Type Counts — Lemma 2 (`zero-types`) -/

/-- **Lemma 2(b) (`zero-types`)**: $F_0(s) \le 2^{s^2 + s}$ for all $s \in \mathbb{N}$. -/
theorem numInterpTypesFO_zero_le (s : ℕ) :
    numInterpTypesFO 0 s ≤ 2 ^ (s ^ 2 + s) := by
  rw [numInterpTypesFO_def]
  have hinj :
      Function.Injective
        (Quotient.lift (s := interpEquivFOSetoid 0 s) (foHintikkaCode 0) fun I J h ↦
          (foHintikkaCode_eq_iff 0 s I J).mpr h) := by
    rintro ⟨I⟩ ⟨J⟩ hq
    exact Quotient.sound ((foHintikkaCode_eq_iff 0 s I J).mp hq)
  calc
    Nat.card (Quotient (interpEquivFOSetoid 0 s))
      ≤ Nat.card (FOHintikkaCode 0 s) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card ((Fin s → Letter) × (Fin s → Fin s → Bool)) := Nat.card_eq_fintype_card
    _ = 2 ^ s * 2 ^ (s * s) := by
      simp [Fintype.card_prod, Fintype.card_fin, Letter.card_eq, Fintype.card_bool, ← pow_mul]
    _ = 2 ^ (s ^ 2 + s) := by rw [← pow_add, sq, Nat.add_comm]

/-- Quantifier-free bound $O_0(r, s) \le 2^{s(r + s + 1)}$ for $(r, s)$-interpretations. -/
theorem numInterpTypesMSO2_zero_le (r s : ℕ) :
    numInterpTypesMSO2 0 r s ≤ 2 ^ (s * (r + s + 1)) := by
  rw [numInterpTypesMSO2_def]
  have hinj :
      Function.Injective
        (Quotient.lift (s := interpEquivMSOSetoid 0 r s) (msoHintikkaCode 0) fun I J h ↦
          (msoHintikkaCode_eq_iff 0 r s I J).mpr h) := by
    rintro ⟨I⟩ ⟨J⟩ hq
    exact Quotient.sound ((msoHintikkaCode_eq_iff 0 r s I J).mp hq)
  calc
    Nat.card (Quotient (interpEquivMSOSetoid 0 r s))
      ≤ Nat.card (MSOHintikkaCode 0 r s) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card ((Fin s → Letter) × (Fin s → Fin s → Bool) × (Fin r → Fin s → Bool)) :=
      Nat.card_eq_fintype_card
    _ = 2 ^ s * (2 ^ (s * s) * 2 ^ (r * s)) := by
      simp [Fintype.card_prod, Fintype.card_fin, Letter.card_eq, Fintype.card_bool, ← pow_mul,
        Nat.mul_comm s r]
    _ = 2 ^ (s * (r + s + 1)) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring

private theorem geom_sum_pow_le {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, ∑ s ∈ Finset.range k, b ^ s ≤ b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]
    have ih := geom_sum_pow_le hb k
    calc
      ∑ s ∈ Finset.range k, b ^ s + b ^ k ≤ b ^ k + b ^ k := Nat.add_le_add_right ih _
      _ = 2 * b ^ k := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ hb
      _ = b ^ (k + 1) := (pow_succ' b k).symm

/-- **Lemma 2(a) (`zero-types`)**: $M_0(m) \le 2^{(m + 1)^2}$ for all $m \in \mathbb{N}$. -/
theorem numInterpTypesMSO_zero_le (m : ℕ) :
    numInterpTypesMSO 0 m ≤ 2 ^ ((m + 1) ^ 2) := by
  rw [numInterpTypesMSO_def]
  have hterm :
      ∑ s ∈ Finset.range (m + 1), numInterpTypesMSO2 0 (m - s) s ≤
        ∑ s ∈ Finset.range (m + 1), (2 ^ (m + 1)) ^ s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 := numInterpTypesMSO2_zero_le (m - s) s
    have h2 : s * (m - s + s + 1) = (m + 1) * s := by
      have hsub : m - s + s = m := Nat.sub_add_cancel hsm
      rw [hsub]
      ring
    rw [h2, pow_mul] at h1
    exact h1
  have hb : 2 ≤ 2 ^ (m + 1) :=
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left 1 m)
  calc
    ∑ s ∈ Finset.range (m + 1), numInterpTypesMSO2 0 (m - s) s
      ≤ ∑ s ∈ Finset.range (m + 1), (2 ^ (m + 1)) ^ s := hterm
    _ ≤ (2 ^ (m + 1)) ^ (m + 1) := geom_sum_pow_le hb (m + 1)
    _ = 2 ^ ((m + 1) ^ 2) := by rw [← pow_mul, sq]

/-! ### Inductive Step for Type Counts — Lemma 3 (`k-types`) -/

private def qCodeFO (k s : ℕ) (I : InterpFO s) :
    Set (Quotient (interpEquivFOSetoid k (s + 1))) :=
  {q | ∃ x : Fin I.word.len, Quotient.mk _ ⟨I.word, Fin.snoc I.elems x⟩ = q}

private theorem qCodeFO_eq_iff (k s : ℕ) (I J : InterpFO s) :
    qCodeFO k s I = qCodeFO k s J ↔ InterpEquivFO (k + 1) s I J := by
  rw [← foHintikkaCode_eq_iff (k + 1) s I J]
  simp only [foHintikkaCode_succ]
  constructor
  · intro heq
    change Finset.univ.image _ = Finset.univ.image _
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : Quotient.mk (interpEquivFOSetoid k (s + 1)) ⟨I.word, Fin.snoc I.elems x⟩ ∈
          qCodeFO k s J :=
        heq ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, (foHintikkaCode_eq_iff k (s + 1) _ _).mpr (Quotient.exact hy)⟩
    · rintro ⟨y, rfl⟩
      have hy : Quotient.mk (interpEquivFOSetoid k (s + 1)) ⟨J.word, Fin.snoc J.elems y⟩ ∈
          qCodeFO k s I :=
        heq.symm ▸ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, (foHintikkaCode_eq_iff k (s + 1) _ _).mpr (Quotient.exact hx)⟩
  · intro heq
    ext q
    simp only [qCodeFO, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      have hmem : foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩ ∈
          Finset.univ.image (fun y : Fin J.word.len ↦
            foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩) := by
        rw [← heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      exact ⟨y, Quotient.sound ((foHintikkaCode_eq_iff k (s + 1) _ _).mp hy)⟩
    · rintro ⟨y, rfl⟩
      have hmem : foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩ ∈
          Finset.univ.image (fun x : Fin I.word.len ↦
            foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩) := by
        rw [heq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      exact ⟨x, Quotient.sound ((foHintikkaCode_eq_iff k (s + 1) _ _).mp hx)⟩

/-- **Lemma 3(b) (`k-types`)**: $F_{k + 1}(s) \le 2^{F_k(s + 1)}$ for all $k, s \in \mathbb{N}$. -/
theorem numInterpTypesFO_succ_le (k s : ℕ) :
    numInterpTypesFO (k + 1) s ≤ 2 ^ numInterpTypesFO k (s + 1) := by
  rw [numInterpTypesFO_def (k + 1) s, numInterpTypesFO_def k (s + 1)]
  have hinj :
      Function.Injective
        (Quotient.lift (s := interpEquivFOSetoid (k + 1) s) (qCodeFO k s) fun I J h ↦
          (qCodeFO_eq_iff k s I J).mpr h) := by
    rintro ⟨I⟩ ⟨J⟩ hq
    exact Quotient.sound ((qCodeFO_eq_iff k s I J).mp hq)
  have : Fintype (Quotient (interpEquivFOSetoid k (s + 1))) :=
    Fintype.ofFinite (Quotient (interpEquivFOSetoid k (s + 1)))
  calc
    Nat.card (Quotient (interpEquivFOSetoid (k + 1) s))
      ≤ Nat.card (Set (Quotient (interpEquivFOSetoid k (s + 1)))) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card (Set (Quotient (interpEquivFOSetoid k (s + 1)))) :=
      Nat.card_eq_fintype_card
    _ = 2 ^ Fintype.card (Quotient (interpEquivFOSetoid k (s + 1))) := Fintype.card_set
    _ = 2 ^ Nat.card (Quotient (interpEquivFOSetoid k (s + 1))) := by
      rw [Nat.card_eq_fintype_card]

private abbrev MSOClassSum (k m : ℕ) : Type :=
  Σ s : Fin (m + 1), Quotient (interpEquivMSOSetoid k (m - s.val) s.val)

private theorem natCard_msoClassSum (k m : ℕ) :
    Nat.card (MSOClassSum k m) = numInterpTypesMSO k m := by
  rw [numInterpTypesMSO_def, Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun a ↦ Nat.card (Quotient (interpEquivMSOSetoid k (m - a) a)))]
  simp only [numInterpTypesMSO2_def]

private def qCodeMSO (k m : ℕ) (s : Fin (m + 1))
    (I : InterpMSO (m - s.val) s.val) : Set (MSOClassSum k (m + 1)) :=
  let sA : Fin (m + 2) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
  let sB : Fin (m + 2) := ⟨s.val + 1, Nat.succ_lt_succ s.isLt⟩
  have hA : (m - s.val) + 1 = m + 1 - sA.val := by dsimp [sA]; omega
  have hB : m - s.val = m + 1 - sB.val := by dsimp [sB]; omega
  {p |
    (∃ X : Set (Fin I.word.len),
      (⟨sA, hA ▸ Quotient.mk _ ⟨I.word, Fin.snoc I.sets X, I.elems⟩⟩ : MSOClassSum k (m + 1)) =
        p) ∨
    (∃ x : Fin I.word.len,
      (⟨sB, hB ▸ Quotient.mk _ ⟨I.word, I.sets, Fin.snoc I.elems x⟩⟩ : MSOClassSum k (m + 1)) =
        p)}

private noncomputable def hintikkaOfClass (k m : ℕ) (p : MSOClassSum k (m + 1)) :
    MSOHintikkaCode k (m + 1 - p.1.val) p.1.val :=
  Quotient.lift (s := interpEquivMSOSetoid k (m + 1 - p.1.val) p.1.val) (msoHintikkaCode k)
    (fun I J h ↦ (msoHintikkaCode_eq_iff k _ _ I J).mpr h) p.2

private theorem hintikkaOfClass_eq_rec {k m r₁ s : ℕ} (hs : s < m + 2)
    (q : Quotient (interpEquivMSOSetoid k r₁ s)) (hr' : r₁ = m + 1 - s) :
    hintikkaOfClass k m ⟨⟨s, hs⟩, hr' ▸ q⟩ =
      Eq.rec (motive := fun r _ ↦ MSOHintikkaCode k r s)
        (Quotient.lift (s := interpEquivMSOSetoid k r₁ s) (msoHintikkaCode k)
          (fun I J h ↦ (msoHintikkaCode_eq_iff k r₁ s I J).mpr h) q) hr' := by
  subst hr'
  rfl

private theorem eqRec_msoHintikkaCode_eq {k r₁ r₂ s : ℕ} (hr : r₁ = r₂)
    {a b : MSOHintikkaCode k r₁ s}
    (h : Eq.rec (motive := fun r _ ↦ MSOHintikkaCode k r s) a hr =
      Eq.rec (motive := fun r _ ↦ MSOHintikkaCode k r s) b hr) :
    a = b := by
  subst hr
  exact h

private theorem qCodeMSO_eq_iff (k m : ℕ) (s₁ s₂ : Fin (m + 1))
    (I₁ : InterpMSO (m - s₁.val) s₁.val) (I₂ : InterpMSO (m - s₂.val) s₂.val) :
    qCodeMSO k m s₁ I₁ = qCodeMSO k m s₂ I₂ ↔
      ∃ hs : s₁ = s₂, InterpEquivMSO (k + 1) (m - s₂.val) s₂.val (hs ▸ I₁) I₂ := by
  constructor
  · intro heq
    have hA1 : (m - s₁.val) + 1 = m + 1 - s₁.val := by omega
    have hB1 : m - s₁.val = m + 1 - (s₁.val + 1) := by omega
    let pA₀ : MSOClassSum k (m + 1) :=
      ⟨⟨s₁.val, Nat.lt_succ_of_lt s₁.isLt⟩,
        hA1 ▸ Quotient.mk _ ⟨I₁.word, Fin.snoc I₁.sets ∅, I₁.elems⟩⟩
    let pB₀ : MSOClassSum k (m + 1) :=
      ⟨⟨s₁.val + 1, Nat.succ_lt_succ s₁.isLt⟩,
        hB1 ▸ Quotient.mk _ ⟨I₁.word, I₁.sets, Fin.snoc I₁.elems ⟨0, I₁.word.len_pos⟩⟩⟩
    have hpA : pA₀ ∈ qCodeMSO k m s₂ I₂ :=
      heq ▸ Or.inl ⟨∅, rfl⟩
    have hpB : pB₀ ∈ qCodeMSO k m s₂ I₂ :=
      heq ▸ Or.inr ⟨⟨0, I₁.word.len_pos⟩, rfl⟩
    have hA_cases : s₁.val = s₂.val ∨ s₁.val = s₂.val + 1 := by
      rcases hpA with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl (congrArg (fun p : MSOClassSum k (m + 1) ↦ p.1.val) h).symm
      · exact Or.inr (congrArg (fun p : MSOClassSum k (m + 1) ↦ p.1.val) h).symm
    have hB_cases : s₁.val + 1 = s₂.val ∨ s₁.val + 1 = s₂.val + 1 := by
      rcases hpB with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl (congrArg (fun p : MSOClassSum k (m + 1) ↦ p.1.val) h).symm
      · exact Or.inr (congrArg (fun p : MSOClassSum k (m + 1) ↦ p.1.val) h).symm
    have hsval : s₁.val = s₂.val := by omega
    have hs : s₁ = s₂ := Fin.ext hsval
    subst hs
    refine ⟨rfl, ?_⟩
    rw [← msoHintikkaCode_eq_iff (k + 1) (m - s₁.val) s₁.val I₁ I₂]
    have hA_eq :
        ∀ (h : (m - s₁.val) + 1 = m + 1 - s₁.val) (K : InterpMSO (m - s₁.val) s₁.val)
          (c : MSOHintikkaCode k ((m - s₁.val) + 1) s₁.val),
          c ∈ (msoHintikkaCode (k + 1) K).1 ↔
            ∃ p ∈ qCodeMSO k m s₁ K,
              ∃ hp : p.1 = ⟨s₁.val, Nat.lt_succ_of_lt s₁.isLt⟩,
                hintikkaOfClass k m p = (hp ▸ h.symm ▸ c) := by
      intro h K c
      simp only [msoHintikkaCode_succ, Finset.mem_image, Finset.mem_univ, true_and, qCodeMSO,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨X, rfl⟩
        refine ⟨_, Or.inl ⟨X, rfl⟩, rfl, ?_⟩
        rw [hintikkaOfClass_eq_rec]
        rfl
      · rintro ⟨p, ⟨X, rfl⟩ | ⟨x, rfl⟩, hp, hc⟩
        · rw [hintikkaOfClass_eq_rec] at hc
          simp only [Quotient.lift_mk] at hc
          cases hp
          exact ⟨X, eqRec_msoHintikkaCode_eq h hc⟩
        · exfalso
          have := congrArg Fin.val hp
          dsimp at this
          omega
    have hB_eq :
        ∀ (h : m - s₁.val = m + 1 - (s₁.val + 1)) (K : InterpMSO (m - s₁.val) s₁.val)
          (c : MSOHintikkaCode k (m - s₁.val) (s₁.val + 1)),
          c ∈ (msoHintikkaCode (k + 1) K).2 ↔
            ∃ p ∈ qCodeMSO k m s₁ K,
              ∃ hp : p.1 = ⟨s₁.val + 1, Nat.succ_lt_succ s₁.isLt⟩,
                hintikkaOfClass k m p = (hp ▸ h.symm ▸ c) := by
      intro h K c
      simp only [msoHintikkaCode_succ, Finset.mem_image, Finset.mem_univ, true_and, qCodeMSO,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨_, Or.inr ⟨x, rfl⟩, rfl, ?_⟩
        rw [hintikkaOfClass_eq_rec]
        rfl
      · rintro ⟨p, ⟨X, rfl⟩ | ⟨x, rfl⟩, hp, hc⟩
        · exfalso
          have := congrArg Fin.val hp
          dsimp at this
          omega
        · rw [hintikkaOfClass_eq_rec] at hc
          simp only [Quotient.lift_mk] at hc
          cases hp
          exact ⟨x, eqRec_msoHintikkaCode_eq h hc⟩
    have hA_pf : (m - s₁.val) + 1 = m + 1 - s₁.val := by omega
    have hB_pf : m - s₁.val = m + 1 - (s₁.val + 1) := by omega
    refine Prod.ext (Finset.ext fun c ↦ ?_) (Finset.ext fun c ↦ ?_)
    · rw [hA_eq hA_pf I₁ c, hA_eq hA_pf I₂ c, heq]
    · rw [hB_eq hB_pf I₁ c, hB_eq hB_pf I₂ c, heq]
  · rintro ⟨rfl, hequiv⟩
    have hcode := (msoHintikkaCode_eq_iff (k + 1) (m - s₁.val) s₁.val I₁ I₂).mpr hequiv
    simp only [msoHintikkaCode_succ] at hcode
    obtain ⟨hc1, hc2⟩ := Prod.mk.inj hcode
    ext p
    simp only [qCodeMSO, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨X, rfl⟩ | ⟨x, rfl⟩)
      · left
        have hmem : msoHintikkaCode k ⟨I₁.word, Fin.snoc I₁.sets X, I₁.elems⟩ ∈
            Finset.univ.image (fun Y : Set (Fin I₂.word.len) ↦
              msoHintikkaCode k ⟨I₂.word, Fin.snoc I₂.sets Y, I₂.elems⟩) :=
          hc1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ X)
        obtain ⟨Y, _, hY⟩ := Finset.mem_image.mp hmem
        refine ⟨Y, ?_⟩
        congr 2
        exact Quotient.sound (s := interpEquivMSOSetoid k ((m - s₁.val) + 1) s₁.val)
          ((msoHintikkaCode_eq_iff k ((m - s₁.val) + 1) s₁.val _ _).mp hY)
      · right
        have hmem : msoHintikkaCode k ⟨I₁.word, I₁.sets, Fin.snoc I₁.elems x⟩ ∈
            Finset.univ.image (fun y : Fin I₂.word.len ↦
              msoHintikkaCode k ⟨I₂.word, I₂.sets, Fin.snoc I₂.elems y⟩) :=
          hc2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        refine ⟨y, ?_⟩
        congr 2
        exact Quotient.sound (s := interpEquivMSOSetoid k (m - s₁.val) (s₁.val + 1))
          ((msoHintikkaCode_eq_iff k (m - s₁.val) (s₁.val + 1) _ _).mp hy)
    · rintro (⟨Y, rfl⟩ | ⟨y, rfl⟩)
      · left
        have hmem : msoHintikkaCode k ⟨I₂.word, Fin.snoc I₂.sets Y, I₂.elems⟩ ∈
            Finset.univ.image (fun X : Set (Fin I₁.word.len) ↦
              msoHintikkaCode k ⟨I₁.word, Fin.snoc I₁.sets X, I₁.elems⟩) :=
          hc1.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ Y)
        obtain ⟨X, _, hX⟩ := Finset.mem_image.mp hmem
        refine ⟨X, ?_⟩
        congr 2
        exact Quotient.sound (s := interpEquivMSOSetoid k ((m - s₁.val) + 1) s₁.val)
          ((msoHintikkaCode_eq_iff k ((m - s₁.val) + 1) s₁.val _ _).mp hX)
      · right
        have hmem : msoHintikkaCode k ⟨I₂.word, I₂.sets, Fin.snoc I₂.elems y⟩ ∈
            Finset.univ.image (fun x : Fin I₁.word.len ↦
              msoHintikkaCode k ⟨I₁.word, I₁.sets, Fin.snoc I₁.elems x⟩) :=
          hc2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        refine ⟨x, ?_⟩
        congr 2
        exact Quotient.sound (s := interpEquivMSOSetoid k (m - s₁.val) (s₁.val + 1))
          ((msoHintikkaCode_eq_iff k (m - s₁.val) (s₁.val + 1) _ _).mp hx)

/-- **Lemma 3(a) (`k-types`)**: $M_{k + 1}(m) \le 2^{M_k(m + 1)}$ for all $k, m \in \mathbb{N}$. -/
theorem numInterpTypesMSO_succ_le (k m : ℕ) :
    numInterpTypesMSO (k + 1) m ≤ 2 ^ numInterpTypesMSO k (m + 1) := by
  rw [← natCard_msoClassSum (k + 1) m, ← natCard_msoClassSum k (m + 1)]
  let embed : MSOClassSum (k + 1) m → Set (MSOClassSum k (m + 1)) := fun p ↦
    Quotient.lift (qCodeMSO k m p.1)
      (fun I J h ↦ (qCodeMSO_eq_iff k m p.1 p.1 I J).mpr ⟨rfl, h⟩) p.2
  have hinj : Function.Injective embed := by
    rintro ⟨s₁, ⟨I₁⟩⟩ ⟨s₂, ⟨I₂⟩⟩ hq
    obtain ⟨hs, heq⟩ := (qCodeMSO_eq_iff k m s₁ s₂ I₁ I₂).mp hq
    subst hs
    exact Sigma.ext rfl (heq_of_eq (Quotient.sound heq))
  have : Fintype (MSOClassSum k (m + 1)) := Fintype.ofFinite (MSOClassSum k (m + 1))
  calc
    Nat.card (MSOClassSum (k + 1) m)
      ≤ Nat.card (Set (MSOClassSum k (m + 1))) := Nat.card_le_card_of_injective _ hinj
    _ = Fintype.card (Set (MSOClassSum k (m + 1))) := Nat.card_eq_fintype_card
    _ = 2 ^ Fintype.card (MSOClassSum k (m + 1)) := Fintype.card_set
    _ = 2 ^ Nat.card (MSOClassSum k (m + 1)) := by rw [Nat.card_eq_fintype_card]

/-! ### Explicit Tower Upper Bounds — Theorem 2, Corollary 3, and Corollary 4 -/

private theorem numInterpTypesFO_le_ntower :
    ∀ (k s : ℕ),
      numInterpTypesFO k s ≤ ntower (k + logStar (((k + s) ^ 2 + (k + s) : ℕ) : ℝ) + 1)
  | 0, s => by
    have h0 := numInterpTypesFO_zero_le s
    have hls : s ^ 2 + s ≤ ntower (logStar ((s ^ 2 + s : ℕ) : ℝ)) :=
      nat_le_ntower_logStar (s ^ 2 + s)
    calc
      numInterpTypesFO 0 s ≤ 2 ^ (s ^ 2 + s) := h0
      _ ≤ 2 ^ ntower (logStar ((s ^ 2 + s : ℕ) : ℝ)) := Nat.pow_le_pow_right (by decide) hls
      _ = ntower (0 + logStar (((0 + s) ^ 2 + (0 + s) : ℕ) : ℝ) + 1) := by
        simp [ntower_succ]
  | k + 1, s => by
    have ih := numInterpTypesFO_le_ntower k (s + 1)
    have hidx : k + (s + 1) = (k + 1) + s := by omega
    rw [hidx] at ih
    calc
      numInterpTypesFO (k + 1) s ≤ 2 ^ numInterpTypesFO k (s + 1) :=
        numInterpTypesFO_succ_le k s
      _ ≤ 2 ^ ntower (k + logStar ((((k + 1) + s) ^ 2 + ((k + 1) + s) : ℕ) : ℝ) + 1) :=
        Nat.pow_le_pow_right (by decide) ih
      _ = ntower (k + 1 + logStar ((((k + 1) + s) ^ 2 + ((k + 1) + s) : ℕ) : ℝ) + 1) := by
        rw [← ntower_succ]
        congr 1
        omega

private theorem numInterpTypesMSO_le_ntower :
    ∀ (k m : ℕ),
      numInterpTypesMSO k m ≤ ntower (k + logStar (((k + m + 1) ^ 2 : ℕ) : ℝ) + 1)
  | 0, m => by
    have h0 := numInterpTypesMSO_zero_le m
    have hls : (m + 1) ^ 2 ≤ ntower (logStar (((m + 1) ^ 2 : ℕ) : ℝ)) :=
      nat_le_ntower_logStar ((m + 1) ^ 2)
    calc
      numInterpTypesMSO 0 m ≤ 2 ^ ((m + 1) ^ 2) := h0
      _ ≤ 2 ^ ntower (logStar (((m + 1) ^ 2 : ℕ) : ℝ)) := Nat.pow_le_pow_right (by decide) hls
      _ = ntower (0 + logStar (((0 + m + 1) ^ 2 : ℕ) : ℝ) + 1) := by
        simp [ntower_succ]
  | k + 1, m => by
    have ih := numInterpTypesMSO_le_ntower k (m + 1)
    have hidx : k + (m + 1) + 1 = (k + 1) + m + 1 := by omega
    rw [hidx] at ih
    calc
      numInterpTypesMSO (k + 1) m ≤ 2 ^ numInterpTypesMSO k (m + 1) :=
        numInterpTypesMSO_succ_le k m
      _ ≤ 2 ^ ntower (k + logStar ((((k + 1) + m + 1) ^ 2 : ℕ) : ℝ) + 1) :=
        Nat.pow_le_pow_right (by decide) ih
      _ = ntower (k + 1 + logStar ((((k + 1) + m + 1) ^ 2 : ℕ) : ℝ) + 1) := by
        rw [← ntower_succ]
        congr 1
        omega

/-- **Theorem 2 (FO part)**: $N_{\FO_k} \le \mathrm{tower}(k + \log^*(k^2 + k) + 1)$ for all
$k \in \mathbb{N}$. -/
theorem numTypesFO_forankFragment_le_tower (k : ℕ) :
    numTypesFO (FORankFragment k) ≤ tower ((k : ℝ) + logStar ((k : ℝ) ^ 2 + (k : ℝ)) + 1) := by
  rw [← numInterpTypesFO_zero_eq]
  have h := numInterpTypesFO_le_ntower k 0
  simp only [Nat.add_zero] at h
  have hcast :
      tower ((k : ℝ) + logStar ((k : ℝ) ^ 2 + (k : ℝ)) + 1) =
        ntower (k + logStar (((k ^ 2 + k : ℕ) : ℝ)) + 1) := by
    have harg : (k : ℝ) ^ 2 + (k : ℝ) = ((k ^ 2 + k : ℕ) : ℝ) := by push_cast; ring
    rw [harg]
    have hnat : ((k : ℝ) + (logStar (((k ^ 2 + k : ℕ) : ℝ)) : ℝ) + 1) =
        ((k + logStar (((k ^ 2 + k : ℕ) : ℝ)) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, tower_natCast]
  rw [hcast]
  exact h

/-- **Theorem 2 (MSO part)**: $N_{\MSO_k} \le \mathrm{tower}(k + \log^*((k + 1)^2) + 1)$ for all
$k \in \mathbb{N}$. -/
theorem numTypesMSO_msorankFragment_le_tower (k : ℕ) :
    numTypesMSO (MSORankFragment k) ≤ tower ((k : ℝ) + logStar (((k : ℝ) + 1) ^ 2) + 1) := by
  rw [← numInterpTypesMSO_zero_eq]
  have h := numInterpTypesMSO_le_ntower k 0
  simp only [Nat.add_zero] at h
  have hcast :
      tower ((k : ℝ) + logStar (((k : ℝ) + 1) ^ 2) + 1) =
        ntower (k + logStar (((k + 1) ^ 2 : ℕ) : ℝ) + 1) := by
    have harg : ((k : ℝ) + 1) ^ 2 = (((k + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    rw [harg]
    have hnat : ((k : ℝ) + (logStar ((((k + 1) ^ 2 : ℕ) : ℝ)) : ℝ) + 1) =
        ((k + logStar ((((k + 1) ^ 2 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hnat, tower_natCast]
  rw [hcast]
  exact h

/-- **Corollary 3 (FO definability part)**:
$\mathrm{DN}(\FO_k) \le \mathrm{tower}(k + \log^*(k^2 + k) + 1)$. -/
theorem defNumFO_forankFragment_le_tower (k : ℕ) :
    defNumFO (FORankFragment k) ≤ tower ((k : ℝ) + logStar ((k : ℝ) ^ 2 + (k : ℝ)) + 1) :=
  (defNumFO_forankFragment_le k).trans (numTypesFO_forankFragment_le_tower k)

/-- **Corollary 3 (FO Löwenheim–Skolem part)**:
$\mathrm{LS}(\FO_k) \le \mathrm{tower}(k + \log^*(k^2 + k) + 1)$. -/
theorem lsNumFO_forankFragment_le_tower (k : ℕ) :
    lsNumFO (FORankFragment k) ≤ tower ((k : ℝ) + logStar ((k : ℝ) ^ 2 + (k : ℝ)) + 1) :=
  (lsNumFO_forankFragment_le k).trans (numTypesFO_forankFragment_le_tower k)

/-- **Corollary 3 (FO Hanf part)**:
$\mathrm{H}(\FO_k) \le \mathrm{tower}(k + \log^*(k^2 + k) + 1)$. -/
theorem hanfNumFO_forankFragment_le_tower (k : ℕ) :
    hanfNumFO (FORankFragment k) ≤ tower ((k : ℝ) + logStar ((k : ℝ) ^ 2 + (k : ℝ)) + 1) :=
  (hanfNumFO_forankFragment_le k).trans (numTypesFO_forankFragment_le_tower k)

/-- **Corollary 3 (MSO definability part)**:
$\mathrm{DN}(\MSO_k) \le \mathrm{tower}(k + \log^*((k + 1)^2) + 1)$. -/
theorem defNumMSO_msorankFragment_le_tower (k : ℕ) :
    defNumMSO (MSORankFragment k) ≤ tower ((k : ℝ) + logStar (((k : ℝ) + 1) ^ 2) + 1) :=
  (defNumMSO_msorankFragment_le k).trans (numTypesMSO_msorankFragment_le_tower k)

/-- **Corollary 3 (MSO Löwenheim–Skolem part)**:
$\mathrm{LS}(\MSO_k) \le \mathrm{tower}(k + \log^*((k + 1)^2) + 1)$. -/
theorem lsNumMSO_msorankFragment_le_tower (k : ℕ) :
    lsNumMSO (MSORankFragment k) ≤ tower ((k : ℝ) + logStar (((k : ℝ) + 1) ^ 2) + 1) :=
  (lsNumMSO_msorankFragment_le k).trans (numTypesMSO_msorankFragment_le_tower k)

/-- **Corollary 3 (MSO Hanf part)**:
$\mathrm{H}(\MSO_k) \le \mathrm{tower}(k + \log^*((k + 1)^2) + 1)$. -/
theorem hanfNumMSO_msorankFragment_le_tower (k : ℕ) :
    hanfNumMSO (MSORankFragment k) ≤ tower ((k : ℝ) + logStar (((k : ℝ) + 1) ^ 2) + 1) :=
  (hanfNumMSO_msorankFragment_le k).trans (numTypesMSO_msorankFragment_le_tower k)

/-! ### Small-Sentence Model-Length Collapse for $n = 3$ and Corollary 4 -/

private theorem tower_three_half_fo_ge_sixteen :
    16 ≤ tower ((3 : ℝ) / 2 + logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) + 1) := by
  have h1 : (ntower 1 : ℝ) < ((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2 := by
    norm_num [ntower]
  have hls : 2 ≤ logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) := by
    by_contra hlt
    push Not at hlt
    have hle1 : logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) ≤ 1 := by omega
    have hnt :
        (ntower (logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2)) : ℝ) ≤ (ntower 1 : ℝ) :=
      Nat.cast_le.mpr (ntower_mono hle1)
    linarith [le_ntower_logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2)]
  have hreal : (4 : ℝ) ≤ (3 : ℝ) / 2 + (logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) : ℝ) := Nat.cast_le.mpr hls
    linarith
  calc
    16 = ntower 3 := rfl
    _ ≤ ntower 4 := ntower_mono (by decide)
    _ = tower (4 : ℝ) := (tower_natCast 4).symm
    _ ≤ tower ((3 : ℝ) / 2 + logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) + 1) :=
      tower_mono hreal

private theorem tower_three_half_mso_ge_sixteen :
    16 ≤ tower ((3 : ℝ) / 2 + logStar (((3 : ℝ) / 2 + 1) ^ 2) + 1) := by
  refine tower_three_half_fo_ge_sixteen.trans (tower_mono ?_)
  have harg : ((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2 ≤ ((3 : ℝ) / 2 + 1) ^ 2 := by norm_num
  have hls :
      (logStar (((3 : ℝ) / 2) ^ 2 + (3 : ℝ) / 2) : ℝ) ≤
        (logStar (((3 : ℝ) / 2 + 1) ^ 2) : ℝ) :=
    Nat.cast_le.mpr (logStar_mono harg)
  linarith

private theorem le_tower_half_fo_of_le_two_mul {m n : ℕ} (hmn : 2 * m ≤ n)
    {x : ℕ} (hx : x ≤ tower ((m : ℝ) + logStar ((m : ℝ) ^ 2 + (m : ℝ)) + 1)) :
    x ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) + 1) := by
  refine hx.trans (tower_mono ?_)
  have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hquad : (m : ℝ) ^ 2 + (m : ℝ) ≤ ((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2 := by
    nlinarith
  have hls :
      (logStar ((m : ℝ) ^ 2 + (m : ℝ)) : ℝ) ≤
        (logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) : ℝ) :=
    Nat.cast_le.mpr (logStar_mono hquad)
  linarith

private theorem le_tower_half_mso_of_le_two_mul {m n : ℕ} (hmn : 2 * m ≤ n)
    {x : ℕ} (hx : x ≤ tower ((m : ℝ) + logStar (((m : ℝ) + 1) ^ 2) + 1)) :
    x ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2 + 1) ^ 2) + 1) := by
  refine hx.trans (tower_mono ?_)
  have hm_le : (m : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hquad : ((m : ℝ) + 1) ^ 2 ≤ ((n : ℝ) / 2 + 1) ^ 2 := by
    nlinarith
  have hls :
      (logStar (((m : ℝ) + 1) ^ 2) : ℝ) ≤
        (logStar (((n : ℝ) / 2 + 1) ^ 2) : ℝ) :=
    Nat.cast_le.mpr (logStar_mono hquad)
  linarith

private theorem minModelLenMSO_msoFragment_three_le_tower {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment 3) :
    minModelLenMSO φ ≤ tower ((3 : ℝ) / 2 + logStar (((3 : ℝ) / 2 + 1) ^ 2) + 1) := by
  by_cases hqr1 : φ.qr ≤ 1
  · exact le_tower_half_mso_of_le_two_mul (by decide : 2 * 1 ≤ 3)
      ((minModelLenMSO_le_numTypesMSO 1 hqr1).trans (numTypesMSO_msorankFragment_le_tower 1))
  · push Not at hqr1
    exact (minModelLenMSO_msoFragment_three_le_of_two_le_qr hφ hqr1).trans
      ((by decide : 2 ≤ 16).trans tower_three_half_mso_ge_sixteen)

private theorem maxModelLenMSO_msoFragment_three_le_tower {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment 3) :
    maxModelLenMSO φ ≤ tower ((3 : ℝ) / 2 + logStar (((3 : ℝ) / 2 + 1) ^ 2) + 1) := by
  by_cases hqr1 : φ.qr ≤ 1
  · exact le_tower_half_mso_of_le_two_mul (by decide : 2 * 1 ≤ 3)
      ((maxModelLenMSO_le_numTypesMSO 1 hqr1).trans (numTypesMSO_msorankFragment_le_tower 1))
  · push Not at hqr1
    exact (maxModelLenMSO_msoFragment_three_le_of_two_le_qr hφ hqr1).trans
      ((by decide : 2 ≤ 16).trans tower_three_half_mso_ge_sixteen)

private theorem minModelLenFO_foFragment_le_tower {n : ℕ} {φ : FOFormula 0}
    (hφ : φ ∈ FOFragment n) :
    minModelLenFO φ ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : 2 * m = m + m := by omega
    rw [← h2] at hφ ⊢
    obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment hφ
    have hset :
        {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
          {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
      ext k; simp [heq]
    have hmin : minModelLenFO φ = minModelLenFO ψ := by
      unfold minModelLenFO; rw [hset]
    rw [hmin]
    exact le_tower_half_fo_of_le_two_mul le_rfl
      ((minModelLenFO_le_numTypesFO m hψ).trans (numTypesFO_forankFragment_le_tower m))
  · by_cases hm1 : m = 1
    · subst hm1
      by_cases hqr1 : φ.qr ≤ 1
      · exact le_tower_half_fo_of_le_two_mul (by decide : 2 * 1 ≤ 3)
          ((minModelLenFO_le_numTypesFO 1 hqr1).trans (numTypesFO_forankFragment_le_tower 1))
      · push Not at hqr1
        have hmso : φ.toMSO ∈ MSOFragment 3 := by
          change φ.toMSO.size ≤ 3; rw [FOFormula.size_toMSO]; exact hφ
        have hset :
            {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
              {k : ℕ | ∃ w : Word, w.len = k ∧ φ.toMSO.Sat w} := by
          ext k; simp
        have hmin : minModelLenFO φ = minModelLenMSO φ.toMSO := by
          unfold minModelLenFO minModelLenMSO; rw [hset]
        have hqr2 : 2 ≤ φ.toMSO.qr := by
          rw [FOFormula.qr_toMSO]; exact hqr1
        rw [hmin]
        exact (minModelLenMSO_msoFragment_three_le_of_two_le_qr hmso hqr2).trans
          ((by decide : 2 ≤ 16).trans tower_three_half_fo_ge_sixteen)
    · obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment_odd hm1 hφ
      have hset :
          {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
            {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
        ext k; simp [heq]
      have hmin : minModelLenFO φ = minModelLenFO ψ := by
        unfold minModelLenFO; rw [hset]
      rw [hmin]
      exact le_tower_half_fo_of_le_two_mul (by omega)
        ((minModelLenFO_le_numTypesFO m hψ).trans (numTypesFO_forankFragment_le_tower m))

private theorem maxModelLenFO_foFragment_le_tower {n : ℕ} {φ : FOFormula 0}
    (hφ : φ ∈ FOFragment n) :
    maxModelLenFO φ ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : 2 * m = m + m := by omega
    rw [← h2] at hφ ⊢
    obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment hφ
    have hset :
        {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
          {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
      ext k; simp [heq]
    have hmax : maxModelLenFO φ = maxModelLenFO ψ := by
      unfold maxModelLenFO; rw [hset]
    rw [hmax]
    exact le_tower_half_fo_of_le_two_mul le_rfl
      ((maxModelLenFO_le_numTypesFO m hψ).trans (numTypesFO_forankFragment_le_tower m))
  · by_cases hm1 : m = 1
    · subst hm1
      by_cases hqr1 : φ.qr ≤ 1
      · exact le_tower_half_fo_of_le_two_mul (by decide : 2 * 1 ≤ 3)
          ((maxModelLenFO_le_numTypesFO 1 hqr1).trans (numTypesFO_forankFragment_le_tower 1))
      · push Not at hqr1
        have hmso : φ.toMSO ∈ MSOFragment 3 := by
          change φ.toMSO.size ≤ 3; rw [FOFormula.size_toMSO]; exact hφ
        have hset :
            {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
              {k : ℕ | ∃ w : Word, w.len = k ∧ φ.toMSO.Sat w} := by
          ext k; simp
        have hmax : maxModelLenFO φ = maxModelLenMSO φ.toMSO := by
          unfold maxModelLenFO maxModelLenMSO; rw [hset]
        have hqr2 : 2 ≤ φ.toMSO.qr := by
          rw [FOFormula.qr_toMSO]; exact hqr1
        rw [hmax]
        exact (maxModelLenMSO_msoFragment_three_le_of_two_le_qr hmso hqr2).trans
          ((by decide : 2 ≤ 16).trans tower_three_half_fo_ge_sixteen)
    · obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment_odd hm1 hφ
      have hset :
          {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
            {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
        ext k; simp [heq]
      have hmax : maxModelLenFO φ = maxModelLenFO ψ := by
        unfold maxModelLenFO; rw [hset]
      rw [hmax]
      exact le_tower_half_fo_of_le_two_mul (by omega)
        ((maxModelLenFO_le_numTypesFO m hψ).trans (numTypesFO_forankFragment_le_tower m))

private theorem minModelLenMSO_msoFragment_le_tower {n : ℕ} {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment n) :
    minModelLenMSO φ ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2 + 1) ^ 2) + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : 2 * m = m + m := by omega
    rw [← h2] at hφ ⊢
    obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment hφ
    have hset :
        {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
          {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
      ext k; simp [heq]
    have hmin : minModelLenMSO φ = minModelLenMSO ψ := by
      unfold minModelLenMSO; rw [hset]
    rw [hmin]
    exact le_tower_half_mso_of_le_two_mul le_rfl
      ((minModelLenMSO_le_numTypesMSO m hψ).trans (numTypesMSO_msorankFragment_le_tower m))
  · by_cases hm1 : m = 1
    · subst hm1
      exact minModelLenMSO_msoFragment_three_le_tower hφ
    · obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment_odd hm1 hφ
      have hset :
          {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
            {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
        ext k; simp [heq]
      have hmin : minModelLenMSO φ = minModelLenMSO ψ := by
        unfold minModelLenMSO; rw [hset]
      rw [hmin]
      exact le_tower_half_mso_of_le_two_mul (by omega)
        ((minModelLenMSO_le_numTypesMSO m hψ).trans (numTypesMSO_msorankFragment_le_tower m))

private theorem maxModelLenMSO_msoFragment_le_tower {n : ℕ} {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment n) :
    maxModelLenMSO φ ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2 + 1) ^ 2) + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : 2 * m = m + m := by omega
    rw [← h2] at hφ ⊢
    obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment hφ
    have hset :
        {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
          {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
      ext k; simp [heq]
    have hmax : maxModelLenMSO φ = maxModelLenMSO ψ := by
      unfold maxModelLenMSO; rw [hset]
    rw [hmax]
    exact le_tower_half_mso_of_le_two_mul le_rfl
      ((maxModelLenMSO_le_numTypesMSO m hψ).trans (numTypesMSO_msorankFragment_le_tower m))
  · by_cases hm1 : m = 1
    · subst hm1
      exact maxModelLenMSO_msoFragment_three_le_tower hφ
    · obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment_odd hm1 hφ
      have hset :
          {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} =
            {k : ℕ | ∃ w : Word, w.len = k ∧ ψ.Sat w} := by
        ext k; simp [heq]
      have hmax : maxModelLenMSO φ = maxModelLenMSO ψ := by
        unfold maxModelLenMSO; rw [hset]
      rw [hmax]
      exact le_tower_half_mso_of_le_two_mul (by omega)
        ((maxModelLenMSO_le_numTypesMSO m hψ).trans (numTypesMSO_msorankFragment_le_tower m))

/-- **Corollary 4 (FO Löwenheim–Skolem part)**: for every $n \in \mathbb{N}$,
$\mathrm{LS}(\FO[n]) \le \mathrm{tower}(n/2 + \log^*((n/2)^2 + n/2) + 1)$. -/
theorem lsNumFO_foFragment_le_tower (n : ℕ) :
    lsNumFO (FOFragment n) ≤
      tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) + 1) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact minModelLenFO_foFragment_le_tower hφ

/-- **Corollary 4 (FO Hanf part)**: for every $n \in \mathbb{N}$,
$\mathrm{H}(\FO[n]) \le \mathrm{tower}(n/2 + \log^*((n/2)^2 + n/2) + 1)$. -/
theorem hanfNumFO_foFragment_le_tower (n : ℕ) :
    hanfNumFO (FOFragment n) ≤
      tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) + 1) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact maxModelLenFO_foFragment_le_tower hφ

/-- **Corollary 4 (FO definability part)**: for every $n \in \mathbb{N}$,
$\mathrm{DN}(\FO[n]) \le \mathrm{tower}(n/2 + \log^*((n/2)^2 + n/2) + 1)$. -/
theorem defNumFO_foFragment_le_tower (n : ℕ) :
    defNumFO (FOFragment n) ≤
      tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2) ^ 2 + (n : ℝ) / 2) + 1) := by
  refine csSup_le' ?_
  rintro _ ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  rw [← (minModelLenFO_eq_and_maxModelLenFO_eq_of_defines hdef).1]
  exact minModelLenFO_foFragment_le_tower hφ

/-- **Corollary 4 (MSO Löwenheim–Skolem part)**: for every $n \in \mathbb{N}$,
$\mathrm{LS}(\MSO[n]) \le \mathrm{tower}(n/2 + \log^*((n/2 + 1)^2) + 1)$. -/
theorem lsNumMSO_msoFragment_le_tower (n : ℕ) :
    lsNumMSO (MSOFragment n) ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2 + 1) ^ 2) + 1) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact minModelLenMSO_msoFragment_le_tower hφ

/-- **Corollary 4 (MSO Hanf part)**: for every $n \in \mathbb{N}$,
$\mathrm{H}(\MSO[n]) \le \mathrm{tower}(n/2 + \log^*((n/2 + 1)^2) + 1)$. -/
theorem hanfNumMSO_msoFragment_le_tower (n : ℕ) :
    hanfNumMSO (MSOFragment n) ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2 + 1) ^ 2) + 1) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact maxModelLenMSO_msoFragment_le_tower hφ

/-- **Corollary 4 (MSO definability part)**: for every $n \in \mathbb{N}$,
$\mathrm{DN}(\MSO[n]) \le \mathrm{tower}(n/2 + \log^*((n/2 + 1)^2) + 1)$. -/
theorem defNumMSO_msoFragment_le_tower (n : ℕ) :
    defNumMSO (MSOFragment n) ≤ tower ((n : ℝ) / 2 + logStar (((n : ℝ) / 2 + 1) ^ 2) + 1) := by
  refine csSup_le' ?_
  rintro _ ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  rw [← (minModelLenMSO_eq_and_maxModelLenMSO_eq_of_defines hdef).1]
  exact minModelLenMSO_msoFragment_le_tower hφ

end Papers.arxiv_2202_10180
