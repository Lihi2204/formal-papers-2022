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

public import «Papers».arxiv_2202_10180.UpperBounds.HintikkaMSO

/-!
# Model-Length and Size-to-Rank Upper Bounds in FO and MSO

This module formalizes **Proposition 2** (`\label{mlm-bound}`), **Corollary 1** (`\label{DNLleNL}`),
**Lemma 1** (`\label{2n-lemma}`, together with the odd-size reduction $\mathrm{FO}[2m+1] \le \FO_m$
and $\mathrm{MSO}[2m+1] \le \MSO_m$ for $m \ne 1$), and **Corollary 2** (`\label{sizeNL}`) from
Section 3.1 of Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO*
(`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».minModelLenFO_le_numTypesFO`,
  `Papers.«arxiv-2202.10180».maxModelLenFO_le_numTypesFO`,
  `Papers.«arxiv-2202.10180».minModelLenMSO_le_numTypesMSO`,
  `Papers.«arxiv-2202.10180».maxModelLenMSO_le_numTypesMSO`
- `Papers.«arxiv-2202.10180».lsNumFO_forankFragment_le`,
  `Papers.«arxiv-2202.10180».hanfNumFO_forankFragment_le`,
  `Papers.«arxiv-2202.10180».defNumFO_forankFragment_le`,
  `Papers.«arxiv-2202.10180».lsNumMSO_msorankFragment_le`,
  `Papers.«arxiv-2202.10180».hanfNumMSO_msorankFragment_le`,
  `Papers.«arxiv-2202.10180».defNumMSO_msorankFragment_le`
- `Papers.«arxiv-2202.10180».exists_equiv_forankFragment_of_foFragment`,
  `Papers.«arxiv-2202.10180».exists_equiv_msorankFragment_of_msoFragment`,
  `Papers.«arxiv-2202.10180».exists_equiv_forankFragment_of_foFragment_odd`,
  `Papers.«arxiv-2202.10180».exists_equiv_msorankFragment_of_msoFragment_odd`
- `Papers.«arxiv-2202.10180».defNumFO_foFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».lsNumFO_foFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».hanfNumFO_foFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».defNumMSO_msoFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».lsNumMSO_msoFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».hanfNumMSO_msoFragment_two_mul_le`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 3.1 (`\label{mlm-bound}`, `\label{DNLleNL}`, `\label{2n-lemma}`, `\label{sizeNL}`):
    Proposition 2, Corollary 1, Lemma 1, and Corollary 2.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Pumping Bounds for Quantifier-Rank Fragments — Proposition 2 & Corollary 1 -/

private theorem exists_shorter_and_longer_of_numTypesFO_lt (k : ℕ) {φ : FOFormula 0}
    (hφ : φ ∈ FORankFragment k) {w : Word} (hsat : φ.Sat w)
    (hlen : numTypesFO (FORankFragment k) < w.len) :
    (∃ w' : Word, φ.Sat w' ∧ w'.len < w.len) ∧
      (∃ w'' : Word, φ.Sat w'' ∧ w.len < w''.len) := by
  unfold numTypesFO at hlen
  have : Fintype (Quotient (wordEquivFOSetoid (FORankFragment k))) := Fintype.ofFinite _
  let f : Fin w.len → Quotient (wordEquivFOSetoid (FORankFragment k)) := fun i ↦
    Quotient.mk _ (w.takePrefix (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt))
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
    omega
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨i₁, i₂, hfeq, hne⟩ := hnotinj
  have hval_ne : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  suffices hstep : ∀ a b : ℕ, (hab : a < b) → (hb : b < w.len) →
      WordEquivFO (FORankFragment k)
        (w.takePrefix (a + 1) (Nat.succ_pos _) (by omega))
        (w.takePrefix (b + 1) (Nat.succ_pos _) (by omega)) →
      (∃ w' : Word, φ.Sat w' ∧ w'.len < w.len) ∧
        (∃ w'' : Word, φ.Sat w'' ∧ w.len < w''.len) by
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hstep i₁.val i₂.val hlt i₂.isLt (Quotient.exact hfeq)
    · exact hstep i₂.val i₁.val hgt i₁.isLt (Quotient.exact hfeq.symm)
  intro a b hab hb heq
  have ha1 : a + 1 < w.len := by omega
  let u₁ := w.takePrefix (a + 1) (Nat.succ_pos _) ha1.le
  let u₂ := w.takePrefix (b + 1) (Nat.succ_pos _) (by omega)
  let v₁ := w.dropSuffix (a + 1) ha1
  have hw₁ : u₁.append v₁ = w :=
    Word.takePrefix_append_dropSuffix w (a + 1) (Nat.succ_pos _) ha1
  by_cases hb1 : b + 1 < w.len
  · let v₂ := w.dropSuffix (b + 1) hb1
    have hw₂ : u₂.append v₂ = w :=
      Word.takePrefix_append_dropSuffix w (b + 1) (Nat.succ_pos _) hb1
    refine ⟨⟨u₁.append v₂, ?_, ?_⟩, ⟨u₂.append v₁, ?_, ?_⟩⟩
    · have h12 := wordEquivFO_append k heq ((wordEquivFOSetoid (FORankFragment k)).refl v₂) φ hφ
      rw [hw₂] at h12
      exact h12.mpr hsat
    · simp [u₁, v₂]; omega
    · have h21 :=
        wordEquivFO_append k (fun ψ hψ ↦ (heq ψ hψ).symm)
          ((wordEquivFOSetoid (FORankFragment k)).refl v₁) φ hφ
      rw [hw₁] at h21
      exact h21.mpr hsat
    · simp [u₂, v₁]; omega
  · have hu₂ : u₂ = w := by
      ext1
      exact List.take_of_length_le (by change w.len ≤ b + 1; omega)
    refine ⟨⟨u₁, ?_, ?_⟩, ⟨w.append v₁, ?_, ?_⟩⟩
    · rw [← hu₂] at hsat
      exact (heq φ hφ).mpr hsat
    · simp [u₁]; omega
    · have h21 : FOFormula.Sat (u₂.append v₁) φ ↔ FOFormula.Sat (u₁.append v₁) φ :=
        wordEquivFO_append k (fun ψ hψ ↦ (heq ψ hψ).symm)
          ((wordEquivFOSetoid (FORankFragment k)).refl v₁) φ hφ
      rw [hu₂, hw₁] at h21
      exact h21.mpr hsat
    · simp [v₁]; omega

/-- **Proposition 2 (`mlm-bound`, FO minimal model length)**: $\mu(\varphi) \le N_{\FO_k}$ for
every sentence $\varphi \in \FO_k$. -/
theorem minModelLenFO_le_numTypesFO (k : ℕ) {φ : FOFormula 0} (hφ : φ ∈ FORankFragment k) :
    minModelLenFO φ ≤ numTypesFO (FORankFragment k) := by
  let S : Set ℕ := {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}
  by_cases hne : S.Nonempty
  · obtain ⟨w₀, hw₀_len, hw₀_sat⟩ := Nat.sInf_mem hne
    by_contra hlt
    push Not at hlt
    change numTypesFO (FORankFragment k) < sInf S at hlt
    rw [← hw₀_len] at hlt
    obtain ⟨⟨w', hw'_sat, hw'_lt⟩, _⟩ :=
      exists_shorter_and_longer_of_numTypesFO_lt k hφ hw₀_sat hlt
    have hle : sInf S ≤ w'.len := Nat.sInf_le ⟨w', rfl, hw'_sat⟩
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [minModelLenFO, S, hne]

/-- **Proposition 2 (`mlm-bound`, FO maximal model length)**: $\nu(\varphi) \le N_{\FO_k}$ for
every sentence $\varphi \in \FO_k$. -/
theorem maxModelLenFO_le_numTypesFO (k : ℕ) {φ : FOFormula 0} (hφ : φ ∈ FORankFragment k) :
    maxModelLenFO φ ≤ numTypesFO (FORankFragment k) := by
  let S : Set ℕ := {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}
  have hstep_long : ∀ m : ℕ, numTypesFO (FORankFragment k) < m → m ∈ S → ∃ m' ∈ S, m < m' := by
    rintro m hm ⟨w, rfl, hsat⟩
    obtain ⟨_, ⟨w'', hw''_sat, hw''_lt⟩⟩ :=
      exists_shorter_and_longer_of_numTypesFO_lt k hφ hsat hm
    exact ⟨w''.len, ⟨w'', rfl, hw''_sat⟩, hw''_lt⟩
  by_cases hbdd : BddAbove S
  · refine csSup_le' ?_
    rintro n hn
    by_contra hlt
    push Not at hlt
    have hgrow : ∀ d : ℕ, ∃ m ∈ S, n + d ≤ m := by
      intro d
      induction d with
      | zero => exact ⟨n, hn, le_rfl⟩
      | succ d ih =>
        obtain ⟨m, hmS, hmd⟩ := ih
        obtain ⟨m', hm'S, hmm'⟩ := hstep_long m (by omega) hmS
        exact ⟨m', hm'S, by omega⟩
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨m, hmS, hBm⟩ := hgrow (B + 1)
    have := hB hmS
    omega
  · rw [maxModelLenFO, Nat.sSup_of_not_bddAbove hbdd]
    exact Nat.zero_le _

private theorem exists_shorter_and_longer_of_numTypesMSO_lt (k : ℕ) {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSORankFragment k) {w : Word} (hsat : φ.Sat w)
    (hlen : numTypesMSO (MSORankFragment k) < w.len) :
    (∃ w' : Word, φ.Sat w' ∧ w'.len < w.len) ∧
      (∃ w'' : Word, φ.Sat w'' ∧ w.len < w''.len) := by
  unfold numTypesMSO at hlen
  have : Fintype (Quotient (wordEquivMSOSetoid (MSORankFragment k))) := Fintype.ofFinite _
  let f : Fin w.len → Quotient (wordEquivMSOSetoid (MSORankFragment k)) := fun i ↦
    Quotient.mk _ (w.takePrefix (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt))
  have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle
    omega
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨i₁, i₂, hfeq, hne⟩ := hnotinj
  have hval_ne : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  suffices hstep : ∀ a b : ℕ, (hab : a < b) → (hb : b < w.len) →
      WordEquivMSO (MSORankFragment k)
        (w.takePrefix (a + 1) (Nat.succ_pos _) (by omega))
        (w.takePrefix (b + 1) (Nat.succ_pos _) (by omega)) →
      (∃ w' : Word, φ.Sat w' ∧ w'.len < w.len) ∧
        (∃ w'' : Word, φ.Sat w'' ∧ w.len < w''.len) by
    rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact hstep i₁.val i₂.val hlt i₂.isLt (Quotient.exact hfeq)
    · exact hstep i₂.val i₁.val hgt i₁.isLt (Quotient.exact hfeq.symm)
  intro a b hab hb heq
  have ha1 : a + 1 < w.len := by omega
  let u₁ := w.takePrefix (a + 1) (Nat.succ_pos _) ha1.le
  let u₂ := w.takePrefix (b + 1) (Nat.succ_pos _) (by omega)
  let v₁ := w.dropSuffix (a + 1) ha1
  have hw₁ : u₁.append v₁ = w :=
    Word.takePrefix_append_dropSuffix w (a + 1) (Nat.succ_pos _) ha1
  by_cases hb1 : b + 1 < w.len
  · let v₂ := w.dropSuffix (b + 1) hb1
    have hw₂ : u₂.append v₂ = w :=
      Word.takePrefix_append_dropSuffix w (b + 1) (Nat.succ_pos _) hb1
    refine ⟨⟨u₁.append v₂, ?_, ?_⟩, ⟨u₂.append v₁, ?_, ?_⟩⟩
    · have h12 := wordEquivMSO_append k heq ((wordEquivMSOSetoid (MSORankFragment k)).refl v₂) φ hφ
      rw [hw₂] at h12
      exact h12.mpr hsat
    · simp [u₁, v₂]; omega
    · have h21 :=
        wordEquivMSO_append k (fun ψ hψ ↦ (heq ψ hψ).symm)
          ((wordEquivMSOSetoid (MSORankFragment k)).refl v₁) φ hφ
      rw [hw₁] at h21
      exact h21.mpr hsat
    · simp [u₂, v₁]; omega
  · have hu₂ : u₂ = w := by
      ext1
      exact List.take_of_length_le (by change w.len ≤ b + 1; omega)
    refine ⟨⟨u₁, ?_, ?_⟩, ⟨w.append v₁, ?_, ?_⟩⟩
    · rw [← hu₂] at hsat
      exact (heq φ hφ).mpr hsat
    · simp [u₁]; omega
    · have h21 : MSOFormula.Sat (u₂.append v₁) φ ↔ MSOFormula.Sat (u₁.append v₁) φ :=
        wordEquivMSO_append k (fun ψ hψ ↦ (heq ψ hψ).symm)
          ((wordEquivMSOSetoid (MSORankFragment k)).refl v₁) φ hφ
      rw [hu₂, hw₁] at h21
      exact h21.mpr hsat
    · simp [v₁]; omega

/-- **Proposition 2 (`mlm-bound`, MSO minimal model length)**: $\mu(\varphi) \le N_{\MSO_k}$ for
every sentence $\varphi \in \MSO_k$. -/
theorem minModelLenMSO_le_numTypesMSO (k : ℕ) {φ : MSOFormula 0 0} (hφ : φ ∈ MSORankFragment k) :
    minModelLenMSO φ ≤ numTypesMSO (MSORankFragment k) := by
  let S : Set ℕ := {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}
  by_cases hne : S.Nonempty
  · obtain ⟨w₀, hw₀_len, hw₀_sat⟩ := Nat.sInf_mem hne
    by_contra hlt
    push Not at hlt
    change numTypesMSO (MSORankFragment k) < sInf S at hlt
    rw [← hw₀_len] at hlt
    obtain ⟨⟨w', hw'_sat, hw'_lt⟩, _⟩ :=
      exists_shorter_and_longer_of_numTypesMSO_lt k hφ hw₀_sat hlt
    have hle : sInf S ≤ w'.len := Nat.sInf_le ⟨w', rfl, hw'_sat⟩
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [minModelLenMSO, S, hne]

/-- **Proposition 2 (`mlm-bound`, MSO maximal model length)**: $\nu(\varphi) \le N_{\MSO_k}$ for
every sentence $\varphi \in \MSO_k$. -/
theorem maxModelLenMSO_le_numTypesMSO (k : ℕ) {φ : MSOFormula 0 0} (hφ : φ ∈ MSORankFragment k) :
    maxModelLenMSO φ ≤ numTypesMSO (MSORankFragment k) := by
  let S : Set ℕ := {n : ℕ | ∃ w : Word, w.len = n ∧ φ.Sat w}
  have hstep_long : ∀ m : ℕ, numTypesMSO (MSORankFragment k) < m → m ∈ S → ∃ m' ∈ S, m < m' := by
    rintro m hm ⟨w, rfl, hsat⟩
    obtain ⟨_, ⟨w'', hw''_sat, hw''_lt⟩⟩ :=
      exists_shorter_and_longer_of_numTypesMSO_lt k hφ hsat hm
    exact ⟨w''.len, ⟨w'', rfl, hw''_sat⟩, hw''_lt⟩
  by_cases hbdd : BddAbove S
  · refine csSup_le' ?_
    rintro n hn
    by_contra hlt
    push Not at hlt
    have hgrow : ∀ d : ℕ, ∃ m ∈ S, n + d ≤ m := by
      intro d
      induction d with
      | zero => exact ⟨n, hn, le_rfl⟩
      | succ d ih =>
        obtain ⟨m, hmS, hmd⟩ := ih
        obtain ⟨m', hm'S, hmm'⟩ := hstep_long m (by omega) hmS
        exact ⟨m', hm'S, by omega⟩
    obtain ⟨B, hB⟩ := hbdd
    obtain ⟨m, hmS, hBm⟩ := hgrow (B + 1)
    have := hB hmS
    omega
  · rw [maxModelLenMSO, Nat.sSup_of_not_bddAbove hbdd]
    exact Nat.zero_le _

/-- **Corollary 1 (`DNLleNL`, FO Löwenheim–Skolem part)**: $\mathrm{LS}(\FO_k) \le N_{\FO_k}$. -/
theorem lsNumFO_forankFragment_le (k : ℕ) :
    lsNumFO (FORankFragment k) ≤ numTypesFO (FORankFragment k) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact minModelLenFO_le_numTypesFO k hφ

/-- **Corollary 1 (`DNLleNL`, FO Hanf part)**: $\mathrm{H}(\FO_k) \le N_{\FO_k}$. -/
theorem hanfNumFO_forankFragment_le (k : ℕ) :
    hanfNumFO (FORankFragment k) ≤ numTypesFO (FORankFragment k) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact maxModelLenFO_le_numTypesFO k hφ

/-- **Corollary 1 (`DNLleNL`, FO definability part)**: $\mathrm{DN}(\FO_k) \le N_{\FO_k}$. -/
theorem defNumFO_forankFragment_le (k : ℕ) :
    defNumFO (FORankFragment k) ≤ numTypesFO (FORankFragment k) :=
  (defNumFO_le_lsNumFO ⟨numTypesFO (FORankFragment k), by
    rintro _ ⟨φ, hφ, rfl⟩; exact minModelLenFO_le_numTypesFO k hφ⟩).trans
    (lsNumFO_forankFragment_le k)

/-- **Corollary 1 (`DNLleNL`, MSO Löwenheim–Skolem part)**:
$\mathrm{LS}(\MSO_k) \le N_{\MSO_k}$. -/
theorem lsNumMSO_msorankFragment_le (k : ℕ) :
    lsNumMSO (MSORankFragment k) ≤ numTypesMSO (MSORankFragment k) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact minModelLenMSO_le_numTypesMSO k hφ

/-- **Corollary 1 (`DNLleNL`, MSO Hanf part)**: $\mathrm{H}(\MSO_k) \le N_{\MSO_k}$. -/
theorem hanfNumMSO_msorankFragment_le (k : ℕ) :
    hanfNumMSO (MSORankFragment k) ≤ numTypesMSO (MSORankFragment k) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact maxModelLenMSO_le_numTypesMSO k hφ

/-- **Corollary 1 (`DNLleNL`, MSO definability part)**: $\mathrm{DN}(\MSO_k) \le N_{\MSO_k}$. -/
theorem defNumMSO_msorankFragment_le (k : ℕ) :
    defNumMSO (MSORankFragment k) ≤ numTypesMSO (MSORankFragment k) :=
  (defNumMSO_le_lsNumMSO ⟨numTypesMSO (MSORankFragment k), by
    rintro _ ⟨φ, hφ, rfl⟩; exact minModelLenMSO_le_numTypesMSO k hφ⟩).trans
    (lsNumMSO_msorankFragment_le k)

/-! ### Quantifier Simplification and Size-to-Rank Reduction — Lemma 1 & Corollary 2 -/

private def hasFreeVarFO : ∀ {s : ℕ}, Fin s → FOFormula s → Bool
  | _, v, .eq i j => decide (i = v) || decide (j = v)
  | _, v, .lt i j => decide (i = v) || decide (j = v)
  | _, v, .predL i => decide (i = v)
  | _, v, .predR i => decide (i = v)
  | _, _, .top => false
  | _, _, .bot => false
  | _, v, .not φ => hasFreeVarFO v φ
  | _, v, .and φ ψ => hasFreeVarFO v φ || hasFreeVarFO v ψ
  | _, v, .or φ ψ => hasFreeVarFO v φ || hasFreeVarFO v ψ
  | _, v, .imp φ ψ => hasFreeVarFO v φ || hasFreeVarFO v ψ
  | _, v, .ex φ => hasFreeVarFO v.castSucc φ
  | _, v, .all φ => hasFreeVarFO v.castSucc φ

private def predAboveFin {s : ℕ} (idx i : Fin (s + 1)) (hne : i ≠ idx) : Fin s :=
  if h : i.val < idx.val then
    ⟨i.val, by have := idx.isLt; omega⟩
  else
    ⟨i.val - 1, by
      have hval : i.val ≠ idx.val := fun h' ↦ hne (Fin.ext h')
      have := i.isLt
      omega⟩

private theorem succAbove_predAboveFin {s : ℕ} (idx i : Fin (s + 1)) (hne : i ≠ idx) :
    idx.succAbove (predAboveFin idx i hne) = i := by
  ext
  simp only [Fin.succAbove, predAboveFin]
  split_ifs with h1 h2 h3
  · simp
  · simp only [Fin.lt_def, Fin.val_castSucc] at h2
    omega
  · simp only [Fin.lt_def, Fin.val_castSucc] at h3
    have hval : i.val ≠ idx.val := fun h ↦ hne (Fin.ext h)
    omega
  · simp only [Fin.val_succ]
    have hval : i.val ≠ idx.val := fun h ↦ hne (Fin.ext h)
    omega

private def dropVarFO :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula (s + 1)),
      hasFreeVarFO idx φ = false → FOFormula s
  | _, idx, .eq i j, h =>
    have h' : i ≠ idx ∧ j ≠ idx := by
      simpa [hasFreeVarFO, Bool.or_eq_false_iff, decide_eq_false_iff_not] using h
    .eq (predAboveFin idx i h'.1) (predAboveFin idx j h'.2)
  | _, idx, .lt i j, h =>
    have h' : i ≠ idx ∧ j ≠ idx := by
      simpa [hasFreeVarFO, Bool.or_eq_false_iff, decide_eq_false_iff_not] using h
    .lt (predAboveFin idx i h'.1) (predAboveFin idx j h'.2)
  | _, idx, .predL i, h =>
    have h' : i ≠ idx := by simpa [hasFreeVarFO, decide_eq_false_iff_not] using h
    .predL (predAboveFin idx i h')
  | _, idx, .predR i, h =>
    have h' : i ≠ idx := by simpa [hasFreeVarFO, decide_eq_false_iff_not] using h
    .predR (predAboveFin idx i h')
  | _, _, .top, _ => .top
  | _, _, .bot, _ => .bot
  | _, idx, .not φ, h => .not (dropVarFO idx φ h)
  | _, idx, .and φ ψ, h =>
    have h' : hasFreeVarFO idx φ = false ∧ hasFreeVarFO idx ψ = false := by
      simpa [hasFreeVarFO, Bool.or_eq_false_iff] using h
    .and (dropVarFO idx φ h'.1) (dropVarFO idx ψ h'.2)
  | _, idx, .or φ ψ, h =>
    have h' : hasFreeVarFO idx φ = false ∧ hasFreeVarFO idx ψ = false := by
      simpa [hasFreeVarFO, Bool.or_eq_false_iff] using h
    .or (dropVarFO idx φ h'.1) (dropVarFO idx ψ h'.2)
  | _, idx, .imp φ ψ, h =>
    have h' : hasFreeVarFO idx φ = false ∧ hasFreeVarFO idx ψ = false := by
      simpa [hasFreeVarFO, Bool.or_eq_false_iff] using h
    .imp (dropVarFO idx φ h'.1) (dropVarFO idx ψ h'.2)
  | _, idx, .ex φ, h => .ex (dropVarFO idx.castSucc φ h)
  | _, idx, .all φ, h => .all (dropVarFO idx.castSucc φ h)

private def insertVarFO2 : ∀ {s : ℕ}, Fin (s + 1) → FOFormula s → FOFormula (s + 1)
  | _, idx, .eq i j => .eq (idx.succAbove i) (idx.succAbove j)
  | _, idx, .lt i j => .lt (idx.succAbove i) (idx.succAbove j)
  | _, idx, .predL i => .predL (idx.succAbove i)
  | _, idx, .predR i => .predR (idx.succAbove i)
  | _, _, .top => .top
  | _, _, .bot => .bot
  | _, idx, .not φ => .not (insertVarFO2 idx φ)
  | _, idx, .and φ ψ => .and (insertVarFO2 idx φ) (insertVarFO2 idx ψ)
  | _, idx, .or φ ψ => .or (insertVarFO2 idx φ) (insertVarFO2 idx ψ)
  | _, idx, .imp φ ψ => .imp (insertVarFO2 idx φ) (insertVarFO2 idx ψ)
  | _, idx, .ex φ => .ex (insertVarFO2 idx.castSucc φ)
  | _, idx, .all φ => .all (insertVarFO2 idx.castSucc φ)

private theorem size_insertVarFO2 :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula s), (insertVarFO2 idx φ).size = φ.size
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .top | _, _, .bot => rfl
  | _, idx, .not φ => by simp [insertVarFO2, FOFormula.size, size_insertVarFO2 idx φ]
  | _, idx, .and φ ψ | _, idx, .or φ ψ | _, idx, .imp φ ψ => by
    simp [insertVarFO2, FOFormula.size, size_insertVarFO2 idx φ, size_insertVarFO2 idx ψ]
  | _, idx, .ex φ | _, idx, .all φ => by
    simp [insertVarFO2, FOFormula.size, size_insertVarFO2 idx.castSucc φ]

private theorem qr_insertVarFO2 :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula s), (insertVarFO2 idx φ).qr = φ.qr
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .top | _, _, .bot => rfl
  | _, idx, .not φ => qr_insertVarFO2 idx φ
  | _, idx, .and φ ψ | _, idx, .or φ ψ | _, idx, .imp φ ψ => by
    simp [insertVarFO2, FOFormula.qr, qr_insertVarFO2 idx φ, qr_insertVarFO2 idx ψ]
  | _, idx, .ex φ | _, idx, .all φ => by
    simp [insertVarFO2, FOFormula.qr, qr_insertVarFO2 idx.castSucc φ]

private theorem insertNth_snoc_castSucc2 {α : Type*} {s : ℕ} (idx : Fin (s + 1))
    (xs : Fin s → α) (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.insertNth idx x xs) y =
      Fin.insertNth idx.castSucc x (Fin.snoc xs y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [Fin.snoc_castSucc]
    rcases lt_trichotomy j idx with hlt | rfl | hgt
    · have h1 : j.castSucc < idx.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
      have hjs : j.val < s := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ idx.isLt)
      simp only [Fin.insertNth_apply_below hlt, Fin.insertNth_apply_below h1, eq_rec_constant]
      rw [← Fin.castSucc_castLT (j.castSucc.castPred _) hjs, Fin.snoc_castSucc]
      exact congrArg xs (Fin.ext rfl)
    · simp
    · have h1 : idx.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hgt
      have hjs : j.val - 1 < s := by omega
      simp only [Fin.insertNth_apply_above hgt, Fin.insertNth_apply_above h1, eq_rec_constant]
      rw [← Fin.castSucc_castLT (j.castSucc.pred _) hjs, Fin.snoc_castSucc]
      exact congrArg xs (Fin.ext rfl)

private theorem eval_insertVarFO2 (w : Word) :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula s) (xs : Fin s → Fin w.len) (x : Fin w.len),
      (insertVarFO2 idx φ).Eval w (Fin.insertNth idx x xs) ↔ φ.Eval w xs
  | _, idx, .eq i j, xs, x => by
    simp only [insertVarFO2, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, idx, .lt i j, xs, x => by
    simp only [insertVarFO2, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, idx, .predL i, xs, x => by
    simp only [insertVarFO2, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, idx, .predR i, xs, x => by
    simp only [insertVarFO2, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, .top, _, _ => Iff.rfl
  | _, _, .bot, _, _ => Iff.rfl
  | _, idx, .not φ, xs, x => not_congr (eval_insertVarFO2 w idx φ xs x)
  | _, idx, .and φ ψ, xs, x =>
    and_congr (eval_insertVarFO2 w idx φ xs x) (eval_insertVarFO2 w idx ψ xs x)
  | _, idx, .or φ ψ, xs, x =>
    or_congr (eval_insertVarFO2 w idx φ xs x) (eval_insertVarFO2 w idx ψ xs x)
  | _, idx, .imp φ ψ, xs, x =>
    imp_congr (eval_insertVarFO2 w idx φ xs x) (eval_insertVarFO2 w idx ψ xs x)
  | _, idx, .ex φ, xs, x => by
    simp only [insertVarFO2, FOFormula.Eval]
    exact exists_congr fun y ↦ by
      rw [insertNth_snoc_castSucc2]
      exact eval_insertVarFO2 w idx.castSucc φ (Fin.snoc xs y) x
  | _, idx, .all φ, xs, x => by
    simp only [insertVarFO2, FOFormula.Eval]
    exact forall_congr' fun y ↦ by
      rw [insertNth_snoc_castSucc2]
      exact eval_insertVarFO2 w idx.castSucc φ (Fin.snoc xs y) x

private theorem insertVarFO2_dropVarFO :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula (s + 1))
      (h : hasFreeVarFO idx φ = false), insertVarFO2 idx (dropVarFO idx φ h) = φ
  | _, idx, .eq i j, h => by
    simp only [dropVarFO, insertVarFO2, succAbove_predAboveFin]
  | _, idx, .lt i j, h => by
    simp only [dropVarFO, insertVarFO2, succAbove_predAboveFin]
  | _, idx, .predL i, h => by
    simp only [dropVarFO, insertVarFO2, succAbove_predAboveFin]
  | _, idx, .predR i, h => by
    simp only [dropVarFO, insertVarFO2, succAbove_predAboveFin]
  | _, _, .top, _ | _, _, .bot, _ => by simp only [dropVarFO, insertVarFO2]
  | _, idx, .not φ, h => by
    simp only [dropVarFO, insertVarFO2, insertVarFO2_dropVarFO idx φ h]
  | _, idx, .and φ ψ, h => by
    simp only [dropVarFO, insertVarFO2, insertVarFO2_dropVarFO idx φ, insertVarFO2_dropVarFO idx ψ]
  | _, idx, .or φ ψ, h => by
    simp only [dropVarFO, insertVarFO2, insertVarFO2_dropVarFO idx φ, insertVarFO2_dropVarFO idx ψ]
  | _, idx, .imp φ ψ, h => by
    simp only [dropVarFO, insertVarFO2, insertVarFO2_dropVarFO idx φ, insertVarFO2_dropVarFO idx ψ]
  | _, idx, .ex φ, h => by
    simp only [dropVarFO, insertVarFO2, insertVarFO2_dropVarFO idx.castSucc φ h]
  | _, idx, .all φ, h => by
    simp only [dropVarFO, insertVarFO2, insertVarFO2_dropVarFO idx.castSucc φ h]
termination_by _ _ φ _ => sizeOf φ

private theorem eval_dropVarFO_last (w : Word) {s : ℕ} (φ : FOFormula (s + 1))
    (h : hasFreeVarFO (Fin.last s) φ = false) (xs : Fin s → Fin w.len) (x : Fin w.len) :
    (dropVarFO (Fin.last s) φ h).Eval w xs ↔ φ.Eval w (Fin.snoc xs x) := by
  have hsnoc : Fin.snoc (α := fun _ ↦ Fin w.len) xs x = Fin.insertNth (Fin.last s) x xs := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hsnoc, ← eval_insertVarFO2 w (Fin.last s) (dropVarFO (Fin.last s) φ h) xs x,
    insertVarFO2_dropVarFO (Fin.last s) φ h]

private theorem size_dropVarFO {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula (s + 1))
    (h : hasFreeVarFO idx φ = false) : (dropVarFO idx φ h).size = φ.size := by
  rw [← size_insertVarFO2 idx (dropVarFO idx φ h), insertVarFO2_dropVarFO idx φ h]

private theorem qr_dropVarFO {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula (s + 1))
    (h : hasFreeVarFO idx φ = false) : (dropVarFO idx φ h).qr = φ.qr := by
  rw [← qr_insertVarFO2 idx (dropVarFO idx φ h), insertVarFO2_dropVarFO idx φ h]

private theorem hasFreeVarFO_dropVarFO_last {s : ℕ} (i : Fin s) (φ : FOFormula (s + 1))
    (h : hasFreeVarFO (Fin.last s) φ = false) :
    hasFreeVarFO i (dropVarFO (Fin.last s) φ h) = hasFreeVarFO i.castSucc φ := by
  have hins : ∀ {t : ℕ} (idx : Fin (t + 1)) (v : Fin t) (ψ : FOFormula t),
      hasFreeVarFO (idx.succAbove v) (insertVarFO2 idx ψ) = hasFreeVarFO v ψ := by
    intro t idx v ψ
    induction ψ with
    | eq a b => simp [insertVarFO2, hasFreeVarFO]
    | lt a b => simp [insertVarFO2, hasFreeVarFO]
    | predL a => simp [insertVarFO2, hasFreeVarFO]
    | predR a => simp [insertVarFO2, hasFreeVarFO]
    | top | bot => rfl
    | not ψ ih => exact ih idx v
    | and ψ₁ ψ₂ ih₁ ih₂ | or ψ₁ ψ₂ ih₁ ih₂ | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp [insertVarFO2, hasFreeVarFO, ih₁ idx v, ih₂ idx v]
    | ex ψ ih | all ψ ih =>
      simp only [insertVarFO2, hasFreeVarFO]
      have hcast : (idx.succAbove v).castSucc = idx.castSucc.succAbove v.castSucc := by
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        split_ifs <;> rfl
      rw [hcast]
      exact ih idx.castSucc v.castSucc
  have h1 := hins (Fin.last s) i (dropVarFO (Fin.last s) φ h)
  rw [insertVarFO2_dropVarFO (Fin.last s) φ h] at h1
  have hlast : (Fin.last s).succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last i)
  rw [hlast] at h1
  exact h1.symm

mutual
  private def pushExFO : ∀ {s : ℕ}, FOFormula (s + 1) → FOFormula s
    | s, φ =>
      if h : hasFreeVarFO (Fin.last s) φ = false then
        dropVarFO (Fin.last s) φ h
      else
        match φ with
        | .and φ₁ φ₂ =>
          if h2 : hasFreeVarFO (Fin.last s) φ₂ = false then
            .and (pushExFO φ₁) (dropVarFO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeVarFO (Fin.last s) φ₁ = false then
            .and (dropVarFO (Fin.last s) φ₁ h1) (pushExFO φ₂)
          else
            .ex (.and φ₁ φ₂)
        | .or φ₁ φ₂ =>
          if h2 : hasFreeVarFO (Fin.last s) φ₂ = false then
            .or (pushExFO φ₁) (dropVarFO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeVarFO (Fin.last s) φ₁ = false then
            .or (dropVarFO (Fin.last s) φ₁ h1) (pushExFO φ₂)
          else
            .ex (.or φ₁ φ₂)
        | .imp φ₁ φ₂ =>
          if h2 : hasFreeVarFO (Fin.last s) φ₂ = false then
            .imp (pushAllFO φ₁) (dropVarFO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeVarFO (Fin.last s) φ₁ = false then
            .imp (dropVarFO (Fin.last s) φ₁ h1) (pushExFO φ₂)
          else
            .ex (.imp φ₁ φ₂)
        | .eq i j => .ex (.eq i j)
        | .lt i j => .ex (.lt i j)
        | .predL i => .ex (.predL i)
        | .predR i => .ex (.predR i)
        | .top => .ex .top
        | .bot => .ex .bot
        | .not ψ => .ex (.not ψ)
        | .ex ψ => .ex (.ex ψ)
        | .all ψ => .ex (.all ψ)

  private def pushAllFO : ∀ {s : ℕ}, FOFormula (s + 1) → FOFormula s
    | s, φ =>
      if h : hasFreeVarFO (Fin.last s) φ = false then
        dropVarFO (Fin.last s) φ h
      else
        match φ with
        | .and φ₁ φ₂ =>
          if h2 : hasFreeVarFO (Fin.last s) φ₂ = false then
            .and (pushAllFO φ₁) (dropVarFO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeVarFO (Fin.last s) φ₁ = false then
            .and (dropVarFO (Fin.last s) φ₁ h1) (pushAllFO φ₂)
          else
            .all (.and φ₁ φ₂)
        | .or φ₁ φ₂ =>
          if h2 : hasFreeVarFO (Fin.last s) φ₂ = false then
            .or (pushAllFO φ₁) (dropVarFO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeVarFO (Fin.last s) φ₁ = false then
            .or (dropVarFO (Fin.last s) φ₁ h1) (pushAllFO φ₂)
          else
            .all (.or φ₁ φ₂)
        | .imp φ₁ φ₂ =>
          if h2 : hasFreeVarFO (Fin.last s) φ₂ = false then
            .imp (pushExFO φ₁) (dropVarFO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeVarFO (Fin.last s) φ₁ = false then
            .imp (dropVarFO (Fin.last s) φ₁ h1) (pushAllFO φ₂)
          else
            .all (.imp φ₁ φ₂)
        | .eq i j => .all (.eq i j)
        | .lt i j => .all (.lt i j)
        | .predL i => .all (.predL i)
        | .predR i => .all (.predR i)
        | .top => .all .top
        | .bot => .all .bot
        | .not ψ => .all (.not ψ)
        | .ex ψ => .all (.ex ψ)
        | .all ψ => .all (.all ψ)
end

mutual
  private theorem eval_pushExFO (w : Word) :
      ∀ {s : ℕ} (φ : FOFormula (s + 1)) (xs : Fin s → Fin w.len),
        (pushExFO φ).Eval w xs ↔ ∃ x : Fin w.len, φ.Eval w (Fin.snoc xs x)
    | s, φ, xs => by
      rw [pushExFO]
      split_ifs with h0
      · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
        constructor
        · intro hdrop
          exact ⟨x₀, (eval_dropVarFO_last w φ h0 xs x₀).mp hdrop⟩
        · rintro ⟨x, hx⟩
          exact (eval_dropVarFO_last w φ h0 xs x).mpr hx
      · cases φ with
        | and φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.Eval, eval_pushExFO w φ₁ xs]
            constructor
            · rintro ⟨⟨x, hx₁⟩, hx₂⟩
              exact ⟨x, hx₁, (eval_dropVarFO_last w φ₂ h2 xs x).mp hx₂⟩
            · rintro ⟨x, hx₁, hx₂⟩
              exact ⟨⟨x, hx₁⟩, (eval_dropVarFO_last w φ₂ h2 xs x).mpr hx₂⟩
          · simp only [FOFormula.Eval, eval_pushExFO w φ₂ xs]
            constructor
            · rintro ⟨hx₁, x, hx₂⟩
              exact ⟨x, (eval_dropVarFO_last w φ₁ h1 xs x).mp hx₁, hx₂⟩
            · rintro ⟨x, hx₁, hx₂⟩
              exact ⟨(eval_dropVarFO_last w φ₁ h1 xs x).mpr hx₁, x, hx₂⟩
          · rfl
        | or φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.Eval, eval_pushExFO w φ₁ xs]
            constructor
            · rintro (⟨x, hx₁⟩ | hx₂)
              · exact ⟨x, Or.inl hx₁⟩
              · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
                exact ⟨x₀, Or.inr ((eval_dropVarFO_last w φ₂ h2 xs x₀).mp hx₂)⟩
            · rintro ⟨x, hx₁ | hx₂⟩
              · exact Or.inl ⟨x, hx₁⟩
              · exact Or.inr ((eval_dropVarFO_last w φ₂ h2 xs x).mpr hx₂)
          · simp only [FOFormula.Eval, eval_pushExFO w φ₂ xs]
            constructor
            · rintro (hx₁ | ⟨x, hx₂⟩)
              · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
                exact ⟨x₀, Or.inl ((eval_dropVarFO_last w φ₁ h1 xs x₀).mp hx₁)⟩
              · exact ⟨x, Or.inr hx₂⟩
            · rintro ⟨x, hx₁ | hx₂⟩
              · exact Or.inl ((eval_dropVarFO_last w φ₁ h1 xs x).mpr hx₁)
              · exact Or.inr ⟨x, hx₂⟩
          · rfl
        | imp φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.Eval, eval_pushAllFO w φ₁ xs]
            constructor
            · intro himp
              by_cases hall : ∀ x : Fin w.len, φ₁.Eval w (Fin.snoc xs x)
              · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
                exact ⟨x₀, fun _ ↦ (eval_dropVarFO_last w φ₂ h2 xs x₀).mp (himp hall)⟩
              · push Not at hall
                obtain ⟨x, hx₁⟩ := hall
                exact ⟨x, fun h ↦ absurd h hx₁⟩
            · rintro ⟨x, himp⟩ hall
              exact (eval_dropVarFO_last w φ₂ h2 xs x).mpr (himp (hall x))
          · simp only [FOFormula.Eval, eval_pushExFO w φ₂ xs]
            constructor
            · intro himp
              by_cases hdrop : (dropVarFO (Fin.last s) φ₁ h1).Eval w xs
              · obtain ⟨x, hx₂⟩ := himp hdrop
                exact ⟨x, fun _ ↦ hx₂⟩
              · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
                exact ⟨x₀, fun hx₁ ↦
                  absurd ((eval_dropVarFO_last w φ₁ h1 xs x₀).mpr hx₁) hdrop⟩
            · rintro ⟨x, himp⟩ hdrop
              exact ⟨x, himp ((eval_dropVarFO_last w φ₁ h1 xs x).mp hdrop)⟩
          · rfl
        | eq _ _ | lt _ _ | predL _ | predR _ | top | bot | not _ | ex _ | all _ => rfl

  private theorem eval_pushAllFO (w : Word) :
      ∀ {s : ℕ} (φ : FOFormula (s + 1)) (xs : Fin s → Fin w.len),
        (pushAllFO φ).Eval w xs ↔ ∀ x : Fin w.len, φ.Eval w (Fin.snoc xs x)
    | s, φ, xs => by
      rw [pushAllFO]
      split_ifs with h0
      · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
        constructor
        · intro hdrop x
          exact (eval_dropVarFO_last w φ h0 xs x).mp hdrop
        · intro hall
          exact (eval_dropVarFO_last w φ h0 xs x₀).mpr (hall x₀)
      · cases φ with
        | and φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.Eval, eval_pushAllFO w φ₁ xs]
            exact ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨h₁ x, (eval_dropVarFO_last w φ₂ h2 xs x).mp h₂⟩,
              fun hall ↦ ⟨fun x ↦ (hall x).1,
                (eval_dropVarFO_last w φ₂ h2 xs ⟨0, w.len_pos⟩).mpr (hall ⟨0, w.len_pos⟩).2⟩⟩
          · simp only [FOFormula.Eval, eval_pushAllFO w φ₂ xs]
            exact ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨(eval_dropVarFO_last w φ₁ h1 xs x).mp h₁, h₂ x⟩,
              fun hall ↦ ⟨(eval_dropVarFO_last w φ₁ h1 xs ⟨0, w.len_pos⟩).mpr
                (hall ⟨0, w.len_pos⟩).1, fun x ↦ (hall x).2⟩⟩
          · rfl
        | or φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.Eval, eval_pushAllFO w φ₁ xs]
            constructor
            · rintro (h₁ | h₂) x
              · exact Or.inl (h₁ x)
              · exact Or.inr ((eval_dropVarFO_last w φ₂ h2 xs x).mp h₂)
            · intro hall
              by_cases hdrop : (dropVarFO (Fin.last s) φ₂ h2).Eval w xs
              · exact Or.inr hdrop
              · refine Or.inl fun x ↦ ?_
                rcases hall x with hx₁ | hx₂
                · exact hx₁
                · exact absurd ((eval_dropVarFO_last w φ₂ h2 xs x).mpr hx₂) hdrop
          · simp only [FOFormula.Eval, eval_pushAllFO w φ₂ xs]
            constructor
            · rintro (h₁ | h₂) x
              · exact Or.inl ((eval_dropVarFO_last w φ₁ h1 xs x).mp h₁)
              · exact Or.inr (h₂ x)
            · intro hall
              by_cases hdrop : (dropVarFO (Fin.last s) φ₁ h1).Eval w xs
              · exact Or.inl hdrop
              · refine Or.inr fun x ↦ ?_
                rcases hall x with hx₁ | hx₂
                · exact absurd ((eval_dropVarFO_last w φ₁ h1 xs x).mpr hx₁) hdrop
                · exact hx₂
          · rfl
        | imp φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.Eval, eval_pushExFO w φ₁ xs]
            constructor
            · intro himp x hx₁
              exact (eval_dropVarFO_last w φ₂ h2 xs x).mp (himp ⟨x, hx₁⟩)
            · rintro hall ⟨x, hx₁⟩
              exact (eval_dropVarFO_last w φ₂ h2 xs x).mpr (hall x hx₁)
          · simp only [FOFormula.Eval, eval_pushAllFO w φ₂ xs]
            constructor
            · intro himp x hx₁
              exact himp ((eval_dropVarFO_last w φ₁ h1 xs x).mpr hx₁) x
            · intro hall hdrop x
              exact hall x ((eval_dropVarFO_last w φ₁ h1 xs x).mp hdrop)
          · rfl
        | eq _ _ | lt _ _ | predL _ | predR _ | top | bot | not _ | ex _ | all _ => rfl
end

mutual
  private theorem size_pushExFO :
      ∀ {s : ℕ} (φ : FOFormula (s + 1)), (pushExFO φ).size ≤ φ.size + 1
    | s, φ => by
      rw [pushExFO]
      split_ifs with h0
      · rw [size_dropVarFO (Fin.last s) φ h0]; exact Nat.le_succ _
      · cases φ with
        | and φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.size]
            have := size_pushExFO φ₁
            rw [size_dropVarFO (Fin.last s) φ₂ h2]; omega
          · simp only [FOFormula.size]
            have := size_pushExFO φ₂
            rw [size_dropVarFO (Fin.last s) φ₁ h1]; omega
          · exact le_rfl
        | or φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.size]
            have := size_pushExFO φ₁
            rw [size_dropVarFO (Fin.last s) φ₂ h2]; omega
          · simp only [FOFormula.size]
            have := size_pushExFO φ₂
            rw [size_dropVarFO (Fin.last s) φ₁ h1]; omega
          · exact le_rfl
        | imp φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.size]
            have := size_pushAllFO φ₁
            rw [size_dropVarFO (Fin.last s) φ₂ h2]; omega
          · simp only [FOFormula.size]
            have := size_pushExFO φ₂
            rw [size_dropVarFO (Fin.last s) φ₁ h1]; omega
          · exact le_rfl
        | eq _ _ | lt _ _ | predL _ | predR _ | top | bot | not _ | ex _ | all _ => exact le_rfl

  private theorem size_pushAllFO :
      ∀ {s : ℕ} (φ : FOFormula (s + 1)), (pushAllFO φ).size ≤ φ.size + 1
    | s, φ => by
      rw [pushAllFO]
      split_ifs with h0
      · rw [size_dropVarFO (Fin.last s) φ h0]; exact Nat.le_succ _
      · cases φ with
        | and φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.size]
            have := size_pushAllFO φ₁
            rw [size_dropVarFO (Fin.last s) φ₂ h2]; omega
          · simp only [FOFormula.size]
            have := size_pushAllFO φ₂
            rw [size_dropVarFO (Fin.last s) φ₁ h1]; omega
          · exact le_rfl
        | or φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.size]
            have := size_pushAllFO φ₁
            rw [size_dropVarFO (Fin.last s) φ₂ h2]; omega
          · simp only [FOFormula.size]
            have := size_pushAllFO φ₂
            rw [size_dropVarFO (Fin.last s) φ₁ h1]; omega
          · exact le_rfl
        | imp φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [FOFormula.size]
            have := size_pushExFO φ₁
            rw [size_dropVarFO (Fin.last s) φ₂ h2]; omega
          · simp only [FOFormula.size]
            have := size_pushAllFO φ₂
            rw [size_dropVarFO (Fin.last s) φ₁ h1]; omega
          · exact le_rfl
        | eq _ _ | lt _ _ | predL _ | predR _ | top | bot | not _ | ex _ | all _ => exact le_rfl
end

private def simplifyFO : ∀ {s : ℕ}, FOFormula s → FOFormula s
  | _, .not φ => .not (simplifyFO φ)
  | _, .and φ ψ => .and (simplifyFO φ) (simplifyFO ψ)
  | _, .or φ ψ => .or (simplifyFO φ) (simplifyFO ψ)
  | _, .imp φ ψ => .imp (simplifyFO φ) (simplifyFO ψ)
  | _, .ex φ => pushExFO (simplifyFO φ)
  | _, .all φ => pushAllFO (simplifyFO φ)
  | _, φ => φ

private theorem eval_simplifyFO (w : Word) :
    ∀ {s : ℕ} (φ : FOFormula s) (xs : Fin s → Fin w.len),
      (simplifyFO φ).Eval w xs ↔ φ.Eval w xs
  | _, .eq _ _, _ | _, .lt _ _, _ | _, .predL _, _ | _, .predR _, _
  | _, .top, _ | _, .bot, _ => Iff.rfl
  | _, .not φ, xs => not_congr (eval_simplifyFO w φ xs)
  | _, .and φ ψ, xs => and_congr (eval_simplifyFO w φ xs) (eval_simplifyFO w ψ xs)
  | _, .or φ ψ, xs => or_congr (eval_simplifyFO w φ xs) (eval_simplifyFO w ψ xs)
  | _, .imp φ ψ, xs => imp_congr (eval_simplifyFO w φ xs) (eval_simplifyFO w ψ xs)
  | _, .ex φ, xs =>
    (eval_pushExFO w (simplifyFO φ) xs).trans
      (exists_congr fun x ↦ eval_simplifyFO w φ (Fin.snoc xs x))
  | _, .all φ, xs =>
    (eval_pushAllFO w (simplifyFO φ) xs).trans
      (forall_congr' fun x ↦ eval_simplifyFO w φ (Fin.snoc xs x))

private theorem size_simplifyFO : ∀ {s : ℕ} (φ : FOFormula s), (simplifyFO φ).size ≤ φ.size
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => le_rfl
  | _, .not φ => Nat.succ_le_succ (size_simplifyFO φ)
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => by
    simp only [simplifyFO, FOFormula.size]
    have := size_simplifyFO φ
    have := size_simplifyFO ψ
    omega
  | _, .ex φ => (size_pushExFO (simplifyFO φ)).trans (Nat.succ_le_succ (size_simplifyFO φ))
  | _, .all φ => (size_pushAllFO (simplifyFO φ)).trans (Nat.succ_le_succ (size_simplifyFO φ))

private def IsSimplifiedFO : ∀ {s : ℕ}, FOFormula s → Prop
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => True
  | _, .not φ => IsSimplifiedFO φ
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => IsSimplifiedFO φ ∧ IsSimplifiedFO ψ
  | s, .ex φ | s, .all φ =>
    IsSimplifiedFO φ ∧ hasFreeVarFO (Fin.last s) φ = true ∧
      match φ with
      | .and φ₁ φ₂ | .or φ₁ φ₂ | .imp φ₁ φ₂ =>
        hasFreeVarFO (Fin.last s) φ₁ = true ∧ hasFreeVarFO (Fin.last s) φ₂ = true
      | _ => True

private theorem hasFreeVarFO_predAboveFin :
    ∀ {s : ℕ} (j w : Fin (s + 1)) (ψ : FOFormula (s + 1)) (hfree : hasFreeVarFO j ψ = false)
      (h : hasFreeVarFO w ψ = true), hasFreeVarFO (predAboveFin j w (by
        rintro rfl; rw [hfree] at h; cases h)) (dropVarFO j ψ hfree) = true
  | _, j, w, .eq _ _, hfree, h | _, j, w, .lt _ _, hfree, h => by
    simp only [hasFreeVarFO, Bool.or_eq_true, decide_eq_true_eq, dropVarFO] at h ⊢
    rcases h with rfl | rfl <;> simp
  | _, j, w, .predL _, hfree, h | _, j, w, .predR _, hfree, h => by
    simp only [hasFreeVarFO, decide_eq_true_eq, dropVarFO] at h ⊢
    subst h; simp
  | _, _, _, .top, _, h | _, _, _, .bot, _, h => by simp [hasFreeVarFO] at h
  | _, j, w, .not ψ, hfree, h => by
    simp only [dropVarFO]
    exact hasFreeVarFO_predAboveFin j w ψ hfree h
  | _, j, w, .and ψ₁ ψ₂, hfree, h | _, j, w, .or ψ₁ ψ₂, hfree, h
  | _, j, w, .imp ψ₁ ψ₂, hfree, h => by
    simp only [hasFreeVarFO, Bool.or_eq_true, dropVarFO] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasFreeVarFO_predAboveFin j w ψ₁ _ h1)
    · exact Or.inr (hasFreeVarFO_predAboveFin j w ψ₂ _ h2)
  | _, j, w, .ex ψ, hfree, h | _, j, w, .all ψ, hfree, h => by
    simp only [hasFreeVarFO, dropVarFO] at h ⊢
    change hasFreeVarFO j.castSucc ψ = false at hfree
    have hcast :
        (predAboveFin j w (by rintro rfl; rw [hfree] at h; cases h)).castSucc =
          predAboveFin j.castSucc w.castSucc (by
            rintro h'; exact absurd (Fin.castSucc_injective _ h') (by
              rintro rfl; rw [hfree] at h; cases h)) := by
      ext; simp only [predAboveFin, Fin.val_castSucc]; split_ifs <;> rfl
    rw [hcast]
    exact hasFreeVarFO_predAboveFin j.castSucc w.castSucc ψ hfree h

private theorem predAboveFin_castSucc_last (s : ℕ) (idx : Fin (s + 1)) :
    predAboveFin idx.castSucc (Fin.last (s + 1)) (Fin.castSucc_ne_last idx).symm = Fin.last s := by
  ext
  simp only [predAboveFin, Fin.val_last, Fin.val_castSucc]
  split_ifs with hlt
  · omega
  · simp

private theorem isSimplifiedFO_dropVarFO :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula (s + 1)) (hfree : hasFreeVarFO idx φ = false),
      IsSimplifiedFO φ → IsSimplifiedFO (dropVarFO idx φ hfree)
  | _, _, .eq _ _, _, _ | _, _, .lt _ _, _, _ | _, _, .predL _, _, _ | _, _, .predR _, _, _
  | _, _, .top, _, _ | _, _, .bot, _, _ => by simp only [dropVarFO, IsSimplifiedFO]
  | _, idx, .not φ, hfree, h => by
    simp only [dropVarFO, IsSimplifiedFO]
    exact isSimplifiedFO_dropVarFO idx φ hfree h
  | _, idx, .and φ ψ, hfree, h | _, idx, .or φ ψ, hfree, h | _, idx, .imp φ ψ, hfree, h => by
    simp only [dropVarFO, IsSimplifiedFO]
    exact ⟨isSimplifiedFO_dropVarFO idx φ _ h.1, isSimplifiedFO_dropVarFO idx ψ _ h.2⟩
  | _, idx, .ex φ, hfree, h | _, idx, .all φ, hfree, h => by
    obtain ⟨hs, hlast, hbin⟩ := h
    simp only [dropVarFO, IsSimplifiedFO]
    change hasFreeVarFO idx.castSucc φ = false at hfree
    refine ⟨isSimplifiedFO_dropVarFO idx.castSucc φ hfree hs, ?_, ?_⟩
    · have h1 := hasFreeVarFO_predAboveFin idx.castSucc (Fin.last _) φ hfree hlast
      rwa [predAboveFin_castSucc_last] at h1
    · cases φ with
      | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
        simp only [dropVarFO]
        simp only [hasFreeVarFO, Bool.or_eq_false_iff] at hfree
        have h1 := hasFreeVarFO_predAboveFin idx.castSucc (Fin.last _) φ₁ hfree.1 hbin.1
        have h2 := hasFreeVarFO_predAboveFin idx.castSucc (Fin.last _) φ₂ hfree.2 hbin.2
        rw [predAboveFin_castSucc_last] at h1 h2
        exact ⟨h1, h2⟩
      | eq _ _ => simp only [dropVarFO]
      | lt _ _ => simp only [dropVarFO]
      | predL _ => simp only [dropVarFO]
      | predR _ => simp only [dropVarFO]
      | top => simp only [dropVarFO]
      | bot => simp only [dropVarFO]
      | not _ => simp only [dropVarFO]
      | ex _ => simp only [dropVarFO]
      | all _ => simp only [dropVarFO]

mutual
  private theorem isSimplifiedFO_pushExFO :
      ∀ {s : ℕ} (φ : FOFormula (s + 1)), IsSimplifiedFO φ → IsSimplifiedFO (pushExFO φ)
    | s, φ, hs => by
      rw [pushExFO]
      split_ifs with h0
      · exact isSimplifiedFO_dropVarFO (Fin.last s) φ h0 hs
      · have htrue : hasFreeVarFO (Fin.last s) φ = true := Bool.eq_true_of_not_eq_false h0
        cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [IsSimplifiedFO]
            first
            | exact ⟨isSimplifiedFO_pushExFO φ₁ hs.1, isSimplifiedFO_dropVarFO _ φ₂ h2 hs.2⟩
            | exact ⟨isSimplifiedFO_pushAllFO φ₁ hs.1, isSimplifiedFO_dropVarFO _ φ₂ h2 hs.2⟩
          · simp only [IsSimplifiedFO]
            exact ⟨isSimplifiedFO_dropVarFO _ φ₁ h1 hs.1, isSimplifiedFO_pushExFO φ₂ hs.2⟩
          · exact ⟨hs, htrue, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
        | eq _ _ | lt _ _ | predL _ | predR _ | top | bot | not _ | ex _ | all _ =>
          exact ⟨hs, htrue, trivial⟩

  private theorem isSimplifiedFO_pushAllFO :
      ∀ {s : ℕ} (φ : FOFormula (s + 1)), IsSimplifiedFO φ → IsSimplifiedFO (pushAllFO φ)
    | s, φ, hs => by
      rw [pushAllFO]
      split_ifs with h0
      · exact isSimplifiedFO_dropVarFO (Fin.last s) φ h0 hs
      · have htrue : hasFreeVarFO (Fin.last s) φ = true := Bool.eq_true_of_not_eq_false h0
        cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only
          split_ifs with h2 h1
          · simp only [IsSimplifiedFO]
            first
            | exact ⟨isSimplifiedFO_pushAllFO φ₁ hs.1, isSimplifiedFO_dropVarFO _ φ₂ h2 hs.2⟩
            | exact ⟨isSimplifiedFO_pushExFO φ₁ hs.1, isSimplifiedFO_dropVarFO _ φ₂ h2 hs.2⟩
          · simp only [IsSimplifiedFO]
            exact ⟨isSimplifiedFO_dropVarFO _ φ₁ h1 hs.1, isSimplifiedFO_pushAllFO φ₂ hs.2⟩
          · exact ⟨hs, htrue, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
        | eq _ _ | lt _ _ | predL _ | predR _ | top | bot | not _ | ex _ | all _ =>
          exact ⟨hs, htrue, trivial⟩
end

private theorem isSimplifiedFO_simplifyFO :
    ∀ {s : ℕ} (φ : FOFormula s), IsSimplifiedFO (simplifyFO φ)
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => trivial
  | _, .not φ => isSimplifiedFO_simplifyFO φ
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ =>
    ⟨isSimplifiedFO_simplifyFO φ, isSimplifiedFO_simplifyFO ψ⟩
  | _, .ex φ => isSimplifiedFO_pushExFO (simplifyFO φ) (isSimplifiedFO_simplifyFO φ)
  | _, .all φ => isSimplifiedFO_pushAllFO (simplifyFO φ) (isSimplifiedFO_simplifyFO φ)

private def numFreeFO {s : ℕ} (φ : FOFormula s) : ℕ :=
  (Finset.univ.filter fun i : Fin s ↦ hasFreeVarFO i φ = true).card

private def hasBinFO : ∀ {s : ℕ}, FOFormula s → Bool
  | _, .and _ _ | _, .or _ _ | _, .imp _ _ => true
  | _, .not φ | _, .ex φ | _, .all φ => hasBinFO φ
  | _, _ => false

private theorem numFreeFO_atom_le_two {s : ℕ} (φ : FOFormula s)
    (hatom : φ = .top ∨ φ = .bot ∨ (∃ i, φ = .predL i) ∨ (∃ i, φ = .predR i) ∨
      (∃ i j, φ = .eq i j) ∨ (∃ i j, φ = .lt i j)) :
    numFreeFO φ ≤ 2 := by
  rcases hatom with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · simp [numFreeFO, hasFreeVarFO]
  · simp [numFreeFO, hasFreeVarFO]
  · have hsub : (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.predL i) = true) ⊆ {i} := by
      intro a ha; simp [hasFreeVarFO] at ha; simp [ha]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub : (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.predR i) = true) ⊆ {i} := by
      intro a ha; simp [hasFreeVarFO] at ha; simp [ha]
    exact (Finset.card_le_card hsub).trans (by simp)
  · have hsub :
        (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.eq i j) = true) ⊆ {i, j} := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasFreeVarFO, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · have hsub :
        (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.lt i j) = true) ⊆ {i, j} := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasFreeVarFO, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private theorem numFreeFO_succ_of_hasFree_last {s : ℕ} (φ : FOFormula (s + 1))
    (hfree : hasFreeVarFO (Fin.last s) φ = true) :
    numFreeFO φ =
      (Finset.univ.filter fun i : Fin s ↦ hasFreeVarFO i.castSucc φ = true).card + 1 := by
  let S := Finset.univ.filter fun j : Fin (s + 1) ↦ hasFreeVarFO j φ = true
  let T := (Finset.univ.filter fun i : Fin s ↦ hasFreeVarFO i.castSucc φ = true).image Fin.castSucc
  have hS : S = insert (Fin.last s) T := by
    ext j
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [hfree]
    · constructor
      · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      · rintro (h | ⟨i', hi', heq⟩)
        · exact absurd h (Fin.castSucc_ne_last i)
        · exact Fin.castSucc_injective _ heq ▸ hi'
  have hnotmem : Fin.last s ∉ T := by
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, _, hi⟩
    exact Fin.castSucc_ne_last i hi
  change S.card = _
  rw [hS, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (Fin.castSucc_injective s)]

private theorem numFreeFO_bin_le {s : ℕ} (φ ψ : FOFormula s) :
    (Finset.univ.filter fun i : Fin s ↦ (hasFreeVarFO i φ || hasFreeVarFO i ψ) = true).card ≤
      numFreeFO φ + numFreeFO ψ := by
  have hunion :
      (Finset.univ.filter fun i : Fin s ↦ (hasFreeVarFO i φ || hasFreeVarFO i ψ) = true) =
        (Finset.univ.filter fun i : Fin s ↦ hasFreeVarFO i φ = true) ∪
          (Finset.univ.filter fun i : Fin s ↦ hasFreeVarFO i ψ = true) := by
    ext i; simp [Bool.or_eq_true]
  rw [hunion]
  exact Finset.card_union_le _ _

private theorem two_mul_qr_add_numFreeFO_le_size_add_one :
    ∀ {s : ℕ} (θ : FOFormula s), IsSimplifiedFO θ → 2 * θ.qr + numFreeFO θ ≤ θ.size + 1
  | _, .eq i j, _ => by
    have := numFreeFO_atom_le_two (.eq i j) (by simp); rw [FOFormula.qr, FOFormula.size]; omega
  | _, .lt i j, _ => by
    have := numFreeFO_atom_le_two (.lt i j) (by simp); rw [FOFormula.qr, FOFormula.size]; omega
  | _, .predL i, _ => by
    have := numFreeFO_atom_le_two (.predL i) (by simp); rw [FOFormula.qr, FOFormula.size]; omega
  | _, .predR i, _ => by
    have := numFreeFO_atom_le_two (.predR i) (by simp); rw [FOFormula.qr, FOFormula.size]; omega
  | s, .top, _ => by
    have := numFreeFO_atom_le_two (.top (s := s)) (by simp)
    rw [FOFormula.qr, FOFormula.size]; omega
  | s, .bot, _ => by
    have := numFreeFO_atom_le_two (.bot (s := s)) (by simp)
    rw [FOFormula.qr, FOFormula.size]; omega
  | _, .not φ, hs => by
    have ih := two_mul_qr_add_numFreeFO_le_size_add_one φ hs
    change 2 * φ.qr + numFreeFO φ ≤ φ.size + 1 + 1
    omega
  | _, .and φ ψ, hs | _, .or φ ψ, hs | _, .imp φ ψ, hs => by
    have ih₁ := two_mul_qr_add_numFreeFO_le_size_add_one φ hs.1
    have ih₂ := two_mul_qr_add_numFreeFO_le_size_add_one ψ hs.2
    have hcard : numFreeFO (.and φ ψ) ≤ numFreeFO φ + numFreeFO ψ := numFreeFO_bin_le φ ψ
    change 2 * max φ.qr ψ.qr + numFreeFO (.and φ ψ) ≤ φ.size + ψ.size + 1 + 1
    omega
  | _, .ex φ, hs | _, .all φ, hs => by
    have ih := two_mul_qr_add_numFreeFO_le_size_add_one φ hs.1
    have hsucc := numFreeFO_succ_of_hasFree_last φ hs.2.1
    change 2 * (φ.qr + 1) +
      (Finset.univ.filter fun i : Fin _ ↦ hasFreeVarFO i.castSucc φ = true).card ≤
      φ.size + 1 + 1
    omega

private theorem numFreeFO_add_qr_le_two_of_hasBinFO_false :
    ∀ {s : ℕ} (θ : FOFormula s), IsSimplifiedFO θ → hasBinFO θ = false →
      numFreeFO θ + θ.qr ≤ 2
  | _, .eq i j, _, _ => by
    have := numFreeFO_atom_le_two (.eq i j) (by simp); rw [FOFormula.qr]; omega
  | _, .lt i j, _, _ => by
    have := numFreeFO_atom_le_two (.lt i j) (by simp); rw [FOFormula.qr]; omega
  | _, .predL i, _, _ => by
    have := numFreeFO_atom_le_two (.predL i) (by simp); rw [FOFormula.qr]; omega
  | _, .predR i, _, _ => by
    have := numFreeFO_atom_le_two (.predR i) (by simp); rw [FOFormula.qr]; omega
  | s, .top, _, _ => by
    have := numFreeFO_atom_le_two (.top (s := s)) (by simp); rw [FOFormula.qr]; omega
  | s, .bot, _, _ => by
    have := numFreeFO_atom_le_two (.bot (s := s)) (by simp); rw [FOFormula.qr]; omega
  | _, .not φ, hs, hbin => numFreeFO_add_qr_le_two_of_hasBinFO_false φ hs hbin
  | _, .and _ _, _, hbin | _, .or _ _, _, hbin | _, .imp _ _, _, hbin => by
    simp [hasBinFO] at hbin
  | _, .ex φ, hs, hbin | _, .all φ, hs, hbin => by
    have ih := numFreeFO_add_qr_le_two_of_hasBinFO_false φ hs.1 hbin
    have hsucc := numFreeFO_succ_of_hasFree_last φ hs.2.1
    change (Finset.univ.filter fun i : Fin _ ↦ hasFreeVarFO i.castSucc φ = true).card +
      (φ.qr + 1) ≤ 2
    omega

private def HasSharedFreeVarFO {s : ℕ} (φ ψ : FOFormula s) : Prop :=
  (∃ i : Fin s, hasFreeVarFO i φ = true ∧ hasFreeVarFO i ψ = true) ∨
    (∀ i : Fin s, hasFreeVarFO i φ = false ∧ hasFreeVarFO i ψ = false)

private def TopBinValidFO : ∀ {s : ℕ}, FOFormula s → Prop
  | _, .eq _ _ | _, .lt _ _ | _, .predL _ | _, .predR _ | _, .top | _, .bot => True
  | _, .not _ => True
  | _, .ex φ | _, .all φ => TopBinValidFO φ
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => HasSharedFreeVarFO φ ψ

private theorem topBinValidFO_of_quantBody :
    ∀ {s : ℕ} (φ : FOFormula (s + 1)), IsSimplifiedFO (.ex φ) → TopBinValidFO φ
  | _, .eq _ _, _ | _, .lt _ _, _ | _, .predL _, _ | _, .predR _, _
  | _, .top, _ | _, .bot, _ | _, .not _, _ => trivial
  | s, .and φ₁ φ₂, hs | s, .or φ₁ φ₂, hs | s, .imp φ₁ φ₂, hs => by
    dsimp only [IsSimplifiedFO] at hs; exact Or.inl ⟨Fin.last s, hs.2.2⟩
  | _, .ex ψ, hs | _, .all ψ, hs => topBinValidFO_of_quantBody ψ hs.1

private theorem topBinValidFO_of_sentence :
    ∀ (θ : FOFormula 0), IsSimplifiedFO θ → TopBinValidFO θ
  | .eq _ _, _ | .lt _ _, _ | .predL _, _ | .predR _, _ | .top, _ | .bot, _ | .not _, _ => trivial
  | .and _ _, _ | .or _ _, _ | .imp _ _, _ => Or.inr fun i ↦ i.elim0
  | .ex φ, hs | .all φ, hs => topBinValidFO_of_quantBody φ hs

private theorem numFreeFO_bin_le_of_shared {s : ℕ} {φ ψ : FOFormula s}
    (hsh : HasSharedFreeVarFO φ ψ) :
    numFreeFO (.and φ ψ) + 1 ≤ numFreeFO φ + numFreeFO ψ ∨ numFreeFO (.and φ ψ) = 0 := by
  rcases hsh with ⟨i, hi₁, hi₂⟩ | hnone
  · left
    let A := Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a φ = true
    let B := Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a ψ = true
    have hunion :
        (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.and φ ψ) = true) = A ∪ B := by
      ext a; simp [A, B, hasFreeVarFO, Bool.or_eq_true]
    have hinter : i ∈ A ∩ B := by simp [A, B, hi₁, hi₂]
    have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨i, hinter⟩
    have hcard := Finset.card_union_add_card_inter A B
    change (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.and φ ψ) = true).card + 1 ≤
      A.card + B.card
    rw [hunion]
    omega
  · right
    have hempty :
        (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.and φ ψ) = true) = ∅ := by
      ext a
      simp [(hnone a).1, (hnone a).2, hasFreeVarFO]
    change (Finset.univ.filter fun a : Fin s ↦ hasFreeVarFO a (.and φ ψ) = true).card = 0
    rw [hempty, Finset.card_empty]

private theorem two_mul_qr_add_numFreeFO_le_size_of_topBin :
    ∀ {s : ℕ} (θ : FOFormula s), IsSimplifiedFO θ → hasBinFO θ = true → TopBinValidFO θ →
      2 * θ.qr + numFreeFO θ ≤ θ.size
  | _, .eq _ _, _, hbin, _ | _, .lt _ _, _, hbin, _ | _, .predL _, _, hbin, _
  | _, .predR _, _, hbin, _ | _, .top, _, hbin, _ | _, .bot, _, hbin, _ => by
    simp [hasBinFO] at hbin
  | _, .not φ, hs, _, _ => by
    have ih := two_mul_qr_add_numFreeFO_le_size_add_one φ hs
    change 2 * φ.qr + numFreeFO φ ≤ φ.size + 1
    omega
  | _, .ex φ, hs, hbin, htop | _, .all φ, hs, hbin, htop => by
    have ih := two_mul_qr_add_numFreeFO_le_size_of_topBin φ hs.1 hbin htop
    have hsucc := numFreeFO_succ_of_hasFree_last φ hs.2.1
    change 2 * (φ.qr + 1) +
      (Finset.univ.filter fun i : Fin _ ↦ hasFreeVarFO i.castSucc φ = true).card ≤
      φ.size + 1
    omega
  | _, .and φ ψ, hs, _, htop | _, .or φ ψ, hs, _, htop | _, .imp φ ψ, hs, _, htop => by
    have ih₁ := two_mul_qr_add_numFreeFO_le_size_add_one φ hs.1
    have ih₂ := two_mul_qr_add_numFreeFO_le_size_add_one ψ hs.2
    have h1 := φ.one_le_size
    have h2 := ψ.one_le_size
    have hsh := numFreeFO_bin_le_of_shared htop
    change 2 * max φ.qr ψ.qr + numFreeFO (.and φ ψ) ≤ φ.size + ψ.size + 1
    omega

/-- **Lemma 1 (`2n-lemma`, FO part)**: every sentence $\varphi \in \FO[2n]$ is logically
equivalent on $\Sigma^+$ to a sentence $\psi \in \FO_n$. -/
theorem exists_equiv_forankFragment_of_foFragment {n : ℕ} {φ : FOFormula 0}
    (hφ : φ ∈ FOFragment (2 * n)) :
    ∃ ψ ∈ FORankFragment n, ∀ w : Word, ψ.Sat w ↔ φ.Sat w := by
  refine ⟨simplifyFO φ, ?_, fun w ↦ eval_simplifyFO w φ Fin.elim0⟩
  have hle := two_mul_qr_add_numFreeFO_le_size_add_one (simplifyFO φ) (isSimplifiedFO_simplifyFO φ)
  have hsize := size_simplifyFO φ
  have hmem : φ.size ≤ 2 * n := hφ
  change (simplifyFO φ).qr ≤ n
  omega

/-- Odd-size extension of Lemma 1 for FO: for $m \ne 1$, every sentence
$\varphi \in \FO[2m+1]$ is logically equivalent on $\Sigma^+$ to a sentence $\psi \in \FO_m$. -/
theorem exists_equiv_forankFragment_of_foFragment_odd {m : ℕ} (hm : m ≠ 1) {φ : FOFormula 0}
    (hφ : φ ∈ FOFragment (2 * m + 1)) :
    ∃ ψ ∈ FORankFragment m, ∀ w : Word, ψ.Sat w ↔ φ.Sat w := by
  refine ⟨simplifyFO φ, ?_, fun w ↦ eval_simplifyFO w φ Fin.elim0⟩
  let θ := simplifyFO φ
  have hs := isSimplifiedFO_simplifyFO φ
  have hsz : θ.size ≤ 2 * m + 1 := (size_simplifyFO φ).trans hφ
  change θ.qr ≤ m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h1 := two_mul_qr_add_numFreeFO_le_size_add_one θ hs
    have hqr_le : θ.qr ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos θ.qr with h0 | hpos
    · exact h0.le
    · exfalso
      cases hθ : simplifyFO φ with
      | eq _ _ | lt _ _ | predL _ | predR _ | top | bot =>
        simp [θ, hθ, FOFormula.qr] at hpos
      | not ψ =>
        have := ψ.one_le_size; simp [θ, hθ, FOFormula.size] at hsz; omega
      | and ψ _ | or ψ _ | imp ψ _ =>
        have := ψ.one_le_size; simp [θ, hθ, FOFormula.size] at hsz; omega
      | ex ψ | all ψ =>
        have := ψ.one_le_size; simp [θ, hθ, FOFormula.size] at hsz; omega
  · have hm2 : 2 ≤ m := by omega
    by_cases hbin : hasBinFO θ = true
    · have h2 := two_mul_qr_add_numFreeFO_le_size_of_topBin θ hs hbin
        (topBinValidFO_of_sentence θ hs)
      omega
    · have hfalse : hasBinFO θ = false := Bool.not_eq_true _ ▸ hbin
      have h3 := numFreeFO_add_qr_le_two_of_hasBinFO_false θ hs hfalse
      omega

/-- **Corollary 2 (`sizeNL`, FO definability part)**: $\mathrm{DN}(\FO[2n]) \le N_{\FO_n}$. -/
theorem defNumFO_foFragment_two_mul_le (n : ℕ) :
    defNumFO (FOFragment (2 * n)) ≤ numTypesFO (FORankFragment n) := by
  refine csSup_le' ?_
  rintro _ ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment hφ
  have hdef' : DefinesWordFO ψ w :=
    ⟨(heq w).mpr hdef.1, fun v hv ↦ hdef.2 v ((heq v).mp hv)⟩
  have hle : w.len ≤ defNumFO (FORankFragment n) :=
    le_csSup ⟨numTypesFO (FORankFragment n), by
      rintro _ ⟨u, ⟨χ, hχ, hdu⟩, rfl⟩
      rw [← (minModelLenFO_eq_and_maxModelLenFO_eq_of_defines hdu).1]
      exact minModelLenFO_le_numTypesFO n hχ⟩ ⟨w, ⟨ψ, hψ, hdef'⟩, rfl⟩
  exact hle.trans (defNumFO_forankFragment_le n)

/-- **Corollary 2 (`sizeNL`, FO Löwenheim–Skolem part)**:
$\mathrm{LS}(\FO[2n]) \le N_{\FO_n}$. -/
theorem lsNumFO_foFragment_two_mul_le (n : ℕ) :
    lsNumFO (FOFragment (2 * n)) ≤ numTypesFO (FORankFragment n) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment hφ
  have hset :
      {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} =
        {m : ℕ | ∃ w : Word, w.len = m ∧ ψ.Sat w} := by
    ext m; simp [heq]
  change sInf {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} ≤ _
  rw [hset]
  exact minModelLenFO_le_numTypesFO n hψ

/-- **Corollary 2 (`sizeNL`, FO Hanf part)**: $\mathrm{H}(\FO[2n]) \le N_{\FO_n}$. -/
theorem hanfNumFO_foFragment_two_mul_le (n : ℕ) :
    hanfNumFO (FOFragment (2 * n)) ≤ numTypesFO (FORankFragment n) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := exists_equiv_forankFragment_of_foFragment hφ
  have hset :
      {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} =
        {m : ℕ | ∃ w : Word, w.len = m ∧ ψ.Sat w} := by
    ext m; simp [heq]
  change sSup {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} ≤ _
  rw [hset]
  exact maxModelLenFO_le_numTypesFO n hψ

end Papers.arxiv_2202_10180

