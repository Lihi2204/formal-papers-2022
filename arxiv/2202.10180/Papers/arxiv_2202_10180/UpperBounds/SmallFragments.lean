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

public import «Papers».arxiv_2202_10180.Defs

/-!
# Small-Size Sentence Bounds ($\mathrm{FO}[3]$ and $\mathrm{MSO}[3]$)

This helper module proves that every sentence $\varphi \in \mathrm{MSO}[3]$ has minimal model
length $\mu(\varphi) \le 2$ and, whenever $\mathrm{qr}(\varphi) \ge 2$, maximal model length
$\nu(\varphi) \le 2$, covering the $n = 3$ ($m = 1$) case of Corollary 4 in Section 3.2 of
Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO*
(`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».minModelLenMSO_msoFragment_three_le_of_two_le_qr`
- `Papers.«arxiv-2202.10180».maxModelLenMSO_msoFragment_three_le_of_two_le_qr`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 3.2: Corollary 4 ($n = 3$ boundary case).
-/

public section

namespace Papers.arxiv_2202_10180

private theorem qr_add_one_le_size_mso :
    ∀ {r s : ℕ} (φ : MSOFormula r s), φ.qr + 1 ≤ φ.size
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .mem _ _ | _, _, .top | _, _, .bot => le_rfl
  | _, _, .not φ => (qr_add_one_le_size_mso φ).trans (Nat.le_succ _)
  | _, _, .and φ ψ | _, _, .or φ ψ | _, _, .imp φ ψ => by
    have h1 := qr_add_one_le_size_mso φ
    have h2 := qr_add_one_le_size_mso ψ
    simp only [MSOFormula.qr, MSOFormula.size]; omega
  | _, _, .exFO φ | _, _, .allFO φ | _, _, .exSO φ | _, _, .allSO φ =>
    Nat.succ_le_succ (qr_add_one_le_size_mso φ)

private def qFO {r s : ℕ} (b : Bool) (ψ : MSOFormula r (s + 1)) : MSOFormula r s :=
  if b then .exFO ψ else .allFO ψ

private def qSO {r s : ℕ} (b : Bool) (ψ : MSOFormula (r + 1) s) : MSOFormula r s :=
  if b then .exSO ψ else .allSO ψ

private inductive TwoQuantAtom : Type
  | fofo (b₁ b₂ : Bool) (α : MSOFormula 0 2)
  | foso (b₁ b₂ : Bool) (α : MSOFormula 1 1)
  | sofo (b₁ b₂ : Bool) (α : MSOFormula 1 1)
  | soso (b₁ b₂ : Bool) (α : MSOFormula 2 0)

private def TwoQuantAtom.isAtom : TwoQuantAtom → Prop
  | .fofo _ _ α => α.size ≤ 1
  | .foso _ _ α => α.size ≤ 1
  | .sofo _ _ α => α.size ≤ 1
  | .soso _ _ α => α.size ≤ 1

private def TwoQuantAtom.toFormula : TwoQuantAtom → MSOFormula 0 0
  | .fofo b₁ b₂ α => qFO b₁ (qFO b₂ α)
  | .foso b₁ b₂ α => qFO b₁ (qSO b₂ α)
  | .sofo b₁ b₂ α => qSO b₁ (qFO b₂ α)
  | .soso b₁ b₂ α => qSO b₁ (qSO b₂ α)

private theorem decompose_size_three_qr_two {φ : MSOFormula 0 0}
    (hsz : φ.size ≤ 3) (hqr : 2 ≤ φ.qr) :
    ∃ t : TwoQuantAtom, t.isAtom ∧ t.toFormula = φ := by
  have decomp1 : ∀ {r s : ℕ} (ψ : MSOFormula r s), ψ.size ≤ 2 → 1 ≤ ψ.qr →
      (∃ (b : Bool) (α : MSOFormula r (s + 1)), α.size ≤ 1 ∧ qFO b α = ψ) ∨
        (∃ (b : Bool) (α : MSOFormula (r + 1) s), α.size ≤ 1 ∧ qSO b α = ψ) := by
    intro r s ψ hpsz hpqr
    cases ψ with
    | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot =>
      simp [MSOFormula.qr] at hpqr
    | not χ =>
      have := qr_add_one_le_size_mso χ
      simp [MSOFormula.size, MSOFormula.qr] at hpsz hpqr; omega
    | and χ₁ χ₂ | or χ₁ χ₂ | imp χ₁ χ₂ =>
      have := χ₁.one_le_size; have := χ₂.one_le_size
      simp [MSOFormula.size] at hpsz; omega
    | exFO α =>
      simp [MSOFormula.size] at hpsz
      exact Or.inl ⟨true, α, by omega, rfl⟩
    | allFO α =>
      simp [MSOFormula.size] at hpsz
      exact Or.inl ⟨false, α, by omega, rfl⟩
    | exSO α =>
      simp [MSOFormula.size] at hpsz
      exact Or.inr ⟨true, α, by omega, rfl⟩
    | allSO α =>
      simp [MSOFormula.size] at hpsz
      exact Or.inr ⟨false, α, by omega, rfl⟩
  cases φ with
  | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot =>
    simp [MSOFormula.qr] at hqr
  | not ψ =>
    have := qr_add_one_le_size_mso ψ
    simp [MSOFormula.size, MSOFormula.qr] at hsz hqr; omega
  | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
    have := ψ₁.one_le_size; have := ψ₂.one_le_size
    have := qr_add_one_le_size_mso ψ₁; have := qr_add_one_le_size_mso ψ₂
    simp [MSOFormula.size, MSOFormula.qr] at hsz hqr; omega
  | exFO ψ =>
    simp [MSOFormula.size, MSOFormula.qr] at hsz hqr
    rcases decomp1 ψ (by omega) (by omega) with ⟨b₂, α, ha, rfl⟩ | ⟨b₂, α, ha, rfl⟩
    · exact ⟨.fofo true b₂ α, ha, rfl⟩
    · exact ⟨.foso true b₂ α, ha, rfl⟩
  | allFO ψ =>
    simp [MSOFormula.size, MSOFormula.qr] at hsz hqr
    rcases decomp1 ψ (by omega) (by omega) with ⟨b₂, α, ha, rfl⟩ | ⟨b₂, α, ha, rfl⟩
    · exact ⟨.fofo false b₂ α, ha, rfl⟩
    · exact ⟨.foso false b₂ α, ha, rfl⟩
  | exSO ψ =>
    simp [MSOFormula.size, MSOFormula.qr] at hsz hqr
    rcases decomp1 ψ (by omega) (by omega) with ⟨b₂, α, ha, rfl⟩ | ⟨b₂, α, ha, rfl⟩
    · exact ⟨.sofo true b₂ α, ha, rfl⟩
    · exact ⟨.soso true b₂ α, ha, rfl⟩
  | allSO ψ =>
    simp [MSOFormula.size, MSOFormula.qr] at hsz hqr
    rcases decomp1 ψ (by omega) (by omega) with ⟨b₂, α, ha, rfl⟩ | ⟨b₂, α, ha, rfl⟩
    · exact ⟨.sofo false b₂ α, ha, rfl⟩
    · exact ⟨.soso false b₂ α, ha, rfl⟩

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hn⟩
  rcases n with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private theorem fin1_eq_zero (i : Fin 1) : i = 0 := Subsingleton.elim i 0

private theorem exists_charAt_repeatSucc_iff (w : Word) (c : Letter) :
    ∀ k : ℕ,
      (∃ y : Fin (w.repeatSucc k).len, (w.repeatSucc k).charAt y = c) ↔
        (∃ x : Fin w.len, w.charAt x = c)
  | 0 => Iff.rfl
  | k + 1 => by
    rw [Word.repeatSucc_succ]
    constructor
    · rintro ⟨z, hz⟩
      have hlt : z.val < (w.repeatSucc k).len + w.len := Word.len_append _ _ ▸ z.isLt
      by_cases hleft : z.val < (w.repeatSucc k).len
      · have h := Word.charAt_append_left (w.repeatSucc k) w ⟨z.val, hleft⟩
        have heq :
            (⟨z.val, z.isLt⟩ : Fin ((w.repeatSucc k).append w).len) = z :=
          Fin.ext rfl
        rw [heq, hz] at h
        exact (exists_charAt_repeatSucc_iff w c k).mp ⟨⟨z.val, hleft⟩, h.symm⟩
      · have hright : z.val - (w.repeatSucc k).len < w.len := by omega
        have hlen : ((w.repeatSucc k).append w).len = (w.repeatSucc k).len + w.len :=
          Word.len_append _ _
        have hb : (w.repeatSucc k).len + (z.val - (w.repeatSucc k).len) <
            ((w.repeatSucc k).append w).len := by
          omega
        have h :=
          Word.charAt_append_right (w.repeatSucc k) w ⟨z.val - (w.repeatSucc k).len, hright⟩
        have heq :
            (⟨(w.repeatSucc k).len + (z.val - (w.repeatSucc k).len), hb⟩ :
              Fin ((w.repeatSucc k).append w).len) = z :=
          Fin.ext (by dsimp only; omega)
        rw [heq, hz] at h
        exact ⟨⟨z.val - (w.repeatSucc k).len, hright⟩, h.symm⟩
    · intro hx
      obtain ⟨j, hj⟩ := hx
      refine ⟨⟨(w.repeatSucc k).len + j.val, by rw [Word.len_append]; omega⟩, ?_⟩
      rw [Word.charAt_append_right, hj]

private theorem sat_u_of_char_set (w u : Word) (hw : 3 ≤ w.len) (hu : 2 ≤ u.len)
    (hl : (∃ x : Fin w.len, w.charAt x = .l) ↔ (∃ y : Fin u.len, u.charAt y = .l))
    (hr : (∃ x : Fin w.len, w.charAt x = .r) ↔ (∃ y : Fin u.len, u.charAt y = .r))
    (t : TwoQuantAtom) (hatom : t.isAtom) (hsat : t.toFormula.Sat w) :
    t.toFormula.Sat u := by
  have hall_l : (∀ x : Fin w.len, w.charAt x = .l) ↔ (∀ y : Fin u.len, u.charAt y = .l) := by
    have hnot : (¬ ∃ x : Fin w.len, w.charAt x = .r) ↔ (¬ ∃ y : Fin u.len, u.charAt y = .r) :=
      not_congr hr
    have hw' : (∀ x : Fin w.len, w.charAt x = .l) ↔ ¬ ∃ x : Fin w.len, w.charAt x = .r := by
      refine ⟨(fun hall ⟨x, hx⟩ ↦ by have := hall x; rw [this] at hx; cases hx),
        fun hno x ↦ ?_⟩
      cases hcx : w.charAt x with
      | l => rfl
      | r => exact absurd ⟨x, hcx⟩ hno
    have hu' : (∀ y : Fin u.len, u.charAt y = .l) ↔ ¬ ∃ y : Fin u.len, u.charAt y = .r := by
      refine ⟨(fun hall ⟨y, hy⟩ ↦ by have := hall y; rw [this] at hy; cases hy),
        fun hno y ↦ ?_⟩
      cases hcy : u.charAt y with
      | l => rfl
      | r => exact absurd ⟨y, hcy⟩ hno
    exact hw'.trans (hnot.trans hu'.symm)
  have hall_r : (∀ x : Fin w.len, w.charAt x = .r) ↔ (∀ y : Fin u.len, u.charAt y = .r) := by
    have hnot : (¬ ∃ x : Fin w.len, w.charAt x = .l) ↔ (¬ ∃ y : Fin u.len, u.charAt y = .l) :=
      not_congr hl
    have hw' : (∀ x : Fin w.len, w.charAt x = .r) ↔ ¬ ∃ x : Fin w.len, w.charAt x = .l := by
      refine ⟨(fun hall ⟨x, hx⟩ ↦ by have := hall x; rw [this] at hx; cases hx),
        fun hno x ↦ ?_⟩
      cases hcx : w.charAt x with
      | r => rfl
      | l => exact absurd ⟨x, hcx⟩ hno
    have hu' : (∀ y : Fin u.len, u.charAt y = .r) ↔ ¬ ∃ y : Fin u.len, u.charAt y = .l := by
      refine ⟨(fun hall ⟨y, hy⟩ ↦ by have := hall y; rw [this] at hy; cases hy),
        fun hno y ↦ ?_⟩
      cases hcy : u.charAt y with
      | r => rfl
      | l => exact absurd ⟨y, hcy⟩ hno
    exact hw'.trans (hnot.trans hu'.symm)
  cases t with
  | fofo b₁ b₂ α =>
    simp only [TwoQuantAtom.isAtom] at hatom
    simp only [TwoQuantAtom.toFormula, qFO] at hsat ⊢
    cases α with
    | top => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | bot => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | eq i j =>
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
      · cases b₁ <;> cases b₂
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
          have hval := congrArg Fin.val (hsat ⟨0, w.len_pos⟩ ⟨1, by omega⟩)
          change (0 : ℕ) = 1 at hval
          cases hval
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte]
          intro x; exact ⟨x, rfl⟩
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte] at hsat
          obtain ⟨x, hx⟩ := hsat
          have h0 := congrArg Fin.val (hx ⟨0, w.len_pos⟩)
          have h1 := congrArg Fin.val (hx ⟨1, by omega⟩)
          change x.val = 0 at h0
          change x.val = 1 at h1
          omega
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
          exact ⟨⟨0, u.len_pos⟩, ⟨0, u.len_pos⟩, rfl⟩
      · cases b₁ <;> cases b₂
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
          have hval := congrArg Fin.val (hsat ⟨0, w.len_pos⟩ ⟨1, by omega⟩)
          change (1 : ℕ) = 0 at hval
          cases hval
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte]
          intro x; exact ⟨x, rfl⟩
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte] at hsat
          obtain ⟨x, hx⟩ := hsat
          have h0 := congrArg Fin.val (hx ⟨0, w.len_pos⟩)
          have h1 := congrArg Fin.val (hx ⟨1, by omega⟩)
          change (0 : ℕ) = x.val at h0
          change (1 : ℕ) = x.val at h1
          omega
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
          exact ⟨⟨0, u.len_pos⟩, ⟨0, u.len_pos⟩, rfl⟩
      · cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | lt i j =>
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
      · cases b₁ <;> cases b₂
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
          exact absurd (hsat ⟨0, w.len_pos⟩ ⟨0, w.len_pos⟩) (Nat.lt_irrefl _)
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
          obtain ⟨y, hy⟩ := hsat ⟨w.len - 1, by omega⟩
          have := y.isLt
          change w.len - 1 < y.val at hy
          omega
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte] at hsat
          obtain ⟨x, hx⟩ := hsat; exact absurd (hx x) (Nat.lt_irrefl _)
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
          exact ⟨⟨0, u.len_pos⟩, ⟨1, by omega⟩, Nat.zero_lt_one⟩
      · cases b₁ <;> cases b₂
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
          exact absurd (hsat ⟨0, w.len_pos⟩ ⟨0, w.len_pos⟩) (Nat.lt_irrefl _)
        · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
          obtain ⟨y, hy⟩ := hsat ⟨0, w.len_pos⟩
          change y.val < 0 at hy
          omega
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte] at hsat
          obtain ⟨x, hx⟩ := hsat; exact absurd (hx x) (Nat.lt_irrefl _)
        · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
          exact ⟨⟨1, by omega⟩, ⟨0, u.len_pos⟩, Nat.zero_lt_one⟩
      · cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | predL i =>
      rcases fin2_cases i with rfl | rfl <;> cases b₁ <;> cases b₂ <;>
        simpa [MSOFormula.Sat, MSOFormula.Eval, Fin.snoc, hl, hall_l] using hsat
    | predR i =>
      rcases fin2_cases i with rfl | rfl <;> cases b₁ <;> cases b₂ <;>
        simpa [MSOFormula.Sat, MSOFormula.Eval, Fin.snoc, hr, hall_r] using hsat
    | mem X _ => exact X.elim0
    | not ψ | exFO ψ | allFO ψ | exSO ψ | allSO ψ =>
      have := ψ.one_le_size; simp [MSOFormula.size] at hatom; omega
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      have := ψ₁.one_le_size; simp [MSOFormula.size] at hatom; omega
  | foso b₁ b₂ α =>
    simp only [TwoQuantAtom.isAtom] at hatom
    simp only [TwoQuantAtom.toFormula, qFO, qSO] at hsat ⊢
    cases α with
    | top => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | bot => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | eq i j =>
      rcases fin1_eq_zero i with rfl; rcases fin1_eq_zero j with rfl
      cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | lt i j =>
      rcases fin1_eq_zero i with rfl; rcases fin1_eq_zero j with rfl
      cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | predL i =>
      rcases fin1_eq_zero i with rfl
      cases b₁ <;> cases b₂ <;>
        simpa [MSOFormula.Sat, MSOFormula.Eval, Fin.snoc, hl, hall_l] using hsat
    | predR i =>
      rcases fin1_eq_zero i with rfl
      cases b₁ <;> cases b₂ <;>
        simpa [MSOFormula.Sat, MSOFormula.Eval, Fin.snoc, hr, hall_r] using hsat
    | mem X i =>
      rcases fin1_eq_zero X with rfl; rcases fin1_eq_zero i with rfl
      cases b₁ <;> cases b₂
      · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
        exact absurd (hsat ⟨0, w.len_pos⟩ ∅) (Set.notMem_empty _)
      · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte]
        intro y; exact ⟨Set.univ, Set.mem_univ y⟩
      · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte] at hsat
        obtain ⟨x, hx⟩ := hsat; exact absurd (hx ∅) (Set.notMem_empty _)
      · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
        exact ⟨⟨0, u.len_pos⟩, Set.univ, Set.mem_univ _⟩
    | not ψ | exFO ψ | allFO ψ | exSO ψ | allSO ψ =>
      have := ψ.one_le_size; simp [MSOFormula.size] at hatom; omega
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      have := ψ₁.one_le_size; simp [MSOFormula.size] at hatom; omega
  | sofo b₁ b₂ α =>
    simp only [TwoQuantAtom.isAtom] at hatom
    simp only [TwoQuantAtom.toFormula, qFO, qSO] at hsat ⊢
    cases α with
    | top => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | bot => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | eq i j =>
      rcases fin1_eq_zero i with rfl; rcases fin1_eq_zero j with rfl
      cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | lt i j =>
      rcases fin1_eq_zero i with rfl; rcases fin1_eq_zero j with rfl
      cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | predL i =>
      rcases fin1_eq_zero i with rfl
      cases b₁ <;> cases b₂ <;>
        simpa [MSOFormula.Sat, MSOFormula.Eval, Fin.snoc, hl, hall_l] using hsat
    | predR i =>
      rcases fin1_eq_zero i with rfl
      cases b₁ <;> cases b₂ <;>
        simpa [MSOFormula.Sat, MSOFormula.Eval, Fin.snoc, hr, hall_r] using hsat
    | mem X i =>
      rcases fin1_eq_zero X with rfl; rcases fin1_eq_zero i with rfl
      cases b₁ <;> cases b₂
      · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
        exact absurd (hsat ∅ ⟨0, w.len_pos⟩) (Set.notMem_empty _)
      · simp only [MSOFormula.Sat, MSOFormula.Eval, Bool.false_eq_true, ↓reduceIte] at hsat
        obtain ⟨_, hx⟩ := hsat ∅; exact absurd hx (Set.notMem_empty _)
      · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
        exact ⟨Set.univ, fun y ↦ Set.mem_univ y⟩
      · simp only [MSOFormula.Sat, MSOFormula.Eval, ↓reduceIte]
        exact ⟨Set.univ, ⟨0, u.len_pos⟩, Set.mem_univ _⟩
    | not ψ | exFO ψ | allFO ψ | exSO ψ | allSO ψ =>
      have := ψ.one_le_size; simp [MSOFormula.size] at hatom; omega
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      have := ψ₁.one_le_size; simp [MSOFormula.size] at hatom; omega
  | soso b₁ b₂ α =>
    simp only [TwoQuantAtom.isAtom] at hatom
    simp only [TwoQuantAtom.toFormula, qSO] at hsat ⊢
    cases α with
    | top => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval]
    | bot => cases b₁ <;> cases b₂ <;> simp [MSOFormula.Sat, MSOFormula.Eval] at hsat
    | eq i _ | lt i _ | predL i | predR i | mem _ i => exact i.elim0
    | not ψ | exFO ψ | allFO ψ | exSO ψ | allSO ψ =>
      have := ψ.one_le_size; simp [MSOFormula.size] at hatom; omega
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      have := ψ₁.one_le_size; simp [MSOFormula.size] at hatom; omega

private theorem charAt_single_append_single_ne (c d : Letter)
    (y : Fin ((Word.single c).append (Word.single c)).len)
    (hy : ((Word.single c).append (Word.single c)).charAt y = d) (hcd : c ≠ d) : False := by
  have h1 : (Word.single c).len = 1 := rfl
  have hlen : ((Word.single c).append (Word.single c)).len = 2 := by
    rw [Word.len_append, h1]
  by_cases h0 : y.val = 0
  · have h := Word.charAt_append_left (Word.single c) (Word.single c) ⟨0, by rw [h1]; decide⟩
    have hy0 : (⟨0, by rw [hlen]; decide⟩ : Fin ((Word.single c).append (Word.single c)).len) = y :=
      Fin.ext h0.symm
    rw [hy0, hy] at h
    exact hcd h.symm
  · have hright : y.val - (Word.single c).len < (Word.single c).len := by
      have hyLt := y.isLt; omega
    have hb : (Word.single c).len + (y.val - (Word.single c).len) <
        ((Word.single c).append (Word.single c)).len := by
      omega
    have h :=
      Word.charAt_append_right (Word.single c) (Word.single c) ⟨y.val - (Word.single c).len, hright⟩
    have hy1 :
        (⟨(Word.single c).len + (y.val - (Word.single c).len), hb⟩ :
          Fin ((Word.single c).append (Word.single c)).len) = y :=
      Fin.ext (by dsimp only; have hyLt := y.isLt; omega)
    rw [hy1, hy, Word.charAt_single] at h
    exact hcd h.symm

private theorem exists_word_len_two_same_chars (w : Word) :
    ∃ u : Word, u.len = 2 ∧
      ((∃ x : Fin w.len, w.charAt x = .l) ↔ (∃ y : Fin u.len, u.charAt y = .l)) ∧
      ((∃ x : Fin w.len, w.charAt x = .r) ↔ (∃ y : Fin u.len, u.charAt y = .r)) := by
  by_cases hl : ∃ x : Fin w.len, w.charAt x = .l
  · by_cases hr : ∃ x : Fin w.len, w.charAt x = .r
    · refine ⟨Word.append (Word.single .l) (Word.single .r), rfl, ?_, ?_⟩
      · exact ⟨fun _ ↦ ⟨⟨0, by decide⟩, rfl⟩, fun _ ↦ hl⟩
      · exact ⟨fun _ ↦ ⟨⟨1, by decide⟩, rfl⟩, fun _ ↦ hr⟩
    · refine ⟨Word.append (Word.single .l) (Word.single .l), rfl, ?_, ?_⟩
      · exact ⟨fun _ ↦ ⟨⟨0, by decide⟩, rfl⟩, fun _ ↦ hl⟩
      · exact ⟨fun h ↦ absurd h hr,
          fun ⟨y, hy⟩ ↦ False.elim (charAt_single_append_single_ne .l .r y hy (by decide))⟩
  · have hr : ∃ x : Fin w.len, w.charAt x = .r := by
      refine ⟨⟨0, w.len_pos⟩, ?_⟩
      cases h0 : w.charAt ⟨0, w.len_pos⟩ with
      | l => exact absurd ⟨⟨0, w.len_pos⟩, h0⟩ hl
      | r => rfl
    refine ⟨Word.append (Word.single .r) (Word.single .r), rfl, ?_, ?_⟩
    · exact ⟨fun h ↦ absurd h hl,
        fun ⟨y, hy⟩ ↦ False.elim (charAt_single_append_single_ne .r .l y hy (by decide))⟩
    · exact ⟨fun _ ↦ ⟨⟨0, by decide⟩, rfl⟩, fun _ ↦ hr⟩

/-- Every sentence $\varphi \in \mathrm{MSO}[3]$ with $\mathrm{qr}(\varphi) \ge 2$ satisfies
$\mu(\varphi) \le 2$. -/
theorem minModelLenMSO_msoFragment_three_le_of_two_le_qr {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment 3) (hqr : 2 ≤ φ.qr) : minModelLenMSO φ ≤ 2 := by
  by_cases hsat : ∃ w : Word, φ.Sat w
  · obtain ⟨w, hwsat⟩ := hsat
    by_cases hlen : w.len ≤ 2
    · exact (Nat.sInf_le (s := {k : ℕ | ∃ v : Word, v.len = k ∧ φ.Sat v})
        ⟨w, rfl, hwsat⟩).trans hlen
    · push Not at hlen
      obtain ⟨t, hatom, ht⟩ := decompose_size_three_qr_two hφ hqr
      rw [← ht] at hwsat
      obtain ⟨u, hulen, hl, hr⟩ := exists_word_len_two_same_chars w
      have husat := sat_u_of_char_set w u hlen (by omega) hl hr t hatom hwsat
      rw [ht] at husat
      have hmem : u.len ∈ {k : ℕ | ∃ v : Word, v.len = k ∧ φ.Sat v} := ⟨u, rfl, husat⟩
      exact (Nat.sInf_le hmem).trans (by omega)
  · have hemp : {k : ℕ | ∃ w : Word, w.len = k ∧ φ.Sat w} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k ⟨w, _, hw⟩ ↦ hsat ⟨w, hw⟩
    simp [minModelLenMSO, hemp]

/-- Every sentence $\varphi \in \mathrm{MSO}[3]$ with $\mathrm{qr}(\varphi) \ge 2$ satisfies
$\nu(\varphi) \le 2$. -/
theorem maxModelLenMSO_msoFragment_three_le_of_two_le_qr {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment 3) (hqr2 : 2 ≤ φ.qr) : maxModelLenMSO φ ≤ 2 := by
  by_cases hub : ∃ w : Word, 3 ≤ w.len ∧ φ.Sat w
  · obtain ⟨w, hwlen, hwsat⟩ := hub
    obtain ⟨t, hatom, ht⟩ := decompose_size_three_qr_two hφ hqr2
    rw [← ht] at hwsat
    have hnotbdd : ¬ BddAbove {k : ℕ | ∃ v : Word, v.len = k ∧ φ.Sat v} := by
      rintro ⟨B, hB⟩
      have hvlen : 2 ≤ (w.repeatSucc B).len := by
        rw [Word.len_repeatSucc]
        exact le_trans (by decide : 2 ≤ 3)
          (le_trans hwlen (Nat.le_mul_of_pos_left w.len (Nat.succ_pos B)))
      have hvsat : t.toFormula.Sat (w.repeatSucc B) :=
        sat_u_of_char_set w (w.repeatSucc B) hwlen hvlen
          (exists_charAt_repeatSucc_iff w .l B).symm
          (exists_charAt_repeatSucc_iff w .r B).symm t hatom hwsat
      rw [ht] at hvsat
      have hmem : (B + 1) * w.len ∈ {k : ℕ | ∃ v : Word, v.len = k ∧ φ.Sat v} :=
        ⟨w.repeatSucc B, Word.len_repeatSucc w B, hvsat⟩
      have hle := hB hmem
      have hlt : B < (B + 1) * w.len := by
        calc
          B < B + 1 := Nat.lt_succ_self B
          _ = (B + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (B + 1) * w.len := Nat.mul_le_mul_left _ w.one_le_len
      omega
    rw [maxModelLenMSO, Nat.sSup_of_not_bddAbove hnotbdd]
    exact Nat.zero_le 2
  · push Not at hub
    refine csSup_le' ?_
    rintro _ ⟨v, rfl, hvsat⟩
    by_contra hgt
    push Not at hgt
    exact hub v hgt hvsat

end Papers.arxiv_2202_10180
