module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00654.ExponentialConservativity
public import Papers.arxiv_2210_00654.CutElimination

/-!
# Modalised Deduction Theorem, Remark 6.3, and Strong Conservativity

Formalizes under standard Lean axioms the remainder of Section 6 (`Rmod_unit_jour.tex` lines
888–972) of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus with Intersection and
Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023): Lemma 6.2 (the modalised deduction
theorem for $!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$), a formal counterexample and sharp
repair for Remark 6.3 on the weakening-free relevant exponential subsystem, and Theorem 6.1 (strong
conservativity of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ and
$\mathbf{L}^\Lambda_{\backslash,/}\wedge$ over $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$).

## Main declarations

- `lewuzDeriv_to_bangLEwuzDeriv`: forward modalised deduction theorem (Lemma 6.2(1)).
- `ded_backward_prodFree`, `ded_backward_prodConstFree`: backward modalised deduction theorems
  via cut elimination and exponential erasure (Lemma 6.2(2)–(3)).
- `lewuzDeriv_inter_var_example`, `not_relBangLEwuzDeriv_inter_var`: disproof of Remark 6.3's
  claim that $!W$ is unnecessary in Lemma 6.2(1).
- `InterRFreeLEwuzDeriv`, `InterRFreeLEwuzDeriv.to_relBangLEwuzDeriv`,
  `LEDeriv.to_relBangLEwuzDeriv`: sharp repair of Remark 6.3 by omitting $\wedge R$.
- `ledwuzDeriv_iff_lewuzDeriv`, `ledwDeriv_iff_lewuzDeriv`: strong conservativity of
  $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$ and
  $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ over $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$
  (Theorem 6.1).

## Source correspondence

- Section 6 (`Rmod_unit_jour.tex` lines 888–890, 935–959, 969–971): Lemma 6.2 and Theorem 6.1.
- Remark 6.3 (`Rmod_unit_jour.tex` lines 963–965): relevant exponential subsystem without $!W$.

## Formalization Notes

- Remark 6.3 (`Rmod_unit_jour.tex` lines 963–965, `arXiv:2210.00654v1`): asserts that $!W$ was
  never used in Lemma 6.2(1) and may be dropped. This fails for $\wedge R$ (`interR`) on
  $\mathcal{H} = \{\Lambda \to p, \Lambda \to q\}$ ($p \neq q$); omitting $\wedge R$
  (`InterRFreeLEwuzDeriv`, and in particular `LEDeriv`) restores Lemma 6.2(1) into
  `RelBangLEwuzDeriv ∅`.
-/

public section

namespace Papers.arxiv_2210_00654

universe u

/-! ### Private List Splitting and Exponential Block Helpers -/

private theorem exists_append_of_map_eq {α : Type*} {β : Type*} (f : α → β)
    {Φ : List α} {Γ Δ : List β} (h : Γ ++ Δ = Φ.map f) :
    ∃ Φ₁ Φ₂ : List α, Φ = Φ₁ ++ Φ₂ ∧ Γ = Φ₁.map f ∧ Δ = Φ₂.map f := by
  induction Φ generalizing Γ with
  | nil =>
    simp only [List.map_nil, List.append_eq_nil_iff] at h
    exact ⟨[], [], rfl, by simp [h.1], by simp [h.2]⟩
  | cons x Φ' ih =>
    cases Γ with
    | nil => exact ⟨[], x :: Φ', rfl, rfl, by simpa using h⟩
    | cons y Γ' =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
      obtain ⟨Φ₁, Φ₂, rfl, hΓ, hΔ⟩ := ih h.2
      exact ⟨x :: Φ₁, Φ₂, rfl, by simp [h.1, hΓ], hΔ⟩

private theorem exists_append_cons_of_map_eq {α : Type*} {β : Type*} (f : α → β)
    {Φ : List α} {Γ Δ : List β} {a : β} (h : Γ ++ a :: Δ = Φ.map f) :
    ∃ Φ₁ : List α, ∃ x : α, ∃ Φ₂ : List α,
      Φ = Φ₁ ++ x :: Φ₂ ∧ Γ = Φ₁.map f ∧ a = f x ∧ Δ = Φ₂.map f := by
  obtain ⟨Φ₁, Ψ, rfl, hΓ, hΨ⟩ := exists_append_of_map_eq f h
  cases Ψ with
  | nil => simp at hΨ
  | cons x Φ₂ =>
    simp only [List.map_cons, List.cons.injEq] at hΨ
    exact ⟨Φ₁, x, Φ₂, rfl, hΓ, hΨ.1, hΨ.2⟩

private lemma bangP1_block_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hP1 : ∀ {Γ Φ Δ A C}, D (Γ ++ Φ ++ .bang A :: Δ) C → D (Γ ++ .bang A :: Φ ++ Δ) C)
    {Γ Φ Δ : List (BangFormula α)} (S : List (BangFormula α)) {C : BangFormula α}
    (hd : D (Γ ++ Φ ++ S.map .bang ++ Δ) C) : D (Γ ++ S.map .bang ++ Φ ++ Δ) C := by
  induction S generalizing Γ with
  | nil => simpa using hd
  | cons X S ih =>
    have h1 : D ((Γ ++ [.bang X]) ++ Φ ++ S.map .bang ++ Δ) C := by
      simpa [List.append_assoc] using hP1 (Γ := Γ) (Φ := Φ) (Δ := S.map .bang ++ Δ) (A := X)
        (by simpa [List.append_assoc] using hd)
    simpa [List.append_assoc] using ih h1

private lemma bangP2_block_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hP2 : ∀ {Γ Φ Δ A C}, D (Γ ++ .bang A :: Φ ++ Δ) C → D (Γ ++ Φ ++ .bang A :: Δ) C)
    {Γ Φ Δ : List (BangFormula α)} (S : List (BangFormula α)) {C : BangFormula α}
    (hd : D (Γ ++ S.map .bang ++ Φ ++ Δ) C) : D (Γ ++ Φ ++ S.map .bang ++ Δ) C := by
  induction S generalizing Γ Δ with
  | nil => simpa using hd
  | cons X S ih =>
    have h1 : D ((Γ ++ [.bang X]) ++ S.map .bang ++ Φ ++ Δ) C := by
      simpa [List.append_assoc] using hd
    have h2 : D ((Γ ++ [.bang X]) ++ Φ ++ S.map .bang ++ Δ) C := ih h1
    simpa [List.append_assoc] using hP2 (Γ := Γ) (Φ := Φ) (Δ := S.map .bang ++ Δ) (A := X)
      (by simpa [List.append_assoc] using h2)

private lemma bangDeriv_bangW_block {α : Type u} {H : Set (Sequent (BangFormula α))}
    {Γ Δ : List (BangFormula α)} (S : List (BangFormula α)) {C : BangFormula α}
    (hd : BangLEwuzDeriv H (Γ ++ Δ) C) : BangLEwuzDeriv H (Γ ++ S.map .bang ++ Δ) C := by
  induction S generalizing Γ with
  | nil => simpa using hd
  | cons X S ih =>
    simpa [List.append_assoc] using BangLEwuzDeriv.bangW (Γ := Γ) (Δ := S.map .bang ++ Δ)
      (A := X) (by simpa [List.append_assoc] using ih hd)

private lemma bangPrefix_cut_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hCut : ∀ {Γ Φ Δ A C}, D Φ A → D (Γ ++ A :: Δ) C → D (Γ ++ Φ ++ Δ) C)
    (hP1 : ∀ {Γ Φ Δ A C}, D (Γ ++ Φ ++ .bang A :: Δ) C → D (Γ ++ .bang A :: Φ ++ Δ) C)
    {L₁ L₂ Γ Φ Δ : List (Formula α)} {A C : Formula α}
    (d₁ : D (L₁.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula) A.toBangFormula)
    (d₂ : D (L₂.map (.bang ∘ Formula.toBangFormula) ++ (Γ ++ A :: Δ).map Formula.toBangFormula)
      C.toBangFormula) :
    D ((L₂ ++ L₁).map (.bang ∘ Formula.toBangFormula) ++ (Γ ++ Φ ++ Δ).map Formula.toBangFormula)
      C.toBangFormula := by
  have hc := hCut (Γ := L₂.map (.bang ∘ Formula.toBangFormula) ++ Γ.map Formula.toBangFormula)
    (Δ := Δ.map Formula.toBangFormula) d₁ (by simpa [List.map_append, List.append_assoc] using d₂)
  simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
    bangP1_block_gen D hP1 (L₁.map Formula.toBangFormula)
      (by simpa [List.map_map, Function.comp_def, List.append_assoc] using hc)

private lemma bangPrefix_ldivL_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hLdivL : ∀ {Γ Φ Δ A B C}, D Φ A → D (Γ ++ B :: Δ) C → D (Γ ++ Φ ++ .ldiv A B :: Δ) C)
    (hP1 : ∀ {Γ Φ Δ A C}, D (Γ ++ Φ ++ .bang A :: Δ) C → D (Γ ++ .bang A :: Φ ++ Δ) C)
    {L₁ L₂ Γ Φ Δ : List (Formula α)} {A B C : Formula α}
    (d₁ : D (L₁.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula) A.toBangFormula)
    (d₂ : D (L₂.map (.bang ∘ Formula.toBangFormula) ++ (Γ ++ B :: Δ).map Formula.toBangFormula)
      C.toBangFormula) :
    D ((L₂ ++ L₁).map (.bang ∘ Formula.toBangFormula) ++
        (Γ ++ Φ ++ Formula.ldiv A B :: Δ).map Formula.toBangFormula) C.toBangFormula := by
  have hl := hLdivL (Γ := L₂.map (.bang ∘ Formula.toBangFormula) ++ Γ.map Formula.toBangFormula)
    (Δ := Δ.map Formula.toBangFormula) d₁ (by simpa [List.map_append, List.append_assoc] using d₂)
  simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
    bangP1_block_gen D hP1 (L₁.map Formula.toBangFormula) (by
      simpa [List.map_map, Function.comp_def, List.append_assoc, Formula.toBangFormula_ldiv]
        using hl)

private lemma bangPrefix_ldivR_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hLdivR : ∀ {Φ A B}, D (A :: Φ) B → D Φ (.ldiv A B))
    (hP2 : ∀ {Γ Φ Δ A C}, D (Γ ++ .bang A :: Φ ++ Δ) C → D (Γ ++ Φ ++ .bang A :: Δ) C)
    {L Φ : List (Formula α)} {A B : Formula α}
    (d : D (L.map (.bang ∘ Formula.toBangFormula) ++ (A :: Φ).map Formula.toBangFormula)
      B.toBangFormula) :
    D (L.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula)
      (Formula.ldiv A B).toBangFormula := by
  have dp := bangP2_block_gen D hP2 (L.map Formula.toBangFormula) (Γ := [])
    (Φ := [A.toBangFormula]) (Δ := Φ.map Formula.toBangFormula)
    (by simpa [List.map_map, Function.comp_def, List.append_assoc] using d)
  rw [Formula.toBangFormula_ldiv]
  exact hLdivR (by simpa [List.map_map, Function.comp_def, List.append_assoc] using dp)

private lemma bangPrefix_rdivL_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hRdivL : ∀ {Γ Φ Δ A B C}, D Φ A → D (Γ ++ B :: Δ) C → D (Γ ++ .rdiv B A :: Φ ++ Δ) C)
    (hP1 : ∀ {Γ Φ Δ A C}, D (Γ ++ Φ ++ .bang A :: Δ) C → D (Γ ++ .bang A :: Φ ++ Δ) C)
    {L₁ L₂ Γ Φ Δ : List (Formula α)} {A B C : Formula α}
    (d₁ : D (L₁.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula) A.toBangFormula)
    (d₂ : D (L₂.map (.bang ∘ Formula.toBangFormula) ++ (Γ ++ B :: Δ).map Formula.toBangFormula)
      C.toBangFormula) :
    D ((L₂ ++ L₁).map (.bang ∘ Formula.toBangFormula) ++
        (Γ ++ Formula.rdiv B A :: Φ ++ Δ).map Formula.toBangFormula) C.toBangFormula := by
  have hr := hRdivL (Γ := L₂.map (.bang ∘ Formula.toBangFormula) ++ Γ.map Formula.toBangFormula)
    (Δ := Δ.map Formula.toBangFormula) d₁ (by simpa [List.map_append, List.append_assoc] using d₂)
  simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
    bangP1_block_gen D hP1 (L₁.map Formula.toBangFormula)
      (Γ := (L₂.map Formula.toBangFormula).map .bang)
      (Φ := Γ.map Formula.toBangFormula ++ [(Formula.rdiv B A).toBangFormula])
      (Δ := Φ.map Formula.toBangFormula ++ Δ.map Formula.toBangFormula)
      (by simpa [List.map_map, Function.comp_def, List.append_assoc, Formula.toBangFormula_rdiv]
        using hr)

private lemma bangPrefix_mulR_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hMulR : ∀ {Φ Δ A B}, D Φ A → D Δ B → D (Φ ++ Δ) (.mul A B))
    (hP1 : ∀ {Γ Φ Δ A C}, D (Γ ++ Φ ++ .bang A :: Δ) C → D (Γ ++ .bang A :: Φ ++ Δ) C)
    {L₁ L₂ Φ Δ : List (Formula α)} {A B : Formula α}
    (d₁ : D (L₁.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula) A.toBangFormula)
    (d₂ : D (L₂.map (.bang ∘ Formula.toBangFormula) ++ Δ.map Formula.toBangFormula)
      B.toBangFormula) :
    D ((L₁ ++ L₂).map (.bang ∘ Formula.toBangFormula) ++ (Φ ++ Δ).map Formula.toBangFormula)
      (Formula.mul A B).toBangFormula := by
  rw [Formula.toBangFormula_mul]
  have hm := hMulR d₁ d₂
  simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
    bangP1_block_gen D hP1 (L₂.map Formula.toBangFormula)
      (Γ := (L₁.map Formula.toBangFormula).map .bang) (Φ := Φ.map Formula.toBangFormula)
      (Δ := Δ.map Formula.toBangFormula)
      (by simpa [List.map_map, Function.comp_def, List.append_assoc] using hm)

private lemma bangPrefix_leftRule_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (sub : List (Formula α)) {L Γ Δ : List (Formula α)} {main C : Formula α}
    (d : D (L.map (.bang ∘ Formula.toBangFormula) ++ (Γ ++ (sub ++ Δ)).map Formula.toBangFormula)
      C.toBangFormula)
    (hRule : ∀ {Γ' Δ' : List (BangFormula α)},
      D (Γ' ++ (sub.map Formula.toBangFormula ++ Δ')) C.toBangFormula →
      D (Γ' ++ main.toBangFormula :: Δ') C.toBangFormula) :
    D (L.map (.bang ∘ Formula.toBangFormula) ++ (Γ ++ main :: Δ).map Formula.toBangFormula)
      C.toBangFormula := by
  simp only [List.map_append, List.map_cons]; rw [← List.append_assoc]
  exact hRule (by simpa [List.map_append, List.append_assoc] using d)

private lemma bangPrefix_rdivR_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hRdivR : ∀ {Φ A B}, D (Φ ++ [A]) B → D Φ (.rdiv B A))
    {L Φ : List (Formula α)} {A B : Formula α}
    (d : D (L.map (.bang ∘ Formula.toBangFormula) ++ (Φ ++ [A]).map Formula.toBangFormula)
      B.toBangFormula) :
    D (L.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula)
      (Formula.rdiv B A).toBangFormula := by
  rw [Formula.toBangFormula_rdiv]
  exact hRdivR (by simpa [List.map_append, List.append_assoc] using d)

private lemma bangPrefix_zeroL_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hZeroL : ∀ {Γ Δ C}, D (Γ ++ .zero :: Δ) C) {Γ Δ : List (Formula α)} {C : Formula α} :
    D (([] : List (Formula α)).map (.bang ∘ Formula.toBangFormula) ++
      (Γ ++ .zero :: Δ).map Formula.toBangFormula) C.toBangFormula := by
  simpa [List.map_append, Formula.toBangFormula_zero] using
    hZeroL (Γ := Γ.map Formula.toBangFormula) (Δ := Δ.map Formula.toBangFormula)
      (C := C.toBangFormula)

private lemma bangPrefix_hyp_gen {α : Type u} (D : List (BangFormula α) → BangFormula α → Prop)
    (hAx : ∀ A, D [A] A) (hBangL : ∀ {Γ Δ A C}, D (Γ ++ A :: Δ) C → D (Γ ++ .bang A :: Δ) C)
    {H' : Set (Sequent (Formula α))} (hH' : ∀ s ∈ H', s.antecedent = [])
    {s : Sequent (Formula α)} (hs : s ∈ H') :
    ∃ L : List (Formula α), (∀ A ∈ L, ⟨[], A⟩ ∈ H') ∧
      D (L.map (.bang ∘ Formula.toBangFormula) ++ s.antecedent.map Formula.toBangFormula)
        s.succedent.toBangFormula := by
  have hAnt : s.antecedent = [] := hH' s hs
  have hSeq : (⟨[], s.succedent⟩ : Sequent (Formula α)) ∈ H' := by
    cases s; simp only at hAnt; subst hAnt; exact hs
  refine ⟨[s.succedent], fun A hA => by simp only [List.mem_singleton] at hA; subst hA; exact hSeq,
    by simpa [hAnt] using hBangL (Γ := []) (Δ := []) (hAx s.succedent.toBangFormula)⟩

private lemma mem_append_left_or_right {α : Type*} {L₁ L₂ : List α} {P : α → Prop}
    (h₁ : ∀ x ∈ L₁, P x) (h₂ : ∀ x ∈ L₂, P x) : ∀ x ∈ L₁ ++ L₂, P x := fun x hx =>
  (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

/-! ### Lemma 6.2: Modalised Deduction Theorem -/

private lemma emptyAnt_lewuzDeriv_to_bangLEwuzDeriv {α : Type u}
    {H' : Set (Sequent (Formula α))} (hH' : ∀ s ∈ H', s.antecedent = [])
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H' Φ B) :
    ∃ L : List (Formula α), (∀ A ∈ L, ⟨[], A⟩ ∈ H') ∧
      BangLEwuzDeriv ∅ (L.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula)
        B.toBangFormula := by
  induction hd with
  | @hyp s hs => exact bangPrefix_hyp_gen (BangLEwuzDeriv ∅) .axId .bangL hH' hs
  | axId A => exact ⟨[], by simp, .axId A.toBangFormula⟩
  | cut _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₂ ++ L₁, mem_append_left_or_right h₂ h₁,
      bangPrefix_cut_gen _ .cut .bangP1 d₁ d₂⟩
  | ldivL _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₂ ++ L₁, mem_append_left_or_right h₂ h₁,
      bangPrefix_ldivL_gen _ .ldivL .bangP1 d₁ d₂⟩
  | ldivR _ ih =>
    obtain ⟨L, hL, d⟩ := ih; exact ⟨L, hL, bangPrefix_ldivR_gen _ .ldivR .bangP2 d⟩
  | @mulL _ _ A B _ _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    exact ⟨L, hL, bangPrefix_leftRule_gen (BangLEwuzDeriv ∅) [A, B] d fun h => by
      rw [Formula.toBangFormula_mul]; exact .mulL (by simpa [List.map_cons] using h)⟩
  | rdivL _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₂ ++ L₁, mem_append_left_or_right h₂ h₁,
      bangPrefix_rdivL_gen _ .rdivL .bangP1 d₁ d₂⟩
  | rdivR _ ih =>
    obtain ⟨L, hL, d⟩ := ih; exact ⟨L, hL, bangPrefix_rdivR_gen _ .rdivR d⟩
  | mulR _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₁ ++ L₂, mem_append_left_or_right h₁ h₂,
      bangPrefix_mulR_gen _ .mulR .bangP1 d₁ d₂⟩
  | @interL1 _ _ A _ _ _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    exact ⟨L, hL, bangPrefix_leftRule_gen (BangLEwuzDeriv ∅) [A] d fun h => by
      rw [Formula.toBangFormula_inter]; exact .interL1 (by simpa using h)⟩
  | @interL2 _ _ _ B _ _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    exact ⟨L, hL, bangPrefix_leftRule_gen (BangLEwuzDeriv ∅) [B] d fun h => by
      rw [Formula.toBangFormula_inter]; exact .interL2 (by simpa using h)⟩
  | @interR Φ A B _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    refine ⟨L₁ ++ L₂, mem_append_left_or_right h₁ h₂, ?_⟩
    rw [Formula.toBangFormula_inter]; refine .interR ?_ ?_
    · simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
        bangDeriv_bangW_block (Γ := L₁.map (.bang ∘ Formula.toBangFormula))
          (Δ := Φ.map Formula.toBangFormula) (L₂.map Formula.toBangFormula) d₁
    · simpa [List.map_append, List.map_map, Function.comp_def, List.append_assoc] using
        bangDeriv_bangW_block (Γ := []) (Δ := L₂.map (.bang ∘ Formula.toBangFormula) ++
          Φ.map Formula.toBangFormula) (L₁.map Formula.toBangFormula) (by simpa using d₂)
  | zeroL => exact ⟨[], by simp, bangPrefix_zeroL_gen _ .zeroL⟩
  | oneL _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    exact ⟨L, hL, bangPrefix_leftRule_gen (BangLEwuzDeriv ∅) [] d fun h => by
      rw [Formula.toBangFormula_one]; exact .oneL (by simpa using h)⟩
  | oneR => exact ⟨[], by simp, by rw [Formula.toBangFormula_one]; exact .oneR⟩

/-- Forward modalised deduction theorem (`Rmod_unit_jour.tex` Lemma 6.2(1)): every derivation
from hypotheses $\mathcal{H}$ in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ internalises a
finite list of curried hypotheses from $\mathcal{H}$ using $!$ into pure derivability in
$!\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$. -/
theorem lewuzDeriv_to_bangLEwuzDeriv {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : LEwuzDeriv H Φ B) :
    ∃ L : List (Formula α), (∀ A ∈ L, ⟨[], A⟩ ∈ Sequent.toEmptyAntecedent '' H) ∧
      BangLEwuzDeriv ∅ (L.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula)
        B.toBangFormula := by
  have hd' : LEwuzDeriv (Sequent.toEmptyAntecedent '' H) Φ B :=
    (LEwuzDeriv.toEmptyAntecedent_hyp_iff H Φ B).mpr hd
  refine emptyAnt_lewuzDeriv_to_bangLEwuzDeriv ?_ hd'
  rintro _ ⟨s, _, rfl⟩
  rfl

private def sumBangInterp {α F : Type u} (toBang : F → BangFormula α) : F ⊕ F → BangFormula α
  | .inl X => toBang X | .inr A => .bang (toBang A)

private def sumErase {F : Type u} : List (F ⊕ F) → List F :=
  List.filterMap fun | .inl X => some X | .inr _ => none

private lemma sumErase_cons_inl {F : Type u} (X : F) (M : List (F ⊕ F)) :
    sumErase (.inl X :: M) = X :: sumErase M := rfl
private lemma sumErase_cons_inr {F : Type u} (A : F) (M : List (F ⊕ F)) :
    sumErase (.inr A :: M) = sumErase M := rfl
private lemma sumErase_append {F : Type u} (M₁ M₂ : List (F ⊕ F)) :
    sumErase (M₁ ++ M₂) = sumErase M₁ ++ sumErase M₂ := List.filterMap_append

private lemma sumErase_map_inl {F : Type u} (Φ : List F) : sumErase (Φ.map Sum.inl) = Φ := by
  induction Φ with | nil => rfl | cons X Φ ih => rw [List.map_cons, sumErase_cons_inl, ih]

private lemma sumErase_map_inr {F : Type u} (L : List F) : sumErase (L.map Sum.inr) = [] := by
  induction L with | nil => rfl | cons A L ih => rw [List.map_cons, sumErase_cons_inr, ih]

private lemma mem_inr_append_inl {F : Type u} {L Φ : List F} {A : F}
    (h : Sum.inr A ∈ L.map Sum.inr ++ Φ.map Sum.inl) : A ∈ L := by
  rcases List.mem_append.mp h with h1 | h2
  · obtain ⟨B, hB, hEq⟩ := List.mem_map.mp h1; cases hEq; exact hB
  · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2; cases hEq

private lemma lift_bang_fragment {α F : Type u}
    (Deriv : Set (Sequent F) → List F → F → Prop)
    (toBang : F → BangFormula α) (toBang_inj : Function.Injective toBang)
    (toBang_ne_bang : ∀ X Y, toBang X ≠ .bang Y)
    (hHyp : ∀ {H : Set (Sequent F)} {s : Sequent F}, s ∈ H → Deriv H s.antecedent s.succedent)
    (hAx : ∀ {H : Set (Sequent F)} (X : F), Deriv H [X] X)
    (hCut : ∀ {H : Set (Sequent F)} {Γ Φ Δ : List F} {A C : F},
      Deriv H Φ A → Deriv H (Γ ++ A :: Δ) C → Deriv H (Γ ++ Φ ++ Δ) C)
    (hLdivL : ∀ {H : Set (Sequent F)} {Γ Φ Δ : List F} {P : F} {X Y : BangFormula α} {C : F},
      X.ldiv Y = toBang P → (∀ P₁, X = toBang P₁ → Deriv H Φ P₁) →
      (∀ P₂, Y = toBang P₂ → Deriv H (Γ ++ P₂ :: Δ) C) → Deriv H (Γ ++ Φ ++ P :: Δ) C)
    (hLdivR : ∀ {H : Set (Sequent F)} {Φ : List F} {B : F} {X Y : BangFormula α},
      X.ldiv Y = toBang B → (∀ B₁ B₂, X = toBang B₁ → Y = toBang B₂ → Deriv H (B₁ :: Φ) B₂) →
      Deriv H Φ B)
    (hMulL : ∀ {P : F} {X Y : BangFormula α}, X.mul Y = toBang P → False)
    (hRdivL : ∀ {H : Set (Sequent F)} {Γ Φ Δ : List F} {P : F} {X Y : BangFormula α} {C : F},
      Y.rdiv X = toBang P → (∀ P₁, X = toBang P₁ → Deriv H Φ P₁) →
      (∀ P₂, Y = toBang P₂ → Deriv H (Γ ++ P₂ :: Δ) C) → Deriv H (Γ ++ P :: Φ ++ Δ) C)
    (hRdivR : ∀ {H : Set (Sequent F)} {Φ : List F} {B : F} {X Y : BangFormula α},
      Y.rdiv X = toBang B → (∀ B₁ B₂, X = toBang B₁ → Y = toBang B₂ → Deriv H (Φ ++ [B₁]) B₂) →
      Deriv H Φ B)
    (hMulR : ∀ {B : F} {X Y : BangFormula α}, X.mul Y = toBang B → False)
    (hInterL1 : ∀ {H : Set (Sequent F)} {Γ Δ : List F} {P : F} {X Y : BangFormula α} {C : F},
      X.inter Y = toBang P → (∀ P₁, X = toBang P₁ → Deriv H (Γ ++ P₁ :: Δ) C) →
      Deriv H (Γ ++ P :: Δ) C)
    (hInterL2 : ∀ {H : Set (Sequent F)} {Γ Δ : List F} {P : F} {X Y : BangFormula α} {C : F},
      X.inter Y = toBang P → (∀ P₂, Y = toBang P₂ → Deriv H (Γ ++ P₂ :: Δ) C) →
      Deriv H (Γ ++ P :: Δ) C)
    (hInterR : ∀ {H : Set (Sequent F)} {Φ : List F} {B : F} {X Y : BangFormula α},
      X.inter Y = toBang B → (∀ B₁, X = toBang B₁ → Deriv H Φ B₁) →
      (∀ B₂, Y = toBang B₂ → Deriv H Φ B₂) → Deriv H Φ B)
    (hZeroL : ∀ {H : Set (Sequent F)} {Γ Δ : List F} {P C : F},
      BangFormula.zero = toBang P → Deriv H (Γ ++ P :: Δ) C)
    (hOneL : ∀ {H : Set (Sequent F)} {Γ Δ : List F} {P C : F},
      BangFormula.one = toBang P → Deriv H (Γ ++ Δ) C → Deriv H (Γ ++ P :: Δ) C)
    (hOneR : ∀ {H : Set (Sequent F)} {B : F}, BangFormula.one = toBang B → Deriv H [] B)
    {Ψ : List (BangFormula α)} {E : BangFormula α} (hd : BangLEwuzCutFree Ψ E) {L : List F} :
    ∀ {M : List (F ⊕ F)} {B : F},
      Ψ = M.map (sumBangInterp toBang) → E = toBang B → (∀ A, Sum.inr A ∈ M → A ∈ L) →
      Deriv { s | ∃ A ∈ L, s = ⟨[], A⟩ } (sumErase M) B := by
  induction hd with
  | axId _ =>
    intro M B hΨ hE _
    cases M with
    | nil => cases hΨ
    | cons m M' =>
      cases M' with
      | cons _ _ => cases hΨ
      | nil =>
        cases m with
        | inl Y =>
          cases hΨ
          obtain rfl := toBang_inj hE
          simpa [sumErase] using hAx Y
        | inr A =>
          cases hΨ
          exact False.elim (toBang_ne_bang B (toBang A) hE.symm)
  | ldivL _ _ iha ihb =>
    intro M B hΨ hE hL
    obtain ⟨M₁₂, m, M₃, rfl, h₁₂, hm, h₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := exists_append_of_map_eq _ h₁₂
    cases m with
    | inr _ => cases hm
    | inl P =>
      simp only [sumBangInterp] at hm
      simpa only [sumErase_append, sumErase_cons_inl, List.append_assoc] using
        hLdivL hm (fun P₁ hP₁ => iha h₂ hP₁ fun A hA => hL A (by simp [hA]))
          (fun P₂ hP₂ => by
            have ih' := ihb (M := M₁ ++ .inl P₂ :: M₃) (by simp [h₁, hP₂, h₃, sumBangInterp]) hE
              fun A hA => hL A (by
                simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hA ⊢; tauto)
            rwa [sumErase_append, sumErase_cons_inl] at ih')
  | ldivR _ ih =>
    intro M B hΨ hE hL
    refine hLdivR hE fun B₁ B₂ h₁ h₂ => ?_
    have ih' := ih (M := .inl B₁ :: M) (by simp [hΨ, h₁, sumBangInterp]) h₂
      fun A hA => hL A (by simp only [List.mem_cons, reduceCtorEq, false_or] at hA; exact hA)
    rwa [sumErase_cons_inl] at ih'
  | mulL _ =>
    intro M _ hΨ _ _
    obtain ⟨_, m, _, rfl, _, hm, _⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with | inr _ => cases hm | inl P => exact False.elim (hMulL hm)
  | rdivL _ _ iha ihb =>
    intro M B hΨ hE hL
    rw [List.append_assoc] at hΨ
    obtain ⟨M₁, m, M₂₃, rfl, h₁, hm, h₂₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨M₂, M₃, rfl, h₂, h₃⟩ := exists_append_of_map_eq _ h₂₃
    cases m with
    | inr _ => cases hm
    | inl P =>
      simp only [sumBangInterp] at hm
      simpa only [sumErase_append, sumErase_cons_inl, List.cons_append, List.append_assoc] using
        hRdivL hm (fun P₁ hP₁ => iha h₂ hP₁ fun A hA => hL A (by simp [hA]))
          (fun P₂ hP₂ => by
            have ih' := ihb (M := M₁ ++ .inl P₂ :: M₃) (by simp [h₁, hP₂, h₃, sumBangInterp]) hE
              fun A hA => hL A (by
                simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hA ⊢; tauto)
            rwa [sumErase_append, sumErase_cons_inl] at ih')
  | rdivR _ ih =>
    intro M B hΨ hE hL
    refine hRdivR hE fun B₁ B₂ h₁ h₂ => ?_
    have ih' := ih (M := M ++ [.inl B₁]) (by simp [hΨ, h₁, sumBangInterp]) h₂
      fun A hA => hL A (by
        simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hA; exact hA)
    rwa [sumErase_append, sumErase_cons_inl] at ih'
  | mulR _ _ => intro _ _ _ hE _; exact False.elim (hMulR hE)
  | interL1 _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁, m, M₂, rfl, h₁, hm, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inr _ => cases hm
    | inl P =>
      simp only [sumBangInterp] at hm; rw [sumErase_append, sumErase_cons_inl]
      refine hInterL1 hm fun P₁ hP₁ => ?_
      have ih' := ih (M := M₁ ++ .inl P₁ :: M₂) (by simp [h₁, hP₁, h₂, sumBangInterp]) hE
        fun A hA => hL A (by
          simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hA ⊢; tauto)
      rwa [sumErase_append, sumErase_cons_inl] at ih'
  | interL2 _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁, m, M₂, rfl, h₁, hm, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inr _ => cases hm
    | inl P =>
      simp only [sumBangInterp] at hm; rw [sumErase_append, sumErase_cons_inl]
      refine hInterL2 hm fun P₂ hP₂ => ?_
      have ih' := ih (M := M₁ ++ .inl P₂ :: M₂) (by simp [h₁, hP₂, h₂, sumBangInterp]) hE
        fun A hA => hL A (by
          simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hA ⊢; tauto)
      rwa [sumErase_append, sumErase_cons_inl] at ih'
  | interR _ _ iha ihb =>
    intro M B hΨ hE hL
    exact hInterR hE (fun B₁ h₁ => iha hΨ h₁ hL) (fun B₂ h₂ => ihb hΨ h₂ hL)
  | zeroL =>
    intro M _ hΨ _ _
    obtain ⟨M₁, m, M₂, rfl, _, hm, _⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inr _ => cases hm
    | inl P =>
      simp only [sumBangInterp] at hm; rw [sumErase_append, sumErase_cons_inl]; exact hZeroL hm
  | oneL _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁, m, M₂, rfl, h₁, hm, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inr _ => cases hm
    | inl P =>
      simp only [sumBangInterp] at hm
      have ih' := ih (M := M₁ ++ M₂) (by simp [h₁, h₂]) hE
        fun A hA => hL A (by simp only [List.mem_append] at hA ⊢; tauto)
      rw [sumErase_append] at ih'; rw [sumErase_append, sumErase_cons_inl]; exact hOneL hm ih'
  | oneR =>
    intro M B hΨ hE _
    cases M with
    | nil => exact hOneR hE
    | cons _ _ => cases hΨ
  | bangL _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁, m, M₂, rfl, h₁, hm, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inl P => exact False.elim (toBang_ne_bang P _ hm.symm)
    | inr X =>
      simp only [sumBangInterp, BangFormula.bang.injEq] at hm
      have hCutPrem := ih (M := M₁ ++ .inl X :: M₂) (by simp [h₁, hm, h₂, sumBangInterp]) hE
        fun A hA => hL A (by
          simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hA ⊢; tauto)
      rw [sumErase_append, sumErase_cons_inl] at hCutPrem
      let H_L : Set (Sequent F) := { s | ∃ A ∈ L, s = ⟨[], A⟩ }
      have hHypPrem : Deriv H_L [] X := hHyp (s := ⟨[], X⟩) ⟨X, hL X (by simp), rfl⟩
      simpa only [sumErase_append, sumErase_cons_inr, List.append_nil] using hCut hHypPrem hCutPrem
  | bangR _ => intro _ B _ hE _; exact False.elim (toBang_ne_bang B _ hE.symm)
  | bangW _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁, m, M₂, rfl, h₁, hm, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inl P => exact False.elim (toBang_ne_bang P _ hm.symm)
    | inr _ =>
      simpa only [sumErase_append, sumErase_cons_inr] using
        ih (M := M₁ ++ M₂) (by simp [h₁, h₂]) hE
          fun A hA => hL A (by simp only [List.mem_append, List.mem_cons] at hA ⊢; tauto)
  | bangP1 _ ih =>
    intro M B hΨ hE hL
    simp only [List.append_assoc, List.cons_append] at hΨ
    obtain ⟨M₁, m, M₂₃, rfl, h₁, hm, h₂₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨M₂, M₃, rfl, h₂, h₃⟩ := exists_append_of_map_eq _ h₂₃
    cases m with
    | inl P => exact False.elim (toBang_ne_bang P _ hm.symm)
    | inr X =>
      simp only [sumBangInterp, BangFormula.bang.injEq] at hm
      simpa only [sumErase_append, sumErase_cons_inr, List.append_assoc] using
        ih (M := M₁ ++ M₂ ++ .inr X :: M₃)
          (by simp [h₁, h₂, hm, h₃, sumBangInterp, List.append_assoc]) hE
          fun A hA => hL A (by simp only [List.mem_append, List.mem_cons] at hA ⊢; tauto)
  | bangP2 _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁₂, m, M₃, rfl, h₁₂, hm, h₃⟩ := exists_append_cons_of_map_eq _ hΨ
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := exists_append_of_map_eq _ h₁₂
    cases m with
    | inl P => exact False.elim (toBang_ne_bang P _ hm.symm)
    | inr X =>
      simp only [sumBangInterp, BangFormula.bang.injEq] at hm
      simpa only [sumErase_append, sumErase_cons_inr, List.append_assoc] using
        ih (M := M₁ ++ .inr X :: M₂ ++ M₃)
          (by simp [h₁, hm, h₂, h₃, sumBangInterp, List.append_assoc]) hE
          fun A hA => hL A (by simp only [List.mem_append, List.mem_cons] at hA ⊢; tauto)
  | bangC _ ih =>
    intro M B hΨ hE hL
    obtain ⟨M₁, m, M₂, rfl, h₁, hm, h₂⟩ := exists_append_cons_of_map_eq _ hΨ
    cases m with
    | inl P => exact False.elim (toBang_ne_bang P _ hm.symm)
    | inr X =>
      simp only [sumBangInterp, BangFormula.bang.injEq] at hm
      have hX : X ∈ L := hL X (by simp)
      simpa only [sumErase_append, sumErase_cons_inr] using
        ih (M := M₁ ++ .inr X :: .inr X :: M₂) (by simp [h₁, hm, h₂, sumBangInterp]) hE
          fun A hA => hL A (by simp only [List.mem_append, List.mem_cons] at hA ⊢; tauto)

/-- Backward modalised deduction theorem for $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}
\mathbf{1}$ (`Rmod_unit_jour.tex` Lemma 6.2(2)). -/
theorem ded_backward_prodFree {α : Type u} {L Φ : List (ProdFreeFormula α)}
    {B : ProdFreeFormula α}
    (hd : BangLEwuzDeriv ∅
      (L.map (.bang ∘ ProdFreeFormula.toBangFormula) ++ Φ.map ProdFreeFormula.toBangFormula)
      B.toBangFormula) :
    LEDwuzDeriv { s | ∃ A ∈ L, s = ⟨[], A⟩ } Φ B := by
  have hne : ∀ (X : ProdFreeFormula α) (Y : BangFormula α), X.toBangFormula ≠ .bang Y :=
    fun X Y => by cases X <;> simp
  have hcf : BangLEwuzCutFree
      ((L.map Sum.inr ++ Φ.map Sum.inl).map (sumBangInterp ProdFreeFormula.toBangFormula))
      B.toBangFormula := by
    simpa [List.map_append, List.map_map, Function.comp_def, sumBangInterp] using hd.toCutFree
  have hRes := lift_bang_fragment LEDwuzDeriv ProdFreeFormula.toBangFormula
    ProdFreeFormula.toBangFormula_injective hne
    (fun hs => .hyp hs) .axId .cut ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcf (L := L)
    rfl rfl (fun _ hA => mem_inr_append_inl hA)
  · simpa [sumErase_append, sumErase_map_inr, sumErase_map_inl] using hRes
  · intro _ _ _ _ P _ _ _ hP h₁ h₂
    rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .ldivL (h₁ _ rfl) (h₂ _ rfl)
  · intro _ _ B _ _ hF h
    rw [ProdFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .ldivR (h _ _ rfl rfl)
  · intro P _ _ hP; rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
  · intro _ _ _ _ P _ _ _ hP h₁ h₂
    rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .rdivL (h₁ _ rfl) (h₂ _ rfl)
  · intro _ _ B _ _ hF h
    rw [ProdFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .rdivR (h _ _ rfl rfl)
  · intro B _ _ hF; rw [ProdFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
  · intro _ _ _ P _ _ _ hP h
    rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .interL1 (h _ rfl)
  · intro _ _ _ P _ _ _ hP h
    rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .interL2 (h _ rfl)
  · intro _ _ B _ _ hF h₁ h₂
    rw [ProdFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .interR (h₁ _ rfl) (h₂ _ rfl)
  · intro _ _ _ P _ hP; rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .zeroL
  · intro _ _ _ P _ hP h; rw [ProdFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .oneL h
  · intro _ B hF; rw [ProdFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .oneR

/-- Backward modalised deduction theorem for $\mathbf{L}^\Lambda_{\backslash,/}\wedge$
(`Rmod_unit_jour.tex` Lemma 6.2(3)). -/
theorem ded_backward_prodConstFree {α : Type u} {L Φ : List (ProdConstFreeFormula α)}
    {B : ProdConstFreeFormula α}
    (hd : BangLEwuzDeriv ∅
      (L.map (.bang ∘ ProdConstFreeFormula.toBangFormula) ++
        Φ.map ProdConstFreeFormula.toBangFormula)
      B.toBangFormula) :
    LEDwDeriv { s | ∃ A ∈ L, s = ⟨[], A⟩ } Φ B := by
  have hne : ∀ (X : ProdConstFreeFormula α) (Y : BangFormula α), X.toBangFormula ≠ .bang Y :=
    fun X Y => by cases X <;> simp
  have hcf : BangLEwuzCutFree
      ((L.map Sum.inr ++ Φ.map Sum.inl).map (sumBangInterp ProdConstFreeFormula.toBangFormula))
      B.toBangFormula := by
    simpa [List.map_append, List.map_map, Function.comp_def, sumBangInterp] using hd.toCutFree
  have hRes := lift_bang_fragment LEDwDeriv ProdConstFreeFormula.toBangFormula
    ProdConstFreeFormula.toBangFormula_injective hne
    (fun hs => .hyp hs) .axId .cut ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcf (L := L)
    rfl rfl (fun _ hA => mem_inr_append_inl hA)
  · simpa [sumErase_append, sumErase_map_inr, sumErase_map_inl] using hRes
  · intro _ _ _ _ P _ _ _ hP h₁ h₂
    rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .ldivL (h₁ _ rfl) (h₂ _ rfl)
  · intro _ _ B _ _ hF h
    rw [ProdConstFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .ldivR (h _ _ rfl rfl)
  · intro P _ _ hP; rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
  · intro _ _ _ _ P _ _ _ hP h₁ h₂
    rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .rdivL (h₁ _ rfl) (h₂ _ rfl)
  · intro _ _ B _ _ hF h
    rw [ProdConstFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .rdivR (h _ _ rfl rfl)
  · intro B _ _ hF; rw [ProdConstFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
  · intro _ _ _ P _ _ _ hP h
    rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .interL1 (h _ rfl)
  · intro _ _ _ P _ _ _ hP h
    rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
    exact .interL2 (h _ rfl)
  · intro _ _ B _ _ hF h₁ h₂
    rw [ProdConstFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF
    exact .interR (h₁ _ rfl) (h₂ _ rfl)
  · intro _ _ _ P _ hP; rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
  · intro _ _ _ P _ hP _; rw [ProdConstFreeFormula.toBangFormula_def] at hP; cases P <;> cases hP
  · intro _ B hF; rw [ProdConstFreeFormula.toBangFormula_def] at hF; cases B <;> cases hF

/-! ### Remark 6.3: Erratum 4 Disproof and Sharp Repair -/

/-- Pointwise join product on `Set (Bool × Bool)` induced by `(||)`. -/
def qMul (X Y : Set (Bool × Bool)) : Set (Bool × Bool) :=
  { z | ∃ x ∈ X, ∃ y ∈ Y, z = (x.1 || y.1, x.2 || y.2) }
/-- Definitional unfolding lemma for `qMul`. -/
theorem qMul_def (X Y : Set (Bool × Bool)) :
    qMul X Y = { z | ∃ x ∈ X, ∃ y ∈ Y, z = (x.1 || y.1, x.2 || y.2) } := by rfl
/-- Membership characterization for `qMul`. -/
@[simp] theorem mem_qMul_iff {X Y : Set (Bool × Bool)} {z : Bool × Bool} :
    z ∈ qMul X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, z = (x.1 || y.1, x.2 || y.2) := by rw [qMul_def]; rfl

/-- Multiplicative unit `{(false, false)}` in `Set (Bool × Bool)`. -/
def qOne : Set (Bool × Bool) := {(false, false)}
/-- Definitional unfolding lemma for `qOne`. -/
theorem qOne_def : qOne = {(false, false)} := by rfl
/-- Membership characterization for `qOne`. -/
@[simp] theorem mem_qOne_iff {z : Bool × Bool} : z ∈ qOne ↔ z = (false, false) := by
  rw [qOne_def]; rfl

/-- Left residual in the finite quantale `Set (Bool × Bool)`. -/
def qLdiv (X Y : Set (Bool × Bool)) : Set (Bool × Bool) :=
  { z | ∀ x ∈ X, (x.1 || z.1, x.2 || z.2) ∈ Y }
/-- Definitional unfolding lemma for `qLdiv`. -/
theorem qLdiv_def (X Y : Set (Bool × Bool)) :
    qLdiv X Y = { z | ∀ x ∈ X, (x.1 || z.1, x.2 || z.2) ∈ Y } := by rfl
/-- Membership characterization for `qLdiv`. -/
@[simp] theorem mem_qLdiv_iff {X Y : Set (Bool × Bool)} {z : Bool × Bool} :
    z ∈ qLdiv X Y ↔ ∀ x ∈ X, (x.1 || z.1, x.2 || z.2) ∈ Y := by rw [qLdiv_def]; rfl

/-- Right residual in the finite quantale `Set (Bool × Bool)`. -/
def qRdiv (Y X : Set (Bool × Bool)) : Set (Bool × Bool) :=
  { z | ∀ x ∈ X, (z.1 || x.1, z.2 || x.2) ∈ Y }
/-- Definitional unfolding lemma for `qRdiv`. -/
theorem qRdiv_def (Y X : Set (Bool × Bool)) :
    qRdiv Y X = { z | ∀ x ∈ X, (z.1 || x.1, z.2 || x.2) ∈ Y } := by rfl
/-- Membership characterization for `qRdiv`. -/
@[simp] theorem mem_qRdiv_iff {Y X : Set (Bool × Bool)} {z : Bool × Bool} :
    z ∈ qRdiv Y X ↔ ∀ x ∈ X, (z.1 || x.1, z.2 || x.2) ∈ Y := by rw [qRdiv_def]; rfl

private lemma qMul_mono {X₁ X₂ Y₁ Y₂ : Set (Bool × Bool)} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    qMul X₁ Y₁ ⊆ qMul X₂ Y₂ := by
  rintro z hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_qMul_iff.mp hz
  exact mem_qMul_iff.mpr ⟨x, hX hx, y, hY hy, rfl⟩

private lemma qOne_qMul (X : Set (Bool × Bool)) : qMul qOne X = X := by
  ext ⟨a, b⟩; simp only [mem_qMul_iff, mem_qOne_iff]
  exact ⟨fun ⟨_, rfl, y, hy, h⟩ => by cases y; simp_all, fun h => ⟨(false, false), rfl, _, h, rfl⟩⟩

private lemma qMul_qOne (X : Set (Bool × Bool)) : qMul X qOne = X := by
  ext ⟨a, b⟩; simp only [mem_qMul_iff, mem_qOne_iff]
  exact ⟨fun ⟨x, hx, _, rfl, h⟩ => by cases x; simp_all,
    fun h => ⟨(a, b), h, (false, false), rfl, by simp⟩⟩

private lemma qMul_assoc (X Y Z : Set (Bool × Bool)) : qMul (qMul X Y) Z = qMul X (qMul Y Z) := by
  ext w; simp only [mem_qMul_iff]; constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, by simp [Bool.or_assoc]⟩
  · rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, by simp [Bool.or_assoc]⟩

private lemma qMul_comm (X Y : Set (Bool × Bool)) : qMul X Y = qMul Y X := by
  ext w; simp only [mem_qMul_iff]
  constructor <;> (rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨y, hy, x, hx, by simp [Bool.or_comm]⟩)

private lemma subset_qMul_self (X : Set (Bool × Bool)) : X ⊆ qMul X X :=
  fun x hx => mem_qMul_iff.mpr ⟨x, hx, x, hx, by simp⟩

/-- Semantics of `BangFormula α` in the finite commutative idempotent quantale `Set (Bool × Bool)`
with `!X := X`. -/
def bangQuantaleEval {α : Type u} (v : α → Set (Bool × Bool)) :
    BangFormula α → Set (Bool × Bool)
  | .var a => v a | .zero => ∅ | .one => qOne
  | .mul A B => qMul (bangQuantaleEval v A) (bangQuantaleEval v B)
  | .ldiv A B => qLdiv (bangQuantaleEval v A) (bangQuantaleEval v B)
  | .rdiv B A => qRdiv (bangQuantaleEval v B) (bangQuantaleEval v A)
  | .inter A B => bangQuantaleEval v A ∩ bangQuantaleEval v B
  | .bang A => bangQuantaleEval v A

/-- Definitional unfolding lemma for `bangQuantaleEval`. -/
theorem bangQuantaleEval_def {α : Type u} (v : α → Set (Bool × Bool)) (F : BangFormula α) :
    bangQuantaleEval v F = match F with
      | .var a => v a | .zero => ∅ | .one => qOne
      | .mul A B => qMul (bangQuantaleEval v A) (bangQuantaleEval v B)
      | .ldiv A B => qLdiv (bangQuantaleEval v A) (bangQuantaleEval v B)
      | .rdiv B A => qRdiv (bangQuantaleEval v B) (bangQuantaleEval v A)
      | .inter A B => bangQuantaleEval v A ∩ bangQuantaleEval v B
      | .bang A => bangQuantaleEval v A := by cases F <;> rfl

@[simp] theorem bangQuantaleEval_var {α : Type u} (v : α → Set (Bool × Bool)) (a : α) :
    bangQuantaleEval v (.var a) = v a := by rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_zero {α : Type u} (v : α → Set (Bool × Bool)) :
    bangQuantaleEval v .zero = ∅ := by rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_one {α : Type u} (v : α → Set (Bool × Bool)) :
    bangQuantaleEval v .one = qOne := by rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_mul {α : Type u} (v : α → Set (Bool × Bool))
    (A B : BangFormula α) :
    bangQuantaleEval v (.mul A B) = qMul (bangQuantaleEval v A) (bangQuantaleEval v B) := by
  rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_ldiv {α : Type u} (v : α → Set (Bool × Bool))
    (A B : BangFormula α) :
    bangQuantaleEval v (.ldiv A B) = qLdiv (bangQuantaleEval v A) (bangQuantaleEval v B) := by
  rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_rdiv {α : Type u} (v : α → Set (Bool × Bool))
    (B A : BangFormula α) :
    bangQuantaleEval v (.rdiv B A) = qRdiv (bangQuantaleEval v B) (bangQuantaleEval v A) := by
  rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_inter {α : Type u} (v : α → Set (Bool × Bool))
    (A B : BangFormula α) :
    bangQuantaleEval v (.inter A B) = bangQuantaleEval v A ∩ bangQuantaleEval v B := by
  rw [bangQuantaleEval_def]
@[simp] theorem bangQuantaleEval_bang {α : Type u} (v : α → Set (Bool × Bool))
    (A : BangFormula α) : bangQuantaleEval v (.bang A) = bangQuantaleEval v A := by
  rw [bangQuantaleEval_def]

/-- Antecedent evaluation in the finite quantale `Set (Bool × Bool)`. -/
def bangQuantaleEvalList {α : Type u} (v : α → Set (Bool × Bool)) :
    List (BangFormula α) → Set (Bool × Bool)
  | [] => qOne
  | A :: Φ => qMul (bangQuantaleEval v A) (bangQuantaleEvalList v Φ)

/-- Definitional unfolding lemma for `bangQuantaleEvalList`. -/
theorem bangQuantaleEvalList_def {α : Type u} (v : α → Set (Bool × Bool))
    (Φ : List (BangFormula α)) :
    bangQuantaleEvalList v Φ = match Φ with
      | [] => qOne | A :: Ψ => qMul (bangQuantaleEval v A) (bangQuantaleEvalList v Ψ) := by
  cases Φ <;> rfl

@[simp] theorem bangQuantaleEvalList_nil {α : Type u} (v : α → Set (Bool × Bool)) :
    bangQuantaleEvalList v [] = qOne := by rw [bangQuantaleEvalList_def]
@[simp] theorem bangQuantaleEvalList_cons {α : Type u} (v : α → Set (Bool × Bool))
    (A : BangFormula α) (Φ : List (BangFormula α)) :
    bangQuantaleEvalList v (A :: Φ) =
      qMul (bangQuantaleEval v A) (bangQuantaleEvalList v Φ) := by rw [bangQuantaleEvalList_def]

private lemma bangQuantaleEvalList_append {α : Type u} (v : α → Set (Bool × Bool))
    (Φ Ψ : List (BangFormula α)) :
    bangQuantaleEvalList v (Φ ++ Ψ) =
      qMul (bangQuantaleEvalList v Φ) (bangQuantaleEvalList v Ψ) := by
  induction Φ with | nil => simp [qOne_qMul] | cons _ _ ih => simp [ih, qMul_assoc]

/-- Soundness of pure `RelBangLEwuzDeriv ∅` with respect to the finite commutative idempotent
quantale semantics on `Set (Bool × Bool)` (`!X := X`). -/
theorem relBangLEwuzDeriv_empty_quantale_sound {α : Type u} (v : α → Set (Bool × Bool))
    {Φ : List (BangFormula α)} {B : BangFormula α} (hd : RelBangLEwuzDeriv ∅ Φ B) :
    bangQuantaleEvalList v Φ ⊆ bangQuantaleEval v B := by
  induction hd with
  | hyp hs => exact False.elim hs
  | axId A => simp [qMul_qOne]
  | cut _ _ i₁ i₂ =>
    intro z hz; apply i₂
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons] at hz ⊢
    rw [qMul_assoc] at hz
    exact qMul_mono Set.Subset.rfl (qMul_mono i₁ Set.Subset.rfl) hz
  | @ldivL Γ Φ Δ A B C _ _ i₁ i₂ =>
    intro z hz; apply i₂
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_ldiv] at hz ⊢
    rw [qMul_assoc, ← qMul_assoc (bangQuantaleEvalList v Φ)] at hz
    refine qMul_mono Set.Subset.rfl (qMul_mono ?_ Set.Subset.rfl) hz
    rintro w hw; obtain ⟨x, hx, y, hy, rfl⟩ := mem_qMul_iff.mp hw
    exact mem_qLdiv_iff.mp hy x (i₁ hx)
  | ldivR _ ih =>
    intro z hz; simp only [bangQuantaleEval_ldiv, mem_qLdiv_iff]; intro x hx
    exact ih (mem_qMul_iff.mpr ⟨x, hx, z, hz, rfl⟩)
  | mulL _ ih => simpa [bangQuantaleEvalList_append, qMul_assoc] using ih
  | @rdivL Γ Φ Δ A B C _ _ i₁ i₂ =>
    intro z hz; apply i₂
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_rdiv] at hz ⊢
    rw [qMul_assoc] at hz
    refine qMul_mono Set.Subset.rfl (qMul_mono ?_ Set.Subset.rfl) hz
    rintro w hw; obtain ⟨y, hy, x, hx, rfl⟩ := mem_qMul_iff.mp hw
    exact mem_qRdiv_iff.mp hy x (i₁ hx)
  | rdivR _ ih =>
    intro z hz; simp only [bangQuantaleEval_rdiv, mem_qRdiv_iff]; intro x hx
    refine ih ?_
    rw [bangQuantaleEvalList_append, bangQuantaleEvalList_cons, bangQuantaleEvalList_nil, qMul_qOne]
    exact mem_qMul_iff.mpr ⟨z, hz, x, hx, rfl⟩
  | mulR _ _ i₁ i₂ => simpa [bangQuantaleEvalList_append] using qMul_mono i₁ i₂
  | interL1 _ ih =>
    intro z hz; apply ih
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_inter] at hz ⊢
    exact qMul_mono Set.Subset.rfl (qMul_mono Set.inter_subset_left Set.Subset.rfl) hz
  | interL2 _ ih =>
    intro z hz; apply ih
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_inter] at hz ⊢
    exact qMul_mono Set.Subset.rfl (qMul_mono Set.inter_subset_right Set.Subset.rfl) hz
  | interR _ _ i₁ i₂ => exact Set.subset_inter i₁ i₂
  | zeroL =>
    rintro z hz
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons, bangQuantaleEval_zero] at hz
    obtain ⟨_, _, _, hz', _⟩ := mem_qMul_iff.mp hz
    obtain ⟨_, hbot, _⟩ := mem_qMul_iff.mp hz'; exact False.elim hbot
  | oneL _ ih => simpa [bangQuantaleEvalList_append, qOne_qMul] using ih
  | oneR => simp
  | bangL _ ih => simpa [bangQuantaleEvalList_append] using ih
  | bangR _ ih => simpa using ih
  | @bangP1 Γ Φ Δ A C _ ih =>
    intro z hz; apply ih
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_bang] at hz ⊢
    rw [qMul_assoc]
    rw [qMul_comm (bangQuantaleEval v A), qMul_assoc, qMul_assoc] at hz; exact hz
  | @bangP2 Γ Φ Δ A C _ ih =>
    intro z hz; apply ih
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_bang] at hz ⊢
    rw [qMul_assoc] at hz ⊢
    rw [qMul_comm (bangQuantaleEval v A), qMul_assoc]; exact hz
  | bangC _ ih =>
    intro z hz; apply ih
    simp only [bangQuantaleEvalList_append, bangQuantaleEvalList_cons,
      bangQuantaleEval_bang] at hz ⊢
    rw [← qMul_assoc (bangQuantaleEval _ _)]
    exact qMul_mono Set.Subset.rfl (qMul_mono (subset_qMul_self _) Set.Subset.rfl) hz

/-- Example witnessing the failure of Remark 6.3 (`Rmod_unit_jour.tex` lines 963–965): from
$\mathcal{H} = \{\Lambda \to p, \Lambda \to q\}$, the sequent $\Lambda \to p \wedge q$ is
derivable in $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ via `interR`. -/
theorem lewuzDeriv_inter_var_example {α : Type u} (p q : α) :
    LEwuzDeriv ({⟨[], .var p⟩, ⟨[], .var q⟩} : Set (Sequent (Formula α))) []
      (.inter (.var p) (.var q)) :=
  .interR (.hyp (Set.mem_insert _ _)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Disproof of Remark 6.3 (`Rmod_unit_jour.tex` lines 963–965): for distinct variables $p \neq q$,
no finite list $L$ of hypotheses from $\{\Lambda \to p, \Lambda \to q\}$ can derive
$!L \to p \wedge q$ in the weakening-free relevant exponential calculus `RelBangLEwuzDeriv ∅`. -/
theorem not_relBangLEwuzDeriv_inter_var {α : Type u} {p q : α} (hpq : p ≠ q)
    {L : List (Formula α)} (hL : ∀ A ∈ L, A = .var p ∨ A = .var q) :
    ¬ RelBangLEwuzDeriv ∅ (L.map (.bang ∘ Formula.toBangFormula)) (.inter (.var p) (.var q)) := by
  classical
  let v : α → Set (Bool × Bool) := fun x =>
    if x = p then {(true, false)} else if x = q then {(false, true)} else ∅
  have hNonempty : (bangQuantaleEvalList v (L.map (.bang ∘ Formula.toBangFormula))).Nonempty := by
    induction L with
    | nil => exact ⟨(false, false), by simp [qOne_def]⟩
    | cons A L ih =>
      obtain ⟨y, hy⟩ := ih fun X hX => hL X (List.mem_cons_of_mem _ hX)
      rcases hL A (List.mem_cons_self ..) with rfl | rfl
      · refine ⟨(true || y.1, false || y.2), ?_⟩
        simp only [List.map_cons, Function.comp_def, bangQuantaleEvalList_cons, mem_qMul_iff]
        exact ⟨(true, false), by simp [v], y, hy, rfl⟩
      · refine ⟨(false || y.1, true || y.2), ?_⟩
        simp only [List.map_cons, Function.comp_def, bangQuantaleEvalList_cons, mem_qMul_iff]
        exact ⟨(false, true), by simp [v, hpq.symm], y, hy, rfl⟩
  intro hd
  obtain ⟨z, hz⟩ := hNonempty
  have hz' := relBangLEwuzDeriv_empty_quantale_sound v hd hz
  have hEmpty : v p ∩ v q = ∅ := by ext ⟨a, b⟩; simp [v, hpq.symm]
  simp only [bangQuantaleEval_inter, bangQuantaleEval_var] at hz'
  rw [hEmpty] at hz'; exact hz'

/-- The $\wedge R$-free fragment of $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (sharp repair of
Remark 6.3, obtaining the maximal subcalculus for which Lemma 6.2(1) holds without $!W$). -/
inductive InterRFreeLEwuzDeriv {α : Type u} (H : Set (Sequent (Formula α))) :
    List (Formula α) → Formula α → Prop where
  | hyp {s : Sequent (Formula α)} (hs : s ∈ H) : InterRFreeLEwuzDeriv H s.antecedent s.succedent
  | axId (A : Formula α) : InterRFreeLEwuzDeriv H [A] A
  | cut {Γ Φ Δ : List (Formula α)} {A C : Formula α} :
      InterRFreeLEwuzDeriv H Φ A → InterRFreeLEwuzDeriv H (Γ ++ A :: Δ) C →
      InterRFreeLEwuzDeriv H (Γ ++ Φ ++ Δ) C
  | ldivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      InterRFreeLEwuzDeriv H Φ A → InterRFreeLEwuzDeriv H (Γ ++ B :: Δ) C →
      InterRFreeLEwuzDeriv H (Γ ++ Φ ++ Formula.ldiv A B :: Δ) C
  | ldivR {Φ : List (Formula α)} {A B : Formula α} :
      InterRFreeLEwuzDeriv H (A :: Φ) B → InterRFreeLEwuzDeriv H Φ (Formula.ldiv A B)
  | mulL {Γ Δ : List (Formula α)} {A B C : Formula α} :
      InterRFreeLEwuzDeriv H (Γ ++ A :: B :: Δ) C →
      InterRFreeLEwuzDeriv H (Γ ++ Formula.mul A B :: Δ) C
  | rdivL {Γ Φ Δ : List (Formula α)} {A B C : Formula α} :
      InterRFreeLEwuzDeriv H Φ A → InterRFreeLEwuzDeriv H (Γ ++ B :: Δ) C →
      InterRFreeLEwuzDeriv H (Γ ++ Formula.rdiv B A :: Φ ++ Δ) C
  | rdivR {Φ : List (Formula α)} {A B : Formula α} :
      InterRFreeLEwuzDeriv H (Φ ++ [A]) B → InterRFreeLEwuzDeriv H Φ (Formula.rdiv B A)
  | mulR {Φ Δ : List (Formula α)} {A B : Formula α} :
      InterRFreeLEwuzDeriv H Φ A → InterRFreeLEwuzDeriv H Δ B →
      InterRFreeLEwuzDeriv H (Φ ++ Δ) (Formula.mul A B)
  | interL1 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      InterRFreeLEwuzDeriv H (Γ ++ A :: Δ) C →
      InterRFreeLEwuzDeriv H (Γ ++ Formula.inter A B :: Δ) C
  | interL2 {Γ Δ : List (Formula α)} {A B C : Formula α} :
      InterRFreeLEwuzDeriv H (Γ ++ B :: Δ) C →
      InterRFreeLEwuzDeriv H (Γ ++ Formula.inter A B :: Δ) C
  | zeroL {Γ Δ : List (Formula α)} {C : Formula α} :
      InterRFreeLEwuzDeriv H (Γ ++ Formula.zero :: Δ) C
  | oneL {Γ Δ : List (Formula α)} {C : Formula α} :
      InterRFreeLEwuzDeriv H (Γ ++ Δ) C → InterRFreeLEwuzDeriv H (Γ ++ Formula.one :: Δ) C
  | oneR : InterRFreeLEwuzDeriv H [] Formula.one

/-- `InterRFreeLEwuzDeriv` embeds into `LEwuzDeriv`. -/
theorem InterRFreeLEwuzDeriv.toLEwuzDeriv {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : InterRFreeLEwuzDeriv H Φ B) :
    LEwuzDeriv H Φ B := by
  induction hd with
  | hyp hs => exact .hyp hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR

private lemma interRFree_of_forall_hyp {α : Type u} {H₁ H₂ : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {B : Formula α} (hd : InterRFreeLEwuzDeriv H₁ Φ B)
    (hH : ∀ s ∈ H₁, InterRFreeLEwuzDeriv H₂ s.antecedent s.succedent) :
    InterRFreeLEwuzDeriv H₂ Φ B := by
  induction hd with
  | hyp hs => exact hH _ hs | axId A => exact .axId A
  | cut _ _ i₁ i₂ => exact .cut i₁ i₂ | ldivL _ _ i₁ i₂ => exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih | mulL _ ih => exact .mulL ih
  | rdivL _ _ i₁ i₂ => exact .rdivL i₁ i₂ | rdivR _ ih => exact .rdivR ih
  | mulR _ _ i₁ i₂ => exact .mulR i₁ i₂ | interL1 _ ih => exact .interL1 ih
  | interL2 _ ih => exact .interL2 ih | zeroL => exact .zeroL
  | oneL _ ih => exact .oneL ih | oneR => exact .oneR

private lemma interRFree_ldivR_iff {α : Type u} {H : Set (Sequent (Formula α))}
    {Φ : List (Formula α)} {A B : Formula α} :
    InterRFreeLEwuzDeriv H Φ (.ldiv A B) ↔ InterRFreeLEwuzDeriv H (A :: Φ) B := by
  refine ⟨fun h => ?_, .ldivR⟩
  have hev : InterRFreeLEwuzDeriv H ([A] ++ .ldiv A B :: []) B :=
    .ldivL (Γ := []) (Φ := [A]) (Δ := []) (.axId A) (.axId B)
  simpa using InterRFreeLEwuzDeriv.cut (Γ := [A]) (Φ := Φ) (Δ := []) h hev

private lemma interRFree_curryLeft_iff {α : Type u} {H : Set (Sequent (Formula α))}
    (Φ : List (Formula α)) (B : Formula α) :
    InterRFreeLEwuzDeriv H Φ B ↔ InterRFreeLEwuzDeriv H [] (Sequent.curryLeft Φ B) := by
  induction Φ generalizing B with
  | nil => rfl | cons _ _ ih => rw [Sequent.curryLeft_cons, ← ih, interRFree_ldivR_iff]

private lemma interRFree_toEmptyAntecedent_hyp_iff {α : Type u}
    (H : Set (Sequent (Formula α))) (Φ : List (Formula α)) (B : Formula α) :
    InterRFreeLEwuzDeriv (Sequent.toEmptyAntecedent '' H) Φ B ↔ InterRFreeLEwuzDeriv H Φ B := by
  constructor
  · intro hd; refine interRFree_of_forall_hyp hd ?_; rintro _ ⟨s, hs, rfl⟩
    exact (interRFree_curryLeft_iff s.antecedent s.succedent).mp (.hyp hs)
  · intro hd; refine interRFree_of_forall_hyp hd ?_; intro s hs
    exact (interRFree_curryLeft_iff s.antecedent s.succedent).mpr (.hyp (Set.mem_image_of_mem _ hs))

private lemma emptyAnt_interRFree_to_relBangLEwuzDeriv {α : Type u}
    {H' : Set (Sequent (Formula α))} (hH' : ∀ s ∈ H', s.antecedent = [])
    {Φ : List (Formula α)} {B : Formula α} (hd : InterRFreeLEwuzDeriv H' Φ B) :
    ∃ L : List (Formula α), (∀ A ∈ L, ⟨[], A⟩ ∈ H') ∧
      RelBangLEwuzDeriv ∅ (L.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula)
        B.toBangFormula := by
  induction hd with
  | @hyp s hs =>
    have hAnt : s.antecedent = [] := hH' s hs
    have hSeq : (⟨[], s.succedent⟩ : Sequent (Formula α)) ∈ H' := by
      cases s; simp only at hAnt; subst hAnt; exact hs
    refine ⟨[s.succedent], fun A hA => ?_, ?_⟩
    · simp only [List.mem_singleton] at hA; subst hA; exact hSeq
    · simpa [hAnt] using RelBangLEwuzDeriv.bangL (H := ∅) (Γ := []) (Δ := [])
        (.axId s.succedent.toBangFormula)
  | axId A => exact ⟨[], by simp, .axId A.toBangFormula⟩
  | cut _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₂ ++ L₁, mem_append_left_or_right h₂ h₁,
      bangPrefix_cut_gen (RelBangLEwuzDeriv ∅) RelBangLEwuzDeriv.cut RelBangLEwuzDeriv.bangP1 d₁ d₂⟩
  | ldivL _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₂ ++ L₁, mem_append_left_or_right h₂ h₁,
      bangPrefix_ldivL_gen (RelBangLEwuzDeriv ∅) RelBangLEwuzDeriv.ldivL
        RelBangLEwuzDeriv.bangP1 d₁ d₂⟩
  | ldivR _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    exact ⟨L, hL, bangPrefix_ldivR_gen (RelBangLEwuzDeriv ∅) RelBangLEwuzDeriv.ldivR
      RelBangLEwuzDeriv.bangP2 d⟩
  | @mulL Γ Δ A B C _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    refine ⟨L, hL, ?_⟩
    simp only [List.map_append, List.map_cons, Formula.toBangFormula_mul]
    rw [← List.append_assoc]
    exact .mulL (by simpa [List.map_append, List.append_assoc] using d)
  | rdivL _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₂ ++ L₁, mem_append_left_or_right h₂ h₁,
      bangPrefix_rdivL_gen (RelBangLEwuzDeriv ∅) RelBangLEwuzDeriv.rdivL
        RelBangLEwuzDeriv.bangP1 d₁ d₂⟩
  | rdivR _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    refine ⟨L, hL, ?_⟩
    rw [Formula.toBangFormula_rdiv]
    exact .rdivR (by simpa [List.map_append, List.append_assoc] using d)
  | mulR _ _ i₁ i₂ =>
    obtain ⟨L₁, h₁, d₁⟩ := i₁; obtain ⟨L₂, h₂, d₂⟩ := i₂
    exact ⟨L₁ ++ L₂, mem_append_left_or_right h₁ h₂,
      bangPrefix_mulR_gen (RelBangLEwuzDeriv ∅) RelBangLEwuzDeriv.mulR
        RelBangLEwuzDeriv.bangP1 d₁ d₂⟩
  | @interL1 Γ Δ A B C _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    refine ⟨L, hL, ?_⟩
    simp only [List.map_append, List.map_cons, Formula.toBangFormula_inter]
    rw [← List.append_assoc]
    exact .interL1 (by simpa [List.map_append, List.append_assoc] using d)
  | @interL2 Γ Δ A B C _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    refine ⟨L, hL, ?_⟩
    simp only [List.map_append, List.map_cons, Formula.toBangFormula_inter]
    rw [← List.append_assoc]
    exact .interL2 (by simpa [List.map_append, List.append_assoc] using d)
  | @zeroL Γ Δ C =>
    exact ⟨[], by simp, by
      simpa [List.map_append, Formula.toBangFormula_zero] using RelBangLEwuzDeriv.zeroL (H := ∅)
        (Γ := Γ.map Formula.toBangFormula) (Δ := Δ.map Formula.toBangFormula)
        (C := C.toBangFormula)⟩
  | @oneL Γ Δ C _ ih =>
    obtain ⟨L, hL, d⟩ := ih
    refine ⟨L, hL, ?_⟩
    simp only [List.map_append, List.map_cons, Formula.toBangFormula_one]
    rw [← List.append_assoc]
    exact .oneL (by simpa [List.map_append, List.append_assoc] using d)
  | oneR => exact ⟨[], by simp, by rw [Formula.toBangFormula_one]; exact .oneR⟩

/-- Sharp repair of Remark 6.3 (`Rmod_unit_jour.tex` lines 963–965): Lemma 6.2(1) holds into the
weakening-free relevant exponential calculus `RelBangLEwuzDeriv ∅` for every derivation without
$\wedge R$. -/
theorem InterRFreeLEwuzDeriv.to_relBangLEwuzDeriv {α : Type u}
    {H : Set (Sequent (Formula α))} {Φ : List (Formula α)} {B : Formula α}
    (hd : InterRFreeLEwuzDeriv H Φ B) :
    ∃ L : List (Formula α), (∀ A ∈ L, ⟨[], A⟩ ∈ Sequent.toEmptyAntecedent '' H) ∧
      RelBangLEwuzDeriv ∅ (L.map (.bang ∘ Formula.toBangFormula) ++ Φ.map Formula.toBangFormula)
        B.toBangFormula := by
  have hd' : InterRFreeLEwuzDeriv (Sequent.toEmptyAntecedent '' H) Φ B :=
    (interRFree_toEmptyAntecedent_hyp_iff H Φ B).mpr hd
  refine emptyAnt_interRFree_to_relBangLEwuzDeriv ?_ hd'
  rintro _ ⟨s, _, rfl⟩; rfl

/-- `LEDeriv` embeds into the $\wedge R$-free fragment `InterRFreeLEwuzDeriv`. -/
theorem LEDeriv.toInterRFreeLEwuzDeriv {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LEDeriv H Φ B) :
    InterRFreeLEwuzDeriv (Sequent.map LambekFormula.toFormula '' H)
      (Φ.map LambekFormula.toFormula) B.toFormula := by
  induction hd with
  | hyp hs => exact .hyp (Set.mem_image_of_mem _ hs)
  | axId A => exact .axId A.toFormula
  | cut _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .cut i₁ i₂
  | ldivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .ldivL i₁ i₂
  | ldivR _ ih => exact .ldivR ih
  | mulL _ ih => simp only [List.map_append, List.map_cons] at ih ⊢; exact .mulL ih
  | rdivL _ _ i₁ i₂ => simp only [List.map_append, List.map_cons] at i₂ ⊢; exact .rdivL i₁ i₂
  | rdivR _ ih => simp only [List.map_append, List.map_cons] at ih; exact .rdivR ih
  | mulR _ _ i₁ i₂ => simp only [List.map_append]; exact .mulR i₁ i₂

/-- Corollary of the sharp Remark 6.3 repair: every derivation in $\mathbf{L}^\Lambda$
(`LEDeriv`) satisfies Lemma 6.2(1) into the weakening-free relevant exponential calculus
`RelBangLEwuzDeriv ∅`. -/
theorem LEDeriv.to_relBangLEwuzDeriv {α : Type u} {H : Set (Sequent (LambekFormula α))}
    {Φ : List (LambekFormula α)} {B : LambekFormula α} (hd : LEDeriv H Φ B) :
    ∃ L : List (Formula α),
      (∀ A ∈ L, ⟨[], A⟩ ∈ Sequent.toEmptyAntecedent ''
        (Sequent.map LambekFormula.toFormula '' H)) ∧
      RelBangLEwuzDeriv ∅
        (L.map (.bang ∘ Formula.toBangFormula) ++
          (Φ.map LambekFormula.toFormula).map Formula.toBangFormula)
        B.toFormula.toBangFormula :=
  hd.toInterRFreeLEwuzDeriv.to_relBangLEwuzDeriv

/-! ### Theorem 6.1: Strong Conservativity without Product -/

private lemma lift_curried_list {α F : Type u} (toF : F → Formula α) (curryF : List F → F → F)
    (hCurry : ∀ (Φ : List F) (B : F), toF (curryF Φ B) = Sequent.curryLeft (Φ.map toF) (toF B))
    (H : Set (Sequent F)) (L_F : List (Formula α))
    (hL : ∀ A ∈ L_F, ⟨[], A⟩ ∈ Sequent.toEmptyAntecedent '' (Sequent.map toF '' H)) :
    ∃ L : List F, L.map toF = L_F ∧ ∀ X ∈ L, ∃ s ∈ H, X = curryF s.antecedent s.succedent := by
  induction L_F with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons A L_F ih =>
    rcases hL A (List.mem_cons_self ..) with ⟨_, ⟨s, hs, rfl⟩, hsEq⟩
    simp only [Sequent.toEmptyAntecedent_def, Sequent.map_antecedent, Sequent.map_succedent,
      Sequent.mk.injEq, true_and] at hsEq
    obtain ⟨L', hMap', hPred'⟩ := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
    refine ⟨curryF s.antecedent s.succedent :: L', by simp [hMap', hCurry, hsEq], fun X hX => ?_⟩
    rcases List.mem_cons.mp hX with rfl | hX'
    · exact ⟨s, hs, rfl⟩
    · exact hPred' X hX'

/-- Strong conservativity of $\mathbf{L}^\Lambda_{\backslash,/}\wedge\mathbf{0}\mathbf{1}$
over $\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (`Rmod_unit_jour.tex` Theorem 6.1, first
statement). -/
theorem ledwuzDeriv_iff_lewuzDeriv {α : Type u} {H : Set (Sequent (ProdFreeFormula α))}
    {Φ : List (ProdFreeFormula α)} {B : ProdFreeFormula α} :
    LEDwuzDeriv H Φ B ↔
      LEwuzDeriv (Sequent.map ProdFreeFormula.toFormula '' H)
        (Φ.map ProdFreeFormula.toFormula) B.toFormula := by
  refine ⟨LEDwuzDeriv.toLEwuzDeriv, fun hd => ?_⟩
  obtain ⟨L_F, hL_F, hdBang⟩ := lewuzDeriv_to_bangLEwuzDeriv hd
  obtain ⟨L, rfl, hL⟩ := lift_curried_list ProdFreeFormula.toFormula ProdFreeFormula.curryLeft
    ProdFreeFormula.toFormula_curryLeft H L_F hL_F
  have hdBang' : BangLEwuzDeriv ∅
      (L.map (.bang ∘ ProdFreeFormula.toBangFormula) ++ Φ.map ProdFreeFormula.toBangFormula)
      B.toBangFormula := by simpa [List.map_map, Function.comp_def] using hdBang
  refine (ded_backward_prodFree hdBang').of_forall_hyp ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hL A hA
  exact (LEDwuzDeriv.curryLeft_iff s.antecedent s.succedent).mp (.hyp hs)

/-- Strong conservativity of $\mathbf{L}^\Lambda_{\backslash,/}\wedge$ over
$\mathbf{L}^\Lambda\wedge\mathbf{0}\mathbf{1}$ (`Rmod_unit_jour.tex` Theorem 6.1, second
statement). -/
theorem ledwDeriv_iff_lewuzDeriv {α : Type u} {H : Set (Sequent (ProdConstFreeFormula α))}
    {Φ : List (ProdConstFreeFormula α)} {B : ProdConstFreeFormula α} :
    LEDwDeriv H Φ B ↔
      LEwuzDeriv (Sequent.map ProdConstFreeFormula.toFormula '' H)
        (Φ.map ProdConstFreeFormula.toFormula) B.toFormula := by
  refine ⟨LEDwDeriv.toLEwuzDeriv, fun hd => ?_⟩
  obtain ⟨L_F, hL_F, hdBang⟩ := lewuzDeriv_to_bangLEwuzDeriv hd
  obtain ⟨L, rfl, hL⟩ := lift_curried_list ProdConstFreeFormula.toFormula
    ProdConstFreeFormula.curryLeft ProdConstFreeFormula.toFormula_curryLeft H L_F hL_F
  have hdBang' : BangLEwuzDeriv ∅
      (L.map (.bang ∘ ProdConstFreeFormula.toBangFormula) ++
        Φ.map ProdConstFreeFormula.toBangFormula)
      B.toBangFormula := by simpa [List.map_map, Function.comp_def] using hdBang
  refine (ded_backward_prodConstFree hdBang').of_forall_hyp ?_
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hL A hA
  exact (LEDwDeriv.curryLeft_iff s.antecedent s.succedent).mp (.hyp hs)

end Papers.arxiv_2210_00654
