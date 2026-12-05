module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.SystemSDELKh

/-!
# Reduction Schemata for $\Box$ and Syntactic Derivations in $\mathsf{SDELKh}$
(`arXiv:2203.12253`, Section 4 & Appendix A)

Provability in $\mathsf{SDELKh}$ of the dynamic-update reduction schemata
(, , and Appendix ): $\mathsf{INV}$,
$\mathsf{KINV}$, $\mathsf{hKINV}$, $\mathsf{BD}$, and $\mathsf{BKD}$ (for all arities `n : ℕ`),
together with pure syntactic derivations of $\mathsf{KKhN}$, $\mathsf{KhDNp}$, and
$\mathsf{KhND}_k$ (Section 4, L1476–1552).

## Main declarations

- Propositional and modal congruence helpers in `SDELKhProves`:
  `SDELKhProves.and_congr`, `SDELKhProves.or_congr`, `SDELKhProves.imp_congr`,
  `SDELKhProves.neg_congr`, `SDELKhProves.finOr_le`, `SDELKhProves.finOr_elim`,
  `SDELKhProves.finOr_congr`, `SDELKhProves.listOr_le`, `SDELKhProves.listOr_elim`,
  `SDELKhProves.listOr_congr`, `SDELKhProves.s5_k_or_listOr_k`.
- Dynamic-update reduction schemata (, , App. A):
  `Papers.arxiv_2203_12253.sdelkh_inv`, `Papers.arxiv_2203_12253.sdelkh_kInv`,
  `Papers.arxiv_2203_12253.sdelkh_bd`, `Papers.arxiv_2203_12253.sdelkh_bkd`,
  `Papers.arxiv_2203_12253.sdelkh_bkd_list`, `Papers.arxiv_2203_12253.sdelkh_hKInv`.
- Syntactic derivations of inquisitive knowing-how principles (L1476–1552):
  `Papers.arxiv_2203_12253.sdelkh_kKhN`, `Papers.arxiv_2203_12253.sdelkh_khDNp`,
  `Papers.arxiv_2203_12253.sdelkh_khND`.

## Source correspondence

Corresponds to Section 4 (L1401–1424, L1476–1552) and Appendix A (, L2550–2618)
of `main.tex`:
- Reduction schemata $\mathsf{INV}$, $\mathsf{KINV}$, $\mathsf{hKINV}$, $\mathsf{BD}$,
  $\mathsf{BKD}$ (, , App. A):
  `sdelkh_inv`, `sdelkh_kInv`, `sdelkh_hKInv`, `sdelkh_bd`, `sdelkh_bkd`, `sdelkh_bkd_list`.
- Syntactic derivations of $\mathsf{KKhN}$, $\mathsf{KhDNp}$, $\mathsf{KhND}_k$ (L1476–1552):
  `sdelkh_kKhN`, `sdelkh_khDNp`, `sdelkh_khND`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u

/-! ### Syntactic Congruence and Finite Disjunction Helpers in $\mathsf{SDELKh}$ -/

namespace SDELKhProves

section Helpers

variable {P : Type u}

/-- Congruence of conjunction under biconditional in `SDELKhProves`. -/
theorem and_congr {φ₁ φ₂ ψ₁ ψ₂ : DELKhFormula P} (h₁ : SDELKhProves (φ₁.biimp φ₂))
    (h₂ : SDELKhProves (ψ₁.biimp ψ₂)) : SDELKhProves ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  biimp_trans (rRE (.andL .hole ψ₁) h₁) (rRE (.andR φ₂ .hole) h₂)

/-- Congruence of disjunction under biconditional in `SDELKhProves`. -/
theorem or_congr {φ₁ φ₂ ψ₁ ψ₂ : DELKhFormula P} (h₁ : SDELKhProves (φ₁.biimp φ₂))
    (h₂ : SDELKhProves (ψ₁.biimp ψ₂)) : SDELKhProves ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) :=
  biimp_trans (rRE (.orL .hole ψ₁) h₁) (rRE (.orR φ₂ .hole) h₂)

/-- Congruence of implication under biconditional in `SDELKhProves`. -/
theorem imp_congr {φ₁ φ₂ ψ₁ ψ₂ : DELKhFormula P} (h₁ : SDELKhProves (φ₁.biimp φ₂))
    (h₂ : SDELKhProves (ψ₁.biimp ψ₂)) : SDELKhProves ((φ₁.imp ψ₁).biimp (φ₂.imp ψ₂)) :=
  biimp_trans (rRE (.impL .hole ψ₁) h₁) (rRE (.impR φ₂ .hole) h₂)

/-- Congruence of negation under biconditional in `SDELKhProves`. -/
theorem neg_congr {φ₁ φ₂ : DELKhFormula P} (h : SDELKhProves (φ₁.biimp φ₂)) :
    SDELKhProves (φ₁.neg.biimp φ₂.neg) := by
  rw [DELKhFormula.neg_def, DELKhFormula.neg_def]
  exact imp_congr h (biimp_refl .bot)

/-- Congruence of `K̂` under biconditional in `SDELKhProves`. -/
theorem kHat_congr {φ₁ φ₂ : DELKhFormula P} (h : SDELKhProves (φ₁.biimp φ₂)) :
    SDELKhProves (φ₁.kHat.biimp φ₂.kHat) := by
  rw [DELKhFormula.kHat_def, DELKhFormula.kHat_def]
  exact neg_congr (k_congr (neg_congr h))

/-- Congruence of `◇` under biconditional in `SDELKhProves`. -/
theorem dia_congr {φ₁ φ₂ : DELKhFormula P} (h : SDELKhProves (φ₁.biimp φ₂)) :
    SDELKhProves (φ₁.dia.biimp φ₂.dia) := by
  rw [DELKhFormula.dia_def, DELKhFormula.dia_def]
  exact neg_congr (box_congr (neg_congr h))

/-- Injection of the `i`-th disjunct into `DELKhFormula.finOr`. -/
theorem finOr_le {n : ℕ} (f : Fin n → DELKhFormula P) (i : Fin n) :
    SDELKhProves ((f i).imp (.finOr f)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [DELKhFormula.finOr_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact .taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v (f 0) <;>
          cases DELKhFormula.propEval v (DELKhFormula.finOr fun k ↦ f k.succ) <;> decide
    · exact imp_trans (ih (fun k ↦ f k.succ) j) (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v (f 0) <;>
          cases DELKhFormula.propEval v (DELKhFormula.finOr fun k ↦ f k.succ) <;> decide)

/-- Elimination from `DELKhFormula.finOr`. -/
theorem finOr_elim {n : ℕ} {f : Fin n → DELKhFormula P} {ψ : DELKhFormula P}
    (h : ∀ i : Fin n, SDELKhProves ((f i).imp ψ)) :
    SDELKhProves ((DELKhFormula.finOr f).imp ψ) := by
  induction n with
  | zero =>
    rw [DELKhFormula.finOr_zero]
    exact .taut fun v ↦ by simp
  | succ n ih =>
    rw [DELKhFormula.finOr_succ]
    exact or_elim (h 0) (ih fun i ↦ h i.succ)

/-- Congruence of `DELKhFormula.finOr` under pointwise biconditionals. -/
theorem finOr_congr {n : ℕ} {f g : Fin n → DELKhFormula P}
    (h : ∀ i : Fin n, SDELKhProves ((f i).biimp (g i))) :
    SDELKhProves ((DELKhFormula.finOr f).biimp (.finOr g)) := by
  induction n with
  | zero =>
    rw [DELKhFormula.finOr_zero, DELKhFormula.finOr_zero]
    exact biimp_refl .bot
  | succ n ih =>
    rw [DELKhFormula.finOr_succ, DELKhFormula.finOr_succ]
    exact or_congr (h 0) (ih fun i ↦ h i.succ)

/-- Injection of any list member into `DELKhFormula.listOr`. -/
theorem listOr_le {a : DELKhFormula P} {l : List (DELKhFormula P)} (h : a ∈ l) :
    SDELKhProves (a.imp (.listOr l)) := by
  induction l with
  | nil => cases h
  | cons b bs ih =>
    rw [DELKhFormula.listOr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v a <;>
          cases DELKhFormula.propEval v (.listOr bs) <;> decide
    · exact imp_trans (ih hmem) (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v b <;>
          cases DELKhFormula.propEval v (.listOr bs) <;> decide)

/-- Elimination from `DELKhFormula.listOr`. -/
theorem listOr_elim {l : List (DELKhFormula P)} {ψ : DELKhFormula P}
    (h : ∀ a ∈ l, SDELKhProves (a.imp ψ)) :
    SDELKhProves ((DELKhFormula.listOr l).imp ψ) := by
  induction l with
  | nil =>
    rw [DELKhFormula.listOr_nil]
    exact .taut fun v ↦ by simp
  | cons b bs ih =>
    rw [DELKhFormula.listOr_cons]
    exact or_elim (h b List.mem_cons_self) (ih fun a ha ↦ h a (List.mem_cons_of_mem b ha))

/-- Congruence of `DELKhFormula.listOr` over mapped lists. -/
theorem listOr_congr {α : Type*} (l : List α) {f g : α → DELKhFormula P}
    (h : ∀ x ∈ l, SDELKhProves ((f x).biimp (g x))) :
    SDELKhProves ((DELKhFormula.listOr (l.map f)).biimp (.listOr (l.map g))) := by
  induction l with
  | nil =>
    rw [List.map_nil, DELKhFormula.listOr_nil]
    exact biimp_refl .bot
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, DELKhFormula.listOr_cons, DELKhFormula.listOr_cons]
    exact or_congr (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Equivalence between `finOr` indexed by `Fin l.length` and `listOr (l.map f)`. -/
theorem finOr_getElem_biimp_listOr_map {α : Type*} (l : List α) (f : α → DELKhFormula P) :
    SDELKhProves ((DELKhFormula.finOr fun i : Fin l.length ↦ f l[i]).biimp
      (.listOr (l.map f))) := by
  induction l with
  | nil => exact biimp_refl .bot
  | cons a l ih =>
    change SDELKhProves (((f a).or (.finOr fun i : Fin l.length ↦ f l[i])).biimp
      ((f a).or (.listOr (l.map f))))
    exact or_congr (biimp_refl (f a)) ih

private lemma neg_and_finAnd_biimp (φ : DELKhFormula P) {n : ℕ} (f : Fin n → DELKhFormula P) :
    SDELKhProves ((φ.and (.finAnd f)).neg.biimp (φ.neg.or (.finOr fun i ↦ (f i).neg))) := by
  induction n with
  | zero =>
    rw [DELKhFormula.finAnd_zero, DELKhFormula.finOr_zero]
    exact .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg,
        DELKhFormula.propEval_and, DELKhFormula.propEval_top, DELKhFormula.propEval_or,
        DELKhFormula.propEval_bot]
      cases DELKhFormula.propEval v φ <;> decide
  | succ n ih =>
    rw [DELKhFormula.finAnd_succ, DELKhFormula.finOr_succ]
    have hsplit : SDELKhProves
        ((φ.and ((f 0).and (.finAnd fun i ↦ f i.succ))).neg.biimp
          ((φ.neg.or (f 0).neg).or ((φ.and (.finAnd fun i ↦ f i.succ)).neg))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg,
        DELKhFormula.propEval_and, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (f 0) <;>
        cases DELKhFormula.propEval v (.finAnd fun i ↦ f i.succ) <;> decide
    have hmid : SDELKhProves
        (((φ.neg.or (f 0).neg).or ((φ.and (.finAnd fun i ↦ f i.succ)).neg)).biimp
          ((φ.neg.or (f 0).neg).or (φ.neg.or (.finOr fun i ↦ (f i.succ).neg)))) :=
      or_congr (biimp_refl _) (ih fun i ↦ f i.succ)
    have hassoc : SDELKhProves
        (((φ.neg.or (f 0).neg).or (φ.neg.or (.finOr fun i ↦ (f i.succ).neg))).biimp
          (φ.neg.or ((f 0).neg.or (.finOr fun i ↦ (f i.succ).neg)))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or, DELKhFormula.propEval_neg]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (f 0) <;>
        cases DELKhFormula.propEval v (.finOr fun i ↦ (f i.succ).neg) <;> decide
    exact biimp_trans hsplit (biimp_trans hmid hassoc)

/-- S5 pull-out law over a list of `K` formulas:
`⊢ K (φ ∨ ⋁_{ψ ∈ l} K ψ) ↔ K φ ∨ ⋁_{ψ ∈ l} K ψ`. -/
theorem s5_k_or_listOr_k (φ : DELKhFormula P) (l : List (DELKhFormula P)) :
    SDELKhProves ((DELKhFormula.k (φ.or (.listOr (l.map .k)))).biimp
      ((DELKhFormula.k φ).or (.listOr (l.map .k)))) := by
  induction l with
  | nil =>
    rw [List.map_nil, DELKhFormula.listOr_nil]
    have hL : SDELKhProves ((DELKhFormula.k (φ.or .bot)).biimp (.k φ)) :=
      k_congr (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or,
          DELKhFormula.propEval_bot]
        cases DELKhFormula.propEval v φ <;> decide)
    have hR : SDELKhProves ((DELKhFormula.k φ).biimp ((DELKhFormula.k φ).or .bot)) :=
      .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or,
          DELKhFormula.propEval_bot]
        cases DELKhFormula.propEval v (.k φ) <;> decide
    exact biimp_trans hL hR
  | cons ψ l ih =>
    rw [List.map_cons, DELKhFormula.listOr_cons]
    have hswap₁ : SDELKhProves
        ((φ.or ((DELKhFormula.k ψ).or (.listOr (l.map .k)))).biimp
          ((φ.or (.listOr (l.map .k))).or (.k ψ))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v φ <;> cases DELKhFormula.propEval v (.k ψ) <;>
        cases DELKhFormula.propEval v (.listOr (l.map .k)) <;> decide
    have h1 := k_congr hswap₁
    have h2 := s5_k_or_k (φ.or (.listOr (l.map .k))) ψ
    have h3 := or_congr ih (biimp_refl (.k ψ))
    have hswap₂ : SDELKhProves
        ((((DELKhFormula.k φ).or (.listOr (l.map .k))).or (.k ψ)).biimp
          ((DELKhFormula.k φ).or ((DELKhFormula.k ψ).or (.listOr (l.map .k))))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or]
      cases DELKhFormula.propEval v (.k φ) <;> cases DELKhFormula.propEval v (.k ψ) <;>
        cases DELKhFormula.propEval v (.listOr (l.map .k)) <;> decide
    exact biimp_trans h1 (biimp_trans h2 (biimp_trans h3 hswap₂))

/-- S5 pull-out law over `finOr` of `K` formulas:
`⊢ K (φ ∨ ⋁_{i} K (f i)) ↔ K φ ∨ ⋁_{i} K (f i)`. -/
theorem s5_k_or_finOr_k (φ : DELKhFormula P) {n : ℕ} (f : Fin n → DELKhFormula P) :
    SDELKhProves ((DELKhFormula.k (φ.or (.finOr fun i ↦ .k (f i)))).biimp
      ((DELKhFormula.k φ).or (.finOr fun i ↦ .k (f i)))) := by
  have heq : SDELKhProves ((DELKhFormula.finOr fun i : Fin n ↦ .k (f i)).biimp
      (.listOr ((List.ofFn f).map .k))) := by
    have hlist : ((List.ofFn f).map DELKhFormula.k) =
        List.ofFn (fun i : Fin n ↦ DELKhFormula.k (f i)) := List.map_ofFn
    clear hlist
    induction n with
    | zero =>
      rw [DELKhFormula.finOr_zero, List.ofFn_zero, List.map_nil, DELKhFormula.listOr_nil]
      exact biimp_refl .bot
    | succ n ih =>
      rw [DELKhFormula.finOr_succ, List.ofFn_succ, List.map_cons, DELKhFormula.listOr_cons]
      exact or_congr (biimp_refl _) (ih fun i ↦ f i.succ)
  have h1 := k_congr (or_congr (biimp_refl φ) heq)
  have h2 := s5_k_or_listOr_k φ (List.ofFn f)
  have h3 := or_congr (biimp_refl (DELKhFormula.k φ)) (biimp_symm heq)
  exact biimp_trans h1 (biimp_trans h2 h3)

end Helpers

end SDELKhProves

/-! ### Dynamic-Update Reduction Schemata (, , App. A) -/

section ReductionAxioms

variable {P : Type u}

/-- **$\mathsf{INV}$**: `⊢ □ α ↔ α` for any propositional `α`. -/
theorem sdelkh_inv (α : IntFormula P) :
    SDELKhProves ((DELKhFormula.box (.ofIntFormula α)).biimp (.ofIntFormula α)) :=
  SDELKhProves.biimp_intro (.tBox (.ofIntFormula α)) (.per α)

/-- **$\mathsf{KINV}$**: `⊢ □ K α ↔ K α` for any propositional `α`. -/
theorem sdelkh_kInv (α : IntFormula P) :
    SDELKhProves ((DELKhFormula.box (.k (.ofIntFormula α))).biimp (.k (.ofIntFormula α))) :=
  SDELKhProves.biimp_intro
    (.tBox (.k (.ofIntFormula α)))
    (SDELKhProves.imp_trans (SDELKhProves.k_mono (.per α)) (.pr (.ofIntFormula α)))

/-- **$\mathsf{BD}$ (, Appendix A)**:
`⊢ □ (α ∨ φ) ↔ α ∨ □ φ` for any propositional `α` and any `φ : DELKhFormula P`
(generalizing `φ ∈ \LDEL`). -/
theorem sdelkh_bd (α : IntFormula P) (φ : DELKhFormula P) :
    SDELKhProves ((DELKhFormula.box ((DELKhFormula.ofIntFormula α).or φ)).biimp
      ((DELKhFormula.ofIntFormula α).or (.box φ))) := by
  refine SDELKhProves.biimp_intro ?_ ?_
  · have hsplit : SDELKhProves ((DELKhFormula.box ((DELKhFormula.ofIntFormula α).or φ)).imp
        ((DELKhFormula.ofIntFormula α).or
          ((DELKhFormula.ofIntFormula α).neg.and
            (.box ((DELKhFormula.ofIntFormula α).or φ))))) := .taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or,
        DELKhFormula.propEval_and, DELKhFormula.propEval_neg]
      cases DELKhFormula.propEval v (.ofIntFormula α) <;>
        cases DELKhFormula.propEval v (.box ((DELKhFormula.ofIntFormula α).or φ)) <;> decide
    have hper : SDELKhProves
        (((DELKhFormula.ofIntFormula α).neg.and
            (.box ((DELKhFormula.ofIntFormula α).or φ))).imp
          ((DELKhFormula.box (DELKhFormula.ofIntFormula α).neg).and
            (.box ((DELKhFormula.ofIntFormula α).or φ)))) :=
      SDELKhProves.biimp_mp (SDELKhProves.and_congr
        (SDELKhProves.biimp_symm (by
          rw [← DELKhFormula.ofIntFormula_neg]
          exact sdelkh_inv α.neg))
        (SDELKhProves.biimp_refl _))
    have hboxAnd : SDELKhProves
        (((DELKhFormula.box (DELKhFormula.ofIntFormula α).neg).and
            (.box ((DELKhFormula.ofIntFormula α).or φ))).imp
          (.box ((DELKhFormula.ofIntFormula α).neg.and ((DELKhFormula.ofIntFormula α).or φ)))) :=
      SDELKhProves.biimp_mpr (SDELKhProves.box_and_biimp _ _)
    have hdrop : SDELKhProves
        ((DELKhFormula.box ((DELKhFormula.ofIntFormula α).neg.and
            ((DELKhFormula.ofIntFormula α).or φ))).imp
          (.box φ)) :=
      SDELKhProves.box_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_and,
          DELKhFormula.propEval_neg, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v (.ofIntFormula α) <;>
          cases DELKhFormula.propEval v φ <;> decide)
    have htail : SDELKhProves
        (((DELKhFormula.ofIntFormula α).neg.and
            (.box ((DELKhFormula.ofIntFormula α).or φ))).imp
          (.box φ)) :=
      SDELKhProves.imp_trans hper (SDELKhProves.imp_trans hboxAnd hdrop)
    have hcombine : SDELKhProves
        ((((DELKhFormula.ofIntFormula α).or
            ((DELKhFormula.ofIntFormula α).neg.and
              (.box ((DELKhFormula.ofIntFormula α).or φ))))).imp
          ((DELKhFormula.ofIntFormula α).or (.box φ))) :=
      SDELKhProves.or_elim
        (.taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
          cases DELKhFormula.propEval v (.ofIntFormula α) <;>
            cases DELKhFormula.propEval v (.box φ) <;> decide)
        (SDELKhProves.imp_trans htail (.taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
          cases DELKhFormula.propEval v (.ofIntFormula α) <;>
            cases DELKhFormula.propEval v (.box φ) <;> decide))
    exact SDELKhProves.imp_trans hsplit hcombine
  · have hleft : SDELKhProves ((DELKhFormula.ofIntFormula α).imp
        (.box ((DELKhFormula.ofIntFormula α).or φ))) :=
      SDELKhProves.imp_trans (.per α) (SDELKhProves.box_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v (.ofIntFormula α) <;>
          cases DELKhFormula.propEval v φ <;> decide))
    have hright : SDELKhProves
        ((DELKhFormula.box φ).imp (.box ((DELKhFormula.ofIntFormula α).or φ))) :=
      SDELKhProves.box_mono (.taut fun v ↦ by
        simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
        cases DELKhFormula.propEval v (.ofIntFormula α) <;>
          cases DELKhFormula.propEval v φ <;> decide)
    exact SDELKhProves.or_elim hleft hright

/-- **$\mathsf{BKD}$ (, Appendix A)**: for any `n : ℕ` (`n = 0` gives
$\mathsf{hKINV}$), `⊢ □(K̂ α ∨ ⋁_i K α_i) ↔ α ∨ ⋁_i K(α ∨ α_i)`. -/
theorem sdelkh_bkd (n : ℕ) (α : IntFormula P) (αs : Fin n → IntFormula P) :
    SDELKhProves
      ((DELKhFormula.box
        ((DELKhFormula.ofIntFormula α).kHat.or
          (.finOr fun i ↦ .k (.ofIntFormula (αs i))))).biimp
        ((DELKhFormula.ofIntFormula α).or
          (.finOr fun i ↦ .k (.ofIntFormula (α.or (αs i)))))) := by
  let lhsInner : DELKhFormula P :=
    (DELKhFormula.ofIntFormula α).kHat.or (.finOr fun i ↦ .k (.ofIntFormula (αs i)))
  let rhs : DELKhFormula P :=
    (DELKhFormula.ofIntFormula α).or (.finOr fun i ↦ .k (.ofIntFormula (α.or (αs i))))
  refine SDELKhProves.biimp_intro ?_ ?_
  · have heu := SDELKhProves.contrapose
      (SDELKhProves.eu n α.neg (fun i ↦ (αs i).neg))
    have hdia_neg : SDELKhProves
        ((DELKhFormula.dia
          ((DELKhFormula.k (.ofIntFormula α.neg)).and
            (.finAnd fun i ↦ .kHat (.ofIntFormula (αs i).neg)))).neg.biimp
          (.box
            ((DELKhFormula.k (.ofIntFormula α.neg)).and
              (.finAnd fun i ↦ .kHat (.ofIntFormula (αs i).neg))).neg)) := by
      rw [DELKhFormula.dia_def]
      exact .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v
          (.box ((DELKhFormula.k (.ofIntFormula α.neg)).and
            (.finAnd fun i ↦ .kHat (.ofIntFormula (αs i).neg))).neg) <;> decide
    have hdem₁ := SDELKhProves.neg_and_finAnd_biimp (DELKhFormula.k (.ofIntFormula α.neg))
      (fun i : Fin n ↦ DELKhFormula.kHat (.ofIntFormula (αs i).neg))
    have hki_eq : ∀ i : Fin n, SDELKhProves
        (((DELKhFormula.kHat (.ofIntFormula (αs i).neg)).neg).biimp
          (.k (.ofIntFormula (αs i)))) := by
      intro i
      rw [DELKhFormula.kHat_def]
      have hdne : SDELKhProves
          ((((DELKhFormula.ofIntFormula (αs i).neg).neg).k).neg.neg.biimp
            (.k ((DELKhFormula.ofIntFormula (αs i).neg).neg))) := .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v
          (.k ((DELKhFormula.ofIntFormula (αs i).neg).neg)) <;> decide
      have harg : SDELKhProves
          (((DELKhFormula.ofIntFormula (αs i).neg).neg).biimp (.ofIntFormula (αs i))) := by
        rw [DELKhFormula.ofIntFormula_neg]
        exact .taut fun v ↦ by
          simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg]
          cases DELKhFormula.propEval v (.ofIntFormula (αs i)) <;> decide
      exact SDELKhProves.biimp_trans hdne (SDELKhProves.k_congr harg)
    have hlhs_inner_eq : SDELKhProves
        (((DELKhFormula.k (.ofIntFormula α.neg)).and
            (.finAnd fun i ↦ .kHat (.ofIntFormula (αs i).neg))).neg.biimp
          lhsInner) :=
      SDELKhProves.biimp_trans hdem₁ (SDELKhProves.or_congr
        (SDELKhProves.biimp_refl _) (SDELKhProves.finOr_congr hki_eq))
    have hlhs_eq : SDELKhProves
        ((DELKhFormula.box lhsInner).biimp
          ((DELKhFormula.dia ((DELKhFormula.k (.ofIntFormula α.neg)).and
            (.finAnd fun i ↦ .kHat (.ofIntFormula (αs i).neg)))).neg)) :=
      SDELKhProves.biimp_symm
        (SDELKhProves.biimp_trans hdia_neg (SDELKhProves.box_congr hlhs_inner_eq))
    have hdem₂ := SDELKhProves.neg_and_finAnd_biimp (DELKhFormula.ofIntFormula α.neg)
      (fun i : Fin n ↦ DELKhFormula.kHat (.ofIntFormula (α.neg.and (αs i).neg)))
    have hα_dne : SDELKhProves
        (((DELKhFormula.ofIntFormula α.neg).neg).biimp (.ofIntFormula α)) := by
      rw [DELKhFormula.ofIntFormula_neg]
      exact .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v (.ofIntFormula α) <;> decide
    have hkor_eq : ∀ i : Fin n, SDELKhProves
        (((DELKhFormula.kHat (.ofIntFormula (α.neg.and (αs i).neg))).neg).biimp
          (.k (.ofIntFormula (α.or (αs i))))) := by
      intro i
      rw [DELKhFormula.kHat_def]
      have hdne : SDELKhProves
          ((((DELKhFormula.ofIntFormula (α.neg.and (αs i).neg)).neg).k).neg.neg.biimp
            (.k ((DELKhFormula.ofIntFormula (α.neg.and (αs i).neg)).neg))) := .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v
          (.k ((DELKhFormula.ofIntFormula (α.neg.and (αs i).neg)).neg)) <;> decide
      have harg : SDELKhProves
          (((DELKhFormula.ofIntFormula (α.neg.and (αs i).neg)).neg).biimp
            (.ofIntFormula (α.or (αs i)))) := by
        rw [DELKhFormula.ofIntFormula_and, DELKhFormula.ofIntFormula_neg,
          DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_or]
        exact .taut fun v ↦ by
          simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_neg,
            DELKhFormula.propEval_and, DELKhFormula.propEval_or]
          cases DELKhFormula.propEval v (.ofIntFormula α) <;>
            cases DELKhFormula.propEval v (.ofIntFormula (αs i)) <;> decide
      exact SDELKhProves.biimp_trans hdne (SDELKhProves.k_congr harg)
    have hrhs_eq : SDELKhProves
        ((((DELKhFormula.ofIntFormula α.neg).and
            (.finAnd fun i ↦ .kHat (.ofIntFormula (α.neg.and (αs i).neg)))).neg).biimp
          rhs) :=
      SDELKhProves.biimp_trans hdem₂
        (SDELKhProves.or_congr hα_dne (SDELKhProves.finOr_congr hkor_eq))
    have hstep1 := SDELKhProves.imp_trans (SDELKhProves.biimp_mp hlhs_eq) heu
    exact SDELKhProves.imp_trans hstep1 (SDELKhProves.biimp_mp hrhs_eq)
  · have hα_left : SDELKhProves
        ((DELKhFormula.ofIntFormula α).imp (.box lhsInner)) := by
      have h1 : SDELKhProves ((DELKhFormula.ofIntFormula α).imp (.box (.ofIntFormula α))) :=
        .per α
      have hweak : SDELKhProves ((DELKhFormula.ofIntFormula α).kHat.imp lhsInner) :=
        .taut fun v ↦ by
          dsimp only [lhsInner]
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
          cases DELKhFormula.propEval v (DELKhFormula.ofIntFormula α).kHat <;>
            cases DELKhFormula.propEval v (.finOr fun i ↦ .k (.ofIntFormula (αs i))) <;> decide
      have h2 : SDELKhProves ((DELKhFormula.box (.ofIntFormula α)).imp (.box lhsInner)) :=
        SDELKhProves.box_mono (SDELKhProves.imp_trans (SDELKhProves.imp_kHat _) hweak)
      exact SDELKhProves.imp_trans h1 h2
    have hk_right : ∀ i : Fin n,
        SDELKhProves ((DELKhFormula.k (.ofIntFormula (α.or (αs i)))).imp (.box lhsInner)) := by
      intro i
      have h1 : SDELKhProves ((DELKhFormula.k (.ofIntFormula (α.or (αs i)))).imp
          (.box (.k (.ofIntFormula (α.or (αs i)))))) :=
        SDELKhProves.biimp_mpr (sdelkh_kInv (α.or (αs i)))
      have hor_imp : SDELKhProves
          ((DELKhFormula.ofIntFormula (α.or (αs i))).imp
            ((DELKhFormula.ofIntFormula α).neg.imp (.ofIntFormula (αs i)))) := by
        rw [DELKhFormula.ofIntFormula_or]
        exact .taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or,
            DELKhFormula.propEval_neg]
          cases DELKhFormula.propEval v (.ofIntFormula α) <;>
            cases DELKhFormula.propEval v (.ofIntFormula (αs i)) <;> decide
      have hdist : SDELKhProves ((DELKhFormula.k (.ofIntFormula (α.or (αs i)))).imp
          ((DELKhFormula.k (DELKhFormula.ofIntFormula α).neg).imp
            (.k (.ofIntFormula (αs i))))) :=
        SDELKhProves.imp_trans (SDELKhProves.k_mono hor_imp)
          (.distK (DELKhFormula.ofIntFormula α).neg (.ofIntFormula (αs i)))
      have hk_split : SDELKhProves ((DELKhFormula.k (.ofIntFormula (α.or (αs i)))).imp
          ((DELKhFormula.ofIntFormula α).kHat.or (.k (.ofIntFormula (αs i))))) :=
        SDELKhProves.imp_trans hdist (.taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or, DELKhFormula.kHat_def,
            DELKhFormula.propEval_neg]
          cases DELKhFormula.propEval v (.k (DELKhFormula.ofIntFormula α).neg) <;>
            cases DELKhFormula.propEval v (.k (.ofIntFormula (αs i))) <;> decide)
      have hweaken : SDELKhProves
          (((DELKhFormula.ofIntFormula α).kHat.or (.k (.ofIntFormula (αs i)))).imp lhsInner) :=
        SDELKhProves.or_elim
          (.taut fun v ↦ by
            dsimp only [lhsInner]
            simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
            cases DELKhFormula.propEval v (DELKhFormula.ofIntFormula α).kHat <;>
              cases DELKhFormula.propEval v (.finOr fun j ↦ .k (.ofIntFormula (αs j))) <;> decide)
          (SDELKhProves.imp_trans
            (SDELKhProves.finOr_le (fun j ↦ .k (.ofIntFormula (αs j))) i)
            (.taut fun v ↦ by
              dsimp only [lhsInner]
              simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
              cases DELKhFormula.propEval v (DELKhFormula.ofIntFormula α).kHat <;>
                cases DELKhFormula.propEval v (.finOr fun j ↦ .k (.ofIntFormula (αs j))) <;>
                decide))
      exact SDELKhProves.imp_trans h1
        (SDELKhProves.box_mono (SDELKhProves.imp_trans hk_split hweaken))
    exact SDELKhProves.or_elim hα_left (SDELKhProves.finOr_elim hk_right)

/-- List form of $\mathsf{BKD}$:
`⊢ □(K̂ α ∨ ⋁_{γ ∈ l} K γ) ↔ α ∨ ⋁_{γ ∈ l} K(α ∨ γ)`. -/
theorem sdelkh_bkd_list (α : IntFormula P) (l : List (IntFormula P)) :
    SDELKhProves
      ((DELKhFormula.box
        ((DELKhFormula.ofIntFormula α).kHat.or
          (.listOr (l.map fun γ ↦ .k (.ofIntFormula γ))))).biimp
        ((DELKhFormula.ofIntFormula α).or
          (.listOr (l.map fun γ ↦ .k (.ofIntFormula (α.or γ)))))) := by
  have hL : SDELKhProves
      ((DELKhFormula.finOr fun i : Fin l.length ↦ .k (.ofIntFormula l[i])).biimp
        (.listOr (l.map fun γ ↦ .k (.ofIntFormula γ)))) :=
    SDELKhProves.finOr_getElem_biimp_listOr_map l fun γ ↦ .k (.ofIntFormula γ)
  have hR : SDELKhProves
      ((DELKhFormula.finOr fun i : Fin l.length ↦ .k (.ofIntFormula (α.or l[i]))).biimp
        (.listOr (l.map fun γ ↦ .k (.ofIntFormula (α.or γ))))) :=
    SDELKhProves.finOr_getElem_biimp_listOr_map l fun γ ↦ .k (.ofIntFormula (α.or γ))
  have h1 := SDELKhProves.box_congr
    (SDELKhProves.or_congr (SDELKhProves.biimp_refl (DELKhFormula.ofIntFormula α).kHat)
      (SDELKhProves.biimp_symm hL))
  have h2 := sdelkh_bkd l.length α (fun i ↦ l[i])
  have h3 := SDELKhProves.or_congr (SDELKhProves.biimp_refl (DELKhFormula.ofIntFormula α)) hR
  exact SDELKhProves.biimp_trans h1 (SDELKhProves.biimp_trans h2 h3)

/-- **$\mathsf{hKINV}$**: `⊢ □ K̂ α ↔ α`, obtained as the `n = 0`
instance of $\mathsf{BKD}$. -/
theorem sdelkh_hKInv (α : IntFormula P) :
    SDELKhProves
      ((DELKhFormula.box (DELKhFormula.ofIntFormula α).kHat).biimp (.ofIntFormula α)) := by
  have h0 := sdelkh_bkd 0 α Fin.elim0
  rw [DELKhFormula.finOr_zero, DELKhFormula.finOr_zero] at h0
  have hdropL : SDELKhProves
      ((DELKhFormula.box (DELKhFormula.ofIntFormula α).kHat).biimp
        (.box ((DELKhFormula.ofIntFormula α).kHat.or .bot))) :=
    SDELKhProves.box_congr (.taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or, DELKhFormula.propEval_bot]
      cases DELKhFormula.propEval v (DELKhFormula.ofIntFormula α).kHat <;> decide)
  have hdropR : SDELKhProves
      (((DELKhFormula.ofIntFormula α).or .bot).biimp (.ofIntFormula α)) :=
    .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or, DELKhFormula.propEval_bot]
      cases DELKhFormula.propEval v (.ofIntFormula α) <;> decide
  exact SDELKhProves.biimp_trans hdropL (SDELKhProves.biimp_trans h0 hdropR)

end ReductionAxioms

/-! ### Syntactic Derivations of $\mathsf{KKhN}$, $\mathsf{KhDNp}$, and $\mathsf{KhND}_k$
(Section 4, L1476–1552) -/

section SyntacticDerivations

variable {P : Type u}

/-- **$\mathsf{KKhN}$ (L1480, proof L1495–1502)**: `⊢ K ¬α → Kh ¬α` in $\mathsf{SDELKh}$. -/
theorem sdelkh_kKhN (α : IntFormula P) :
    SDELKhProves ((DELKhFormula.k (.ofIntFormula α.neg)).imp (.kh α.neg)) := by
  have h106 : SDELKhProves ((DELKhFormula.kh α).imp (.ofIntFormula α)) :=
    SDELKhProves.imp_trans (.khK α) (.tK (.ofIntFormula α))
  have h107 : SDELKhProves ((DELKhFormula.ofIntFormula α).neg.imp (DELKhFormula.kh α).neg) :=
    SDELKhProves.contrapose h106
  have h108 : SDELKhProves
      ((DELKhFormula.box (.ofIntFormula α.neg)).imp (.box (DELKhFormula.kh α).neg)) := by
    rw [DELKhFormula.ofIntFormula_neg]
    exact SDELKhProves.box_mono h107
  have h109 : SDELKhProves
      ((DELKhFormula.ofIntFormula α.neg).imp (.box (DELKhFormula.kh α).neg)) :=
    SDELKhProves.imp_trans (.per α.neg) h108
  have h110 : SDELKhProves
      ((DELKhFormula.k (.ofIntFormula α.neg)).imp (.k (.box (DELKhFormula.kh α).neg))) :=
    SDELKhProves.k_mono h109
  have hbot : SDELKhProves
      ((DELKhFormula.kh α).neg.biimp ((DELKhFormula.kh α).imp (.kh (.bot : IntFormula P)))) := by
    have hbot' := SDELKhProves.biimp_symm (SDELKhProves.khBot (P := P))
    rw [DELKhFormula.neg_def]
    exact SDELKhProves.imp_congr (SDELKhProves.biimp_refl (.kh α)) hbot'
  have h111 := SDELKhProves.imp_trans h110
    (SDELKhProves.biimp_mp (SDELKhProves.k_congr (SDELKhProves.box_congr hbot)))
  exact SDELKhProves.imp_trans h111 (SDELKhProves.biimp_mpr (.khImp α .bot))

/-- Negated know-how reduction: `⊢ Kh ¬α ↔ K ¬α` in $\mathsf{SDELKh}$. -/
theorem sdelkh_khNeg_biimp_kNeg (α : IntFormula P) :
    SDELKhProves ((DELKhFormula.kh α.neg).biimp (.k (.ofIntFormula α.neg))) :=
  SDELKhProves.biimp_intro (.khK α.neg) (sdelkh_kKhN α)

/-- **$\mathsf{KhDNp}$ (L1481, proof L1507–1514)**: `⊢ Kh (¬¬p → p)` in $\mathsf{SDELKh}$. -/
theorem sdelkh_khDNp (p : P) :
    SDELKhProves (.kh ((IntFormula.var p).neg.neg.imp (.var p))) := by
  have h100 : SDELKhProves ((DELKhFormula.ofIntFormula (IntFormula.var p).neg.neg).imp
      (.ofIntFormula (.var p))) := by
    rw [DELKhFormula.ofIntFormula_neg, DELKhFormula.ofIntFormula_neg,
      DELKhFormula.ofIntFormula_var]
    exact .taut fun v ↦ by
      simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_neg]
      cases DELKhFormula.propEval v (.var p) <;> decide
  have h102 : SDELKhProves ((DELKhFormula.k (.ofIntFormula (IntFormula.var p).neg.neg)).imp
      (.k (.ofIntFormula (.var p)))) :=
    SDELKhProves.k_mono h100
  have h105 : SDELKhProves ((DELKhFormula.kh (IntFormula.var p).neg.neg).imp (.kh (.var p))) :=
    SDELKhProves.imp_trans (.khK _) (SDELKhProves.imp_trans h102 (.kKhp p))
  exact SDELKhProves.rKhI h105

private lemma sdelkh_kh_bigOrFin_biimp {n : ℕ} (f : Fin (n + 1) → IntFormula P) :
    SDELKhProves ((DELKhFormula.kh (bigOrFin f)).biimp
      (.finOr fun i ↦ .kh (f i))) := by
  induction n with
  | zero =>
    rw [bigOrFin_zero, DELKhFormula.finOr_succ, DELKhFormula.finOr_zero]
    exact .taut fun v ↦ by
      simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or, DELKhFormula.propEval_bot]
      cases DELKhFormula.propEval v (.kh (f 0)) <;> decide
  | succ n ih =>
    rw [bigOrFin_succ, DELKhFormula.finOr_succ]
    exact SDELKhProves.biimp_trans (.khOr (f 0) _)
      (SDELKhProves.or_congr (SDELKhProves.biimp_refl _) (ih fun i ↦ f i.succ))

/-- **$\mathsf{KhND}_k$ (L1485, proof L1520–1551)**: for `k = n + 1 ≥ 1`,
`⊢ Kh ((¬α → ⋁_i ¬β_i) → ⋁_i (¬α → ¬β_i))` in $\mathsf{SDELKh}$. -/
theorem sdelkh_khND (n : ℕ) (α : IntFormula P) (β : Fin (n + 1) → IntFormula P) :
    SDELKhProves (.kh ((α.neg.imp (bigOrFin fun i ↦ (β i).neg)).imp
      (bigOrFin fun i ↦ α.neg.imp (β i).neg))) := by
  have h121 : SDELKhProves
      (((DELKhFormula.k (.ofIntFormula α)).or
          (.finOr fun i : Fin (n + 1) ↦ .k (.ofIntFormula (α.or (β i).neg)))).imp
        (.finOr fun i : Fin (n + 1) ↦
          (DELKhFormula.k (.ofIntFormula α)).or (.k (.ofIntFormula (α.or (β i).neg))))) :=
    SDELKhProves.or_elim
      (SDELKhProves.imp_trans
        (.taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
          cases DELKhFormula.propEval v (.k (.ofIntFormula α)) <;>
            cases DELKhFormula.propEval v (.k (.ofIntFormula (α.or (β 0).neg))) <;> decide)
        (SDELKhProves.finOr_le
          (fun i : Fin (n + 1) ↦
            (DELKhFormula.k (.ofIntFormula α)).or (.k (.ofIntFormula (α.or (β i).neg)))) 0))
      (SDELKhProves.finOr_elim fun i ↦ SDELKhProves.imp_trans
        (.taut fun v ↦ by
          simp only [DELKhFormula.propEval_imp, DELKhFormula.propEval_or]
          cases DELKhFormula.propEval v (.k (.ofIntFormula α)) <;>
            cases DELKhFormula.propEval v (.k (.ofIntFormula (α.or (β i).neg))) <;> decide)
        (SDELKhProves.finOr_le
          (fun j : Fin (n + 1) ↦
            (DELKhFormula.k (.ofIntFormula α)).or (.k (.ofIntFormula (α.or (β j).neg)))) i))
  have h122 := SDELKhProves.s5_k_or_finOr_k (.ofIntFormula α)
    (fun i : Fin (n + 1) ↦ .ofIntFormula (α.or (β i).neg))
  have h123 : ∀ i : Fin (n + 1), SDELKhProves
      ((DELKhFormula.k ((DELKhFormula.ofIntFormula α).or
          (.k (.ofIntFormula (α.or (β i).neg))))).biimp
        ((DELKhFormula.k (.ofIntFormula α)).or (.k (.ofIntFormula (α.or (β i).neg))))) :=
    fun i ↦ SDELKhProves.s5_k_or_k (.ofIntFormula α) (.ofIntFormula (α.or (β i).neg))
  have h124 := SDELKhProves.imp_trans (SDELKhProves.biimp_mp h122)
    (SDELKhProves.imp_trans h121 (SDELKhProves.biimp_mpr (SDELKhProves.finOr_congr h123)))
  have h125 := sdelkh_bkd (n + 1) α (fun i ↦ (β i).neg)
  have h126 : ∀ i : Fin (n + 1), SDELKhProves
      ((DELKhFormula.box ((DELKhFormula.ofIntFormula α).kHat.or
          (.k (.ofIntFormula (β i).neg)))).biimp
        ((DELKhFormula.ofIntFormula α).or (.k (.ofIntFormula (α.or (β i).neg))))) := by
    intro i
    have hb1 := sdelkh_bkd 1 α (fun _ ↦ (β i).neg)
    have hL : SDELKhProves
        ((DELKhFormula.box ((DELKhFormula.ofIntFormula α).kHat.or
            (.k (.ofIntFormula (β i).neg)))).biimp
          (.box ((DELKhFormula.ofIntFormula α).kHat.or
            (.finOr fun _ : Fin 1 ↦ .k (.ofIntFormula (β i).neg))))) :=
      SDELKhProves.box_congr (SDELKhProves.or_congr (SDELKhProves.biimp_refl _)
        (by
          rw [DELKhFormula.finOr_succ, DELKhFormula.finOr_zero]
          exact .taut fun v ↦ by
            simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or,
              DELKhFormula.propEval_bot]
            cases DELKhFormula.propEval v (.k (.ofIntFormula (β i).neg)) <;> decide))
    have hR : SDELKhProves
        (((DELKhFormula.ofIntFormula α).or
            (.finOr fun _ : Fin 1 ↦ .k (.ofIntFormula (α.or (β i).neg)))).biimp
          ((DELKhFormula.ofIntFormula α).or (.k (.ofIntFormula (α.or (β i).neg))))) :=
      SDELKhProves.or_congr (SDELKhProves.biimp_refl _)
        (by
          rw [DELKhFormula.finOr_succ, DELKhFormula.finOr_zero]
          exact .taut fun v ↦ by
            simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_or,
              DELKhFormula.propEval_bot]
            cases DELKhFormula.propEval v (.k (.ofIntFormula (α.or (β i).neg))) <;> decide)
    exact SDELKhProves.biimp_trans hL (SDELKhProves.biimp_trans hb1 hR)
  have hboxL : SDELKhProves
      ((DELKhFormula.k (.box ((DELKhFormula.k (.ofIntFormula α.neg)).imp
          (.finOr fun i ↦ .k (.ofIntFormula (β i).neg))))).biimp
        (.k ((DELKhFormula.ofIntFormula α).or
          (.finOr fun i ↦ .k (.ofIntFormula (α.or (β i).neg)))))) := by
    have hkHatImp : SDELKhProves
        (((DELKhFormula.k (.ofIntFormula α.neg)).imp
            (.finOr fun i ↦ .k (.ofIntFormula (β i).neg))).biimp
          ((DELKhFormula.ofIntFormula α).kHat.or
            (.finOr fun i ↦ .k (.ofIntFormula (β i).neg)))) := by
      rw [DELKhFormula.kHat_def, DELKhFormula.ofIntFormula_neg]
      exact .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_imp, DELKhFormula.propEval_or,
          DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v (.k (DELKhFormula.ofIntFormula α).neg) <;>
          cases DELKhFormula.propEval v (.finOr fun i ↦ .k (.ofIntFormula (β i).neg)) <;> decide
    exact SDELKhProves.k_congr (SDELKhProves.biimp_trans (SDELKhProves.box_congr hkHatImp) h125)
  have hboxR : SDELKhProves
      ((DELKhFormula.finOr fun i : Fin (n + 1) ↦ .k (.box
          ((DELKhFormula.k (.ofIntFormula α.neg)).imp (.k (.ofIntFormula (β i).neg))))).biimp
        (.finOr fun i : Fin (n + 1) ↦
          .k ((DELKhFormula.ofIntFormula α).or (.k (.ofIntFormula (α.or (β i).neg)))))) := by
    refine SDELKhProves.finOr_congr fun i ↦ ?_
    have hkHatImp : SDELKhProves
        (((DELKhFormula.k (.ofIntFormula α.neg)).imp (.k (.ofIntFormula (β i).neg))).biimp
          ((DELKhFormula.ofIntFormula α).kHat.or (.k (.ofIntFormula (β i).neg)))) := by
      rw [DELKhFormula.kHat_def, DELKhFormula.ofIntFormula_neg]
      exact .taut fun v ↦ by
        simp only [DELKhFormula.propEval_biimp, DELKhFormula.propEval_imp, DELKhFormula.propEval_or,
          DELKhFormula.propEval_neg]
        cases DELKhFormula.propEval v (.k (DELKhFormula.ofIntFormula α).neg) <;>
          cases DELKhFormula.propEval v (.k (.ofIntFormula (β i).neg)) <;> decide
    exact SDELKhProves.k_congr (SDELKhProves.biimp_trans (SDELKhProves.box_congr hkHatImp) (h126 i))
  have h128 := SDELKhProves.imp_trans (SDELKhProves.biimp_mp hboxL)
    (SDELKhProves.imp_trans h124 (SDELKhProves.biimp_mpr hboxR))
  have hnegα := sdelkh_khNeg_biimp_kNeg α
  have hnegβ : ∀ i : Fin (n + 1),
      SDELKhProves ((DELKhFormula.kh (β i).neg).biimp (.k (.ofIntFormula (β i).neg))) :=
    fun i ↦ sdelkh_khNeg_biimp_kNeg (β i)
  have hkhL : SDELKhProves
      ((DELKhFormula.k (.box ((DELKhFormula.kh α.neg).imp
          (.finOr fun i ↦ .kh (β i).neg)))).biimp
        (.k (.box ((DELKhFormula.k (.ofIntFormula α.neg)).imp
          (.finOr fun i ↦ .k (.ofIntFormula (β i).neg)))))) :=
    SDELKhProves.k_congr (SDELKhProves.box_congr
      (SDELKhProves.imp_congr hnegα (SDELKhProves.finOr_congr hnegβ)))
  have hkhR : SDELKhProves
      ((DELKhFormula.finOr fun i : Fin (n + 1) ↦
          .k (.box ((DELKhFormula.kh α.neg).imp (.kh (β i).neg)))).biimp
        (.finOr fun i : Fin (n + 1) ↦
          .k (.box ((DELKhFormula.k (.ofIntFormula α.neg)).imp
            (.k (.ofIntFormula (β i).neg)))))) :=
    SDELKhProves.finOr_congr fun i ↦ SDELKhProves.k_congr (SDELKhProves.box_congr
      (SDELKhProves.imp_congr hnegα (hnegβ i)))
  have h129 := SDELKhProves.imp_trans (SDELKhProves.biimp_mp hkhL)
    (SDELKhProves.imp_trans h128 (SDELKhProves.biimp_mpr hkhR))
  have hbig : SDELKhProves
      ((DELKhFormula.kh (bigOrFin fun i ↦ (β i).neg)).biimp
        (.finOr fun i ↦ .kh (β i).neg)) :=
    sdelkh_kh_bigOrFin_biimp fun i ↦ (β i).neg
  have h130L : SDELKhProves
      ((DELKhFormula.kh (α.neg.imp (bigOrFin fun i ↦ (β i).neg))).biimp
        (.k (.box ((DELKhFormula.kh α.neg).imp (.finOr fun i ↦ .kh (β i).neg))))) :=
    SDELKhProves.biimp_trans (.khImp _ _)
      (SDELKhProves.k_congr (SDELKhProves.box_congr
        (SDELKhProves.imp_congr (SDELKhProves.biimp_refl _) hbig)))
  have h130R : SDELKhProves
      ((DELKhFormula.finOr fun i : Fin (n + 1) ↦
          .k (.box ((DELKhFormula.kh α.neg).imp (.kh (β i).neg)))).biimp
        (.kh (bigOrFin fun i ↦ α.neg.imp (β i).neg))) :=
    SDELKhProves.biimp_trans
      (SDELKhProves.finOr_congr fun i ↦ SDELKhProves.biimp_symm (.khImp _ _))
      (SDELKhProves.biimp_symm (sdelkh_kh_bigOrFin_biimp fun i ↦ α.neg.imp (β i).neg))
  have h131 := SDELKhProves.imp_trans (SDELKhProves.biimp_mp h130L)
    (SDELKhProves.imp_trans h129 (SDELKhProves.biimp_mp h130R))
  exact SDELKhProves.rKhI h131

end SyntacticDerivations

end Papers.arxiv_2203_12253
