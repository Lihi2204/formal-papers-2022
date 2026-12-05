module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hammer, Zbyněk Křivka, "Practical
   Aspects of Membership Problem of Watson-Crick Context-free Grammars", arXiv:2209.03655,
   https://arxiv.org/abs/2209.03655, DOI: https://doi.org/10.4204/EPTCS.367.7. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03655.Grammars11to15
import Papers.arxiv_2209_03655.Grammars1to5

/-!
# Appendix B Test Grammars 18–20 and Formalization-Note Witnesses

Formalization of Grammars 18, 19, and 20 from Appendix B (`main.tex:671-694`) of Hammer and Křivka
(`arXiv:2209.03655`), including exact language characterizations, verification of the paper's
Grammar 18 examples, and compiling counterexamples for the Appendix B Grammar 19 formula
discrepancy.

## Main definitions

* `grammar18`, `grammar19`, `grammar20`: exact Lean encodings of Appendix B Grammars 18–20.
* `mkLRBlocks`: concatenation of `l^{nᵢ} r^{nᵢ}` blocks (`main.tex:676`).
* `rho19`, `rho20`: modified complementarity relations for Grammars 19 and 20.

## Main results

* `grammar18_language`, `grammar18_paper_examples`: `L(G₁₈)` consists of non-empty
  concatenations `l^{n₁} r^{n₁} ⋯ l^{nₖ} r^{nₖ}` with `n₁ ≥ ⋯ ≥ nₖ ≥ 1`, plus verification of
  the paper's examples `lllrrrlrlr ∈ L(G₁₈)`, `llrrlllrrr ∉ L(G₁₈)`, and `llrrlr ∈ L(G₁₈)`
  (`main.tex:676-678`).
* `grammar19_language`, `grammar19_counterexamples`: exact language
  `L(G₁₉) = { aⁿ cᵐ bⁿ | n ≥ 1 }` (`m ≥ 0`), together with counterexamples `[a,b,c] ∉ L(G₁₉)`,
  `[a,c,b] ∈ L(G₁₉)`, and `[a,b] ∈ L(G₁₉)` refuting the paper's `aⁿ bᵐ cⁿ` (`n, m ≥ 1`)
  formula (`main.tex:684`).
* `grammar20_language`: `L(G₂₀) = { aᵐ bⁿ cᵒ dᵖ | m, n, o, p ≥ 1 ∧ m + n = o + p }`
  (`main.tex:690`).
-/

public section

namespace Papers.arxiv_2209_03655

/-! ### 1. Grammar 18: Monotonically non-increasing `(lⁿ rⁿ)ᵏ` blocks (`main.tex:671-679`) -/

/-- Appendix B Grammar 18 (`main.tex:671-679`): `0=S, 1=A, 2=B`, `ρ = id`. -/
abbrev grammar18 : WKCFG Char where
  cfg :=
    { NT := Fin 3
      initial := 0
      rules :=
        { ⟨0, [.terminal (['l'], []), .nonterminal 0]⟩,
          ⟨0, [.terminal (['l'], []), .nonterminal 1]⟩,
          ⟨1, [.terminal (['r'], ['l']), .nonterminal 1]⟩,
          ⟨1, [.terminal (['r'], ['l']), .nonterminal 2]⟩,
          ⟨2, [.terminal (['l'], ['r']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], ['r']), .nonterminal 2]⟩,
          ⟨2, [.terminal ([], [])]⟩,
          ⟨2, [.nonterminal 1]⟩ } }
  rho := Eq
  rho_symm := fun _ _ h => h.symm

/-- Concatenation `l^{n₁} r^{n₁} ⋯ l^{nₖ} r^{nₖ}` for a list of block sizes `ns`
(`main.tex:676`). -/
@[expose] def mkLRBlocks : List ℕ → List Char
  | [] => []
  | n :: ns => List.replicate n 'l' ++ List.replicate n 'r' ++ mkLRBlocks ns

private def evalG18Phases : List (ℕ × ℕ × ℕ) → DSString Char
  | [] => ([], [])
  | (m, p, s) :: rest =>
    concatDS (List.replicate m 'r' ++ List.replicate p 'l',
              List.replicate m 'l' ++ List.replicate s 'r')
      (evalG18Phases rest)

private def validG18Phases (phases : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ phases, 1 ≤ t.1 ∧ t.2.1 ≤ t.2.2

private def g18Inv : Fin 3 → DSString Char → Prop
  | ⟨2, _⟩, q => ∃ p₀ s₀ : ℕ, ∃ phases : List (ℕ × ℕ × ℕ),
      p₀ ≤ s₀ ∧ validG18Phases phases ∧
      q = concatDS (List.replicate p₀ 'l', List.replicate s₀ 'r') (evalG18Phases phases)
  | ⟨1, _⟩, q => ∃ phases : List (ℕ × ℕ × ℕ),
      phases ≠ [] ∧ validG18Phases phases ∧ q = evalG18Phases phases
  | ⟨0, _⟩, q => ∃ n₀ : ℕ, ∃ phases : List (ℕ × ℕ × ℕ),
      1 ≤ n₀ ∧ phases ≠ [] ∧ validG18Phases phases ∧
      q = concatDS (List.replicate n₀ 'l', []) (evalG18Phases phases)

private theorem g18Phases_counts (phases : List (ℕ × ℕ × ℕ)) (hv : validG18Phases phases) :
    (evalG18Phases phases).1.count 'r' = (evalG18Phases phases).2.count 'l' ∧
    (evalG18Phases phases).1.count 'l' +
      (phases.map (fun t => t.2.2 - t.2.1)).sum = (evalG18Phases phases).2.count 'r' := by
  induction phases with
  | nil => simp [evalG18Phases]
  | cons t rest ih =>
    rcases t with ⟨m, p, s⟩
    have ht := hv (m, p, s) List.mem_cons_self
    have ⟨h1, h2⟩ := ih fun x hx => hv x (List.mem_cons_of_mem _ hx)
    simp only [evalG18Phases, concatDS_fst, concatDS_snd, List.count_append, List.count_replicate,
      List.map_cons, List.sum_cons]
    have hlr : ('l' == 'r') = false := rfl
    have hrl : ('r' == 'l') = false := rfl
    simp only [beq_self_eq_true, ↓reduceIte, hlr, hrl, Bool.false_eq_true] at *
    omega

private theorem g18_solve_phases :
    ∀ k (n₀ : ℕ) (phases : List (ℕ × ℕ × ℕ)),
      phases.length = k →
      1 ≤ n₀ →
      phases ≠ [] →
      validG18Phases phases →
      List.replicate n₀ 'l' ++ (evalG18Phases phases).1 = (evalG18Phases phases).2 →
      ∃ ns : List ℕ, ns ≠ [] ∧ (∀ n ∈ ns, 1 ≤ n) ∧ ns.Pairwise (· ≥ ·) ∧
        ns.head? = some n₀ ∧ (evalG18Phases phases).2 = mkLRBlocks ns := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n₀ phases hlen hn₀ hne hv heq
    cases phases with
    | nil => exact absurd rfl hne
    | cons t rest =>
      rcases t with ⟨m, p, s⟩
      have ht := hv (m, p, s) List.mem_cons_self
      have hrest_v : validG18Phases rest := fun x hx => hv x (List.mem_cons_of_mem _ hx)
      dsimp only at ht
      simp only [evalG18Phases, concatDS_fst, concatDS_snd, List.append_assoc] at heq
      by_cases hs0 : s = 0
      · have hp0 : p = 0 := by omega
        subst hs0 hp0
        cases rest with
        | nil =>
          simp only [evalG18Phases, List.replicate_zero, List.append_nil] at heq
          have hcnt := congrArg (List.count 'r') heq
          simp only [List.count_append, List.count_replicate] at hcnt
          have : ('l' == 'r') = false := rfl
          simp only [beq_self_eq_true, ↓reduceIte, this, Bool.false_eq_true] at hcnt
          omega
        | cons t' rest' =>
          rcases t' with ⟨m', p', s'⟩
          have ht' := hrest_v (m', p', s') List.mem_cons_self
          dsimp only at ht'
          set merged : List (ℕ × ℕ × ℕ) := (m + m', p', s') :: rest'
          have hmv : validG18Phases merged := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨by omega, ht'.2⟩
            · exact hrest_v x (List.mem_cons_of_mem _ hx')
          have heval_eq :
              evalG18Phases merged = evalG18Phases ((m, 0, 0) :: (m', p', s') :: rest') := by
            simp only [merged, evalG18Phases, List.replicate_zero, List.append_nil,
              ← concatDS_assoc, concatDS_mk, List.replicate_add, List.append_assoc]
          have hsol := ih merged.length (by simp [merged, ← hlen]) n₀ merged rfl hn₀
            (by simp [merged]) hmv (by
              rw [heval_eq]
              simpa [evalG18Phases, concatDS_mk, List.append_assoc] using heq)
          obtain ⟨ns, h1, h2, h3, h4, h5⟩ := hsol
          exact ⟨ns, h1, h2, h3, h4, by rw [← h5, heval_eq]⟩
      · have hspos : 1 ≤ s := by omega
        have hhead_r : ∀ k' ≥ 1, ∀ tail x,
            (List.replicate k' 'r' ++ tail).head? = some x → x ≠ 'l' := by
          intro k' hk' tail x hx
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk'
          simp only [List.replicate_succ, List.cons_append, List.head?_cons,
            Option.some.injEq] at hx
          exact hx ▸ (by decide)
        obtain ⟨enm, heq'⟩ := replicate_append_eq_replicate_append
          (hhead_r m ht.1 _) (hhead_r s hspos _) heq
        subst enm
        by_cases hp0 : p = 0
        · subst hp0
          cases rest with
          | nil =>
            simp only [evalG18Phases, List.replicate_zero, List.append_nil] at heq'
            have hms : n₀ = s := by
              have := congrArg List.length heq'
              simpa using this
            subst hms
            refine ⟨[n₀], by simp, fun x hx => by simp at hx; omega, List.pairwise_singleton _ _,
              rfl, ?_⟩
            simp [evalG18Phases, mkLRBlocks]
          | cons t' rest' =>
            rcases t' with ⟨m', p', s'⟩
            have ht' := hrest_v (m', p', s') List.mem_cons_self
            dsimp only at ht'
            have hcnt_r := congrArg (List.count 'r') heq
            have hcnt_l := congrArg (List.count 'l') heq
            have hsum_eq :
                n₀ = (s - 0) +
                  (((m', p', s') :: rest').map (fun t => t.2.2 - t.2.1)).sum := by
              set ph := (n₀, 0, s) :: (m', p', s') :: rest'
              have h1 : (List.replicate n₀ 'l' ++ (evalG18Phases ph).1).count 'l' =
                  (evalG18Phases ph).2.count 'l' := by
                simpa [ph, evalG18Phases, concatDS_mk, List.append_assoc] using hcnt_l
              have h2 : (List.replicate n₀ 'l' ++ (evalG18Phases ph).1).count 'r' =
                  (evalG18Phases ph).2.count 'r' := by
                simpa [ph, evalG18Phases, concatDS_mk, List.append_assoc] using hcnt_r
              simp only [List.count_append, List.count_replicate] at h1 h2
              have hlr : ('l' == 'r') = false := rfl
              simp only [beq_self_eq_true, ↓reduceIte, hlr, Bool.false_eq_true, zero_add] at h1 h2
              have ⟨hc1, hc2⟩ := g18Phases_counts ph hv
              have hsum_ph : (ph.map (fun t => t.2.2 - t.2.1)).sum =
                  (s - 0) + (((m', p', s') :: rest').map (fun t => t.2.2 - t.2.1)).sum := rfl
              omega
            have heq'' : List.replicate (n₀ + m') 'r' ++
                (List.replicate p' 'l' ++ (evalG18Phases rest').1) =
                List.replicate s 'r' ++
                (List.replicate m' 'l' ++ List.replicate s' 'r' ++ (evalG18Phases rest').2) := by
              rw [List.replicate_add, List.append_assoc]
              simpa only [evalG18Phases, concatDS_fst, concatDS_snd, List.replicate_zero,
                List.nil_append, List.append_assoc] using heq'
            have hlt_s : n₀ + m' ≤ s := by
              by_contra hgt
              push Not at hgt
              have hlhs : (List.replicate (n₀ + m') 'r' ++
                  (List.replicate p' 'l' ++ (evalG18Phases rest').1))[s]? = some 'r' := by
                rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
                simp [hgt]
              have hrhs : (List.replicate s 'r' ++
                  (List.replicate m' 'l' ++ List.replicate s' 'r' ++ (evalG18Phases rest').2))[s]? =
                  some 'l' := by
                rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
                  List.append_assoc, List.getElem?_append_left (by simp; omega),
                  List.getElem?_replicate]
                simp [show m' ≠ 0 by omega]
              rw [heq''] at hlhs
              have : some 'r' = some 'l' := hlhs.symm.trans hrhs
              cases this
            omega
        · have hppos : 1 ≤ p := by omega
          cases rest with
          | nil =>
            simp only [evalG18Phases, List.append_nil] at heq'
            have hcnt := congrArg (List.count 'l') heq'
            simp only [List.count_append, List.count_replicate] at hcnt
            have : ('r' == 'l') = false := rfl
            simp only [beq_self_eq_true, ↓reduceIte, this, Bool.false_eq_true] at hcnt
            omega
          | cons t' rest' =>
            rcases t' with ⟨m', p', s'⟩
            have ht' := hrest_v (m', p', s') List.mem_cons_self
            dsimp only at ht'
            have hhead_l : ∀ k' ≥ 1, ∀ tail x,
                (List.replicate k' 'l' ++ tail).head? = some x → x ≠ 'r' := by
              intro k' hk' tail x hx
              obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk'
              simp only [List.replicate_succ, List.cons_append, List.head?_cons,
                Option.some.injEq] at hx
              exact hx ▸ (by decide)
            have heq_r : List.replicate n₀ 'r' ++
                (List.replicate p 'l' ++ (evalG18Phases ((m', p', s') :: rest')).1) =
                List.replicate s 'r' ++
                (List.replicate m' 'l' ++ (List.replicate s' 'r' ++ (evalG18Phases rest').2)) := by
              simpa [evalG18Phases, concatDS_mk, List.append_assoc] using heq'
            obtain ⟨ens, heq_rest⟩ := replicate_append_eq_replicate_append
              (hhead_l p hppos _) (hhead_l m' ht'.1 _) heq_r
            subst ens
            have hrec := ih ((m', p', s') :: rest').length (by simp [← hlen]) p
              ((m', p', s') :: rest') rfl hppos (by simp) hrest_v
              (by simpa [evalG18Phases, concatDS_mk, List.append_assoc] using heq_rest)
            obtain ⟨ns, hns_ne, hns_pos, hns_pw, hns_hd, hns_eq⟩ := hrec
            refine ⟨n₀ :: ns, by simp,
              fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hn₀) (hns_pos x),
              List.pairwise_cons.mpr ⟨?_, hns_pw⟩, rfl, ?_⟩
            · intro x hx
              cases ns with
              | nil => exact absurd rfl hns_ne
              | cons n₁ ns' =>
                simp only [List.head?_cons, Option.some.injEq] at hns_hd
                subst hns_hd
                rcases List.mem_cons.mp hx with rfl | hx'
                · omega
                · exact le_trans ((List.pairwise_cons.mp hns_pw).1 x hx') ht.2
            · simp only [evalG18Phases, concatDS_snd, mkLRBlocks, List.append_assoc] at hns_eq ⊢
              rw [hns_eq]

/-- **Exact language of Grammar 18 (`main.tex:671-679`)**: non-empty concatenations
`l^{n₁} r^{n₁} ⋯ l^{nₖ} r^{nₖ}` with monotonically non-increasing positive block sizes
`n₁ ≥ n₂ ≥ ⋯ ≥ nₖ ≥ 1`. -/
theorem grammar18_language (w : List Char) :
    w ∈ grammar18.language ↔
      ∃ ns : List ℕ, ns ≠ [] ∧ (∀ n ∈ ns, 1 ≤ n) ∧ ns.Pairwise (· ≥ ·) ∧ w = mkLRBlocks ns := by
  rw [WKCFG.mem_language_of_rho_eq (G := grammar18) rfl]
  constructor
  · intro hder
    have hP := derivesDS_induction (G := grammar18) g18Inv
      (fun r hr p hw => by
        simp only [WKCFG.rules_mk, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, ⟨p₁, _, ⟨n₀, phases, hn₀, hne, hv, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨n₀ + 1, phases, by omega, hne, hv,
            by simp [hp₁, ← concatDS_assoc, concatDS_mk, List.replicate_succ]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨phases, hne, hv, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨1, phases, le_rfl, hne, hv, by simp [hp₁]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨phases, hne, hv, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          cases phases with
          | nil => exact absurd rfl hne
          | cons t rest =>
            rcases t with ⟨m, p', s⟩
            have ht := hv (m, p', s) List.mem_cons_self
            refine ⟨(m + 1, p', s) :: rest, by simp, ?_, ?_⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨by omega, ht.2⟩
              · exact hv x (List.mem_cons_of_mem _ hx')
            · simp [hp₁, evalG18Phases, ← concatDS_assoc, concatDS_mk, List.replicate_succ]
        · obtain ⟨_, ⟨p₁, _, ⟨p₀, s₀, phases, hle, hv, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          refine ⟨(1, p₀, s₀) :: phases, by simp, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨le_rfl, hle⟩
            · exact hv x hx'
          · simp [hp₁, evalG18Phases, ← concatDS_assoc, concatDS_mk]
        · obtain ⟨_, ⟨p₁, _, ⟨p₀, s₀, phases, hle, hv, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨p₀ + 1, s₀ + 1, phases, by omega, hv,
            by simp [hp₁, ← concatDS_assoc, concatDS_mk, List.replicate_succ]⟩
        · obtain ⟨_, ⟨p₁, _, ⟨p₀, s₀, phases, hle, hv, hp₁⟩, rfl, rfl⟩, rfl⟩ := hw
          exact ⟨p₀, s₀ + 1, phases, by omega, hv,
            by simp [hp₁, ← concatDS_assoc, concatDS_mk, List.replicate_succ]⟩
        · obtain ⟨_, rfl, rfl⟩ := hw
          exact ⟨0, 0, [], le_rfl, by simp [validG18Phases], by simp [evalG18Phases]⟩
        · obtain ⟨p₁, _, ⟨phases, hne, hv, hp₁⟩, rfl, rfl⟩ := hw
          exact ⟨0, 0, phases, le_rfl, hv, by simp [hp₁]⟩)
      hder
    obtain ⟨n₀, phases, hn₀, hne, hv, heq⟩ := hP
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    simp only [List.nil_append] at hw2
    obtain ⟨ns, h1, h2, h3, -, h5⟩ := g18_solve_phases phases.length n₀ phases rfl hn₀ hne hv
      (hw1.symm.trans hw2)
    exact ⟨ns, h1, h2, h3, by rw [hw2, h5]⟩
  · rintro ⟨ns, hne, hpos, hpw, rfl⟩
    -- Build `B`-derivation for `mkLRBlocks` suffix, `A`-derivation, and `S`-derivation!
    have hB_pad : ∀ (p q : ℕ) (u v : List Char),
        grammar18.DerivesDS [.nonterminal 2] (u, v) →
        grammar18.DerivesDS [.nonterminal 2]
          (List.replicate p 'l' ++ u, List.replicate (p + q) 'r' ++ v) := by
      intro p q u v hbase
      induction p with
      | zero =>
        induction q with
        | zero => simpa using hbase
        | succ q ih =>
          simpa [concatDS_mk, List.replicate_succ] using WKCFG.derivesDS_of_rule (G := grammar18)
            (r := ⟨2, [.terminal ([], ['r']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ p ih =>
        rw [show p + 1 + q = (p + q) + 1 by omega]
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar18)
            (r := ⟨2, [.terminal (['l'], ['r']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA_step : ∀ (m : ℕ), 1 ≤ m → ∀ (u v : List Char),
        grammar18.DerivesDS [.nonterminal 2] (u, v) →
        grammar18.DerivesDS [.nonterminal 1]
          (List.replicate m 'r' ++ u, List.replicate m 'l' ++ v) := by
      intro m hm u v hbase
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
      clear hm
      induction m with
      | zero =>
        simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar18)
          (r := ⟨1, [.terminal (['r'], ['l']), .nonterminal 2]⟩) (by simp [WKCFG.rules_mk])
          (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
            WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hbase,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      | succ m ih =>
        simpa [concatDS_mk, List.replicate_succ] using
          WKCFG.derivesDS_of_rule (G := grammar18)
            (r := ⟨1, [.terminal (['r'], ['l']), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
    have hA_blocks : ∀ (n₁ : ℕ) (rest : List ℕ),
        1 ≤ n₁ → (∀ x ∈ rest, 1 ≤ x) → (n₁ :: rest).Pairwise (· ≥ ·) →
        grammar18.DerivesDS [.nonterminal 1]
          (List.replicate n₁ 'r' ++ mkLRBlocks rest, mkLRBlocks (n₁ :: rest)) := by
      intro n₁ rest
      induction rest generalizing n₁ with
      | nil =>
        intro hn₁ _ _
        have hBnil : grammar18.DerivesDS [.nonterminal 2] ([], []) :=
          WKCFG.derivesDS_of_rule (G := grammar18) (r := ⟨2, [.terminal ([], [])]⟩)
            (by simp [WKCFG.rules_mk]) (WKCFG.derivesDS_terminal_iff.mpr rfl)
        have hB := hB_pad 0 n₁ [] [] hBnil
        simpa [mkLRBlocks, List.append_assoc] using hA_step n₁ hn₁ _ _ hB
      | cons n₂ rest ih =>
        intro hn₁ hpos hpw
        have hn₂ : 1 ≤ n₂ := hpos n₂ List.mem_cons_self
        have hge : n₁ ≥ n₂ := (List.pairwise_cons.mp hpw).1 n₂ List.mem_cons_self
        have hA2 := ih n₂ hn₂ (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
          (List.pairwise_cons.mp hpw).2
        have hB2 : grammar18.DerivesDS [.nonterminal 2]
            (List.replicate n₂ 'r' ++ mkLRBlocks rest, mkLRBlocks (n₂ :: rest)) := by
          simpa [concatDS_mk] using WKCFG.derivesDS_of_rule (G := grammar18)
            (r := ⟨2, [.nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA2,
              WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩)
        have hB1 := hB_pad n₂ (n₁ - n₂) _ _ hB2
        have hsum : n₂ + (n₁ - n₂) = n₁ := by omega
        rw [hsum] at hB1
        simpa [mkLRBlocks, List.append_assoc] using hA_step n₁ hn₁ _ _ hB1
    cases ns with
    | nil => exact absurd rfl hne
    | cons n₁ rest =>
      have hn₁ := hpos n₁ List.mem_cons_self
      have hA := hA_blocks n₁ rest hn₁ (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hpw
      have hS : ∀ k ≥ 1, grammar18.DerivesDS [.nonterminal 0]
          (List.replicate k 'l' ++ List.replicate n₁ 'r' ++ mkLRBlocks rest,
           mkLRBlocks (n₁ :: rest)) := by
        intro k hk
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
        clear hk
        induction k with
        | zero =>
          simpa [concatDS_mk, List.append_assoc] using WKCFG.derivesDS_of_rule (G := grammar18)
            (r := ⟨0, [.terminal (['l'], []), .nonterminal 1]⟩) (by simp [WKCFG.rules_mk])
            (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
              WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, hA,
                WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
        | succ k ih =>
          simpa [concatDS_mk, List.replicate_succ, List.append_assoc] using
            WKCFG.derivesDS_of_rule (G := grammar18)
              (r := ⟨0, [.terminal (['l'], []), .nonterminal 0]⟩) (by simp [WKCFG.rules_mk])
              (WKCFG.derivesDS_cons_terminal_iff.mpr ⟨_,
                WKCFG.derivesDS_cons_nonterminal_iff.mpr ⟨_, _, ih,
                  WKCFG.derivesDS_nil_iff.mpr rfl, rfl⟩, rfl⟩)
      exact hS n₁ hn₁

/-- **Verification of the Grammar 18 examples (`main.tex:676-678`)**:
`lllrrrlrlr ∈ L(G₁₈)`, `llrrlllrrr ∉ L(G₁₈)`, and `llrrlr ∈ L(G₁₈)` (witnessing the paper's
remark that `L(G₁₈)` is NOT `(lⁿ rⁿ)ᵏ`). -/
theorem grammar18_paper_examples :
    ['l', 'l', 'l', 'r', 'r', 'r', 'l', 'r', 'l', 'r'] ∈ grammar18.language ∧
    ['l', 'l', 'r', 'r', 'l', 'l', 'l', 'r', 'r', 'r'] ∉ grammar18.language ∧
    ['l', 'l', 'r', 'r', 'l', 'r'] ∈ grammar18.language := by
  refine ⟨?_, ?_, ?_⟩
  · exact (grammar18_language _).mpr ⟨[3, 1, 1], by simp, by simp, by decide, rfl⟩
  · intro h
    obtain ⟨ns, hne, hpos, hpw, heq⟩ := (grammar18_language _).mp h
    cases ns with
    | nil => exact hne rfl
    | cons n₁ rest =>
      have hn₁ : 1 ≤ n₁ := hpos n₁ List.mem_cons_self
      have heq1 : List.replicate 2 'l' ++ ['r', 'r', 'l', 'l', 'l', 'r', 'r', 'r'] =
          List.replicate n₁ 'l' ++ (List.replicate n₁ 'r' ++ mkLRBlocks rest) := by
        simpa [mkLRBlocks, List.append_assoc] using heq
      have hhead_r : ∀ x, (List.replicate n₁ 'r' ++ mkLRBlocks rest).head? = some x → x ≠ 'l' := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn₁
        intro x hx
        simp only [List.replicate_succ, List.cons_append, List.head?_cons,
          Option.some.injEq] at hx
        exact hx ▸ (by decide)
      obtain ⟨hn₁_eq, htail⟩ := replicate_append_eq_replicate_append
        (fun x hx => by simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; decide)
        hhead_r heq1
      subst hn₁_eq
      simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at htail
      cases rest with
      | nil => simp [mkLRBlocks] at htail
      | cons n₂ rest' =>
        have hn₂ : 1 ≤ n₂ := hpos n₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hle2 : n₂ ≤ 2 := (List.pairwise_cons.mp hpw).1 n₂ List.mem_cons_self
        have heq2 : List.replicate 3 'l' ++ ['r', 'r', 'r'] =
            List.replicate n₂ 'l' ++ (List.replicate n₂ 'r' ++ mkLRBlocks rest') := by
          simpa [mkLRBlocks, List.append_assoc] using htail
        have hhead_r2 : ∀ x,
            (List.replicate n₂ 'r' ++ mkLRBlocks rest').head? = some x → x ≠ 'l' := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn₂
          intro x hx
          simp only [List.replicate_succ, List.cons_append, List.head?_cons,
            Option.some.injEq] at hx
          exact hx ▸ (by decide)
        obtain ⟨hn₂_eq, _⟩ := replicate_append_eq_replicate_append
          (fun x hx => by simp only [List.head?_cons, Option.some.injEq] at hx; subst hx; decide)
          hhead_r2 heq2
        omega
  · exact (grammar18_language _).mpr ⟨[2, 1], by simp, by simp, by decide, rfl⟩

/-! ### 2. Grammar 19: `aⁿ cᵐ bⁿ` (`n ≥ 1`, `main.tex:681-685`) -/

/-- Complementarity relation of Grammar 19 (`main.tex:682`):
`ρ₁₉ = id ∪ {(a,b), (b,a), (a,c), (c,a)}`. -/
@[expose] def rho19 (x y : Char) : Prop :=
  x = y ∨ (x = 'a' ∧ y = 'b') ∨ (x = 'b' ∧ y = 'a') ∨ (x = 'a' ∧ y = 'c') ∨ (x = 'c' ∧ y = 'a')

/-- Appendix B Grammar 19 (`main.tex:681-685`): identical rules to Grammar 13 (`grammar13CFG`)
with complementarity relation `rho19`. -/
abbrev grammar19 : WKCFG Char where
  cfg := grammar13CFG
  rho := rho19
  rho_symm := fun a b h => by
    unfold rho19 at h ⊢
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem inWKDomain_rho19_ac {u v : List Char}
    (hu : ∀ x ∈ u, x = 'a' ∨ x = 'c') (hv : ∀ x ∈ v, x = 'a' ∨ x = 'c')
    (hlen : u.length = v.length) : inWKDomain rho19 (u, v) := by
  induction u generalizing v with
  | nil =>
    have hv' : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hv'; simp
  | cons x u ih =>
    cases v with
    | nil => simp at hlen
    | cons y v =>
      rw [inWKDomain_cons]
      refine ⟨?_, ih (fun z hz => hu z (List.mem_cons_of_mem _ hz))
        (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (by simp at hlen; omega)⟩
      rcases hu x List.mem_cons_self with rfl | rfl <;>
        rcases hv y List.mem_cons_self with rfl | rfl <;> simp [rho19]

private theorem inWKDomain_rho19_refl (u : List Char) : inWKDomain rho19 (u, u) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [inWKDomain_cons]
    exact ⟨Or.inl rfl, ih⟩

/-- **Exact language of Grammar 19 (`main.tex:681-685`)**: `{ aⁿ cᵐ bⁿ | n ≥ 1, m ≥ 0 }`.
Note that the paper states `aⁿ bᵐ cⁿ` (`n, m ≥ 1`), which swaps `b` and `c` and omits `m = 0`
(see `grammar19_counterexamples`). -/
theorem grammar19_language (w : List Char) :
    w ∈ grammar19.language ↔
      ∃ n m : ℕ, n ≥ 1 ∧
        w = List.replicate n 'a' ++ List.replicate m 'c' ++ List.replicate n 'b' := by
  rw [WKCFG.mem_language_iff]
  constructor
  · rintro ⟨w₂, hder, -⟩
    obtain ⟨i, j, k, hi, hk, heq⟩ := (grammar13CFG_derivesDS_iff grammar19 rfl _).mp hder
    exact ⟨i, j, hi, (Prod.mk.inj heq).1⟩
  · rintro ⟨n, m, hn, rfl⟩
    refine ⟨List.replicate m 'a' ++ List.replicate n 'c' ++ List.replicate n 'b', ?_, ?_⟩
    · exact (grammar13CFG_derivesDS_iff grammar19 rfl _).mpr ⟨n, m, n, hn, hn, rfl⟩
    · have h1 := inWKDomain_rho19_ac
        (u := List.replicate n 'a' ++ List.replicate m 'c')
        (v := List.replicate m 'a' ++ List.replicate n 'c')
        (fun x hx => (List.mem_append.mp hx).elim
          (fun h => Or.inl (List.eq_of_mem_replicate h))
          (fun h => Or.inr (List.eq_of_mem_replicate h)))
        (fun x hx => (List.mem_append.mp hx).elim
          (fun h => Or.inl (List.eq_of_mem_replicate h))
          (fun h => Or.inr (List.eq_of_mem_replicate h)))
        (by simp; omega)
      have h2 := inWKDomain_rho19_refl (List.replicate n 'b')
      exact inWKDomain_append h1 h2

/-- **Formalization note witnesses for Grammar 19 (`main.tex:684`)**:
1. `"abc" ∉ L(G₁₉)` (refuting `aⁿ bᵐ cⁿ` for `n = m = 1`),
2. `"acb" ∈ L(G₁₉)` (confirming the actual symbol order `aⁿ cᵐ bⁿ`),
3. `"ab" ∈ L(G₁₉)` (confirming `m = 0` is accepted). -/
theorem grammar19_counterexamples :
    ['a', 'b', 'c'] ∉ grammar19.language ∧
    ['a', 'c', 'b'] ∈ grammar19.language ∧
    ['a', 'b'] ∈ grammar19.language := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨n, m, hn, heq⟩ := (grammar19_language _).mp h
    have hlast := congrArg List.getLast? heq
    have hnb : (List.replicate n 'b').getLast? = some 'b' := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [List.replicate_succ']
      simp
    have hne : List.replicate n 'b' ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ hne, hnb] at hlast
    simp at hlast
  · exact (grammar19_language _).mpr ⟨1, 1, le_rfl, rfl⟩
  · exact (grammar19_language _).mpr ⟨1, 0, le_rfl, rfl⟩

/-! ### 3. Grammar 20: `aᵐ bⁿ cᵒ dᵖ` (`m, n, o, p ≥ 1 ∧ m + n = o + p`, `main.tex:687-691`) -/

/-- Complementarity relation of Grammar 20 (`main.tex:688`):
`ρ₂₀ = id ∪ {(a,b), (b,a)}`. -/
@[expose] def rho20 (x y : Char) : Prop :=
  x = y ∨ (x = 'a' ∧ y = 'b') ∨ (x = 'b' ∧ y = 'a')

/-- Appendix B Grammar 20 (`main.tex:687-691`): identical rules to Grammar 14 (`grammar14CFG`)
with complementarity relation `rho20`. -/
abbrev grammar20 : WKCFG Char where
  cfg := grammar14CFG
  rho := rho20
  rho_symm := fun a b h => by
    unfold rho20 at h ⊢
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private def isABChar (c : Char) : Bool :=
  c == 'a' || c == 'b'

private theorem filter_isABChar_len_eq_of_rho20 {u v : List Char}
    (h : inWKDomain rho20 (u, v)) :
    (u.filter isABChar).length = (v.filter isABChar).length := by
  change List.Forall₂ rho20 u v at h
  induction h with
  | nil => rfl
  | @cons a b u v hab _ ih =>
    have hbool : isABChar a = isABChar b := by
      unfold rho20 at hab
      rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [List.filter_cons, hbool]
    cases isABChar b <;> simp [ih]

private theorem inWKDomain_rho20_ab {u v : List Char}
    (hu : ∀ x ∈ u, x = 'a' ∨ x = 'b') (hv : ∀ x ∈ v, x = 'a' ∨ x = 'b')
    (hlen : u.length = v.length) : inWKDomain rho20 (u, v) := by
  induction u generalizing v with
  | nil =>
    have hv' : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hv'; simp
  | cons x u ih =>
    cases v with
    | nil => simp at hlen
    | cons y v =>
      rw [inWKDomain_cons]
      refine ⟨?_, ih (fun z hz => hu z (List.mem_cons_of_mem _ hz))
        (fun z hz => hv z (List.mem_cons_of_mem _ hz)) (by simp at hlen; omega)⟩
      rcases hu x List.mem_cons_self with rfl | rfl <;>
        rcases hv y List.mem_cons_self with rfl | rfl <;> simp [rho20]

private theorem inWKDomain_rho20_refl (u : List Char) : inWKDomain rho20 (u, u) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [inWKDomain_cons]
    exact ⟨Or.inl rfl, ih⟩

/-- **Exact language of Grammar 20 (`main.tex:690`)**:
`{ aᵐ bⁿ cᵒ dᵖ | m, n, o, p ≥ 1 ∧ m + n = o + p }`. -/
theorem grammar20_language (w : List Char) :
    w ∈ grammar20.language ↔
      ∃ m n o p : ℕ, m ≥ 1 ∧ n ≥ 1 ∧ o ≥ 1 ∧ p ≥ 1 ∧ m + n = o + p ∧
        w = List.replicate m 'a' ++ List.replicate n 'b' ++
          List.replicate o 'c' ++ List.replicate p 'd' := by
  rw [WKCFG.mem_language_iff]
  constructor
  · rintro ⟨w₂, hder, hdom⟩
    obtain ⟨m, n, o, q, e, hm, hn, ho, hq, he, heq⟩ :=
      (grammar14CFG_derivesDS_iff grammar20 rfl _).mp hder
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj heq
    have hflt := filter_isABChar_len_eq_of_rho20 hdom
    rw [hw1, hw2] at hflt
    have hfilt_e : e.filter isABChar = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rcases he x hx with rfl | rfl <;> decide
    have hfilt_rep : ∀ (k : ℕ) (c : Char),
        (List.replicate k c).filter isABChar = if isABChar c then List.replicate k c else [] := by
      intro k c
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.filter_cons, ih]
        cases isABChar c <;> simp
    simp only [List.filter_append, hfilt_rep, hfilt_e, List.length_append,
      List.length_nil] at hflt
    have ha : isABChar 'a' = true := rfl
    have hb : isABChar 'b' = true := rfl
    have hc : isABChar 'c' = false := rfl
    have hd : isABChar 'd' = false := rfl
    simp only [ha, hb, hc, hd, ↓reduceIte, Bool.false_eq_true, List.length_replicate,
      List.length_nil] at hflt
    exact ⟨m, n, o, q, hm, hn, ho, hq, by omega, hw1⟩
  · rintro ⟨m, n, o, p, hm, hn, ho, hp, hsum, rfl⟩
    refine ⟨List.replicate o 'a' ++ List.replicate p 'b' ++
        (List.replicate o 'c' ++ List.replicate p 'd'), ?_, ?_⟩
    · exact (grammar14CFG_derivesDS_iff grammar20 rfl _).mpr
        ⟨m, n, o, p, List.replicate o 'c' ++ List.replicate p 'd', hm, hn, ho, hp,
          fun x hx => (List.mem_append.mp hx).elim
            (fun h => Or.inl (List.eq_of_mem_replicate h))
            (fun h => Or.inr (List.eq_of_mem_replicate h)), rfl⟩
    · have h1 := inWKDomain_rho20_ab
        (u := List.replicate m 'a' ++ List.replicate n 'b')
        (v := List.replicate o 'a' ++ List.replicate p 'b')
        (fun x hx => (List.mem_append.mp hx).elim
          (fun h => Or.inl (List.eq_of_mem_replicate h))
          (fun h => Or.inr (List.eq_of_mem_replicate h)))
        (fun x hx => (List.mem_append.mp hx).elim
          (fun h => Or.inl (List.eq_of_mem_replicate h))
          (fun h => Or.inr (List.eq_of_mem_replicate h)))
        (by simp; omega)
      have h2 := inWKDomain_rho20_refl (List.replicate o 'c' ++ List.replicate p 'd')
      have hcat := inWKDomain_append h1 h2
      simpa [concatDS_mk, List.append_assoc] using hcat

end Papers.arxiv_2209_03655
