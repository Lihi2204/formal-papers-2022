module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.BasicConcat
public import Papers.arxiv_2210_15642.KleeneStar

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Data.List.Sublists

/-!
# Generator languages `G_#` and `G` (Section 3, Step IV)

This module formalizes Step IV of Section 3 of Baumann–Ganardi–Thinniyam–Zetzsche:

* **Lemma `lem:replacement`** (`sigma1_ab_sep_star`): `Σ₁`-definability of `{ab, #}*` over
  `basicConsts A` (and hence over `{a, b, #}`) for pairwise distinct `a, b, #`.
* `genLangSep` (`G_# = {a^n b^n # | n ≥ 0}*`) and `genLang` (`G = {a^n b^n | n ≥ 0}*`).
* **Lemma `lem:generator`** (`sigma1_genLangSep`, `sigma1_genLang`): `Σ₁`-definability of `G_#`
  and `G` over `basicConsts A` (and hence over `A`) whenever `{a, b} ⊆ A` and `|A| ≥ 3`.
-/

public section

namespace Papers.arxiv_2210_15642

section StepFour

variable {A : Type*}

private theorem snoc_zero1_gen (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 0 = v 0 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 0

private theorem snoc_last1_gen (v : Fin 1 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 1 = w :=
  Fin.snoc_last (α := fun _ => List A) w v

/-- Language `{a^n b^n # | n ≥ 0}*` (`G_#`, Section 3, Step IV). -/
def genLangSep (a b sep : A) : Language A :=
  KStar.kstar ({ w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b ++ [sep] } : Language A)

/-- Language `{a^n b^n | n ≥ 0}*` (`G`, Section 3, Step IV). -/
def genLang (a b : A) : Language A :=
  KStar.kstar ({ w | ∃ n : ℕ, w = List.replicate n a ++ List.replicate n b } : Language A)

/-- Characterization of `G_# = {a^n b^n # | n ≥ 0}*` as flattened blocks. -/
theorem mem_genLangSep_iff (a b sep : A) (w : List A) :
    w ∈ genLangSep a b sep ↔
      ∃ ns : List ℕ,
        w = (ns.map fun n => List.replicate n a ++ List.replicate n b ++ [sep]).flatten := by
  let L : Language A := { u | ∃ n : ℕ, u = List.replicate n a ++ List.replicate n b ++ [sep] }
  change w ∈ KStar.kstar L ↔ _
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨xs, rfl, hxs⟩
    have hex : ∃ ns : List ℕ,
        xs = ns.map fun n => List.replicate n a ++ List.replicate n b ++ [sep] := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons x t ih =>
        obtain ⟨n, hn⟩ := hxs x List.mem_cons_self
        obtain ⟨ns, hns⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        exact ⟨n :: ns, by simp [hn, hns]⟩
    obtain ⟨ns, rfl⟩ := hex
    exact ⟨ns, rfl⟩
  · rintro ⟨ns, rfl⟩
    refine ⟨ns.map fun n => List.replicate n a ++ List.replicate n b ++ [sep], rfl, ?_⟩
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨n, rfl⟩

/-- Characterization of `G = {a^n b^n | n ≥ 0}*` as flattened blocks. -/
theorem mem_genLang_iff (a b : A) (w : List A) :
    w ∈ genLang a b ↔
      ∃ ns : List ℕ,
        w = (ns.map fun n => List.replicate n a ++ List.replicate n b).flatten := by
  let L : Language A := { u | ∃ n : ℕ, u = List.replicate n a ++ List.replicate n b }
  change w ∈ KStar.kstar L ↔ _
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨xs, rfl, hxs⟩
    have hex : ∃ ns : List ℕ,
        xs = ns.map fun n => List.replicate n a ++ List.replicate n b := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons x t ih =>
        obtain ⟨n, hn⟩ := hxs x List.mem_cons_self
        obtain ⟨ns, hns⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
        exact ⟨n :: ns, by simp [hn, hns]⟩
    obtain ⟨ns, rfl⟩ := hex
    exact ⟨ns, rfl⟩
  · rintro ⟨ns, rfl⟩
    refine ⟨ns.map fun n => List.replicate n a ++ List.replicate n b, rfl, ?_⟩
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨n, rfl⟩

private theorem kstar_append_mem {L : Language A} {u v : List A}
    (hu : u ∈ KStar.kstar L) (hv : v ∈ KStar.kstar L) : u ++ v ∈ KStar.kstar L := by
  rw [Language.mem_kstar] at hu hv ⊢
  obtain ⟨Lu, rfl, hLu⟩ := hu
  obtain ⟨Lv, rfl, hLv⟩ := hv
  refine ⟨Lu ++ Lv, by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with h1 | h2
  · exact hLu x h1
  · exact hLv x h2

private theorem replicate_mem_kstar_singleton {L : Language A} {c : A} (hc : [c] ∈ L) (n : ℕ) :
    List.replicate n c ∈ KStar.kstar L := by
  rw [Language.mem_kstar]
  refine ⟨List.replicate n [c], ?_, fun x hx => by rw [(List.mem_replicate.mp hx).2]; exact hc⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, ih]; rfl

private theorem joinSep_eq_flatten_map (sep : A) (bs : List (List A)) :
    joinSep sep bs = (bs.map (· ++ [sep])).flatten := by
  induction bs with
  | nil => simp
  | cons b t ih => simp [joinSep_cons, ih]

private theorem forall₂_replicate_right_iff {α β : Type*} {R : α → β → Prop}
    {l : List α} {n : ℕ} {b : β} :
    List.Forall₂ R l (List.replicate n b) ↔ l.length = n ∧ ∀ a ∈ l, R a b := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp
    | succ n => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.replicate_succ, List.forall₂_cons, ih]
      simp only [List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
      tauto

private theorem subword_pow_sep_ab_sep_mem [DecidableEq A] {a b sep : A}
    (hab : a ≠ b) (has : a ≠ sep) (hbs : b ≠ sep) (p q : ℕ) :
    ∀ (k : ℕ) (u : List A),
      u.Sublist (wordPow (List.replicate p sep ++ [a, b] ++ List.replicate q sep) k) →
      u.count a = k → u.count b = k →
      u ∈ KStar.kstar ({[a, b], [sep]} : Language A)
  | 0, u, hsub, _, _ => by
    simp only [wordPow_zero, List.sublist_nil] at hsub
    rw [hsub]; exact Language.nil_mem_kstar _
  | k + 1, u, hsub, hca, hcb => by
    let blk := List.replicate p sep ++ [a, b] ++ List.replicate q sep
    let rest := wordPow blk k
    have hblk_a : blk.count a = 1 := by
      simp [blk, List.count_append, List.count_replicate, has.symm, hab.symm]
    have hblk_b : blk.count b = 1 := by
      simp [blk, List.count_append, List.count_replicate, hbs.symm, hab]
    have hrest_a : rest.count a = k := by simp [rest, count_wordPow, hblk_a]
    have hrest_b : rest.count b = k := by simp [rest, count_wordPow, hblk_b]
    rw [wordPow_succ] at hsub
    have hsub' :
        u.Sublist (List.replicate p sep ++ (a :: b :: (List.replicate q sep ++ rest))) := by
      simpa [blk, rest, List.append_assoc] using hsub
    obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ := List.sublist_append_iff.mp hsub'
    have hu₁_sep : u₁ ∈ Subalphabet ({sep} : Set A) :=
      sublist_mem_subalphabet hu₁ ((mem_star_singleton_iff sep _).mpr ⟨p, rfl⟩)
    obtain ⟨p', rfl⟩ := (mem_star_singleton_iff sep u₁).mp hu₁_sep
    have hu₁_a : (List.replicate p' sep).count a = 0 := by simp [List.count_replicate, has.symm]
    have hu₁_b : (List.replicate p' sep).count b = 0 := by simp [List.count_replicate, hbs.symm]
    rw [List.count_append, hu₁_a, Nat.zero_add] at hca
    rw [List.count_append, hu₁_b, Nat.zero_add] at hcb
    cases hu₂ with
    | cons _ hskip =>
      have hle : u₂.count a ≤ (b :: (List.replicate q sep ++ rest)).count a := hskip.count_le a
      have hbc : (b :: (List.replicate q sep ++ rest)).count a = k := by
        simp [List.count_append, List.count_replicate, hab.symm, has.symm, hrest_a]
      omega
    | cons_cons _ hu₂' =>
      rename_i u₂t
      have hu₂t_a : u₂t.count a = k := by simpa [List.count_cons] using hca
      have hu₂t_b : u₂t.count b = k + 1 := by
        simpa [List.count_cons, beq_iff_eq, hab] using hcb
      cases hu₂' with
      | cons _ hskip =>
        have hle : u₂t.count b ≤ (List.replicate q sep ++ rest).count b := hskip.count_le b
        have hqc : (List.replicate q sep ++ rest).count b = k := by
          simp [List.count_append, List.count_replicate, hbs.symm, hrest_b]
        omega
      | cons_cons _ hu₃ =>
        rename_i u₃
        have hu₃_a : u₃.count a = k := by
          simpa [List.count_cons, beq_iff_eq, hab.symm] using hu₂t_a
        have hu₃_b : u₃.count b = k := by simpa [List.count_cons] using hu₂t_b
        obtain ⟨u₄, u₅, rfl, hu₄, hu₅⟩ := List.sublist_append_iff.mp hu₃
        have hu₄_sep : u₄ ∈ Subalphabet ({sep} : Set A) :=
          sublist_mem_subalphabet hu₄ ((mem_star_singleton_iff sep _).mpr ⟨q, rfl⟩)
        obtain ⟨q', rfl⟩ := (mem_star_singleton_iff sep u₄).mp hu₄_sep
        have hu₄_a : (List.replicate q' sep).count a = 0 := by simp [List.count_replicate, has.symm]
        have hu₄_b : (List.replicate q' sep).count b = 0 := by simp [List.count_replicate, hbs.symm]
        rw [List.count_append, hu₄_a, Nat.zero_add] at hu₃_a
        rw [List.count_append, hu₄_b, Nat.zero_add] at hu₃_b
        have hu₅_mem := subword_pow_sep_ab_sep_mem hab has hbs p q k u₅ hu₅ hu₃_a hu₃_b
        have hab_mem : [a, b] ∈ KStar.kstar ({[a, b], [sep]} : Language A) := by
          rw [Language.mem_kstar]
          exact ⟨[[a, b]], by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact Or.inl rfl⟩
        have hsep_p' := replicate_mem_kstar_singleton (L := ({[a, b], [sep]} : Language A))
          (Or.inr rfl) p'
        have hsep_q' := replicate_mem_kstar_singleton (L := ({[a, b], [sep]} : Language A))
          (Or.inr rfl) q'
        have hcat : List.replicate p' sep ++ a :: b :: (List.replicate q' sep ++ u₅) =
            List.replicate p' sep ++ ([a, b] ++ (List.replicate q' sep ++ u₅)) := by simp
        rw [hcat]
        exact kstar_append_mem hsep_p' (kstar_append_mem hab_mem (kstar_append_mem hsep_q' hu₅_mem))

private theorem exists_sep_ab_pow_of_mem_ab_sep_kstar {a b sep : A} :
    ∀ {u : List A}, u ∈ KStar.kstar ({[a, b], [sep]} : Language A) →
      u ∈ Subalphabet ({sep} : Set A) ∨
        ∃ m k : ℕ, 1 ≤ k ∧
          u.Sublist (wordPow (List.replicate m sep ++ [a, b] ++ List.replicate m sep) k) ∧
          ∀ [DecidableEq A], a ≠ b → a ≠ sep → b ≠ sep →
            proj ({a, b} : Set A) u = wordPow [a, b] k := by
  intro u hu
  rw [Language.mem_kstar] at hu
  obtain ⟨L, rfl, hL⟩ := hu
  induction L with
  | nil => exact Or.inl (nil_mem_subalphabet _)
  | cons x xs ih =>
    have hx := hL x List.mem_cons_self
    have hxs := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
    rcases hx with rfl | rfl
    · rcases hxs with hsep_xs | ⟨m, k, hk, hsub, hproj⟩
      · obtain ⟨r, hr⟩ := (mem_star_singleton_iff sep xs.flatten).mp hsep_xs
        refine Or.inr ⟨r, 1, le_rfl, ?_, ?_⟩
        · rw [List.flatten_cons, hr, wordPow_one]
          simp [List.append_assoc]
        · intro _ hab has hbs
          rw [List.flatten_cons, hr, proj_append, wordPow_one]
          have h1 : proj ({a, b} : Set A) [a, b] = [a, b] :=
            proj_eq_self_of_mem_subalphabet (mem_subalphabet_iff.mpr fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; exact hc)
          have h2 : proj ({a, b} : Set A) (List.replicate r sep) = [] := by
            clear h1 hr hsep_xs hL
            induction r with
            | zero => simp
            | succ r ihr =>
              rw [List.replicate_succ,
                show sep :: List.replicate r sep = [sep] ++ List.replicate r sep from rfl,
                proj_append, proj_singleton_of_not_mem (by simp [has.symm, hbs.symm]),
                List.nil_append, ihr]
          rw [h1, h2, List.append_nil]
      · refine Or.inr ⟨m, k + 1, by omega, ?_, ?_⟩
        · rw [List.flatten_cons, wordPow_succ]
          have h1 : [a, b].Sublist (List.replicate m sep ++ [a, b] ++ List.replicate m sep) :=
            (List.sublist_append_right (List.replicate m sep) [a, b]).trans
              (List.sublist_append_left _ _)
          exact h1.append hsub
        · intro _ hab has hbs
          rw [List.flatten_cons, proj_append, wordPow_succ, hproj hab has hbs]
          have h1 : proj ({a, b} : Set A) [a, b] = [a, b] :=
            proj_eq_self_of_mem_subalphabet (mem_subalphabet_iff.mpr fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; exact hc)
          rw [h1]
    · rcases hxs with hsep_xs | ⟨m, k, hk, hsub, hproj⟩
      · left
        rw [List.flatten_cons]
        exact append_mem_subalphabet.mpr ⟨singleton_mem_subalphabet.mpr rfl, hsep_xs⟩
      · refine Or.inr ⟨m + 1, k, hk, ?_, ?_⟩
        · rw [List.flatten_cons]
          cases k with
          | zero => omega
          | succ k' =>
            rw [wordPow_succ] at hsub ⊢
            have h1 : ([sep] ++ (List.replicate m sep ++ [a, b] ++ List.replicate m sep)).Sublist
                (List.replicate (m + 1) sep ++ [a, b] ++ List.replicate (m + 1) sep) := by
              rw [List.replicate_succ (n := m)]
              simp [List.append_assoc]
            have h2 :
                (wordPow (List.replicate m sep ++ [a, b] ++ List.replicate m sep) k').Sublist
                  (wordPow (List.replicate (m + 1) sep ++ [a, b] ++
                    List.replicate (m + 1) sep) k') := by
              refine wordPow_sublist_of_sublist ?_ k'
              have hle : (List.replicate m sep).Sublist (List.replicate (m + 1) sep) := by
                rw [List.replicate_succ']; exact List.sublist_append_left _ _
              exact (hle.append (List.Sublist.refl [a, b])).append hle
            have h3 : ([sep] ++ xs.flatten).Sublist
                ([sep] ++ (List.replicate m sep ++ [a, b] ++ List.replicate m sep) ++
                  wordPow (List.replicate m sep ++ [a, b] ++ List.replicate m sep) k') := by
              simpa [List.append_assoc] using (List.Sublist.refl [sep]).append hsub
            exact h3.trans (h1.append h2)
        · intro _ hab has hbs
          rw [List.flatten_cons, proj_append,
            proj_singleton_of_not_mem (by simp [has.symm, hbs.symm]), List.nil_append]
          exact hproj hab has hbs

/-- **Lemma `lem:replacement`** (Section 3, Step IV):
For pairwise distinct `a, b, sep ∈ A`, the language `{ab, #}*` is `Σ₁`-definable over
`basicConsts A` (and hence over `{a, b, #}`). -/
theorem sigma1_ab_sep_star [Finite A] {a b sep : A}
    (hab : a ≠ b) (has : a ≠ sep) (hbs : b ≠ sep) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ∈ KStar.kstar ({[a, b], [sep]} : Language A)) := by
  classical
  have := Fintype.ofFinite A
  have hcard : 3 ≤ Fintype.card A := by
    have : ({a, b, sep} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
    have hc3 : ({a, b, sep} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, has]), Finset.card_pair hbs]
    omega
  have hcard2 : 2 ≤ Fintype.card A := by omega
  have hSepAbSep : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        ∃ p q : ℕ, v 0 = List.replicate p sep ++ [a, b] ++ List.replicate q sep) := by
    let h := ((sigma1_subalphabet ({sep} : Set A)).comp (k := 4) ![1]).and
      (((sigma1_subalphabet ({sep} : Set A)).comp (k := 4) ![2]).and
        (((sigma1_append_const hcard2 [a, b]).comp (k := 4) ![1, 3]).and
          ((sigma1_concat hcard).comp (k := 4) ![3, 2, 0])))
    refine (h.exists_append (k := 1) (m := 3)).of_iff fun v => ?_
    constructor
    · rintro ⟨z, hz1, hz2, hz3, hcat⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 2 = z 1 from Fin.append_right v z 1,
        show Fin.append v z 3 = z 2 from Fin.append_right v z 2] at *
      obtain ⟨p, hp⟩ := (mem_star_singleton_iff sep (z 0)).mp hz1
      obtain ⟨q, hq⟩ := (mem_star_singleton_iff sep (z 1)).mp hz2
      exact ⟨p, q, by rw [hcat, hz3, hp, hq]⟩
    · rintro ⟨p, q, hv0⟩
      let z : Fin 3 → List A :=
        ![List.replicate p sep, List.replicate q sep, List.replicate p sep ++ [a, b]]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = List.replicate p sep from Fin.append_right v z 0,
        show Fin.append v z 2 = List.replicate q sep from Fin.append_right v z 1,
        show Fin.append v z 3 = List.replicate p sep ++ [a, b] from Fin.append_right v z 2]
      exact ⟨(mem_star_singleton_iff sep _).mpr ⟨p, rfl⟩,
        (mem_star_singleton_iff sep _).mpr ⟨q, rfl⟩, rfl, hv0⟩
  have hComm : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 ++ v 0 = v 0 ++ v 1) := by
    have h := ((sigma1_concat hcard).comp (k := 3) ![1, 0, 2]).and
      ((sigma1_concat hcard).comp (k := 3) ![0, 1, 2])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at h1 h2
      rw [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v] at h1 h2
      exact h1.symm.trans h2
    · intro heq
      let z := v 1 ++ v 0
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v]
      exact ⟨rfl, heq⟩
  have hProjEq : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => proj ({a, b} : Set A) (v 0) = proj ({a, b} : Set A) (v 1)) := by
    have h := ((sigma1_proj_eq hcard2 ({a, b} : Set A)).comp (k := 3) ![0, 2]).and
      ((sigma1_proj_eq hcard2 ({a, b} : Set A)).comp (k := 3) ![1, 2])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        at h1 h2
      simp only [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v] at h1 h2
      exact h1.symm.trans h2
    · intro heq
      let z := proj ({a, b} : Set A) (v 0)
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      simp only [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v]
      exact ⟨rfl, heq⟩
  have hMain := ((hSepAbSep.comp (k := 3) ![1]).and
    ((hComm.comp (k := 3) ![1, 2]).and
      ((SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (0 : Fin 3) 2).and
        (hProjEq.comp (k := 3) ![0, 2])))).exists_append (k := 1) (m := 2)
  refine ((sigma1_subalphabet ({sep} : Set A)).or hMain).of_iff fun v => ?_
  constructor
  · rintro (hsep_u | ⟨z, ⟨p, q, hvpq⟩, hcomm, hsub, hproj⟩)
    · obtain ⟨r, hr⟩ := (mem_star_singleton_iff sep (v 0)).mp hsep_u
      rw [hr]
      exact replicate_mem_kstar_singleton (Or.inr rfl) r
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 2 = z 1 from Fin.append_right v z 1] at *
      have hprim : IsPrimitive (z 0) := isPrimitive_of_count_eq_one (c := a) (by
        rw [hvpq]; simp [List.count_append, List.count_replicate, has.symm, hab.symm])
      obtain ⟨k, hk⟩ := (commute_primitive_iff hprim (z 1)).mp hcomm
      rw [hk, hvpq] at hsub hproj
      have hblk_a : (List.replicate p sep ++ [a, b] ++ List.replicate q sep).count a = 1 := by
        simp [List.count_append, List.count_replicate, has.symm, hab.symm]
      have hblk_b : (List.replicate p sep ++ [a, b] ++ List.replicate q sep).count b = 1 := by
        simp [List.count_append, List.count_replicate, hbs.symm, hab]
      have hca : (v 0).count a = k := by
        have := congrArg (List.count a) hproj
        rw [count_proj_of_mem (Or.inl rfl), count_proj_of_mem (Or.inl rfl),
          count_wordPow, hblk_a] at this
        simpa using this
      have hcb : (v 0).count b = k := by
        have := congrArg (List.count b) hproj
        rw [count_proj_of_mem (Or.inr rfl), count_proj_of_mem (Or.inr rfl),
          count_wordPow, hblk_b] at this
        simpa using this
      exact subword_pow_sep_ab_sep_mem hab has hbs p q k (v 0) hsub hca hcb
  · intro hv
    rcases exists_sep_ab_pow_of_mem_ab_sep_kstar hv with hsep_u | ⟨m, k, hk, hsub, hproj⟩
    · exact Or.inl hsep_u
    · right
      let blk := List.replicate m sep ++ [a, b] ++ List.replicate m sep
      let w := wordPow blk k
      let z : Fin 2 → List A := ![blk, w]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = blk from Fin.append_right v z 0,
        show Fin.append v z 2 = w from Fin.append_right v z 1]
      have hprim : IsPrimitive blk := isPrimitive_of_count_eq_one (c := a) (by
        simp [blk, List.count_append, List.count_replicate, has.symm, hab.symm])
      have hproj_blk : proj ({a, b} : Set A) blk = [a, b] := by
        have hrep_empty : proj ({a, b} : Set A) (List.replicate m sep) = [] := by
          clear hk hsub hproj hprim blk w z
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.replicate_succ,
              show sep :: List.replicate m sep = [sep] ++ List.replicate m sep from rfl,
              proj_append, proj_singleton_of_not_mem (by simp [has.symm, hbs.symm]),
              List.nil_append, ihm]
        have hab_self : proj ({a, b} : Set A) [a, b] = [a, b] :=
          proj_eq_self_of_mem_subalphabet (mem_subalphabet_iff.mpr fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; exact hc)
        rw [show blk = List.replicate m sep ++ [a, b] ++ List.replicate m sep from rfl,
          proj_append, proj_append, hrep_empty, hab_self, List.nil_append, List.append_nil]
      have hproj_w : proj ({a, b} : Set A) w = wordPow [a, b] k := by
        clear hk hsub hproj hprim z
        change proj ({a, b} : Set A) (wordPow blk k) = wordPow [a, b] k
        induction k with
        | zero => simp
        | succ k ihk => rw [wordPow_succ, wordPow_succ, proj_append, hproj_blk, ihk]
      exact ⟨⟨m, m, rfl⟩, (commute_primitive_iff hprim w).mpr ⟨k, rfl⟩, hsub,
        (hproj hab has hbs).trans hproj_w.symm⟩

private theorem mem_ab_sep_kstar_decomp_of_proj_joinSep [DecidableEq A] {a b sep : A}
    (hab : a ≠ b) (has : a ≠ sep) (hbs : b ≠ sep) :
    ∀ {v : List A}, v ∈ KStar.kstar ({[a, b], [sep]} : Language A) →
      ∀ {rs ss : List ℕ},
        proj ({a, sep} : Set A) v = joinSep sep (rs.map fun r => List.replicate r a) →
        proj ({b, sep} : Set A) v = joinSep sep (ss.map fun s => List.replicate s b) →
        rs = ss := by
  intro v hv
  rw [Language.mem_kstar] at hv
  obtain ⟨L, rfl, hL⟩ := hv
  have hblocks : ∃ (ts : List ℕ) (tail : ℕ),
      L.flatten = joinSep sep (ts.map fun t => wordPow [a, b] t) ++ wordPow [a, b] tail := by
    induction L with
    | nil => exact ⟨[], 0, by simp⟩
    | cons x xs ih =>
      obtain ⟨ts, tail, hflat⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
      rcases hL x List.mem_cons_self with rfl | rfl
      · cases ts with
        | nil =>
          refine ⟨[], tail + 1, ?_⟩
          simp only [List.flatten_cons, List.map_nil, joinSep_nil, List.nil_append, wordPow_succ]
            at hflat ⊢
          rw [hflat]
        | cons t0 ts' =>
          refine ⟨(t0 + 1) :: ts', tail, ?_⟩
          simp only [List.flatten_cons, List.map_cons, joinSep_cons, wordPow_succ,
            List.append_assoc] at hflat ⊢
          rw [hflat]
      · refine ⟨0 :: ts, tail, ?_⟩
        simp only [List.flatten_cons, List.map_cons, wordPow_zero, joinSep_cons, List.nil_append]
          at hflat ⊢
        rw [hflat, List.append_assoc]
  obtain ⟨ts, tail, hflat⟩ := hblocks
  have hproj_ab_a : ∀ t : ℕ, proj ({a, sep} : Set A) (wordPow [a, b] t) = List.replicate t a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [wordPow_succ, proj_append, ih, List.replicate_succ,
        show [a, b] = [a] ++ [b] from rfl, proj_append,
        proj_singleton_of_mem (Or.inl rfl),
        proj_singleton_of_not_mem (by simp [hab.symm, hbs]), List.append_nil, List.singleton_append]
  have hproj_ab_b : ∀ t : ℕ, proj ({b, sep} : Set A) (wordPow [a, b] t) = List.replicate t b := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [wordPow_succ, proj_append, ih, List.replicate_succ,
        show [a, b] = [a] ++ [b] from rfl, proj_append,
        proj_singleton_of_not_mem (by simp [hab, has]),
        proj_singleton_of_mem (Or.inl rfl), List.nil_append, List.singleton_append]
  have hsep_a : proj ({a, sep} : Set A) [sep] = [sep] := proj_singleton_of_mem (Or.inr rfl)
  have hsep_b : proj ({b, sep} : Set A) [sep] = [sep] := proj_singleton_of_mem (Or.inr rfl)
  have hproj_join_a : proj ({a, sep} : Set A) (joinSep sep (ts.map fun t => wordPow [a, b] t)) =
      joinSep sep (ts.map fun t => List.replicate t a) := by
    clear hflat hL
    induction ts with
    | nil => simp
    | cons t0 ts' ih =>
      simp only [List.map_cons, joinSep_cons, proj_append, hproj_ab_a, hsep_a, ih]
  have hproj_join_b : proj ({b, sep} : Set A) (joinSep sep (ts.map fun t => wordPow [a, b] t)) =
      joinSep sep (ts.map fun t => List.replicate t b) := by
    clear hflat hL hproj_join_a
    induction ts with
    | nil => simp
    | cons t0 ts' ih =>
      simp only [List.map_cons, joinSep_cons, proj_append, hproj_ab_b, hsep_b, ih]
  intro rs ss hrs hss
  rw [hflat, proj_append, hproj_join_a, hproj_ab_a] at hrs
  rw [hflat, proj_append, hproj_join_b, hproj_ab_b] at hss
  have htail0 : tail = 0 := by
    cases tail with
    | zero => rfl
    | succ k =>
      exfalso
      have hrev := congrArg List.reverse hrs
      rw [List.replicate_succ', ← List.append_assoc, List.reverse_append] at hrev
      cases hrs_rev : rs.reverse with
      | nil =>
        have hlen := congrArg List.length hrs
        have h1 : rs = [] := by
          have := congrArg List.reverse hrs_rev
          simpa using this
        subst h1; simp at hlen
      | cons rlast rinit =>
        have hrs_eq : rs = rinit.reverse ++ [rlast] := by
          have := congrArg List.reverse hrs_rev
          simpa using this
        rw [hrs_eq, List.map_append, List.map_singleton, joinSep_append, joinSep_cons, joinSep_nil,
          List.append_nil] at hrev
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.cons.injEq] at hrev
        exact has hrev.1
  subst htail0
  simp only [List.replicate_zero, List.append_nil] at hrs hss
  have hno_a : ∀ l : List ℕ, ∀ u ∈ l.map (fun r => List.replicate r a), sep ∉ u := by
    intro l u hu
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
    intro h; exact has (List.mem_replicate.mp h).2.symm
  have hno_b : ∀ l : List ℕ, ∀ u ∈ l.map (fun s => List.replicate s b), sep ∉ u := by
    intro l u hu
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hu
    intro h; exact hbs (List.mem_replicate.mp h).2.symm
  have hmap_a : ts.map (fun t => List.replicate t a) = rs.map (fun r => List.replicate r a) :=
    joinSep_injective (hno_a ts) (hno_a rs) hrs
  have hmap_b : ts.map (fun t => List.replicate t b) = ss.map (fun s => List.replicate s b) :=
    joinSep_injective (hno_b ts) (hno_b ss) hss
  have hts_rs : ts = rs := by
    have := congrArg (List.map List.length) hmap_a
    simpa [List.map_map, Function.comp_def] using this
  have hts_ss : ts = ss := by
    have := congrArg (List.map List.length) hmap_b
    simpa [List.map_map, Function.comp_def] using this
  exact hts_rs.symm.trans hts_ss

/-- **Lemma `lem:generator`** (Section 3, Step IV, `G_#` version):
For pairwise distinct `a, b, sep ∈ A`, `G_# = {a^n b^n # | n ≥ 0}*` is `Σ₁`-definable over
`basicConsts A` (and hence over `A`). -/
theorem sigma1_genLangSep [Finite A] {a b sep : A}
    (hab : a ≠ b) (has : a ≠ sep) (hbs : b ≠ sep) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ∈ genLangSep a b sep) := by
  classical
  have := Fintype.ofFinite A
  have hcard : 3 ≤ Fintype.card A := by
    have : ({a, b, sep} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
    have hc3 : ({a, b, sep} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, has]), Finset.card_pair hbs]
    omega
  have hcard2 : 2 ≤ Fintype.card A := by omega
  have hAstarBstarSep : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        ∃ r s : ℕ, v 0 = List.replicate r a ++ List.replicate s b ++ [sep]) := by
    let h := ((sigma1_subalphabet ({a} : Set A)).comp (k := 4) ![1]).and
      (((sigma1_subalphabet ({b} : Set A)).comp (k := 4) ![2]).and
        (((sigma1_concat hcard).comp (k := 4) ![1, 2, 3]).and
          ((sigma1_append_letter hcard2 sep).comp (k := 4) ![3, 0])))
    refine (h.exists_append (k := 1) (m := 3)).of_iff fun v => ?_
    constructor
    · rintro ⟨z, hz1, hz2, hcat, happ⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 2 = z 1 from Fin.append_right v z 1,
        show Fin.append v z 3 = z 2 from Fin.append_right v z 2] at *
      obtain ⟨r, hr⟩ := (mem_star_singleton_iff a (z 0)).mp hz1
      obtain ⟨s, hs⟩ := (mem_star_singleton_iff b (z 1)).mp hz2
      exact ⟨r, s, by rw [happ, hcat, hr, hs]⟩
    · rintro ⟨r, s, hv0⟩
      let z : Fin 3 → List A :=
        ![List.replicate r a, List.replicate s b, List.replicate r a ++ List.replicate s b]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = List.replicate r a from Fin.append_right v z 0,
        show Fin.append v z 2 = List.replicate s b from Fin.append_right v z 1,
        show Fin.append v z 3 = List.replicate r a ++ List.replicate s b from
          Fin.append_right v z 2]
      exact ⟨(mem_star_singleton_iff a _).mpr ⟨r, rfl⟩,
        (mem_star_singleton_iff b _).mpr ⟨s, rfl⟩, rfl, hv0⟩
  have hComm : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 2 → List A => v 1 ++ v 0 = v 0 ++ v 1) := by
    have h := ((sigma1_concat hcard).comp (k := 3) ![1, 0, 2]).and
      ((sigma1_concat hcard).comp (k := 3) ![0, 1, 2])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at h1 h2
      simp only [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v] at h1 h2
      exact h1.symm.trans h2
    · intro heq
      let z := v 1 ++ v 0
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      simp only [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v]
      exact ⟨rfl, heq⟩
  have hK : SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A =>
        ∃ ps : List (ℕ × ℕ),
          v 0 = joinSep sep (ps.map fun p => List.replicate p.1 a ++ List.replicate p.2 b)) := by
    let h := ((hAstarBstarSep.comp (k := 3) ![1]).and
      ((hComm.comp (k := 3) ![1, 2]).and
        ((SigmaDefinableWith.var_sublist (S := basicConsts A) (i := 1) (0 : Fin 3) 2).and
          ((sigma1_count_eq hcard2 sep sep).comp (k := 3) ![0, 2])))).exists_append
        (k := 1) (m := 2)
    refine h.of_iff fun v => ?_
    constructor
    · rintro ⟨z, ⟨r, s, hu⟩, hcomm, hsub, hcnt⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at *
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = z 0 from Fin.append_right v z 0,
        show Fin.append v z 2 = z 1 from Fin.append_right v z 1] at *
      have hprim : IsPrimitive (z 0) := isPrimitive_of_count_eq_one (c := sep) (by
        rw [hu]; simp [List.count_append, List.count_replicate, has, hbs])
      obtain ⟨m, hm⟩ := (commute_primitive_iff hprim (z 1)).mp hcomm
      rw [hm, hu, joinSep_replicate] at hsub hcnt
      have hno : ∀ u ∈ List.replicate m (List.replicate r a ++ List.replicate s b), sep ∉ u := by
        intro u hu'
        rw [(List.mem_replicate.mp hu').2]
        simp only [List.mem_append, List.mem_replicate, not_or, not_and]
        exact ⟨fun _ h => has h.symm, fun _ h => hbs h.symm⟩
      rw [count_joinSep sep hno] at hcnt
      obtain ⟨us, hus_eq, hno_us, hfa⟩ := exists_joinSep_of_sublist_of_count_eq hno hsub hcnt
      have hsub_all : ∀ u ∈ us, ∃ p : ℕ × ℕ, u = List.replicate p.1 a ++ List.replicate p.2 b := by
        intro u hu'
        have hsub' : u.Sublist (List.replicate r a ++ List.replicate s b) :=
          (forall₂_replicate_right_iff.mp hfa).2 u hu'
        have hab_sub : u ∈ Subalphabet ({a, b} : Set A) ∧ ¬ [b, a].Sublist u := by
          have h := (subalphabet_pair_no_ba_iff hab (List.replicate r a ++ List.replicate s b)).mpr
            ⟨r, s, rfl⟩
          exact ⟨sublist_mem_subalphabet hsub' h.1, fun hba => h.2 (hba.trans hsub')⟩
        obtain ⟨r', s', heq⟩ := (subalphabet_pair_no_ba_iff hab u).mp hab_sub
        exact ⟨(r', s'), heq⟩
      have hex_ps : ∃ ps : List (ℕ × ℕ),
          us = ps.map fun p => List.replicate p.1 a ++ List.replicate p.2 b := by
        clear hus_eq hno_us hfa hcnt hsub hm hcomm hu hprim
        induction us with
        | nil => exact ⟨[], rfl⟩
        | cons u t ih =>
          obtain ⟨p, hp⟩ := hsub_all u List.mem_cons_self
          obtain ⟨ps, hps⟩ := ih fun x hx => hsub_all x (List.mem_cons_of_mem _ hx)
          exact ⟨p :: ps, by simp [hp, hps]⟩
      obtain ⟨ps, rfl⟩ := hex_ps
      exact ⟨ps, hus_eq⟩
    · rintro ⟨ps, hv0⟩
      let R := (ps.map Prod.fst).foldr max 0
      let S := (ps.map Prod.snd).foldr max 0
      have hR : ∀ p ∈ ps, p.1 ≤ R := by
        intro p hp
        dsimp only [R]
        clear hv0
        induction ps with
        | nil => simp at hp
        | cons q t ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_max_left _ _
          · exact (ih hp').trans (le_max_right _ _)
      have hS : ∀ p ∈ ps, p.2 ≤ S := by
        intro p hp
        dsimp only [S]
        clear hv0 hR
        induction ps with
        | nil => simp at hp
        | cons q t ih =>
          simp only [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_max_left _ _
          · exact (ih hp').trans (le_max_right _ _)
      let blk := List.replicate R a ++ List.replicate S b ++ [sep]
      let w := wordPow blk ps.length
      let z : Fin 2 → List A := ![blk, w]
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      rw [show Fin.append v z 0 = v 0 from Fin.append_left v z 0,
        show Fin.append v z 1 = blk from Fin.append_right v z 0,
        show Fin.append v z 2 = w from Fin.append_right v z 1]
      have hprim : IsPrimitive blk := isPrimitive_of_count_eq_one (c := sep) (by
        simp [blk, List.count_append, List.count_replicate, has, hbs])
      have hfa : List.Forall₂ List.Sublist
          (ps.map fun p => List.replicate p.1 a ++ List.replicate p.2 b)
          (List.replicate ps.length (List.replicate R a ++ List.replicate S b)) := by
        refine forall₂_replicate_right_iff.mpr ⟨by simp, fun u hu => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
        have ha_sub : (List.replicate p.1 a).Sublist (List.replicate R a) :=
          (replicate_sublist_iff a p.1 _).mpr (by simp [hR p hp])
        have hb_sub : (List.replicate p.2 b).Sublist (List.replicate S b) :=
          (replicate_sublist_iff b p.2 _).mpr (by simp [hS p hp])
        exact ha_sub.append hb_sub
      have hno_ps : ∀ u ∈ ps.map (fun p => List.replicate p.1 a ++ List.replicate p.2 b),
          sep ∉ u := by
        intro u hu
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu
        simp only [List.mem_append, List.mem_replicate, not_or, not_and]
        exact ⟨fun _ h => has h.symm, fun _ h => hbs h.symm⟩
      refine ⟨⟨R, S, rfl⟩, (commute_primitive_iff hprim w).mpr ⟨ps.length, rfl⟩, ?_, ?_⟩
      · rw [hv0, show w = wordPow blk ps.length from rfl, show blk = _ from rfl, joinSep_replicate]
        exact sublist_joinSep_of_forall₂ hfa
      · rw [hv0, count_joinSep sep hno_ps, List.length_map,
          show w = wordPow blk ps.length from rfl, count_wordPow]
        simp [blk, List.count_append, List.count_replicate, has, hbs]
  have hProjEqSet : ∀ B : Set A, [DecidablePred (· ∈ B)] →
      SigmaDefinableWith (basicConsts A) 1
        (fun v : Fin 2 → List A => proj B (v 0) = proj B (v 1)) := by
    intro B _
    have h := ((sigma1_proj_eq hcard2 B).comp (k := 3) ![0, 2]).and
      ((sigma1_proj_eq hcard2 B).comp (k := 3) ![1, 2])
    refine h.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨z, h1, h2⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        at h1 h2
      simp only [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v] at h1 h2
      exact h1.symm.trans h2
    · intro heq
      let z := proj B (v 0)
      refine ⟨z, ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      simp only [show Fin.snoc (α := fun _ => List A) v z 0 = v 0 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 0,
        show Fin.snoc (α := fun _ => List A) v z 1 = v 1 from
          Fin.snoc_castSucc (α := fun _ => List A) z v 1,
        show Fin.snoc (α := fun _ => List A) v z 2 = z from
          Fin.snoc_last (α := fun _ => List A) z v]
      exact ⟨rfl, heq⟩
  have hBody := (hK.comp (k := 2) ![0]).and
    (((sigma1_ab_sep_star hab has hbs).comp (k := 2) ![1]).and
      (((hProjEqSet ({a, sep} : Set A)).comp (k := 2) ![0, 1]).and
        ((hProjEqSet ({b, sep} : Set A)).comp (k := 2) ![0, 1])))
  refine hBody.exists_last.of_iff fun v => ?_
  have hsep_a : proj ({a, sep} : Set A) [sep] = [sep] := proj_singleton_of_mem (Or.inr rfl)
  have hsep_b : proj ({b, sep} : Set A) [sep] = [sep] := proj_singleton_of_mem (Or.inr rfl)
  have hproj_pair_a : ∀ ps : List (ℕ × ℕ),
      proj ({a, sep} : Set A)
          (joinSep sep (ps.map fun p => List.replicate p.1 a ++ List.replicate p.2 b)) =
        joinSep sep ((ps.map Prod.fst).map fun r => List.replicate r a) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p t ih =>
      have hb_empty : proj ({a, sep} : Set A) (List.replicate p.2 b) = [] := by
        clear ih
        induction p.2 with
        | zero => simp
        | succ n ihn =>
          rw [List.replicate_succ, show b :: List.replicate n b = [b] ++ List.replicate n b
            from rfl, proj_append, proj_singleton_of_not_mem (by simp [hab.symm, hbs]),
            List.nil_append, ihn]
      have ha_self : proj ({a, sep} : Set A) (List.replicate p.1 a) = List.replicate p.1 a :=
        proj_eq_self_of_mem_subalphabet (Subalphabet.mono (fun _ h => Or.inl h)
          ((mem_star_singleton_iff a _).mpr ⟨p.1, rfl⟩))
      simp only [List.map_cons, joinSep_cons, proj_append, ha_self, hb_empty, List.append_nil,
        hsep_a, ih]
  have hproj_pair_b : ∀ ps : List (ℕ × ℕ),
      proj ({b, sep} : Set A)
          (joinSep sep (ps.map fun p => List.replicate p.1 a ++ List.replicate p.2 b)) =
        joinSep sep ((ps.map Prod.snd).map fun s => List.replicate s b) := by
    intro ps
    induction ps with
    | nil => simp
    | cons p t ih =>
      have ha_empty : proj ({b, sep} : Set A) (List.replicate p.1 a) = [] := by
        clear ih
        induction p.1 with
        | zero => simp
        | succ n ihn =>
          rw [List.replicate_succ, show a :: List.replicate n a = [a] ++ List.replicate n a
            from rfl, proj_append, proj_singleton_of_not_mem (by simp [hab, has]),
            List.nil_append, ihn]
      have hb_self : proj ({b, sep} : Set A) (List.replicate p.2 b) = List.replicate p.2 b :=
        proj_eq_self_of_mem_subalphabet (Subalphabet.mono (fun _ h => Or.inl h)
          ((mem_star_singleton_iff b _).mpr ⟨p.2, rfl⟩))
      simp only [List.map_cons, joinSep_cons, proj_append, ha_empty, List.nil_append, hb_self,
        hsep_b, ih]
  constructor
  · rintro ⟨w, ⟨ps, hv0⟩, hw_ab, hpa, hpb⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc_zero1_gen, snoc_last1_gen] at hv0 hw_ab hpa hpb
    rw [hv0, hproj_pair_a] at hpa
    rw [hv0, hproj_pair_b] at hpb
    have heq_lists : ps.map Prod.fst = ps.map Prod.snd :=
      mem_ab_sep_kstar_decomp_of_proj_joinSep hab has hbs hw_ab hpa.symm hpb.symm
    rw [mem_genLangSep_iff]
    refine ⟨ps.map Prod.fst, ?_⟩
    rw [hv0, joinSep_eq_flatten_map, List.map_map, List.map_map]
    congr 1
    clear hv0 hw_ab hpa hpb hproj_pair_a hproj_pair_b
    induction ps with
    | nil => rfl
    | cons q t ih =>
      simp only [List.map_cons, List.cons.injEq] at heq_lists
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨by rw [heq_lists.1], ih heq_lists.2⟩
  · intro hv
    rw [mem_genLangSep_iff] at hv
    obtain ⟨ns, hv0⟩ := hv
    let ps : List (ℕ × ℕ) := ns.map fun n => (n, n)
    let w := joinSep sep (ns.map fun n => wordPow [a, b] n)
    refine ⟨w, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc_zero1_gen, snoc_last1_gen]
    have hv0' :
        v 0 = joinSep sep (ps.map fun p => List.replicate p.1 a ++ List.replicate p.2 b) := by
      rw [hv0, joinSep_eq_flatten_map, List.map_map, List.map_map]; rfl
    have hw_mem : w ∈ KStar.kstar ({[a, b], [sep]} : Language A) := by
      dsimp only [w]
      clear hv0 hv0'
      induction ns with
      | nil => simp [Language.nil_mem_kstar]
      | cons n t ih =>
        rw [List.map_cons, joinSep_cons]
        have hpow : wordPow [a, b] n ∈ KStar.kstar ({[a, b], [sep]} : Language A) := by
          clear ih
          induction n with
          | zero => rw [wordPow_zero]; exact Language.nil_mem_kstar _
          | succ n ihn =>
            rw [wordPow_succ]
            have hab_mem : [a, b] ∈ KStar.kstar ({[a, b], [sep]} : Language A) := by
              rw [Language.mem_kstar]
              exact ⟨[[a, b]], by simp, fun x hx => by
                rw [List.mem_singleton.mp hx]; exact Or.inl rfl⟩
            exact kstar_append_mem hab_mem ihn
        have hsep_mem : [sep] ∈ KStar.kstar ({[a, b], [sep]} : Language A) := by
          rw [Language.mem_kstar]
          exact ⟨[[sep]], by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact Or.inr rfl⟩
        exact kstar_append_mem (kstar_append_mem hpow hsep_mem) ih
    have hwa : proj ({a, sep} : Set A) w = joinSep sep (ns.map fun n => List.replicate n a) := by
      dsimp only [w]
      clear hv0 hv0' hw_mem
      induction ns with
      | nil => simp
      | cons n t ih =>
        have h1 : proj ({a, sep} : Set A) (wordPow [a, b] n) = List.replicate n a := by
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [wordPow_succ, proj_append, ihn, List.replicate_succ,
              show [a, b] = [a] ++ [b] from rfl, proj_append, proj_singleton_of_mem (Or.inl rfl),
              proj_singleton_of_not_mem (by simp [hab.symm, hbs]), List.append_nil,
              List.singleton_append]
        simp only [List.map_cons, joinSep_cons, proj_append, h1, hsep_a, ih]
    have hwb : proj ({b, sep} : Set A) w = joinSep sep (ns.map fun n => List.replicate n b) := by
      dsimp only [w]
      clear hv0 hv0' hw_mem hwa
      induction ns with
      | nil => simp
      | cons n t ih =>
        have h1 : proj ({b, sep} : Set A) (wordPow [a, b] n) = List.replicate n b := by
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [wordPow_succ, proj_append, ihn, List.replicate_succ,
              show [a, b] = [a] ++ [b] from rfl, proj_append,
              proj_singleton_of_not_mem (by simp [hab, has]),
              proj_singleton_of_mem (Or.inl rfl), List.nil_append, List.singleton_append]
        simp only [List.map_cons, joinSep_cons, proj_append, h1, hsep_b, ih]
    refine ⟨⟨ps, hv0'⟩, hw_mem, ?_, ?_⟩
    · rw [hv0', hproj_pair_a, hwa]; simp [ps, List.map_map, Function.comp_def]
    · rw [hv0', hproj_pair_b, hwb]; simp [ps, List.map_map, Function.comp_def]

/-- **Lemma `lem:generator`** (Section 3, Step IV):
For distinct `a, b ∈ A` with `|A| ≥ 3`, the generator language `G = {a^n b^n | n ≥ 0}*` is
`Σ₁`-definable over `basicConsts A` (and hence over `A`). -/
theorem sigma1_genLang [Fintype A] (hcard : 3 ≤ Fintype.card A) {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin 1 → List A => v 0 ∈ genLang a b) := by
  classical
  have hcard2 : 2 ≤ Fintype.card A := by omega
  obtain ⟨sep, hsep⟩ : ∃ sep : A, sep ∈ Finset.univ ∧ sep ∉ ({a, b} : Finset A) := by
    have hlt : ({a, b} : Finset A).card < Fintype.card A := by rw [Finset.card_pair hab]; omega
    exact Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsep
  have has : a ≠ sep := Ne.symm hsep.2.1
  have hbs : b ≠ sep := Ne.symm hsep.2.2
  have hBody := ((sigma1_genLangSep hab has hbs).comp (k := 2) ![1]).and
    ((sigma1_proj_eq hcard2 ({a, b} : Set A)).comp (k := 2) ![1, 0])
  refine hBody.exists_last.of_iff fun v => ?_
  have hsep_not : sep ∉ ({a, b} : Set A) := by simp [has.symm, hbs.symm]
  have hproj_blk : ∀ n : ℕ,
      proj ({a, b} : Set A) (List.replicate n a ++ List.replicate n b ++ [sep]) =
        List.replicate n a ++ List.replicate n b := by
    intro n
    have hab_sub : List.replicate n a ++ List.replicate n b ∈ Subalphabet ({a, b} : Set A) :=
      append_mem_subalphabet.mpr
        ⟨Subalphabet.mono (fun _ h => Or.inl h) ((mem_star_singleton_iff a _).mpr ⟨n, rfl⟩),
         Subalphabet.mono (fun _ h => Or.inr h) ((mem_star_singleton_iff b _).mpr ⟨n, rfl⟩)⟩
    rw [proj_append, proj_eq_self_of_mem_subalphabet hab_sub,
      proj_singleton_of_not_mem hsep_not, List.append_nil]
  have hproj_ns : ∀ ns : List ℕ,
      proj ({a, b} : Set A)
          (ns.map fun n => List.replicate n a ++ List.replicate n b ++ [sep]).flatten =
        (ns.map fun n => List.replicate n a ++ List.replicate n b).flatten := by
    intro ns
    induction ns with
    | nil => simp
    | cons n t ih =>
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
        proj_append, hproj_blk, ih]
  constructor
  · rintro ⟨w, hw, hproj⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc_zero1_gen, snoc_last1_gen] at hw hproj
    rw [mem_genLangSep_iff] at hw
    obtain ⟨ns, rfl⟩ := hw
    rw [mem_genLang_iff]
    exact ⟨ns, by rw [hproj, hproj_ns]⟩
  · intro hv
    rw [mem_genLang_iff] at hv
    obtain ⟨ns, hv0⟩ := hv
    let w := (ns.map fun n => List.replicate n a ++ List.replicate n b ++ [sep]).flatten
    refine ⟨w, ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc_zero1_gen, snoc_last1_gen]
    exact ⟨(mem_genLangSep_iff a b sep w).mpr ⟨ns, rfl⟩, by rw [hv0, hproj_ns]⟩

end StepFour

end Papers.arxiv_2210_15642
