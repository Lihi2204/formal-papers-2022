module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.NCMSwap

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Separation Lemmas for `NCM`, `F̂(NCM)`, and `F̂_NCM(Reg)`

This module establishes the two strict hierarchy separations witnessing the exact boundaries in
Section 4 (Corollary `main.tex:630` and Proposition `non-semi` `main.tex:638`) of Ibarra and
McQuillan, "Semilinearity of Families of Languages" (`arXiv:2212.01301`):

## Main definitions

- `abBlockLang`: `L_ab = ({ a^n b^n | n ≥ 1 })∗` over `Bool` (`false = a`, `true = b`).
- `abcBlockLang`: `K = { a^{n₁} b^{n₁} ⋯ a^{n_m} b^{n_m} c^{n₁+⋯+n_m} | m ≥ 1, n_i ≥ 1 }`
  over `Fin 3` (`0 = a`, `1 = b`, `2 = c`).

## Main results

- `abBlockLang_mem_aflClosure_ncm` and `abBlockLang_not_mem_ncmFamily`:
  `L_ab ∈ F̂(NCM) \ NCM`.
- `abcBlockLang_mem_aflNcmClosure_reg` and `abcBlockLang_not_mem_aflClosure_ncm`:
  `K ∈ F̂_NCM(Reg) \ F̂(NCM)`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Separation 1: `L_ab = ({ a^n b^n | n ≥ 1 })∗ ∈ F̂(NCM) \ NCM` -/

/-- The language `L_ab = ({ false^n true^n | n ≥ 1 })∗` over `Bool`. -/
def abBlockLang : Language Bool :=
  (singleBlockLang false true)∗

/-- `{ a^n b^n | n ≥ 1 }` belongs to `ncmFamily` for any distinct `a ≠ b` in a finite alphabet. -/
theorem singleBlockLang_mem_ncmFamily {A : Type} [Finite A] {a b : A} (hab : a ≠ b) :
    singleBlockLang a b ∈ ncmFamily.mem A := by
  -- Intersect `a⁺ b⁺` (regular) with `{ w | parikh w a = parikh w b }` (`NCM`).
  let R : Language A := ({[a]} : Language A) * ({[a]} : Language A)∗ *
      (({[b]} : Language A) * ({[b]} : Language A)∗)
  have hR_reg : R.IsRegular :=
    Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul (IsRegular.char a) (IsRegular.kstar (IsRegular.char a)))
      (Cslib.Language.IsRegular.mul (IsRegular.char b) (IsRegular.kstar (IsRegular.char b)))
  -- Build `{ w | parikh w a = parikh w b }` via `invHom` of `eqPairCounts_mem_ncmFamily`.
  classical
  let h : Language.Hom A (A ⊕ (Fin 1 × Bool)) := Language.Hom.lift fun x =>
    if x = a then [Sum.inr (0, false)]
    else if x = b then [Sum.inr (0, true)]
    else [Sum.inl x]
  have hpar_eq : ∀ w : List A,
      parikh (h w) (Sum.inr (0, false)) = parikh w a ∧
      parikh (h w) (Sum.inr (0, true)) = parikh w b := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons, parikh_append, Pi.add_apply, Pi.add_apply, ih.1, ih.2]
      rw [parikh_cons, Pi.add_apply, Pi.add_apply]
      by_cases hxa : x = a
      · subst hxa
        have hx : h [x] = [Sum.inr (0, false)] := by simp [h, Language.Hom.lift_eq_flatMap]
        rw [hx, parikh_singleton_self, parikh_singleton_self,
          parikh_singleton_ne (by simp), parikh_singleton_ne hab.symm]
        exact ⟨rfl, rfl⟩
      · by_cases hxb : x = b
        · subst hxb
          have hx : h [x] = [Sum.inr (0, true)] := by simp [h, hxa, Language.Hom.lift_eq_flatMap]
          rw [hx, parikh_singleton_self, parikh_singleton_self,
            parikh_singleton_ne (by simp), parikh_singleton_ne hab]
          exact ⟨rfl, rfl⟩
        · have hx : h [x] = [Sum.inl x] := by simp [h, hxa, hxb, Language.Hom.lift_eq_flatMap]
          have h1 : parikh [Sum.inl x] (Sum.inr (0, false) : A ⊕ (Fin 1 × Bool)) = 0 :=
            parikh_singleton_ne (by simp)
          have h2 : parikh [Sum.inl x] (Sum.inr (0, true) : A ⊕ (Fin 1 × Bool)) = 0 :=
            parikh_singleton_ne (by simp)
          rw [hx, h1, h2, parikh_singleton_ne (Ne.symm hxa), parikh_singleton_ne (Ne.symm hxb)]
          exact ⟨rfl, rfl⟩
  let E : Language (A ⊕ (Fin 1 × Bool)) :=
    { w | ∀ j : Fin 1, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) }
  have hE_ncm : E ∈ ncmFamily.mem (A ⊕ (Fin 1 × Bool)) := eqPairCounts_mem_ncmFamily A 1
  have hmem : E.preimage h ⊓ R ∈ ncmFamily.mem A :=
    isFullTrio_ncmFamily.interReg (isFullTrio_ncmFamily.invHom hE_ncm h) hR_reg
  have hchar_kstar : ∀ (c : A) (u : List A),
      u ∈ ({[c]} : Language A) * ({[c]} : Language A)∗ ↔ ∃ n ≥ 1, u = List.replicate n c := by
    intro c u
    simp only [Language.mem_mul, Language.mem_kstar]
    constructor
    · rintro ⟨_, rfl, _, ⟨ls, rfl, hls⟩, rfl⟩
      refine ⟨ls.length + 1, by omega, ?_⟩
      rw [List.replicate_succ, List.singleton_append]
      congr 1
      clear * - hls
      induction ls with
      | nil => simp
      | cons l ls ih =>
        rw [List.flatten_cons, hls l List.mem_cons_self, List.length_cons, List.replicate_succ,
          List.singleton_append, ih fun v hv => hls v (List.mem_cons_of_mem _ hv)]
    · rintro ⟨n, hn, rfl⟩
      cases n with
      | zero => omega
      | succ n =>
        refine ⟨[c], rfl, List.replicate n c, ⟨List.replicate n [c], ?_, fun s hs => by
          rw [List.mem_replicate] at hs; exact hs.2⟩, by rw [List.replicate_succ,
            List.singleton_append]⟩
        clear hn
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.replicate_succ (a := [c]), List.flatten_cons, ← ih, List.replicate_succ]; rfl
  have heq : singleBlockLang a b = E.preimage h ⊓ R := by
    ext w
    rw [mem_singleBlockLang_iff]
    simp only [Language.mem_inf, R, Language.mem_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨?_, List.replicate n a, (hchar_kstar a _).mpr ⟨n, hn, rfl⟩,
        List.replicate n b, (hchar_kstar b _).mpr ⟨n, hn, rfl⟩, rfl⟩
      rw [Language.mem_preimage]
      intro j
      rw [Fin.eq_zero j, (hpar_eq _).1, (hpar_eq _).2]
      simp only [parikh_append, Pi.add_apply, parikh_replicate, Pi.smul_apply, smul_eq_mul,
        parikh_singleton_self, parikh_singleton_ne hab, parikh_singleton_ne hab.symm,
        mul_one, mul_zero, add_zero, zero_add]
    · rintro ⟨hbal, u, hu, v, hv, rfl⟩
      rw [Language.mem_preimage] at hbal
      rcases (hchar_kstar a u).mp hu with ⟨n, hn, rfl⟩
      rcases (hchar_kstar b v).mp hv with ⟨m, hm, rfl⟩
      have h0 := hbal 0
      rw [(hpar_eq _).1, (hpar_eq _).2] at h0
      simp only [parikh_append, Pi.add_apply, parikh_replicate, Pi.smul_apply, smul_eq_mul,
        parikh_singleton_self, parikh_singleton_ne hab, parikh_singleton_ne hab.symm,
        mul_one, mul_zero, add_zero, zero_add] at h0
      subst h0
      exact ⟨n, hn, rfl⟩
  rw [heq]; exact hmem

theorem abBlockLang_mem_aflClosure_ncm :
    abBlockLang ∈ (aflClosure ncmFamily).mem Bool :=
  (isFullAFL_aflClosure ncmFamily).kstar
    (le_aflClosure ncmFamily Bool (singleBlockLang_mem_ncmFamily (by decide : false ≠ true)))

/-- `abBlockLang = ({ a^n b^n | n ≥ 1 })∗` is NOT accepted by any reversal-bounded multicounter
machine (`abBlockLang ∉ ncmFamily`). -/
theorem abBlockLang_not_mem_ncmFamily :
    abBlockLang ∉ ncmFamily.mem Bool := by
  intro hmem
  rcases mem_ncmFamily_iff.mp hmem with ⟨Q, hQ, k, M, hM⟩
  have : Fintype Q := Fintype.ofFinite Q
  let B : ℕ := (k * (3 * M.revBound + 2) + 1) * (Fintype.card Q * Fintype.card Q) +
    k * (3 * M.revBound + 2) + 1
  let lens : List ℕ := List.ofFn fun i : Fin B => i.1 + 1
  have hlen : lens.length = B := List.length_ofFn
  have hw_mem : [] ++ (lens.map fun n => List.replicate n false ++ List.replicate n true).flatten ++
      [] ∈ M.language := by
    rw [← hM, List.nil_append, List.append_nil]
    refine Language.mem_kstar.mpr ⟨lens.map fun n =>
      List.replicate n false ++ List.replicate n true, rfl, fun s hs => ?_⟩
    rcases List.mem_map.mp hs with ⟨n, hn, rfl⟩
    rcases List.mem_ofFn.mp hn with ⟨r, rfl⟩
    exact mem_singleBlockLang_iff.mpr ⟨r.1 + 1, by omega, rfl⟩
  obtain ⟨i, j, hij, hswap⟩ := ncm_exists_block_swap M false true lens (by omega) [] [] hw_mem
  rw [← hM] at hswap
  rcases Language.mem_kstar.mp hswap with ⟨ws, hws_flat, hws_mem⟩
  let pref := (lens.take i.1).map (fun n => List.replicate n false ++ List.replicate n true)
  let mid := ((lens.drop (i.1 + 1)).take (j.1 - i.1 - 1)).map
    (fun n => List.replicate n false ++ List.replicate n true)
  let suff := (lens.drop (j.1 + 1)).map (fun n => List.replicate n false ++ List.replicate n true)
  have hlens_get : ∀ t : Fin lens.length, lens[t] = t.1 + 1 := by
    intro t; simp only [lens, Fin.getElem_fin, List.getElem_ofFn]
  have hpref_last : pref.flatten = [] ∨ pref.flatten.getLast? ≠ some false := by
    by_cases hp0 : pref.flatten = []
    · exact Or.inl hp0
    · refine Or.inr ?_
      have hlast_t : ∀ (ls : List ℕ),
          ((ls.map fun n => List.replicate (n + 1) false ++ List.replicate (n + 1) true).flatten) =
            [] ∨
          ((ls.map fun n => List.replicate (n + 1) false ++ List.replicate (n +
            1) true).flatten).getLast? =
            some true := by
        intro ls
        induction ls with
        | nil => left; rfl
        | cons n ls ih =>
          rw [List.map_cons, List.flatten_cons]
          rcases ih with hnil | hsome
          · right
            rw [hnil, List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)]
            rw [List.getLast?_replicate]; simp
          · right
            have hne : (ls.map fun n =>
                List.replicate (n + 1) false ++ List.replicate (n + 1) true).flatten ≠ [] :=
              fun h => by rw [h] at hsome; simp at hsome
            rw [List.getLast?_append_of_ne_nil _ hne]
            exact hsome
      have hpref_eq : pref =
          ((lens.take i.1).map (· - 1)).map
            (fun n => List.replicate (n + 1) false ++ List.replicate (n + 1) true) := by
        simp only [pref, List.map_map]
        refine List.map_congr_left fun n hn => ?_
        have hn_mem : n ∈ lens := List.mem_of_mem_take hn
        rcases List.mem_ofFn.mp hn_mem with ⟨r, rfl⟩
        simp
      rw [hpref_eq] at hp0 ⊢
      rcases hlast_t ((lens.take i.1).map (· - 1)) with h0 | h1
      · exact absurd h0 hp0
      · rw [h1]; decide
  let tail : List Bool := mid.flatten ++ List.replicate lens[i] false ++
    List.replicate lens[j] true ++ suff.flatten
  have htail_head : tail = [] ∨ tail.head? ≠ some true := by
    refine Or.inr ?_
    by_cases hm0 : mid.flatten = []
    · simp only [tail, hm0, List.nil_append, List.append_assoc]
      rw [hlens_get i, List.replicate_succ, List.cons_append]
      simp
    · have hne : mid ≠ [] := fun h => hm0 (by simp [h])
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hmid_eq⟩
      have hb0_mem : b0 ∈ mid := hmid_eq ▸ List.mem_cons_self
      rcases List.mem_map.mp hb0_mem with ⟨n, hn, rfl⟩
      have hn_mem : n ∈ lens := List.mem_of_mem_drop (List.mem_of_mem_take hn)
      rcases List.mem_ofFn.mp hn_mem with ⟨r, rfl⟩
      simp only [tail, hmid_eq, List.flatten_cons, List.replicate_succ, List.cons_append,
        List.append_assoc, List.head?_cons]
      decide
  have hflat_eq : ws.flatten = pref.flatten ++ List.replicate lens[j] false ++
      List.replicate lens[i] true ++ tail := by
    rw [← hws_flat]
    simp only [tail, pref, mid, suff, List.nil_append, List.append_nil, List.append_assoc]
  have heq_ji := singleBlockLang_kstar_block_eq (by decide : false ≠ true) ws hws_mem
    pref.flatten tail lens[j] lens[i] (by rw [hlens_get j]; omega) (by rw [hlens_get i]; omega)
    hpref_last htail_head hflat_eq
  rw [hlens_get j, hlens_get i] at heq_ji
  omega

/-! ### Separation 2: `K =
  { a^{n₁} b^{n₁} ⋯ a^{n_m} b^{n_m} c^{n₁+⋯+n_m} } ∈ F̂_NCM(Reg) \ F̂(NCM)` -/

/-- The separating language
`K = { a^{n₁} b^{n₁} ⋯ a^{n_m} b^{n_m} c^{n₁+⋯+n_m} | m ≥ 1, n_i ≥ 1 }` over `Fin 3`
(`0 = a`, `1 = b`, `2 = c`), separating `F̂(NCM)` from `F̂_NCM(Reg) = F̂_NCM(RNCSA)`. -/
def abcBlockLang : Language (Fin 3) :=
  { w | ∃ (u : List (Fin 3)) (s : ℕ),
      u ∈ singleBlockLang (0 : Fin 3) 1 * (singleBlockLang (0 : Fin 3) 1)∗ ∧
      s = parikh u 0 ∧ w = u ++ List.replicate s 2 }

theorem abcBlockLang_mem_aflNcmClosure_reg :
    abcBlockLang ∈ (aflNcmClosure regFamily).mem (Fin 3) := by
  have hncm_le : ncmFamily ≤ aflNcmClosure regFamily := by
    intro α _ L hL
    have huniv : (⊤ : Language α) ∈ (aflNcmClosure regFamily).mem α :=
      le_aflNcmClosure regFamily α (mem_regFamily_iff.mpr IsRegular.top)
    have hinf := aflNcmClosure_inter_ncm huniv hL
    have heq : (⊤ : Language α) ⊓ L = L := by ext w; simp
    rwa [heq] at hinf
  have hab1 : singleBlockLang (0 : Fin 3) 1 ∈ (aflNcmClosure regFamily).mem (Fin 3) :=
    hncm_le (Fin 3) (singleBlockLang_mem_ncmFamily (by decide : (0 : Fin 3) ≠ 1))
  have hafl := isFullAFL_aflNcmClosure regFamily
  have habPlus : singleBlockLang (0 : Fin 3) 1 * (singleBlockLang (0 : Fin 3) 1)∗ ∈
      (aflNcmClosure regFamily).mem (Fin 3) :=
    hafl.concat hab1 (hafl.kstar hab1)
  have hcStar : ({[(2 : Fin 3)]} : Language (Fin 3))∗ ∈ (aflNcmClosure regFamily).mem (Fin 3) :=
    le_aflNcmClosure regFamily (Fin 3) (mem_regFamily_iff.mpr (IsRegular.kstar (IsRegular.char 2)))
  have hprod : (singleBlockLang (0 : Fin 3) 1 * (singleBlockLang (0 : Fin 3) 1)∗) *
      ({[(2 : Fin 3)]} : Language (Fin 3))∗ ∈ (aflNcmClosure regFamily).mem (Fin 3) :=
    hafl.concat habPlus hcStar
  -- Equal `0`-count and `2`-count in `ncmFamily`.
  let h : Language.Hom (Fin 3) (Fin 3 ⊕ (Fin 1 × Bool)) := Language.Hom.lift fun
    | 0 => [Sum.inr (0, false)]
    | 1 => [Sum.inl 1]
    | 2 => [Sum.inr (0, true)]
  have hpar : ∀ w : List (Fin 3),
      parikh (h w) (Sum.inr (0, false)) = parikh w 0 ∧
      parikh (h w) (Sum.inr (0, true)) = parikh w 2 := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [Language.Hom.map_cons, parikh_append, Pi.add_apply, Pi.add_apply, ih.1, ih.2]
      rw [parikh_cons, Pi.add_apply, Pi.add_apply]
      rcases x with ⟨_ | _ | _ | k, hk⟩
      · have hx : h [0] = [Sum.inr (0, false)] := by simp [h, Language.Hom.lift_eq_flatMap]
        change parikh (h [0]) (Sum.inr (0, false)) + parikh w 0 =
          parikh [(0 : Fin 3)] 0 + parikh w 0 ∧
          parikh (h [0]) (Sum.inr (0, true)) + parikh w 2 = parikh [(0 : Fin 3)] 2 + parikh w 2
        rw [hx, parikh_singleton_self, parikh_singleton_self,
          parikh_singleton_ne (by simp), parikh_singleton_ne (by decide)]
        exact ⟨rfl, rfl⟩
      · have hx : h [1] = [Sum.inl 1] := by simp [h, Language.Hom.lift_eq_flatMap]
        change parikh (h [1]) (Sum.inr (0, false)) + parikh w 0 =
          parikh [(1 : Fin 3)] 0 + parikh w 0 ∧
          parikh (h [1]) (Sum.inr (0, true)) + parikh w 2 = parikh [(1 : Fin 3)] 2 + parikh w 2
        have h1 : parikh [Sum.inl 1] (Sum.inr (0, false) : Fin 3 ⊕ (Fin 1 × Bool)) = 0 :=
          parikh_singleton_ne (by simp)
        have h2 : parikh [Sum.inl 1] (Sum.inr (0, true) : Fin 3 ⊕ (Fin 1 × Bool)) = 0 :=
          parikh_singleton_ne (by simp)
        rw [hx, h1, h2, parikh_singleton_ne (by decide : (0 : Fin 3) ≠ 1),
          parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 1)]
        exact ⟨rfl, rfl⟩
      · have hx : h [2] = [Sum.inr (0, true)] := by simp [h, Language.Hom.lift_eq_flatMap]
        change parikh (h [2]) (Sum.inr (0, false)) + parikh w 0 =
          parikh [(2 : Fin 3)] 0 + parikh w 0 ∧
          parikh (h [2]) (Sum.inr (0, true)) + parikh w 2 = parikh [(2 : Fin 3)] 2 + parikh w 2
        rw [hx, parikh_singleton_self, parikh_singleton_self,
          parikh_singleton_ne (by simp), parikh_singleton_ne (by decide)]
        exact ⟨rfl, rfl⟩
      · omega
  let E : Language (Fin 3 ⊕ (Fin 1 × Bool)) :=
    { w | ∀ j : Fin 1, parikh w (Sum.inr (j, false)) = parikh w (Sum.inr (j, true)) }
  have hEq02 : E.preimage h ∈ ncmFamily.mem (Fin 3) :=
    isFullTrio_ncmFamily.invHom (eqPairCounts_mem_ncmFamily (Fin 3) 1) h
  have hinter := aflNcmClosure_inter_ncm hprod hEq02
  have hc_iff : ∀ v : List (Fin 3), v ∈ ({[(2 : Fin 3)]} : Language (Fin 3))∗ ↔
      ∃ s : ℕ, v = List.replicate s 2 := by
    intro v
    rw [Language.mem_kstar]
    constructor
    · rintro ⟨ls, rfl, hls⟩
      refine ⟨ls.length, ?_⟩
      induction ls with
      | nil => simp
      | cons l ls ih =>
        rw [List.flatten_cons, hls l List.mem_cons_self, List.length_cons, List.replicate_succ,
          List.singleton_append, ih fun x hx => hls x (List.mem_cons_of_mem _ hx)]
    · rintro ⟨s, rfl⟩
      refine ⟨List.replicate s [2], ?_, fun x hx => by rw [List.mem_replicate] at hx; exact hx.2⟩
      induction s with
      | zero => simp
      | succ s ih =>
        rw [List.replicate_succ (a := [2]), List.flatten_cons, ← ih, List.replicate_succ]; rfl
  have hno2_ab : ∀ u : List (Fin 3),
      u ∈ singleBlockLang (0 : Fin 3) 1 * (singleBlockLang (0 : Fin 3) 1)∗ → parikh u 2 = 0 := by
    rintro u ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases mem_singleBlockLang_iff.mp hu₁ with ⟨n₁, _, rfl⟩
    have h1 : parikh (List.replicate n₁ (0 : Fin 3) ++ List.replicate n₁ 1) 2 = 0 := by
      simp only [parikh_append, Pi.add_apply, parikh_replicate, Pi.smul_apply, smul_eq_mul,
        parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 0),
        parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, add_zero]
    rcases Language.mem_kstar.mp hu₂ with ⟨ls, rfl, hls⟩
    have h2 : parikh ls.flatten 2 = 0 := by
      clear hu₂
      induction ls with
      | nil => simp
      | cons l ls ih =>
        rw [List.flatten_cons, parikh_append, Pi.add_apply,
          ih fun x hx => hls x (List.mem_cons_of_mem _ hx), add_zero]
        rcases mem_singleBlockLang_iff.mp (hls l List.mem_cons_self) with ⟨n, _, rfl⟩
        simp only [parikh_append, Pi.add_apply, parikh_replicate, Pi.smul_apply, smul_eq_mul,
          parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 0),
          parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, add_zero]
    rw [parikh_append, Pi.add_apply, h1, h2]
  have heq : abcBlockLang =
      ((singleBlockLang (0 : Fin 3) 1 * (singleBlockLang (0 : Fin 3) 1)∗) *
        ({[(2 : Fin 3)]} : Language (Fin 3))∗) ⊓ E.preimage h := by
    ext w
    simp only [abcBlockLang, Language.mem_inf, Language.mem_mul]
    constructor
    · rintro ⟨u, s, hu, rfl, rfl⟩
      refine ⟨⟨u, hu, List.replicate (parikh u 0) 2, (hc_iff _).mpr ⟨_, rfl⟩, rfl⟩, ?_⟩
      rw [Language.mem_preimage]
      intro j
      rw [Fin.eq_zero j, (hpar _).1, (hpar _).2, parikh_append, Pi.add_apply,
        Pi.add_apply, hno2_ab u hu, parikh_replicate, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, parikh_singleton_self,
        parikh_singleton_ne (by decide : (0 : Fin 3) ≠ 2)]
      simp
    · rintro ⟨⟨u, hu, v, hv, rfl⟩, hbal⟩
      rw [Language.mem_preimage] at hbal
      rcases (hc_iff v).mp hv with ⟨s, rfl⟩
      have h0 := hbal 0
      rw [(hpar _).1, (hpar _).2, parikh_append, Pi.add_apply, Pi.add_apply,
        hno2_ab u hu, parikh_replicate, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, parikh_singleton_self,
        parikh_singleton_ne (by decide : (0 : Fin 3) ≠ 2)] at h0
      simp only [mul_zero, add_zero, zero_add, mul_one] at h0
      exact ⟨u, s, hu, h0.symm, rfl⟩
  rw [heq]; exact hinter

/-- Every word in `abcBlockLang` satisfies `parikh w 0 + parikh w 1 = 2 * parikh w 2`. -/
private theorem abcBlockLang_parikh_balance {w : List (Fin 3)} (hw : w ∈ abcBlockLang) :
    parikh w 0 + parikh w 1 = 2 * parikh w 2 := by
  rcases hw with ⟨u, s, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl, rfl⟩
  rcases mem_singleBlockLang_iff.mp hu₁ with ⟨n₁, _, rfl⟩
  rcases Language.mem_kstar.mp hu₂ with ⟨ls, rfl, hls⟩
  have hsingle : ∀ n, parikh (List.replicate n (0 : Fin 3) ++ List.replicate n 1) 0 = n ∧
      parikh (List.replicate n (0 : Fin 3) ++ List.replicate n 1) 1 = n ∧
      parikh (List.replicate n (0 : Fin 3) ++ List.replicate n 1) 2 = 0 := fun n => by
    simp only [parikh_append, Pi.add_apply, parikh_replicate, Pi.smul_apply, smul_eq_mul,
      parikh_singleton_self,
      parikh_singleton_ne (by decide : (0 : Fin 3) ≠ 1),
      parikh_singleton_ne (by decide : (1 : Fin 3) ≠ 0),
      parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 0),
      parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 1),
      mul_one, mul_zero, add_zero, zero_add, and_self]
  have hls_bal : parikh ls.flatten 0 = parikh ls.flatten 1 ∧ parikh ls.flatten 2 = 0 := by
    clear hu₂
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rcases mem_singleBlockLang_iff.mp (hls l List.mem_cons_self) with ⟨n, _, rfl⟩
      rcases ih fun x hx => hls x (List.mem_cons_of_mem _ hx) with ⟨h01, h2⟩
      rw [List.flatten_cons]
      have hpa : ∀ c : Fin 3,
          parikh ((List.replicate n (0 : Fin 3) ++ List.replicate n 1) ++ ls.flatten) c =
            parikh (List.replicate n (0 : Fin 3) ++ List.replicate n 1) c + parikh ls.flatten c :=
        fun c => by rw [parikh_append, Pi.add_apply]
      rw [hpa 0, hpa 1, hpa 2, (hsingle n).1, (hsingle n).2.1, (hsingle n).2.2]
      omega
  simp only [parikh_append, Pi.add_apply, parikh_replicate, Pi.smul_apply, smul_eq_mul,
    parikh_singleton_self,
    parikh_singleton_ne (by decide : (0 : Fin 3) ≠ 1),
    parikh_singleton_ne (by decide : (1 : Fin 3) ≠ 0),
    parikh_singleton_ne (by decide : (0 : Fin 3) ≠ 2),
    parikh_singleton_ne (by decide : (1 : Fin 3) ≠ 2),
    parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 0),
    parikh_singleton_ne (by decide : (2 : Fin 3) ≠ 1),
    hls_bal.2]
  omega

/-- A word of the form `xPref ++ 0^p ++ 1^q ++ yTail ++ 2^totalA` with `p ≠ q`, `p, q ≥ 1`,
`2 ∉ xPref`, `2 ∉ yTail`, `xPref` not ending in `0`, and `yTail` not starting with `1`
cannot belong to `abcBlockLang`. -/
private theorem abcBlockLang_swapped_not_mem (xPref yTail : List (Fin 3)) (p q totalA : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hne : p ≠ q)
    (hx_no2 : ∀ x ∈ xPref, x ≠ (2 : Fin 3)) (hy_no2 : ∀ x ∈ yTail, x ≠ (2 : Fin 3))
    (hx_last : xPref = [] ∨ xPref.getLast? ≠ some 0)
    (hy_head : yTail = [] ∨ yTail.head? ≠ some 1) :
    xPref ++ List.replicate p 0 ++ List.replicate q 1 ++ yTail ++ List.replicate totalA 2 ∉
      abcBlockLang := by
  rintro ⟨u', s', hu'_mem, _, hfs'_u'⟩
  have hu'_kstar : u' ∈ (singleBlockLang (0 : Fin 3) 1)∗ := by
    rcases hu'_mem with ⟨u1, hu1, u2, hu2, rfl⟩
    rcases Language.mem_kstar.mp hu2 with ⟨ls, rfl, hls⟩
    exact Language.mem_kstar.mpr ⟨u1 :: ls, rfl, fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hu1
      · exact hls s hs⟩
  rcases Language.mem_kstar.mp hu'_kstar with ⟨ws, hws_flat, hws_mem⟩
  have hno2_u' : ∀ x ∈ u', x ≠ (2 : Fin 3) := by
    intro x hx
    rw [hws_flat] at hx
    rcases List.mem_flatten.mp hx with ⟨blk, hblk, hxblk⟩
    rcases mem_singleBlockLang_iff.mp (hws_mem blk hblk) with ⟨n, _, rfl⟩
    rcases List.mem_append.mp hxblk with h0 | h1
    · rw [List.eq_of_mem_replicate h0]; decide
    · rw [List.eq_of_mem_replicate h1]; decide
  let u_swapped : List (Fin 3) :=
    xPref ++ List.replicate p 0 ++ List.replicate q 1 ++ yTail
  have hno2_swapped : ∀ x ∈ u_swapped, x ≠ (2 : Fin 3) := by
    intro x hx
    simp only [u_swapped, List.mem_append] at hx
    rcases hx with ((h | h) | h) | h
    · exact hx_no2 x h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
    · exact hy_no2 x h
  have hu'_eq_swapped : u' = u_swapped := by
    have hboth : u' ++ List.replicate s' 2 = u_swapped ++ List.replicate totalA 2 := hfs'_u'.symm
    have htk1 : (u' ++ List.replicate s' 2).takeWhile (· != 2) = u' := by
      rw [List.takeWhile_append_of_pos (p := (· != 2)) (by
        intro x hx; simp [hno2_u' x hx])]
      cases s' with
      | zero => simp
      | succ s' => simp [List.replicate_succ]
    have htk2 : (u_swapped ++ List.replicate totalA 2).takeWhile (· != 2) = u_swapped := by
      rw [List.takeWhile_append_of_pos (p := (· != 2)) (by
        intro x hx; simp [hno2_swapped x hx])]
      cases totalA with
      | zero => simp
      | succ t => simp [List.replicate_succ]
    rw [← htk1, hboth, htk2]
  have hws_swapped : ws.flatten = xPref ++ List.replicate p 0 ++ List.replicate q 1 ++ yTail := by
    rw [← hws_flat, hu'_eq_swapped]
  exact hne (singleBlockLang_kstar_block_eq (by decide : (0 : Fin 3) ≠ 1) ws hws_mem
    xPref yTail p q hp hq hx_last hy_head hws_swapped)

/-- Auxiliary decomposition: `w ∈ wordSubst τ u` yields a list of factors `fs` of length `u.length`
with `fs[i] ∈ τ u[i]` and `fs.flatten = w`. -/
private theorem mem_wordSubst_iff_exists_factors {α β : Type} (τ : α → Language β) :
    ∀ (u : List α) (w : List β),
      w ∈ wordSubst τ u ↔
        ∃ (fs : List (List β)) (hlen : fs.length = u.length), fs.flatten = w ∧
          ∀ i : Fin u.length, fs[i.1]'(hlen.symm ▸ i.2) ∈ τ u[i] := by
  intro u
  induction u with
  | nil =>
    intro w
    rw [wordSubst_nil, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl, fun i => i.elim0⟩
    · rintro ⟨fs, hlen, rfl, _⟩
      cases fs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a u ih =>
    intro w
    rw [wordSubst_cons, Language.mem_mul]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨fs, hlen, hflat, hmem⟩ := (ih w₂).mp hw₂
      refine ⟨w₁ :: fs, by simp [hlen], by simp [hflat], fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa using hw₁
      | succ j => exact hmem j
    · rintro ⟨fs, hlen, rfl, hmem⟩
      cases fs with
      | nil => simp at hlen
      | cons w₁ fs' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨w₁, by simpa using hmem 0, fs'.flatten, (ih fs'.flatten).mpr
          ⟨fs', hlen, rfl, fun j => by simpa using hmem j.succ⟩, rfl⟩

/-- Helper finishing the contradiction in `abcBlockLang_not_mem_aflClosure_ncm`: swapping two
distinct blocks inside `midLens` inside `blocks` produces a word outside `abcBlockLang`. -/
private theorem abcBlockLang_finish_swap
    {B rMin rMax totalA : ℕ}
    (ia ja : Fin ((List.ofFn fun i : Fin B => i.1 + 1).drop rMin |>.take (rMax - rMin)).length)
    (hija : ia.1 < ja.1)
    {fs : List (List (Fin 3))} {j : ℕ} (hj : j < fs.length)
    {preJ postJ : List (Fin 3)}
    (hpre_full : (fs.take j).flatten ++ preJ ++
      ((((List.ofFn fun i : Fin B => i.1 + 1).drop rMin |>.take (rMax - rMin)).take ia.1).map
        fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1).flatten =
      (((List.ofFn fun i : Fin B => i.1 + 1).map
        fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1).take (rMin + ia.1)).flatten)
    (hpost_full : postJ ++ (fs.drop (j + 1)).flatten =
      (((List.ofFn fun i : Fin B => i.1 + 1).map
        fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1).drop rMax).flatten ++
      List.replicate totalA 2)
    (hw'_mem :
      let midLens := ((List.ofFn fun i : Fin B => i.1 + 1).drop rMin).take (rMax - rMin)
      let prefM := (midLens.take ia.1).map
        (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
      let midM := ((midLens.drop (ia.1 + 1)).take (ja.1 - ia.1 - 1)).map
        (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
      let suffM := (midLens.drop (ja.1 + 1)).map
        (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
      let fj' : List (Fin 3) := preJ ++ prefM.flatten ++
        List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
        midM.flatten ++
        List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
        suffM.flatten ++ postJ
      (fs.set j fj').flatten ∈ abcBlockLang) :
    False := by
  let lens : List ℕ := List.ofFn fun i : Fin B => i.1 + 1
  let blocks := lens.map fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1
  let midLens := (lens.drop rMin).take (rMax - rMin)
  let prefM := (midLens.take ia.1).map
    (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
  let midM := ((midLens.drop (ia.1 + 1)).take (ja.1 - ia.1 - 1)).map
    (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
  let suffM := (midLens.drop (ja.1 + 1)).map
    (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
  let fj' : List (Fin 3) := preJ ++ prefM.flatten ++
    List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
    midM.flatten ++
    List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
    suffM.flatten ++ postJ
  have hfs'_eq : (fs.set j fj').flatten =
      (fs.take j).flatten ++ fj' ++ (fs.drop (j + 1)).flatten := by
    simp only [List.set_eq_take_append_cons_drop, hj, ↓reduceIte,
      List.flatten_append, List.flatten_cons, List.append_assoc]
  let xPref := (blocks.take (rMin + ia.1)).flatten
  let yTail := midM.flatten ++ List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
    suffM.flatten ++ (blocks.drop rMax).flatten
  have hfs'_swapped : (fs.set j fj').flatten =
      xPref ++ List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
      yTail ++ List.replicate totalA 2 := by
    rw [hfs'_eq]
    change (fs.take j).flatten ++
        (preJ ++ prefM.flatten ++
          List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
          midM.flatten ++
          List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
          suffM.flatten ++ postJ) ++ (fs.drop (j + 1)).flatten = _
    have hreassoc : (fs.take j).flatten ++
        (preJ ++ prefM.flatten ++
          List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
          midM.flatten ++
          List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
          suffM.flatten ++ postJ) ++ (fs.drop (j + 1)).flatten =
        ((fs.take j).flatten ++ preJ ++ prefM.flatten) ++
          List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
          midM.flatten ++
          List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
          suffM.flatten ++ (postJ ++ (fs.drop (j + 1)).flatten) := by
      simp only [List.append_assoc]
    rw [hreassoc, hpre_full, hpost_full]
    simp only [xPref, yTail, blocks, lens, List.append_assoc]
  have hno2_blks : ∀ (ls : List ℕ) (x : Fin 3),
      x ∈ (ls.map fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1).flatten →
      x ≠ 2 := by
    intro ls x hx
    rcases List.mem_flatten.mp hx with ⟨blk, hblk, hxblk⟩
    rcases List.mem_map.mp hblk with ⟨n, _, rfl⟩
    rcases List.mem_append.mp hxblk with h0 | h1
    · rw [List.eq_of_mem_replicate h0]; decide
    · rw [List.eq_of_mem_replicate h1]; decide
  have hx_no2 : ∀ x ∈ xPref, x ≠ (2 : Fin 3) := by
    intro x hx
    rcases List.mem_flatten.mp hx with ⟨b, hb, hxb⟩
    exact hno2_blks lens x (List.mem_flatten.mpr ⟨b, List.mem_of_mem_take hb, hxb⟩)
  have hy_no2 : ∀ x ∈ yTail, x ≠ (2 : Fin 3) := by
    intro x hx
    simp only [yTail, List.mem_append] at hx
    rcases hx with (((h | h) | h) | h) | h
    · exact hno2_blks _ x h
    · rw [List.eq_of_mem_replicate h]; decide
    · rw [List.eq_of_mem_replicate h]; decide
    · exact hno2_blks _ x h
    · rcases List.mem_flatten.mp h with ⟨b, hb, hxb⟩
      exact hno2_blks lens x (List.mem_flatten.mpr ⟨b, List.mem_of_mem_drop hb, hxb⟩)
  have hmid_get : ∀ t : Fin midLens.length, midLens[t] = rMin + t.1 + 1 := by
    intro t
    simp only [midLens, lens, Fin.getElem_fin, List.getElem_take, List.getElem_drop,
      List.getElem_ofFn]
  have hxPref_last : xPref = [] ∨ xPref.getLast? ≠ some 0 := by
    by_cases hx0 : xPref = []
    · exact Or.inl hx0
    · refine Or.inr ?_
      have hlast_t : ∀ (ls : List ℕ),
          ((ls.map fun n => List.replicate (n + 1) (0 : Fin 3) ++
            List.replicate (n + 1) 1).flatten) = [] ∨
          ((ls.map fun n => List.replicate (n + 1) (0 : Fin 3) ++
            List.replicate (n + 1) 1).flatten).getLast? = some 1 := by
        intro ls
        induction ls with
        | nil => left; rfl
        | cons n ls ih =>
          rw [List.map_cons, List.flatten_cons]
          rcases ih with hnil | hsome
          · right
            rw [hnil, List.append_nil, List.getLast?_append_of_ne_nil _ (by simp),
              List.getLast?_replicate]
            simp
          · right
            have hne : (ls.map fun n =>
                List.replicate (n + 1) (0 : Fin 3) ++
                List.replicate (n + 1) 1).flatten ≠ [] :=
              fun h => by rw [h] at hsome; simp at hsome
            rw [List.getLast?_append_of_ne_nil _ hne]
            exact hsome
      have hx_eq : xPref =
          (((lens.take (rMin + ia.1)).map (· - 1)).map
            fun n => List.replicate (n + 1) (0 : Fin 3) ++
              List.replicate (n + 1) 1).flatten := by
        simp only [xPref, blocks, List.map_take, List.map_map]
        congr 2
        refine List.map_congr_left fun n hn => ?_
        rcases List.mem_ofFn.mp hn with ⟨r, rfl⟩
        simp
      rw [hx_eq] at hx0 ⊢
      rcases hlast_t ((lens.take (rMin + ia.1)).map (· - 1)) with h0 | h1
      · exact absurd h0 hx0
      · rw [h1]; decide
  have hyTail_head : yTail = [] ∨ yTail.head? ≠ some 1 := by
    refine Or.inr ?_
    by_cases hm0 : midM.flatten = []
    · simp only [yTail, hm0, List.nil_append, List.append_assoc]
      rw [hmid_get ia, List.replicate_succ, List.cons_append]
      simp
    · have hne : midM ≠ [] := fun h => hm0 (by simp [h])
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, bs, hmid_eq⟩
      have hb0_mem : b0 ∈ midM := hmid_eq ▸ List.mem_cons_self
      rcases List.mem_map.mp hb0_mem with ⟨n, hn, rfl⟩
      have hn_mem : n ∈ lens :=
        List.mem_of_mem_drop
          (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_of_mem_take hn)))
      rcases List.mem_ofFn.mp hn_mem with ⟨r, rfl⟩
      simp only [yTail, hmid_eq, List.flatten_cons, List.replicate_succ, List.cons_append,
        List.append_assoc, List.head?_cons]
      decide
  have hmem' : (fs.set j fj').flatten ∈ abcBlockLang := hw'_mem
  rw [hfs'_swapped] at hmem'
  exact abcBlockLang_swapped_not_mem xPref yTail midLens[ja] midLens[ia] totalA
    (by rw [hmid_get ja]; omega) (by rw [hmid_get ia]; omega)
    (by rw [hmid_get ja, hmid_get ia]; omega) hx_no2 hy_no2 hxPref_last hyTail_head hmem'

/-- `abcBlockLang` is NOT in `F̂(NCM)` (`abcBlockLang ∉ aflClosure ncmFamily`). -/
theorem abcBlockLang_not_mem_aflClosure_ncm :
    abcBlockLang ∉ (aflClosure ncmFamily).mem (Fin 3) := by
  classical
  intro hmem
  have hle := aflClosure_le_regSubstFamily isFullTrio_ncmFamily
  rcases mem_regSubstFamily_iff.mp (hle (Fin 3) hmem) with ⟨α, hα, R, τ, hR, hτ, hK⟩
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨S, hS, dfa, hdfa⟩ := IsRegular.iff_dfa.mp hR
  have : Fintype S := Fintype.ofFinite S
  have hτ_ncm : ∀ x : α, τ x ∈ ncmFamily.mem (Fin 3) := fun x => by
    rcases LanguageFamily.mem_sup.mp (hτ x) with h1 | h2
    · exact h1
    · exact regFamily_le_ncmFamily (Fin 3) h2
  -- Extract uniform upper bound `B₁` across all `NCM`s accepting `τ x` (`x : α`).
  have hex_bound : ∀ x : α, ∃ b : ℕ, ∀ (lens : List ℕ) (pre post : List (Fin 3)),
      b ≤ lens.length →
      pre ++ (lens.map fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1).flatten ++
        post ∈ τ x →
      ∃ (i j : Fin lens.length), i.1 < j.1 ∧
        let pref := (lens.take i.1).map
          (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
        let mid := ((lens.drop (i.1 + 1)).take (j.1 - i.1 - 1)).map
          (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
        let suff := (lens.drop (j.1 + 1)).map
          (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
        pre ++ pref.flatten ++
          List.replicate lens[j] (0 : Fin 3) ++ List.replicate lens[i] 1 ++
          mid.flatten ++
          List.replicate lens[i] (0 : Fin 3) ++ List.replicate lens[j] 1 ++
          suff.flatten ++ post ∈ τ x := by
    intro x
    rcases mem_ncmFamily_iff.mp (hτ_ncm x) with ⟨Qx, hQx, kx, Mx, hMx⟩
    have : Fintype Qx := Fintype.ofFinite Qx
    refine ⟨(kx * (3 * Mx.revBound + 2) + 1) * (Fintype.card Qx * Fintype.card Qx) +
        kx * (3 * Mx.revBound + 2) + 1, fun lens pre post hlen hw => ?_⟩
    rw [hMx] at hw ⊢
    exact ncm_exists_block_swap Mx 0 1 lens hlen pre post hw
  choose bound hbound using hex_bound
  let B₁ : ℕ := max 1 ((Finset.univ : Finset α).sup bound)
  let s₀ : ℕ := Fintype.card S
  let B : ℕ := (s₀ + 1) * (B₁ + 2) + 2
  let lens : List ℕ := List.ofFn fun i : Fin B => i.1 + 1
  let blocks : List (List (Fin 3)) :=
    lens.map fun n => List.replicate n 0 ++ List.replicate n 1
  let u₀ : List (Fin 3) := blocks.flatten
  let totalA : ℕ := parikh u₀ 0
  let w₀ : List (Fin 3) := u₀ ++ List.replicate totalA 2
  have hu₀_mem : u₀ ∈ singleBlockLang (0 : Fin 3) 1 * (singleBlockLang (0 : Fin 3) 1)∗ := by
    have hBpos : 0 < B := by omega
    have hlens_cons : lens = 1 :: (List.ofFn fun i : Fin (B - 1) => i.1 + 2) := by
      apply List.ext_getElem
      · simp [lens]
      · intro r h1 h2
        cases r with
        | zero => simp [lens]
        | succ r => simp [lens]
    rw [show u₀ = blocks.flatten from rfl, show blocks = lens.map _ from rfl, hlens_cons,
      List.map_cons, List.flatten_cons]
    refine ⟨List.replicate 1 0 ++ List.replicate 1 1, mem_singleBlockLang_iff.mpr ⟨1, le_rfl, rfl⟩,
      _, Language.mem_kstar.mpr ⟨_, rfl, fun s hs => ?_⟩, rfl⟩
    rcases List.mem_map.mp hs with ⟨n, hn, rfl⟩
    rcases List.mem_ofFn.mp hn with ⟨r, rfl⟩
    exact mem_singleBlockLang_iff.mpr ⟨r.1 + 2, by omega, rfl⟩
  have hw₀_mem : w₀ ∈ abcBlockLang := ⟨u₀, totalA, hu₀_mem, rfl, rfl⟩
  rw [hK, mem_langSubst] at hw₀_mem
  rcases hw₀_mem with ⟨u, huR, hwu⟩
  obtain ⟨fs, hfs_len, hfs_flat, hfs_mem⟩ := (mem_wordSubst_iff_exists_factors τ u w₀).mp hwu
  -- Find the first factor containing `2` (or `fs.length` if none — actually `totalA ≥ 1`).
  have hu₀_no2 : ∀ x ∈ u₀, x ≠ (2 : Fin 3) := by
    intro x hx
    rcases List.mem_flatten.mp hx with ⟨blk, hblk, hxblk⟩
    rcases List.mem_map.mp hblk with ⟨n, _, rfl⟩
    rcases List.mem_append.mp hxblk with h0 | h1
    · rw [List.eq_of_mem_replicate h0]; decide
    · rw [List.eq_of_mem_replicate h1]; decide
  have htotalA_pos : 0 < totalA := by
    have h0_mem : (0 : Fin 3) ∈ u₀ := by
      have hBpos : 0 < B := by omega
      refine List.mem_flatten.mpr ⟨List.replicate 1 0 ++ List.replicate 1 1, ?_, by simp⟩
      refine List.mem_map.mpr ⟨1, ?_, rfl⟩
      exact List.mem_ofFn.mpr ⟨⟨0, hBpos⟩, rfl⟩
    have hcnt : 0 < u₀.count 0 := List.count_pos_iff.mpr h0_mem
    simpa [totalA, parikh_count] using hcnt
  have hex_c : ∃ j : Fin fs.length, (2 : Fin 3) ∈ fs[j] := by
    have h2mem : (2 : Fin 3) ∈ fs.flatten := by
      rw [hfs_flat]
      exact List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
    rcases List.mem_flatten.mp h2mem with ⟨f, hf, h2f⟩
    rcases List.mem_iff_getElem.mp hf with ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, h2f⟩
  have hex_c_nat : ∃ j : ℕ, ∃ h : j < fs.length, (2 : Fin 3) ∈ fs[j]'h :=
    let ⟨j, hj⟩ := hex_c; ⟨j.1, j.2, hj⟩
  let jc : ℕ := Nat.find hex_c_nat
  have hjc_spec := Nat.find_spec hex_c_nat
  have hjc_lt : jc < fs.length := hjc_spec.1
  have hjc_has2 : (2 : Fin 3) ∈ fs[jc]'hjc_lt := hjc_spec.2
  have hbefore_no2 : ∀ j (hj : j < jc), (2 : Fin 3) ∉ fs[j]'(by omega) := by
    intro j hj h2
    exact Nat.find_min hex_c_nat hj ⟨by omega, h2⟩
  -- Nonempty factors strictly before `jc`.
  let neBefore : Finset (Fin jc) := Finset.univ.filter fun j : Fin jc => fs[j.1]'(by omega) ≠ []
  by_cases hmany : s₀ < neBefore.card
  · -- Case B: at least `s₀ + 1` nonempty `2`-free factors before `jc` → pump DFA `dfa`!
    let st : { j : Fin jc // j ∈ neBefore } → S := fun j => dfa.mtr dfa.start (u.take j.1.1)
    have hcard_lt : Fintype.card S < Fintype.card { j : Fin jc // j ∈ neBefore } := by
      simpa [s₀, Fintype.card_coe] using hmany
    obtain ⟨j₁, j₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt st hcard_lt
    have hne_val : j₁.1.1 ≠ j₂.1.1 := fun h => hne (Subtype.ext (Fin.ext h))
    -- Order `p < q < jc` with `fs[p] ≠ []` and `dfa.mtr dfa.start (u.take p) = dfa.mtr dfa.start
    -- (u.take q)`.
    suffices hpump : ∀ (p q : Fin jc), p ∈ neBefore → p.1 < q.1 →
        dfa.mtr dfa.start (u.take p.1) = dfa.mtr dfa.start (u.take q.1) → False by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hpump j₁.1 j₂.1 j₁.2 hlt hst_eq
      · exact hpump j₂.1 j₁.1 j₂.2 hgt hst_eq.symm
    intro p q hp_ne hpq hmtr
    let u_pre := u.take p.1
    let u_mid := (u.drop p.1).take (q.1 - p.1)
    let u_post := u.drop q.1
    have hu_split : u = u_pre ++ u_mid ++ u_post := by
      have h1 : u.take q.1 = u_pre ++ u_mid := by
        simpa [u_pre, u_mid, Nat.add_sub_cancel' (le_of_lt hpq)] using
          (List.take_add (l := u) (i := p.1) (j := q.1 - p.1))
      rw [← h1]; exact (List.take_append_drop q.1 u).symm
    have hu'_mem : u_pre ++ u_mid ++ u_mid ++ u_post ∈ R := by
      rw [← hdfa] at huR ⊢
      change dfa.mtr dfa.start (u_pre ++ u_mid ++ u_mid ++ u_post) ∈ dfa.accept
      change dfa.mtr dfa.start u ∈ dfa.accept at huR
      have hmid_loop : dfa.mtr (dfa.mtr dfa.start u_pre) u_mid = dfa.mtr dfa.start u_pre := by
        have h1 : u.take q.1 = u_pre ++ u_mid := by
          simpa [u_pre, u_mid, Nat.add_sub_cancel' (le_of_lt hpq)] using
            (List.take_add (l := u) (i := p.1) (j := q.1 - p.1))
        rw [← FLTS.mtr_append_eq, ← h1, ← hmtr]
      rw [hu_split] at huR
      rw [FLTS.mtr_append_eq, FLTS.mtr_append_eq, FLTS.mtr_append_eq, hmid_loop]
      simpa [FLTS.mtr_append_eq] using huR
    let fs_pre := fs.take p.1
    let fs_mid := (fs.drop p.1).take (q.1 - p.1)
    let fs_post := fs.drop q.1
    have hfs_split : fs = fs_pre ++ fs_mid ++ fs_post := by
      have h1 : fs.take q.1 = fs_pre ++ fs_mid := by
        simpa [fs_pre, fs_mid, Nat.add_sub_cancel' (le_of_lt hpq)] using
          (List.take_add (l := fs) (i := p.1) (j := q.1 - p.1))
      rw [← h1]; exact (List.take_append_drop q.1 fs).symm
    have hmem_slice : ∀ (a d : ℕ) (had : a + d ≤ u.length),
        ((fs.drop a).take d).flatten ∈ wordSubst τ ((u.drop a).take d) := by
      intro a d had
      refine (mem_wordSubst_iff_exists_factors τ _ _).mpr ⟨(fs.drop a).take d, ?_, rfl, fun t => ?_⟩
      · simp [hfs_len]
      · simp only [List.getElem_take, List.getElem_drop]
        have ht := t.2
        simp only [List.length_take, List.length_drop] at ht
        simpa [List.getElem_take, List.getElem_drop] using hfs_mem ⟨a + t.1, by omega⟩
    have hpre_sub : fs_pre.flatten ∈ wordSubst τ u_pre := by
      simpa [fs_pre, u_pre] using hmem_slice 0 p.1 (by omega)
    have hmid_sub : fs_mid.flatten ∈ wordSubst τ u_mid :=
      hmem_slice p.1 (q.1 - p.1) (by omega)
    have hpost_sub : fs_post.flatten ∈ wordSubst τ u_post := by
      have h1 : (fs.drop q.1).take (u.length - q.1) = fs_post := by
        have : (fs.drop q.1).length = u.length - q.1 := by simp [hfs_len]
        rw [← this, List.take_length]
      have h2 : (u.drop q.1).take (u.length - q.1) = u_post := by
        have : (u.drop q.1).length = u.length - q.1 := by simp
        rw [← this, List.take_length]
      simpa [h1, h2] using hmem_slice q.1 (u.length - q.1) (by omega)
    let w' : List (Fin 3) := fs_pre.flatten ++ fs_mid.flatten ++ fs_mid.flatten ++ fs_post.flatten
    have hw'_mem : w' ∈ abcBlockLang := by
      rw [hK, mem_langSubst]
      refine ⟨u_pre ++ u_mid ++ u_mid ++ u_post, hu'_mem, ?_⟩
      rw [wordSubst_append, wordSubst_append, wordSubst_append]
      exact Language.mem_mul.mpr ⟨_, Language.mem_mul.mpr ⟨_, Language.mem_mul.mpr
        ⟨_, hpre_sub, _, hmid_sub, rfl⟩, _, hmid_sub, rfl⟩, _, hpost_sub, rfl⟩
    have hw0_eq : w₀ = fs_pre.flatten ++ fs_mid.flatten ++ fs_post.flatten := by
      rw [← hfs_flat, hfs_split, List.flatten_append, List.flatten_append]
    have hmid_no2 : parikh fs_mid.flatten 2 = 0 := by
      have hnotmem : (2 : Fin 3) ∉ fs_mid.flatten := by
        intro h2
        rcases List.mem_flatten.mp h2 with ⟨f, hf, h2f⟩
        rcases List.mem_iff_getElem.mp hf with ⟨t, ht, rfl⟩
        simp only [fs_mid, List.length_take, List.length_drop] at ht
        simp only [fs_mid, List.getElem_take, List.getElem_drop] at h2f
        exact hbefore_no2 (p.1 + t) (by omega) h2f
      simpa [parikh_count] using List.count_eq_zero.mpr hnotmem
    have hmid_ne : fs_mid.flatten ≠ [] := by
      have hp_f_ne : fs[p.1]'(by omega) ≠ [] := by
        simp only [neBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hp_ne
        exact hp_ne
      have hmem_mid : fs[p.1]'(by omega) ∈ fs_mid := by
        refine List.mem_iff_getElem.mpr ⟨0, by simp [fs_mid]; omega, ?_⟩
        simp [fs_mid]
      intro hemp
      exact hp_f_ne (List.flatten_eq_nil_iff.mp hemp _ hmem_mid)
    have hmid_len_pos : 0 < fs_mid.flatten.length := List.length_pos_of_ne_nil hmid_ne
    have hmid_sum : parikh fs_mid.flatten 0 + parikh fs_mid.flatten 1 +
        parikh fs_mid.flatten 2 = fs_mid.flatten.length := by
      have := sum_parikh_eq_length fs_mid.flatten
      simpa [Fin.sum_univ_three, add_assoc] using this
    have hbal0 := abcBlockLang_parikh_balance (w := w₀) ⟨u₀, totalA, hu₀_mem, rfl, rfl⟩
    have hbal' := abcBlockLang_parikh_balance hw'_mem
    rw [hw0_eq] at hbal0
    simp only [w', parikh_append, Pi.add_apply] at hbal0 hbal'
    omega
  · -- Case A: at most `s₀` nonempty factors before `jc`, so some factor `j ≤ jc` covers `≥ B₁`
    -- complete blocks `a^r b^r`! Apply `hbound` to that factor!
    push Not at hmany
    -- Compute cumulative prefix lengths `pos j = (fs.take j).flatten.length` for `j ≤ jc + 1`.
    let pos : ℕ → ℕ := fun j => (fs.take j).flatten.length
    have hpos_le : ∀ {j₁ j₂}, j₁ ≤ j₂ → pos j₁ ≤ pos j₂ := by
      intro j₁ j₂ hle
      have hsplit : fs.take j₂ = fs.take j₁ ++ (fs.drop j₁).take (j₂ - j₁) := by
        simpa [Nat.add_sub_cancel' hle] using (List.take_add (l := fs) (i := j₁) (j := j₂ - j₁))
      simp only [pos, hsplit, List.flatten_append, List.length_append]
      omega
    have hpos_jc1 : u₀.length ≤ pos (jc + 1) := by
      by_contra hlt
      push Not at hlt
      have h2_in : (2 : Fin 3) ∈ (fs.take (jc + 1)).flatten := by
        have hmem_tk : fs[jc]'hjc_lt ∈ fs.take (jc + 1) := by
          refine List.mem_iff_getElem.mpr ⟨jc, by simp; omega, by simp⟩
        exact List.mem_flatten.mpr ⟨fs[jc]'hjc_lt, hmem_tk, hjc_has2⟩
      have hpref_eq : w₀.take (pos (jc + 1)) = (fs.take (jc + 1)).flatten := by
        have hsp : (fs.take (jc + 1)).flatten ++ (fs.drop (jc + 1)).flatten = w₀ := by
          rw [← List.flatten_append, List.take_append_drop, hfs_flat]
        rw [← hsp, List.take_left' rfl]
      have h2_u0 : (2 : Fin 3) ∈ u₀ := by
        rw [← hpref_eq] at h2_in
        have htk : w₀.take (pos (jc + 1)) = u₀.take (pos (jc + 1)) := by
          simp only [w₀]
          exact List.take_append_of_le_length (le_of_lt hlt)
        rw [htk] at h2_in
        exact List.mem_of_mem_take h2_in
      exact hu₀_no2 2 h2_u0 rfl
    -- Block `r` (`0 ≤ r < B`) occupies `[blkStart r, blkStart (r + 1))` inside `u₀`.
    let blkStart : ℕ → ℕ := fun r => (blocks.take r).flatten.length
    have hblks_len : blocks.length = B := by
      simp only [blocks, lens, List.length_map, List.length_ofFn]
    have hblk_mono : ∀ r < B, blkStart r < blkStart (r + 1) := by
      intro r hr
      have hlt : r < blocks.length := by omega
      rw [show blkStart (r + 1) = (blocks.take (r + 1)).flatten.length from rfl,
        List.take_succ_eq_append_getElem hlt, List.flatten_append, List.flatten_singleton,
        List.length_append]
      have hpos_blk : 0 < blocks[r].length := by
        simp only [blocks, lens, List.getElem_map, List.getElem_ofFn, List.length_append,
          List.length_replicate]
        omega
      dsimp only [blkStart]; omega
    have hblk_end : blkStart B = u₀.length := by
      dsimp only [blkStart, u₀]
      rw [← hblks_len, List.take_length]
    let active : Finset (Fin (jc + 1)) :=
      insert ⟨jc, Nat.lt_succ_self jc⟩
        (neBefore.map ⟨fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩,
          fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩)
    have hactive_card : active.card ≤ s₀ + 1 := by
      calc active.card
          ≤ (neBefore.map _).card + 1 := Finset.card_insert_le _ _
        _ = neBefore.card + 1 := by rw [Finset.card_map]
        _ ≤ s₀ + 1 := Nat.add_le_add_right hmany 1
    -- For each `r : Fin B`, let `owner r` be the unique `j ≤ jc` with `pos j ≤ blkStart r < pos (j
    -- + 1)`.
    -- Notice: if `j` is the least index with `blkStart r < pos (j + 1)`, then `j ≤ jc`,
    -- `pos j ≤ blkStart r < pos (j + 1)`, AND `fs[j] ≠ []` (so `j ∈ active`)!
    have hex_owner : ∀ r : Fin B, ∃ j : Fin (jc + 1), j ∈ active ∧
        pos j.1 ≤ blkStart r.1 ∧ blkStart r.1 < pos (j.1 + 1) := by
      intro r
      have hex : ∃ j : ℕ, blkStart r.1 < pos (j + 1) := by
        refine ⟨jc, lt_of_lt_of_le ?_ hpos_jc1⟩
        rw [← hblk_end]
        have hstep : ∀ m, r.1 < m → m ≤ B → blkStart r.1 < blkStart m := by
          intro m hlt hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hrm : r.1 = m
            · subst hrm; exact hblk_mono r.1 r.2
            · exact lt_trans (ih (by omega) (by omega)) (hblk_mono m (by omega))
        exact hstep B r.2 le_rfl
      let j₀ := Nat.find hex
      have hj₀_gt : blkStart r.1 < pos (j₀ + 1) := Nat.find_spec hex
      have hj₀_le_jc : j₀ ≤ jc := Nat.find_min' hex (lt_of_lt_of_le (by
        rw [← hblk_end]
        have hstep : ∀ m, r.1 < m → m ≤ B → blkStart r.1 < blkStart m := by
          intro m hlt hm
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hrm : r.1 = m
            · subst hrm; exact hblk_mono r.1 r.2
            · exact lt_trans (ih (by omega) (by omega)) (hblk_mono m (by omega))
        exact hstep B r.2 le_rfl) hpos_jc1)
      have hj₀_le : pos j₀ ≤ blkStart r.1 := by
        cases hj₀ : j₀ with
        | zero => simp [pos]
        | succ m =>
          have hmin := Nat.find_min hex (show m < j₀ by omega)
          omega
      have hj₀_act : (⟨j₀, Nat.lt_succ_of_le hj₀_le_jc⟩ : Fin (jc + 1)) ∈ active := by
        by_cases hjeq : j₀ = jc
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hjeq))
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_map.mpr ⟨⟨j₀, by omega⟩, ?_, rfl⟩))
          simp only [neBefore, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hemp
          have hpos_eq : pos (j₀ + 1) = pos j₀ := by
            simp only [pos, List.take_succ_eq_append_getElem (by omega : j₀ < fs.length),
              List.flatten_append, List.flatten_singleton, hemp, List.append_nil]
          omega
      exact ⟨⟨j₀, Nat.lt_succ_of_le hj₀_le_jc⟩, hj₀_act, hj₀_le, hj₀_gt⟩
    choose owner hown_act hown_le hown_gt using hex_owner
    -- By pigeonhole over `active` (`card ≤ s₀ + 1`), some `j ∈ active` owns `≥ B₁ + 2` blocks!
    have hcard_blocks : (active.sum fun j => (Finset.univ.filter fun r : Fin B => owner r =
      j).card) =
        B := by
      rw [← Finset.card_biUnion]
      · have heq : active.biUnion (fun j => Finset.univ.filter fun r : Fin B => owner r = j) =
            Finset.univ := by
          ext r; simp [hown_act r]
        rw [heq, Finset.card_univ, Fintype.card_fin]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    have hex_big : ∃ j ∈ active, B₁ + 2 ≤ (Finset.univ.filter fun r : Fin B => owner r =
      j).card := by
      by_contra hall
      push Not at hall
      have hsum_le : (active.sum fun j =>
          (Finset.univ.filter fun r : Fin B => owner r = j).card) ≤
          active.card * (B₁ + 1) := by
        calc (active.sum fun j => (Finset.univ.filter fun r : Fin B => owner r = j).card)
            ≤ active.sum (fun _ => B₁ + 1) :=
              Finset.sum_le_sum fun j hj => Nat.lt_succ_iff.mp (hall j hj)
          _ = active.card * (B₁ + 1) := by simp
      have hmul : active.card * (B₁ + 1) ≤ (s₀ + 1) * (B₁ + 1) :=
        Nat.mul_le_mul_right _ hactive_card
      have : (s₀ + 1) * (B₁ + 1) < B := by
        dsimp only [B]; nlinarith
      omega
    rcases hex_big with ⟨j, _, hj_big⟩
    -- All blocks owned by `j` form a CONTIGUOUS interval `[rMin, rMax]`, and every owned block
    -- EXCEPT possibly the last one (`rMax`) is COMPLETELY inside `fs[j]`!
    let S_j : Finset (Fin B) := Finset.univ.filter fun r : Fin B => owner r = j
    have hSj_card : B₁ + 2 ≤ S_j.card := hj_big
    have hSj_ne : S_j.Nonempty := Finset.card_pos.mp (by omega)
    let rMin : Fin B := S_j.min' hSj_ne
    let rMax : Fin B := S_j.max' hSj_ne
    have hrMin_mem : rMin ∈ S_j := Finset.min'_mem S_j hSj_ne
    have hrMax_mem : rMax ∈ S_j := Finset.max'_mem S_j hSj_ne
    have howner_rMin : owner rMin = j := (Finset.mem_filter.mp hrMin_mem).2
    have howner_rMax : owner rMax = j := (Finset.mem_filter.mp hrMax_mem).2
    have hspan_ge : B₁ + 1 ≤ rMax.1 - rMin.1 := by
      have hsub : S_j.image Fin.val ⊆ Finset.Icc rMin.1 rMax.1 := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le S_j r hr, Finset.le_max' S_j r hr⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hcard_le
      omega
    have hblk_le : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ B → blkStart r₁ ≤ blkStart r₂ := by
      intro r₁ r₂ hle hr₂
      induction hle with
      | refl => exact le_rfl
      | @step m _ ih => exact le_trans (ih (by omega)) (le_of_lt (hblk_mono m (by omega)))
    have hblk_min_max : blkStart rMin.1 ≤ blkStart rMax.1 := hblk_le (by omega) (le_of_lt rMax.2)
    -- Therefore blocks `rMin.1, rMin.1 + 1, ..., rMax.1 - 1` (`d = rMax.1 - rMin.1 ≥ B₁` blocks!)
    -- lie COMPLETELY inside `[pos j, pos (j + 1))`, i.e., inside `fs[j]`!
    have hstart_in : pos j.1 ≤ blkStart rMin.1 := hown_le rMin |>.trans_eq rfl |> fun h => by
      rwa [howner_rMin] at h
    have hend_in : blkStart rMax.1 < pos (j.1 + 1) := by
      have := hown_gt rMax; rwa [howner_rMax] at this
    -- Extract the exact slice `pre_j ++ slice_blocks ++ post_j = fs[j]`.
    have hfsj_slice : fs[j.1]'(by omega) =
        (w₀.drop (pos j.1)).take (pos (j.1 + 1) - pos j.1) := by
      have hlen_j : pos (j.1 + 1) - pos j.1 = (fs[j.1]'(by omega)).length := by
        simp only [pos, List.take_succ_eq_append_getElem (by omega : j.1 < fs.length),
          List.flatten_append, List.flatten_singleton, List.length_append]
        omega
      have hsp : (fs.take j.1).flatten ++ (fs.drop j.1).flatten = w₀ := by
        rw [← List.flatten_append, List.take_append_drop, hfs_flat]
      rw [← hsp, List.drop_left' rfl]
      have hdrop_cons : fs.drop j.1 = fs[j.1]'(by omega) :: fs.drop (j.1 + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hdrop_cons, List.flatten_cons, hlen_j, List.take_left]
    have hblks_slice :
        ((blocks.drop rMin.1).take (rMax.1 - rMin.1)).flatten =
        (w₀.drop (blkStart rMin.1)).take (blkStart rMax.1 - blkStart rMin.1) := by
      have hblocks_eq : blocks = blocks.take rMin.1 ++
          ((blocks.drop rMin.1).take (rMax.1 - rMin.1)) ++ blocks.drop rMax.1 := by
        have h1 : blocks.take rMax.1 = blocks.take rMin.1 ++
            (blocks.drop rMin.1).take (rMax.1 - rMin.1) := by
          simpa [Nat.add_sub_cancel' (show rMin.1 ≤ rMax.1 by omega)] using
            (List.take_add (l := blocks) (i := rMin.1) (j := rMax.1 - rMin.1))
        rw [← h1]; exact (List.take_append_drop rMax.1 blocks).symm
      have hlen_slice : ((blocks.drop rMin.1).take (rMax.1 - rMin.1)).flatten.length =
          blkStart rMax.1 - blkStart rMin.1 := by
        have h1 : blocks.take rMax.1 = blocks.take rMin.1 ++
            (blocks.drop rMin.1).take (rMax.1 - rMin.1) := by
          simpa [Nat.add_sub_cancel' (show rMin.1 ≤ rMax.1 by omega)] using
            (List.take_add (l := blocks) (i := rMin.1) (j := rMax.1 - rMin.1))
        simp only [blkStart, h1, List.flatten_append, List.length_append]; omega
      have hw0_decomp : w₀ = (blocks.take rMin.1).flatten ++
          ((blocks.drop rMin.1).take (rMax.1 - rMin.1)).flatten ++
          ((blocks.drop rMax.1).flatten ++ List.replicate totalA 2) := by
        simp only [w₀, u₀]
        conv_lhs => rw [hblocks_eq]
        simp [List.flatten_append, List.append_assoc]
      rw [hw0_decomp, List.append_assoc, List.drop_left' rfl, ← hlen_slice, List.take_left]
    let preJ : List (Fin 3) := (w₀.drop (pos j.1)).take (blkStart rMin.1 - pos j.1)
    let midLens : List ℕ := (lens.drop rMin.1).take (rMax.1 - rMin.1)
    let postJ : List (Fin 3) := (w₀.drop (blkStart rMax.1)).take (pos (j.1 + 1) - blkStart rMax.1)
    have hmid_blocks :
        (midLens.map fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1) =
        (blocks.drop rMin.1).take (rMax.1 - rMin.1) := by
      simp [midLens, blocks, List.map_take, List.map_drop]
    have hfsj_eq : fs[j.1]'(by omega) =
        preJ ++ (midLens.map fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1).flatten ++
          postJ := by
      rw [hfsj_slice, hmid_blocks, hblks_slice]
      have h1 : (w₀.drop (pos j.1)).take (blkStart rMax.1 - pos j.1) =
          preJ ++ (w₀.drop (blkStart rMin.1)).take (blkStart rMax.1 - blkStart rMin.1) := by
        have ha : (blkStart rMin.1 - pos j.1) + (blkStart rMax.1 - blkStart rMin.1) =
            blkStart rMax.1 - pos j.1 := by omega
        rw [← ha, List.take_add, List.drop_drop,
          show pos j.1 + (blkStart rMin.1 - pos j.1) = blkStart rMin.1 by omega]
      have h2 : (w₀.drop (pos j.1)).take (pos (j.1 + 1) - pos j.1) =
          (w₀.drop (pos j.1)).take (blkStart rMax.1 - pos j.1) ++ postJ := by
        have hb : (blkStart rMax.1 - pos j.1) + (pos (j.1 + 1) - blkStart rMax.1) =
            pos (j.1 + 1) - pos j.1 := by omega
        rw [← hb, List.take_add, List.drop_drop,
          show pos j.1 + (blkStart rMax.1 - pos j.1) = blkStart rMax.1 by omega]
      rw [h2, h1]
    have hmidLens_len : midLens.length = rMax.1 - rMin.1 := by
      simp only [midLens, List.length_take, List.length_drop, lens, List.length_ofFn]
      have := rMax.2; omega
    have hxj_mem : fs[j.1]'(by omega) ∈ τ (u[j.1]'(by omega)) :=
      hfs_mem ⟨j.1, by omega⟩
    rw [hfsj_eq] at hxj_mem
    have hbound_le : bound (u[j.1]'(by omega)) ≤ midLens.length := by
      have h1 : bound (u[j.1]'(by omega)) ≤ B₁ :=
        le_trans (Finset.le_sup (f := bound) (Finset.mem_univ _)) (le_max_right _ _)
      omega
    obtain ⟨ia, ja, hija, hswap_j⟩ :=
      hbound (u[j.1]'(by omega)) midLens preJ postJ hbound_le hxj_mem
    -- Replace factor `j` in `fs` with the swapped word `fj'` to obtain `w' ∈ langSubst τ u ⊆ K`.
    let prefM := (midLens.take ia.1).map
      (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
    let midM := ((midLens.drop (ia.1 + 1)).take (ja.1 - ia.1 - 1)).map
      (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
    let suffM := (midLens.drop (ja.1 + 1)).map
      (fun n => List.replicate n (0 : Fin 3) ++ List.replicate n 1)
    let fj' : List (Fin 3) := preJ ++ prefM.flatten ++
      List.replicate midLens[ja] 0 ++ List.replicate midLens[ia] 1 ++
      midM.flatten ++
      List.replicate midLens[ia] 0 ++ List.replicate midLens[ja] 1 ++
      suffM.flatten ++ postJ
    let fs' : List (List (Fin 3)) := fs.set j.1 fj'
    have hw'_mem : fs'.flatten ∈ abcBlockLang := by
      rw [hK, mem_langSubst]
      refine ⟨u, huR, (mem_wordSubst_iff_exists_factors τ u _).mpr
        ⟨fs', by simp [fs', hfs_len], rfl, fun t => ?_⟩⟩
      by_cases htj : t.1 = j.1
      · simp only [fs', htj, List.getElem_set_self]
        have htu : u[t] = u[j.1]'(by omega) := by
          simp only [Fin.getElem_fin, htj]
        rw [htu]
        exact hswap_j
      · simp only [fs', List.getElem_set_ne (Ne.symm htj)]
        exact hfs_mem t
    have hpre_full : (fs.take j.1).flatten ++ preJ ++ prefM.flatten =
        (blocks.take (rMin.1 + ia.1)).flatten := by
      have h1 : (fs.take j.1).flatten ++ preJ = w₀.take (blkStart rMin.1) := by
        have hpos_take : (fs.take j.1).flatten = w₀.take (pos j.1) := by
          have hsp : (fs.take j.1).flatten ++ (fs.drop j.1).flatten = w₀ := by
            rw [← List.flatten_append, List.take_append_drop, hfs_flat]
          rw [← hsp, List.take_left' rfl]
        rw [hpos_take]
        have ha : pos j.1 + (blkStart rMin.1 - pos j.1) = blkStart rMin.1 := by omega
        simpa [preJ, ha] using (List.take_add (l := w₀) (i := pos j.1)
          (j := blkStart rMin.1 - pos j.1)).symm
      have h2 : w₀.take (blkStart rMin.1) = (blocks.take rMin.1).flatten := by
        have hw0_d : w₀ = (blocks.take rMin.1).flatten ++
            ((blocks.drop rMin.1).flatten ++ List.replicate totalA 2) := by
          simp only [w₀, u₀]
          conv_lhs => rw [← List.take_append_drop rMin.1 blocks]
          rw [List.flatten_append, List.append_assoc]
        rw [hw0_d, List.take_left' rfl]
      have h3 : prefM = (blocks.drop rMin.1).take ia.1 := by
        have hle_ia : ia.1 ≤ rMax.1 - rMin.1 := by omega
        simp [prefM, midLens, blocks, List.map_take, List.map_drop, List.take_take,
          Nat.min_eq_left hle_ia]
      rw [h1, h2, h3, ← List.flatten_append, ← List.take_add]
    have hpost_full : postJ ++ (fs.drop (j.1 + 1)).flatten =
        (blocks.drop rMax.1).flatten ++ List.replicate totalA 2 := by
      have hdrop_eq : (fs.drop (j.1 + 1)).flatten = w₀.drop (pos (j.1 + 1)) := by
        have hsp : (fs.take (j.1 + 1)).flatten ++ (fs.drop (j.1 + 1)).flatten = w₀ := by
          rw [← List.flatten_append, List.take_append_drop, hfs_flat]
        rw [← hsp, List.drop_left' rfl]
      rw [hdrop_eq]
      have h1 : postJ ++ w₀.drop (pos (j.1 + 1)) = w₀.drop (blkStart rMax.1) := by
        have hb : blkStart rMax.1 + (pos (j.1 + 1) - blkStart rMax.1) = pos (j.1 + 1) := by omega
        simpa [postJ, List.drop_drop, hb] using
          (List.take_append_drop (pos (j.1 + 1) - blkStart rMax.1) (w₀.drop (blkStart rMax.1)))
      rw [h1]
      have hw0_d : w₀ = (blocks.take rMax.1).flatten ++
          ((blocks.drop rMax.1).flatten ++ List.replicate totalA 2) := by
        simp only [w₀, u₀]
        conv_lhs => rw [← List.take_append_drop rMax.1 blocks]
        rw [List.flatten_append, List.append_assoc]
      rw [hw0_d, List.drop_left' rfl]
    exact abcBlockLang_finish_swap ia ja hija
      (by omega : j.1 < fs.length) hpre_full hpost_full hw'_mem

end Papers.arxiv_2212_01301
