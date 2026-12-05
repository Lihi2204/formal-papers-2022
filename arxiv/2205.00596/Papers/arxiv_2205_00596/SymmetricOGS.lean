module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawsan Khaskeia, Robert Shwartz,
   "Generalization of the basis theorem for the B-type Coxeter groups", arXiv:2205.00596,
   https://arxiv.org/abs/2205.00596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.MajorIndex
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Coxeter.Parabolic

/-!
# Ordered Generating Systems and Exchange Laws for the Symmetric Group

This module formalizes ordered generating systems (OGS) of groups together with Coxeter
conventions, normal reduced words, canonical cycle OGS, and three-case exchange laws for
`Equiv.Perm (Fin n)` from Section 1 of Sawsan Khaskeia and Robert Shwartz, *"Generalization of
the basis theorem for the B-type Coxeter groups"*, `arXiv:2205.00596v1`, under standard Lean
axioms. Left-to-right one-line evaluation `(π₁ · π₂)(i) = π₂(π₁(i))` is `symOneLine π i = π⁻¹ i`.

## Main declarations

* `Papers.arxiv_2205_00596.OrderedGeneratingSystem`: universe-polymorphic OGS of a group `G`,
  with `IsValidOGSExp`, `ogsEval`, `ogsExp`, `ogsEquiv`, `closure_range_gen`, `ogsExchangeLaw`.
* `Papers.arxiv_2205_00596.symSimple`, `Papers.arxiv_2205_00596.symOneLine`,
  `Papers.arxiv_2205_00596.symDes`, `Papers.arxiv_2205_00596.symMaj`,
  `Papers.arxiv_2205_00596.symNormEquiv`: Coxeter generators, descents, major index, `norm(π)`.
* `Papers.arxiv_2205_00596.symGenT`, `Papers.arxiv_2205_00596.symOGSEquiv`,
  `Papers.arxiv_2205_00596.symStandardOGS`: canonical cycles `t_m` and standard OGS of `S_n`.
* `Papers.arxiv_2205_00596.symGenT_exchange`,
  `Papers.arxiv_2205_00596.card_support_symOGS_exchange_eq_two_iff`: exchange laws and
  two-generator canonical forms for `t_q^{i_q} · t_p^{i_p}`.

## Source correspondence

*  (`main.tex:76-83`): `OrderedGeneratingSystem`, `ogsEquiv`, `ogsExchangeLaw`.
*  (`main.tex:89-115`): `symSimple`, `symOneLine`, `symDes`, `symMaj`, `symNormEquiv`.
*  (`main.tex:117-123`): `symGenT`, `symOGSEquiv`, `symStandardOGS`.
*  (`main.tex:125-140`): `symGenT_exchange`, `symGenT_exchange_of_le_sub`,
  `symGenT_exchange_of_between`, `symGenT_exchange_of_sub_le`.
*  (`main.tex:142-155`): `symGenT_exchange_of_sub_eq_left`,
  `symGenT_exchange_of_sub_eq_right`, `card_support_symOGS_exchange_eq_two_iff`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2205_00596

private lemma prod_map_eq_of_pairwise_lt {α M : Type*} [LinearOrder α] [Monoid M] {f : α → M}
    {l₁ l₂ : List α} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hsub : ∀ x ∈ l₁, x ∈ l₂) (hone : ∀ x ∈ l₂, x ∉ l₁ → f x = 1) :
    (l₁.map f).prod = (l₂.map f).prod := by
  induction l₂ generalizing l₁ with
  | nil =>
    cases l₁ with
    | nil => rfl
    | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
  | cons b l₂' ih =>
    rw [List.pairwise_cons] at h₂; cases l₁ with
    | nil =>
      rw [List.map_cons, List.prod_cons, hone b List.mem_cons_self (by simp), one_mul]
      exact ih List.Pairwise.nil h₂.2 (by simp) fun x hx _ ↦
        hone x (List.mem_cons_of_mem b hx) (by simp)
    | cons a l₁' =>
      rw [List.pairwise_cons] at h₁
      rcases List.mem_cons.mp (hsub a List.mem_cons_self) with rfl | ha
      · rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih h₁.2 h₂.2]
        · exact fun x hx ↦ (List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx))).resolve_left
            fun hxa ↦ lt_irrefl _ (hxa ▸ h₁.1 x hx)
        · exact fun x hx hx' ↦ hone x (List.mem_cons_of_mem a hx) fun hm ↦
            hx' ((List.mem_cons.mp hm).resolve_left fun hxa ↦ lt_irrefl _ (hxa ▸ h₂.1 x hx))
      · have hbl : b ∉ a :: l₁' := fun hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact lt_irrefl _ (h₂.1 b ha)
          · exact lt_irrefl _ (lt_trans (h₂.1 a ha) (h₁.1 b hm'))
        conv_rhs => rw [List.map_cons, List.prod_cons, hone b List.mem_cons_self hbl, one_mul]
        exact ih (List.pairwise_cons.mpr h₁) h₂.2
          (fun x hx ↦ (List.mem_cons.mp (hsub x hx)).resolve_left fun hxb ↦ hbl (hxb ▸ hx))
          (fun x hx hx' ↦ hone x (List.mem_cons_of_mem b hx) hx')
private lemma finRange_take_succ {m k : ℕ} (hk : k < m) :
    (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]; rfl

/-! ### Ordered generating systems of groups -/

/-- An ordered generating system (`OGS`) of length `m` for a group `G`: generators `gen k` and
bounds `bound k` dividing `orderOf (gen k)` when finite (`0` when infinite), such that every
`g : G` has a unique presentation `∏ k, gen k ^ exp k` with `0 ≤ exp k < bound k` on finite-order
generators. -/
structure OrderedGeneratingSystem (G : Type*) [Group G] (m : ℕ) where
  /-- The ordered sequence of generators `g_1, ..., g_m`. -/
  gen : Fin m → G
  /-- The canonical exponent bound `r_k` (`0` when `gen k` has infinite order). -/
  bound : Fin m → ℕ
  /-- Whenever `gen k` has finite order, `bound k` is a positive divisor of `orderOf (gen k)`. -/
  bound_dvd_orderOf : ∀ k : Fin m, orderOf (gen k) ≠ 0 → 0 < bound k ∧ bound k ∣ orderOf (gen k)
  /-- Whenever `gen k` has infinite order, `bound k = 0`. -/
  bound_eq_zero_of_orderOf_eq_zero : ∀ k : Fin m, orderOf (gen k) = 0 → bound k = 0
  /-- Every group element admits a unique canonical OGS exponent tuple. -/
  existsUnique_presentation : ∀ g : G, ∃! exp : Fin m → ℤ,
    (∀ k : Fin m, orderOf (gen k) ≠ 0 → 0 ≤ exp k ∧ exp k < bound k) ∧
      ((List.finRange m).map fun k : Fin m ↦ gen k ^ exp k).prod = g

namespace OrderedGeneratingSystem
variable {G : Type*} [Group G] {m : ℕ} (S : OrderedGeneratingSystem G m)
/-- Predicate asserting `0 ≤ exp k < S.bound k` at every finite-order generator `k`. -/
def IsValidOGSExp (exp : Fin m → ℤ) : Prop :=
  ∀ k : Fin m, orderOf (S.gen k) ≠ 0 → 0 ≤ exp k ∧ exp k < S.bound k
@[simp] theorem isValidOGSExp_iff (exp : Fin m → ℤ) : S.IsValidOGSExp exp ↔
    ∀ k : Fin m, orderOf (S.gen k) ≠ 0 → 0 ≤ exp k ∧ exp k < S.bound k := Iff.rfl
/-- Evaluates `exp : Fin m → ℤ` in the ordered product `g_1^{exp_1} ⋯ g_m^{exp_m}`. -/
def ogsEval (exp : Fin m → ℤ) : G := ((List.finRange m).map fun k : Fin m ↦ S.gen k ^ exp k).prod
theorem ogsEval_def (exp : Fin m → ℤ) :
    S.ogsEval exp = ((List.finRange m).map fun k : Fin m ↦ S.gen k ^ exp k).prod := (rfl)
/-- The unique canonical OGS exponent tuple of `g : G` with respect to `S`. -/
noncomputable def ogsExp (g : G) : Fin m → ℤ := (S.existsUnique_presentation g).choose
/-- The canonical exponent tuple `S.ogsExp g` satisfies the OGS bounds. -/
theorem ogsExp_valid (g : G) : S.IsValidOGSExp (S.ogsExp g) :=
  (S.existsUnique_presentation g).choose_spec.1.1
/-- Evaluating `S.ogsExp g` recovers `g`. -/
@[simp] theorem ogsEval_ogsExp (g : G) : S.ogsEval (S.ogsExp g) = g :=
  (S.existsUnique_presentation g).choose_spec.1.2
/-- Uniqueness of canonical OGS exponent tuples evaluating to `g`. -/
theorem ogsExp_unique {g : G} {exp : Fin m → ℤ} (hvalid : S.IsValidOGSExp exp)
    (heval : S.ogsEval exp = g) : exp = S.ogsExp g :=
  (S.existsUnique_presentation g).choose_spec.2 exp ⟨hvalid, heval⟩
theorem ogsExp_ogsEval {exp : Fin m → ℤ} (hvalid : S.IsValidOGSExp exp) :
    S.ogsExp (S.ogsEval exp) = exp := (S.ogsExp_unique hvalid rfl).symm
/-- Bijection between valid canonical OGS exponent tuples and elements of `G`. -/
noncomputable def ogsEquiv : {exp : Fin m → ℤ // S.IsValidOGSExp exp} ≃ G :=
  ⟨fun e ↦ S.ogsEval e.1, fun g ↦ ⟨S.ogsExp g, S.ogsExp_valid g⟩,
    fun e ↦ Subtype.ext (S.ogsExp_ogsEval e.2), S.ogsEval_ogsExp⟩
@[simp] theorem ogsEquiv_apply (e : {exp : Fin m → ℤ // S.IsValidOGSExp exp}) :
    S.ogsEquiv e = S.ogsEval e.1 := (rfl)
@[simp] theorem ogsEquiv_symm_apply_coe (g : G) : (S.ogsEquiv.symm g).1 = S.ogsExp g := (rfl)
/-- Every ordered generating system generates the whole group `G`. -/
theorem closure_range_gen : Subgroup.closure (Set.range S.gen) = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [← S.ogsEval_ogsExp g, ogsEval_def]
  exact Subgroup.list_prod_mem _ fun x hx ↦ by
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self k)) _
/-- Relation expressing that `exp` rewrites `g_q^{x_q} · g_p^{x_p}` (`p < q`) into OGS form. -/
def IsOGSExchangeLaw (p q : Fin m) (xp xq : ℕ) (exp : Fin m → ℤ) : Prop :=
  p < q ∧ 1 ≤ xp ∧ xp < S.bound p ∧ 1 ≤ xq ∧ xq < S.bound q ∧
    S.IsValidOGSExp exp ∧ S.gen q ^ (xq : ℤ) * S.gen p ^ (xp : ℤ) = S.ogsEval exp
/-- Existence, canonical evaluation identity, and uniqueness of the OGS exchange law. -/
theorem ogsExchangeLaw {p q : Fin m} {xp xq : ℕ} (hpq : p < q) (hxp₁ : 1 ≤ xp)
    (hxp₂ : xp < S.bound p) (hxq₁ : 1 ≤ xq) (hxq₂ : xq < S.bound q) :
    S.gen q ^ (xq : ℤ) * S.gen p ^ (xp : ℤ) =
      S.ogsEval (S.ogsExp (S.gen q ^ (xq : ℤ) * S.gen p ^ (xp : ℤ))) ∧
    ∃! exp : Fin m → ℤ, S.IsOGSExchangeLaw p q xp xq exp := by
  set g := S.gen q ^ (xq : ℤ) * S.gen p ^ (xp : ℤ)
  refine ⟨(S.ogsEval_ogsExp g).symm, S.ogsExp g,
    ⟨hpq, hxp₁, hxp₂, hxq₁, hxq₂, S.ogsExp_valid g, (S.ogsEval_ogsExp g).symm⟩, ?_⟩
  rintro exp ⟨-, -, -, -, -, hvalid, heval⟩; exact S.ogsExp_unique hvalid heval.symm
end OrderedGeneratingSystem

/-! ### Symmetric group conventions, descents, major index, and normal reduced words -/

/-- The `j`-th adjacent Coxeter generator `s_{j+1} = (j+1, j+2)` of `Equiv.Perm (Fin n)`. -/
noncomputable def symSimple (n : ℕ) (j : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  (TauCeti.permCoxeterSystem n).simple j
theorem symSimple_def (n : ℕ) (j : Fin (n - 1)) :
    symSimple n j = (TauCeti.permCoxeterSystem n).simple j := (rfl)
/-- `symSimple n j` is the adjacent transposition swapping `j` and `j + 1`. -/
theorem symSimple_eq_swap (n : ℕ) (j : Fin (n - 1)) :
    symSimple n j = Equiv.swap ⟨j, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ := by
  rw [symSimple_def, TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  congr 1 <;> ext <;> simp

/-- Left-to-right one-line evaluation `π(i) = π⁻¹ i` on `Equiv.Perm (Fin n)`. -/
def symOneLine {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := π⁻¹ i
theorem symOneLine_def {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : symOneLine π i = π⁻¹ i :=
  (rfl)
@[simp] theorem symOneLine_one {n : ℕ} (i : Fin n) : symOneLine (1 : Equiv.Perm (Fin n)) i = i :=
  (rfl)
/-- Left-to-right multiplication law `(π₁ · π₂)(i) = π₂(π₁(i))`. -/
@[simp] theorem symOneLine_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    symOneLine (π₁ * π₂) i = symOneLine π₂ (symOneLine π₁ i) := by
  simp [symOneLine_def, mul_inv_rev]
/-- For a fixed permutation `π`, one-line evaluation `symOneLine π` is injective. -/
theorem symOneLine_injective {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Function.Injective (symOneLine π) := π⁻¹.injective
/-- Two permutations on `Fin n` are equal iff their left-to-right one-line evaluations agree. -/
theorem eq_iff_forall_symOneLine {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} :
    π₁ = π₂ ↔ ∀ i : Fin n, symOneLine π₁ i = symOneLine π₂ i :=
  ⟨fun h i ↦ congrArg (symOneLine · i) h, fun h ↦ inv_injective (Equiv.ext h)⟩

/-- Coordinate action of the adjacent transposition `symSimple n j` under `symOneLine`. -/
theorem val_symOneLine_symSimple {n : ℕ} (j : Fin (n - 1)) (i : Fin n) :
    (symOneLine (symSimple n j) i : ℕ) = if (i : ℕ) = j then (j : ℕ) + 1
      else if (i : ℕ) = (j : ℕ) + 1 then (j : ℕ) else (i : ℕ) := by
  rw [symOneLine_def, symSimple_def, CoxeterSystem.inv_simple, TauCeti.permCoxeterSystem_simple,
    TauCeti.BraidGroup.val_transposition_apply]

/-- Coxeter length `ℓ(π)` equals the number of one-line inversions `i < j` with `π(i) > π(j)`. -/
theorem permCoxeterSystem_length_eq_card_symOneLine_inversion {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (TauCeti.permCoxeterSystem n).length π = (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ symOneLine π p.2 < symOneLine π p.1).card := by
  rw [← (TauCeti.permCoxeterSystem n).length_inv,
    TauCeti.permCoxeterSystem_length_eq_card_inversion]; rfl

/-- The 1-indexed left descent finset `des(π) = {1 ≤ i ≤ n - 1 | π(i) > π(i + 1)}` of `π`. -/
def symDes {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (π⁻¹).descentSet.map ⟨fun i : Fin n ↦ (i : ℕ) + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩
theorem symDes_def {n : ℕ} (π : Equiv.Perm (Fin n)) : symDes π = (π⁻¹).descentSet.map
    ⟨fun i : Fin n ↦ (i : ℕ) + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩ := (rfl)

/-- Membership in `symDes π` characterizes `1 ≤ i < n` where `π(i) > π(i + 1)`. -/
theorem mem_symDes_iff_symOneLine {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) :
    i ∈ symDes π ↔
      ∃ (hi0 : 0 < i) (hi : i < n), symOneLine π ⟨i, hi⟩ < symOneLine π ⟨i - 1, by omega⟩ := by
  rw [symDes_def, Finset.mem_map]
  simp only [Equiv.Perm.mem_descentSet_iff, Equiv.Perm.isDescentAt_iff, symOneLine_def]
  refine ⟨fun ⟨k, ⟨hk, hlt⟩, heq⟩ ↦ ?_, fun ⟨hi0, hi, hlt⟩ ↦ ?_⟩
  · change (k : ℕ) + 1 = i at heq; subst heq; exact ⟨Nat.succ_pos _, hk, hlt⟩
  · refine ⟨⟨i - 1, by omega⟩, ⟨by simpa [Nat.sub_add_cancel hi0] using hi, ?_⟩, ?_⟩
    · convert hlt using 2; exact Fin.ext (Nat.sub_add_cancel hi0)
    · change i - 1 + 1 = i; omega

/-- `(j : ℕ) + 1 ∈ symDes π` iff `j` is a left descent of `π` in `TauCeti.permCoxeterSystem n`. -/
theorem mem_symDes_iff_isLeftDescent {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    (j : ℕ) + 1 ∈ symDes π ↔ (TauCeti.permCoxeterSystem n).IsLeftDescent π j := by
  rw [mem_symDes_iff_symOneLine, TauCeti.isLeftDescent_permCoxeterSystem_iff,
    show TauCeti.BraidGroup.strand j = ⟨(j : ℕ), by omega⟩ from Fin.ext (by simp),
    show TauCeti.BraidGroup.strandSucc j = ⟨(j : ℕ) + 1, by omega⟩ from Fin.ext (by simp)]
  exact ⟨fun ⟨_, _, hlt⟩ ↦ hlt, fun hlt ↦ ⟨Nat.succ_pos _, by omega, hlt⟩⟩

/-- `(j : ℕ) + 1 ∈ symDes π` iff left multiplication by `s_{j+1}` shortens `π`. -/
theorem mem_symDes_iff_length_lt {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    (j : ℕ) + 1 ∈ symDes π ↔
      (TauCeti.permCoxeterSystem n).length ((TauCeti.permCoxeterSystem n).simple j * π) <
        (TauCeti.permCoxeterSystem n).length π := by
  rw [mem_symDes_iff_isLeftDescent, CoxeterSystem.isLeftDescent_iff]
  have := (TauCeti.permCoxeterSystem n).length_simple_mul π j; omega

/-- The major index `maj(π)` of `π : Equiv.Perm (Fin n)` under left-to-right one-line notation. -/
def symMaj {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ := (π⁻¹).majorIndex
theorem symMaj_def {n : ℕ} (π : Equiv.Perm (Fin n)) : symMaj π = (π⁻¹).majorIndex := (rfl)
/-- The major index `symMaj π` equals the sum of the 1-indexed descent positions in `symDes π`. -/
theorem symMaj_eq_sum_symDes {n : ℕ} (π : Equiv.Perm (Fin n)) : symMaj π = ∑ i ∈ symDes π, i := by
  rw [symMaj_def, Equiv.Perm.majorIndex_def, symDes_def, Finset.sum_map]; rfl

private lemma bijective_prod_of_triangular_symOneLine {n : ℕ}
    (g : Fin (n - 1) → ℕ → Equiv.Perm (Fin n))
    (hfix : ∀ (k : Fin (n - 1)) (r : ℕ), r < (k : ℕ) + 2 → ∀ x : Fin n, (k : ℕ) + 1 < (x : ℕ) →
      symOneLine (g k r) x = x)
    (htop : ∀ (k : Fin (n - 1)) (r : ℕ), r < (k : ℕ) + 2 →
      (symOneLine (g k r) ⟨(k : ℕ) + 1, by omega⟩ : ℕ) = (k : ℕ) + 1 - r) :
    Function.Bijective (fun f : {f : Fin (n - 1) → ℕ // ∀ k : Fin (n - 1), f k < (k : ℕ) + 2} ↦
      ((List.finRange (n - 1)).map fun k : Fin (n - 1) ↦ g k (f.1 k)).prod) := by
  set φ := fun f : {f : Fin (n - 1) → ℕ // ∀ k : Fin (n - 1), f k < (k : ℕ) + 2} ↦
    ((List.finRange (n - 1)).map fun k : Fin (n - 1) ↦ g k (f.1 k)).prod
  have hpfix : ∀ (f : Fin (n - 1) → ℕ), (∀ k, f k < (k : ℕ) + 2) → ∀ (K : ℕ) (_ : K ≤ n - 1)
      (x : Fin n), K < (x : ℕ) →
      symOneLine (((List.finRange (n - 1)).take K).map fun k ↦ g k (f k)).prod x = x := by
    intro f hf K hK; induction K with
    | zero => simp
    | succ K ih =>
      intro x hx; rw [finRange_take_succ (by omega), List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, symOneLine_mul, ih (by omega) x (by omega)]
      exact hfix ⟨K, by omega⟩ _ (hf _) x hx
  have hinj : Function.Injective φ := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    have hpre : ∀ (K : ℕ) (_ : K ≤ n - 1),
        (((List.finRange (n - 1)).take K).map fun k ↦ g k (f₁ k)).prod =
        (((List.finRange (n - 1)).take K).map fun k ↦ g k (f₂ k)).prod →
        ∀ k : Fin (n - 1), (k : ℕ) < K → f₁ k = f₂ k := by
      intro K hK; induction K with
      | zero => intro _ k hk; omega
      | succ K ih =>
        set k₀ : Fin (n - 1) := ⟨K, by omega⟩
        simp only [finRange_take_succ (by omega : K < n - 1), List.map_append, List.map_singleton,
          List.prod_append, List.prod_singleton]; intro hK_eq
        have hval := congrArg (fun σ ↦ (symOneLine σ ⟨K + 1, by omega⟩ : ℕ)) hK_eq
        rw [symOneLine_mul, symOneLine_mul, hpfix f₁ hf₁ K (by omega) _ (by dsimp; omega),
          hpfix f₂ hf₂ K (by omega) _ (by dsimp; omega),
          htop k₀ (f₁ k₀) (hf₁ k₀), htop k₀ (f₂ k₀) (hf₂ k₀)] at hval
        have h₁ := hf₁ k₀; have h₂ := hf₂ k₀; change (k₀ : ℕ) + 1 - _ = _ at hval
        rw [show (k₀ : ℕ) = K from rfl] at hval h₁ h₂
        have hfk₀ : f₁ k₀ = f₂ k₀ := by omega
        rw [hfk₀] at hK_eq; intro k hk
        exact (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ih (by omega) (mul_right_cancel hK_eq) k)
          fun heqk ↦ (Fin.ext heqk : k = k₀) ▸ hfk₀
    ext k; apply hpre (n - 1) le_rfl _ k k.isLt; rw [List.take_of_length_le (by simp)]; exact heq
  let e : {f : Fin (n - 1) → ℕ // ∀ u : Fin (n - 1), f u < (u : ℕ) + 2} ≃
      ∀ u : Fin (n - 1), Fin ((u : ℕ) + 2) :=
    ⟨fun f u ↦ ⟨f.1 u, f.2 u⟩, fun h ↦ ⟨fun u ↦ (h u).1, fun u ↦ (h u).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfact : ∀ k : ℕ, (∏ u : Fin k, ((u : ℕ) + 2)) = (k + 1).factorial := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
      rw [ih, Nat.factorial_succ (k + 1), mul_comm]
  have hcard : Fintype.card (∀ u : Fin (n - 1), Fin ((u : ℕ) + 2)) =
      Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_pi, Fintype.card_perm]; simp only [Fintype.card_fin]
    rcases n with _ | _ | m <;> simp [hfact]
  exact (funext fun x ↦ congrArg φ (e.symm_apply_apply x) : (φ ∘ e.symm) ∘ e = φ) ▸
    ((Fintype.bijective_iff_injective_and_card (φ ∘ e.symm)).mpr
      ⟨hinj.comp e.symm.injective, hcard⟩).comp e.bijective

/-- Descending Coxeter block `s_u, s_{u-1}, ..., s_{u-y+1}` for `y ≤ u ≤ n - 1` (`[]` else). -/
def symNormBlock (n u y : ℕ) : List (Fin (n - 1)) :=
  if h : u ≤ n - 1 ∧ y ≤ u then (List.finRange y).map fun r : Fin y ↦ ⟨u - 1 - (r : ℕ), by omega⟩
  else []
theorem symNormBlock_of_le {n u y : ℕ} (hu : u ≤ n - 1) (hy : y ≤ u) :
    symNormBlock n u y = (List.finRange y).map fun r : Fin y ↦ ⟨u - 1 - (r : ℕ), by omega⟩ :=
  dite_eq_left_of_eq_true (eq_true ⟨hu, hy⟩)
@[simp] theorem symNormBlock_zero (n u : ℕ) : symNormBlock n u 0 = [] := by
  unfold symNormBlock; split_ifs <;> simp

/-- Björner–Brenti normal word `∏_{u=1}^{n-1} ∏_{r=0}^{y_u - 1} s_{u - r}` for `y`. -/
def symNormWord (n : ℕ) (y : Fin (n - 1) → ℕ) : List (Fin (n - 1)) :=
  (List.finRange (n - 1)).flatMap fun u : Fin (n - 1) ↦ symNormBlock n ((u : ℕ) + 1) (y u)
theorem symNormWord_def (n : ℕ) (y : Fin (n - 1) → ℕ) : symNormWord n y =
    (List.finRange (n - 1)).flatMap fun u : Fin (n - 1) ↦ symNormBlock n ((u : ℕ) + 1) (y u) :=
  (rfl)
theorem length_symNormWord {n : ℕ} {y : Fin (n - 1) → ℕ}
    (hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1) :
    (symNormWord n y).length = ∑ u : Fin (n - 1), y u := by
  rw [symNormWord_def, List.length_flatMap, Fin.sum_univ_def]; congr 1
  exact List.map_congr_left fun u _ ↦ by rw [symNormBlock_of_le (by omega) (hy u)]; simp

private lemma symNormBlock_succ {n u y : ℕ} (hu : u ≤ n - 1) (hy : y + 1 ≤ u) :
    symNormBlock n u (y + 1) = symNormBlock n u y ++ [⟨u - 1 - y, by omega⟩] := by
  rw [symNormBlock_of_le hu hy, symNormBlock_of_le hu (by omega),
    List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]; rfl
private lemma val_symOneLine_wordProd_symNormBlock {n u y : ℕ} (hun : u ≤ n - 1) (hy : y ≤ u)
    (x : Fin n) :
    (symOneLine ((TauCeti.permCoxeterSystem n).wordProd (symNormBlock n u y)) x : ℕ) =
      if (x : ℕ) < u - y then (x : ℕ) else if (x : ℕ) < u then (x : ℕ) + 1
      else if (x : ℕ) = u then u - y else (x : ℕ) := by
  induction y generalizing x with
  | zero =>
    rw [symNormBlock_zero, CoxeterSystem.wordProd_nil, symOneLine_one]; split_ifs <;> omega
  | succ y ih =>
    rw [symNormBlock_succ hun hy, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
      symOneLine_mul, ← symSimple_def, val_symOneLine_symSimple, ih (by omega)]
    dsimp only; split_ifs <;> omega
private lemma length_wordProd_symNormBlock {n u y : ℕ} (hun : u ≤ n - 1) (hy : y ≤ u) :
    (TauCeti.permCoxeterSystem n).length
      ((TauCeti.permCoxeterSystem n).wordProd (symNormBlock n u y)) = y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [symNormBlock_succ hun hy, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton]
    set β := (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n u y)
    set s : Fin (n - 1) := ⟨u - 1 - y, by omega⟩
    have h₁ : symOneLine β ⟨u - 1 - y, by omega⟩ = ⟨u - 1 - y, by omega⟩ := by
      ext; rw [val_symOneLine_wordProd_symNormBlock hun (by omega)]; dsimp; split_ifs <;> omega
    have h₂ : symOneLine β ⟨u, by omega⟩ = ⟨u - y, by omega⟩ := by
      ext; rw [val_symOneLine_wordProd_symNormBlock hun (by omega)]; dsimp; split_ifs <;> omega
    have hnot : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent β s := by
      rw [TauCeti.isRightDescent_permCoxeterSystem_iff, not_lt, Fin.le_def,
        show TauCeti.BraidGroup.strand s = ⟨u - 1 - y, by omega⟩ from Fin.ext (by simp [s]),
        show TauCeti.BraidGroup.strandSucc s = ⟨u - y, by omega⟩ from
          Fin.ext (by simp [s]; omega),
        show β ⟨u - 1 - y, by omega⟩ = _ by simpa [symOneLine_def] using (congrArg β h₁).symm,
        show β ⟨u - y, by omega⟩ = _ by simpa [symOneLine_def] using (congrArg β h₂).symm]
      dsimp only; omega
    rw [(TauCeti.permCoxeterSystem n).not_isRightDescent_iff.mp hnot, ih (by omega)]

private lemma symNormPrefix_props {n : ℕ} {y : Fin (n - 1) → ℕ}
    (hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1) (k : ℕ) (hk : k ≤ n - 1) :
    let ω := ((List.finRange (n - 1)).take k).flatMap fun u : Fin (n - 1) ↦
      symNormBlock n ((u : ℕ) + 1) (y u)
    (∀ i ∈ ω, (i : ℕ) < k) ∧
      (TauCeti.permCoxeterSystem n).length ((TauCeti.permCoxeterSystem n).wordProd ω) =
        (((List.finRange (n - 1)).take k).map y).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hmem, hlen⟩ := ih (by omega); let u₀ : Fin (n - 1) := ⟨k, by omega⟩
    rw [finRange_take_succ (by omega), List.flatMap_append, List.flatMap_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hi with hi₀ | hi₁
      · exact Nat.lt_succ_of_lt (hmem i hi₀)
      · rw [symNormBlock_of_le (by omega) (hy u₀), List.mem_map] at hi₁
        obtain ⟨r, -, rfl⟩ := hi₁; dsimp only [u₀]; omega
    · rw [CoxeterSystem.wordProd_append]
      have hx := CoxeterSystem.wordProd_mem_parabolic (cs := TauCeti.permCoxeterSystem n)
        (J := {i | (i : ℕ) < k}) hmem
      set β := (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n ((u₀ : ℕ) + 1) (y u₀))
      have hv : ∀ i ∈ ({i : Fin (n - 1) | (i : ℕ) < k} : Set _),
          ¬ (TauCeti.permCoxeterSystem n).IsLeftDescent β i := fun i hik ↦ by
        have hik' : (i : ℕ) < k := hik
        rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, not_lt, Fin.le_def]
        change (symOneLine β (TauCeti.BraidGroup.strand i) : ℕ) ≤
          (symOneLine β (TauCeti.BraidGroup.strandSucc i) : ℕ)
        rw [val_symOneLine_wordProd_symNormBlock (by omega) (hy u₀),
          val_symOneLine_wordProd_symNormBlock (by omega) (hy u₀)]
        simp only [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc, u₀]
        split_ifs <;> omega
      rw [(TauCeti.permCoxeterSystem n).length_mul_of_forall_not_isLeftDescent hx hv, hlen,
        length_wordProd_symNormBlock (by omega) (hy u₀)]

/-- For `y u ≤ u + 1`, the Coxeter length of `wordProd (symNormWord n y)` equals `∑ u, y u`. -/
theorem length_wordProd_symNormWord {n : ℕ} {y : Fin (n - 1) → ℕ}
    (hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1) :
    (TauCeti.permCoxeterSystem n).length
      ((TauCeti.permCoxeterSystem n).wordProd (symNormWord n y)) = ∑ u : Fin (n - 1), y u := by
  have h := (symNormPrefix_props hy (n - 1) le_rfl).2
  rwa [List.take_of_length_le (by simp), ← Fin.sum_univ_def] at h

/-- Every Björner–Brenti normal word `symNormWord n y` with `y u ≤ u + 1` is reduced. -/
theorem isReduced_symNormWord {n : ℕ} {y : Fin (n - 1) → ℕ}
    (hy : ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1) :
    (TauCeti.permCoxeterSystem n).IsReduced (symNormWord n y) := by
  change (TauCeti.permCoxeterSystem n).length
    ((TauCeti.permCoxeterSystem n).wordProd (symNormWord n y)) = (symNormWord n y).length
  rw [length_wordProd_symNormWord hy, length_symNormWord hy]

/-- Bijection between normal-form exponent tuples `0 ≤ y_u ≤ u` and `Equiv.Perm (Fin n)`. -/
noncomputable def symNormEquiv (n : ℕ) :
    {y : Fin (n - 1) → ℕ // ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1} ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun y ↦ (TauCeti.permCoxeterSystem n).wordProd (symNormWord n y.1)) (by
    let conv : {y : Fin (n - 1) → ℕ // ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1} ≃
        {y : Fin (n - 1) → ℕ // ∀ u : Fin (n - 1), y u < (u : ℕ) + 2} :=
      ⟨fun y ↦ ⟨y.1, fun u ↦ Nat.lt_succ_of_le (y.2 u)⟩,
        fun y ↦ ⟨y.1, fun u ↦ Nat.le_of_lt_succ (y.2 u)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hflat : ∀ (l : List (Fin (n - 1))) (y : Fin (n - 1) → ℕ),
        (TauCeti.permCoxeterSystem n).wordProd
          (l.flatMap fun u : Fin (n - 1) ↦ symNormBlock n ((u : ℕ) + 1) (y u)) =
        (l.map fun u : Fin (n - 1) ↦ (TauCeti.permCoxeterSystem n).wordProd
          (symNormBlock n ((u : ℕ) + 1) (y u))).prod := fun l y ↦ by
      induction l with
      | nil => simp
      | cons _ _ ih => rw [List.flatMap_cons, CoxeterSystem.wordProd_append, List.map_cons,
          List.prod_cons, ih]
    have hbij := bijective_prod_of_triangular_symOneLine
      (fun u r ↦ (TauCeti.permCoxeterSystem n).wordProd (symNormBlock n ((u : ℕ) + 1) r))
      (fun u r _ x hx ↦ by
        ext; rw [val_symOneLine_wordProd_symNormBlock (by omega) (by omega)]; split_ifs <;> omega)
      (fun u r _ ↦ by
        rw [val_symOneLine_wordProd_symNormBlock (by omega) (by omega)]; dsimp only
        split_ifs <;> omega)
    convert hbij.comp conv.bijective using 1; funext y; exact hflat (List.finRange (n - 1)) y.1)
@[simp] theorem symNormEquiv_apply (n : ℕ)
    (y : {y : Fin (n - 1) → ℕ // ∀ u : Fin (n - 1), y u ≤ (u : ℕ) + 1}) :
    symNormEquiv n y = (TauCeti.permCoxeterSystem n).wordProd (symNormWord n y.1) := (rfl)

/-! ### Canonical cycle generators `t_m` and the standard OGS of `S_n` -/

/-- Canonical cycle generator `t_m = ∏_{j=1}^{m-1} s_j` for `2 ≤ m ≤ n`, and `1` outside. -/
noncomputable def symGenT (n m : ℕ) : Equiv.Perm (Fin n) :=
  if hm : 2 ≤ m ∧ m ≤ n then (TauCeti.permCoxeterSystem n).wordProd
    ((List.finRange (m - 1)).map fun j : Fin (m - 1) ↦ ⟨(j : ℕ), by omega⟩) else 1
theorem symGenT_eq_wordProd {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) :
    symGenT n m = (TauCeti.permCoxeterSystem n).wordProd
      ((List.finRange (m - 1)).map fun j : Fin (m - 1) ↦ ⟨(j : ℕ), by omega⟩) :=
  dite_eq_left_of_eq_true (eq_true ⟨hm₂, hmn⟩)
theorem symGenT_of_not_range {n m : ℕ} (h : ¬ (2 ≤ m ∧ m ≤ n)) : symGenT n m = 1 :=
  dite_eq_right_of_eq_false (eq_false h)
@[simp] theorem symGenT_zero (n : ℕ) : symGenT n 0 = 1 := symGenT_of_not_range (by omega)
@[simp] theorem symGenT_one (n : ℕ) : symGenT n 1 = 1 := symGenT_of_not_range (by omega)

/-- One-line action of `t_m` (`2 ≤ m ≤ n`) matching `[m; 1; 2; ...; m - 1; m + 1; ...; n]`. -/
theorem symOneLine_symGenT {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) (j : Fin n) :
    (symOneLine (symGenT n m) j : ℕ) =
      if (j : ℕ) = 0 then m - 1 else if (j : ℕ) < m then (j : ℕ) - 1 else (j : ℕ) := by
  have hword : ∀ (k : ℕ) (hk : k ≤ n - 1) (x : Fin n),
      (symOneLine ((TauCeti.permCoxeterSystem n).wordProd
        ((List.finRange k).map fun i : Fin k ↦ ⟨(i : ℕ), by omega⟩)) x : ℕ) =
        if (x : ℕ) = 0 then k else if (x : ℕ) ≤ k then (x : ℕ) - 1 else (x : ℕ) := by
    intro k hk; induction k with
    | zero =>
      intro x; rw [List.finRange_zero, List.map_nil, CoxeterSystem.wordProd_nil, symOneLine_one]
      split_ifs <;> omega
    | succ k ih =>
      intro x; rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
        CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, symOneLine_mul,
        ← symSimple_def, val_symOneLine_symSimple,
        show ((List.finRange k).map
            ((fun i : Fin (k + 1) ↦ (⟨(i : ℕ), by omega⟩ : Fin (n - 1))) ∘ Fin.castSucc)) =
          (List.finRange k).map fun i : Fin k ↦ ⟨(i : ℕ), by omega⟩ by ext i; simp,
        ih (by omega) x]; dsimp only [Fin.val_last]; split_ifs <;> omega
  rw [symGenT_eq_wordProd hm₂ hmn, hword (m - 1) (by omega) j]; split_ifs <;> omega

/-- Closed-form one-line formula for natural powers `t_m ^ r` for all `1 ≤ m ≤ n` and `r ≤ m`. -/
theorem symOneLine_symGenT_pow {n m r : ℕ} (hm₁ : 1 ≤ m) (hmn : m ≤ n) (hr : r ≤ m) (j : Fin n) :
    (symOneLine (symGenT n m ^ r) j : ℕ) = if (j : ℕ) < r then (j : ℕ) + m - r
      else if (j : ℕ) < m then (j : ℕ) - r else (j : ℕ) := by
  rcases eq_or_lt_of_le hm₁ with rfl | hm₂
  · rw [symGenT_one, one_pow, symOneLine_one]; split_ifs <;> omega
  · induction r generalizing j with
    | zero => rw [pow_zero, symOneLine_one]; split_ifs <;> omega
    | succ r ih =>
      rw [pow_succ, symOneLine_mul, symOneLine_symGenT hm₂ hmn, ih (by omega)]
      split_ifs <;> omega

/-- For `2 ≤ m ≤ n`, `symGenT n m` is a single cycle (`IsCycle`). -/
theorem isCycle_symGenT {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) : (symGenT n m).IsCycle := by
  let x₀ : Fin n := ⟨0, by omega⟩; refine ⟨x₀, fun h ↦ ?_, fun y hy ↦ ?_⟩
  · have h0 := congrArg (fun z ↦ (symOneLine (symGenT n m) z : ℕ)) h
    rw [show symOneLine (symGenT n m) (symGenT n m x₀) = x₀ by simp [symOneLine_def],
      symOneLine_symGenT hm₂ hmn x₀] at h0; dsimp [x₀] at h0; omega
  · have hym : (y : ℕ) < m := by
      by_contra hge
      have hfix : symOneLine (symGenT n m) y = y :=
        Fin.ext (by rw [symOneLine_symGenT hm₂ hmn y]; split_ifs <;> omega)
      exact hy (by simpa [symOneLine_def] using (congrArg (symGenT n m) hfix).symm)
    refine ⟨-(((m - (y : ℕ)) % m : ℕ) : ℤ), ?_⟩; rw [zpow_neg, zpow_natCast]
    change symOneLine (symGenT n m ^ ((m - (y : ℕ)) % m)) x₀ = y; ext
    rw [symOneLine_symGenT_pow (by omega) hmn (Nat.le_of_lt (Nat.mod_lt _ (by omega))) x₀]
    dsimp [x₀]; rcases Nat.eq_zero_or_pos (y : ℕ) with hy0 | _
    · simp [hy0]
    · rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega

@[simp] theorem symGenT_pow_self (n m : ℕ) : symGenT n m ^ m = 1 := by
  by_cases hm : 2 ≤ m ∧ m ≤ n
  · rw [eq_iff_forall_symOneLine]; intro j; ext
    rw [symOneLine_symGenT_pow (by omega) hm.2 le_rfl, symOneLine_one]; split_ifs <;> omega
  · rw [symGenT_of_not_range hm, one_pow]
/-- For `2 ≤ m ≤ n`, `symGenT n m` has order `m`. -/
theorem orderOf_symGenT {n m : ℕ} (hm₂ : 2 ≤ m) (hmn : m ≤ n) : orderOf (symGenT n m) = m := by
  rw [orderOf_eq_iff (by omega)]; refine ⟨symGenT_pow_self n m, fun r hrm hr0 hpow ↦ ?_⟩
  have h0 := congrArg (fun σ ↦ (symOneLine σ ⟨0, by omega⟩ : ℕ)) hpow
  rw [symOneLine_symGenT_pow (by omega) hmn (by omega), symOneLine_one] at h0
  dsimp only at h0; split_ifs at h0; omega

/-- Evaluates `i : Fin (n - 1) → ℕ` in standard OGS order `t_2^{i_2} · t_3^{i_3} ⋯ t_n^{i_n}`. -/
noncomputable def symOGSEval (n : ℕ) (i : Fin (n - 1) → ℕ) : Equiv.Perm (Fin n) :=
  ((List.finRange (n - 1)).map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ i k).prod
theorem symOGSEval_def (n : ℕ) (i : Fin (n - 1) → ℕ) : symOGSEval n i =
    ((List.finRange (n - 1)).map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ i k).prod :=
  (rfl)
/-- Sparse evaluation of `symOGSEval n i` along a strictly increasing index list `L`. -/
theorem symOGSEval_eq_prod_of_pairwise_lt {n : ℕ} {L : List (Fin (n - 1))}
    (hL : L.Pairwise (· < ·)) {i : Fin (n - 1) → ℕ} (hzero : ∀ k : Fin (n - 1), k ∉ L → i k = 0) :
    symOGSEval n i = (L.map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ i k).prod := by
  symm; refine prod_map_eq_of_pairwise_lt hL (List.pairwise_lt_finRange (n - 1))
    (fun x _ ↦ List.mem_finRange x) fun k _ hk ↦ ?_
  rw [hzero k hk, pow_zero]

/-- Bijection between canonical exponent tuples `0 ≤ i_k < k` and `Equiv.Perm (Fin n)`. -/
noncomputable def symOGSEquiv (n : ℕ) :
    {i : Fin (n - 1) → ℕ // ∀ k : Fin (n - 1), i k < (k : ℕ) + 2} ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ symOGSEval n i.1) <|
    bijective_prod_of_triangular_symOneLine (fun k r ↦ symGenT n ((k : ℕ) + 2) ^ r)
      (fun k r hr x hx ↦ by
        ext; rw [symOneLine_symGenT_pow (by omega) (by omega) (by omega)]; split_ifs <;> omega)
      (fun k r hr ↦ by
        rw [symOneLine_symGenT_pow (by omega) (by omega) (by omega)]; dsimp only
        split_ifs <;> omega)
@[simp] theorem symOGSEquiv_apply (n : ℕ)
    (i : {i : Fin (n - 1) → ℕ // ∀ k : Fin (n - 1), i k < (k : ℕ) + 2}) :
    symOGSEquiv n i = symOGSEval n i.1 := (rfl)
theorem symOGSEquiv_symm_apply_symOGSEval {n : ℕ} {i : Fin (n - 1) → ℕ}
    (hi : ∀ k : Fin (n - 1), i k < (k : ℕ) + 2) :
    ((symOGSEquiv n).symm (symOGSEval n i)).1 = i :=
  congrArg Subtype.val ((symOGSEquiv n).symm_apply_apply ⟨i, hi⟩)

/-- The standard ordered generating system `⟨t_2, t_3, ..., t_n⟩` of `Equiv.Perm (Fin n)`. -/
noncomputable def symStandardOGS (n : ℕ) :
    OrderedGeneratingSystem (Equiv.Perm (Fin n)) (n - 1) where
  gen k := symGenT n ((k : ℕ) + 2)
  bound k := (k : ℕ) + 2
  bound_dvd_orderOf k _ := by
    rw [orderOf_symGenT (by omega) (by omega)]; exact ⟨by omega, dvd_rfl⟩
  bound_eq_zero_of_orderOf_eq_zero k hk := by
    rw [orderOf_symGenT (by omega) (by omega)] at hk; omega
  existsUnique_presentation π := by
    let e := (symOGSEquiv n).symm π
    have hord : ∀ k : Fin (n - 1), orderOf (symGenT n ((k : ℕ) + 2)) ≠ 0 := fun k ↦ by
      rw [orderOf_symGenT (by omega) (by omega)]; omega
    refine ⟨fun k ↦ (e.1 k : ℤ), ⟨fun k _ ↦ ⟨Nat.cast_nonneg _, ?_⟩, ?_⟩, ?_⟩
    · dsimp only; exact_mod_cast e.2 k
    · simp only [zpow_natCast]
      rw [← symOGSEval_def, ← symOGSEquiv_apply]; exact (symOGSEquiv n).apply_symm_apply π
    · rintro exp ⟨hvalid, heval⟩
      have hnat : ∀ k : Fin (n - 1), ((exp k).toNat : ℤ) = exp k := fun k ↦
        Int.toNat_of_nonneg (hvalid k (hord k)).1
      have hlt : ∀ k : Fin (n - 1), (exp k).toNat < (k : ℕ) + 2 := fun k ↦ by
        have := hvalid k (hord k); omega
      have heval' : symOGSEval n (fun k ↦ (exp k).toNat) = π := by
        rw [symOGSEval_def, ← heval]
        exact congrArg List.prod (List.map_congr_left fun k _ ↦ by rw [← zpow_natCast, hnat k])
      have heq := (symOGSEquiv n).injective (show symOGSEquiv n ⟨_, hlt⟩ = symOGSEquiv n e from
        heval'.trans ((symOGSEquiv n).apply_symm_apply π).symm)
      ext k; rw [← hnat k, ← congrFun (congrArg Subtype.val heq) k]
@[simp] theorem symStandardOGS_gen (n : ℕ) (k : Fin (n - 1)) :
    (symStandardOGS n).gen k = symGenT n ((k : ℕ) + 2) := (rfl)
@[simp] theorem symStandardOGS_bound (n : ℕ) (k : Fin (n - 1)) :
    (symStandardOGS n).bound k = (k : ℕ) + 2 := (rfl)

/-- The cycles `{t_m | 2 ≤ m ≤ n}` generate `Equiv.Perm (Fin n)`. -/
theorem closure_symGenT (n : ℕ) :
    Subgroup.closure {σ : Equiv.Perm (Fin n) | ∃ m, (2 ≤ m ∧ m ≤ n) ∧ symGenT n m = σ} = ⊤ := by
  have hset : {σ : Equiv.Perm (Fin n) | ∃ m, (2 ≤ m ∧ m ≤ n) ∧ symGenT n m = σ} =
      Set.range (symStandardOGS n).gen := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_range, symStandardOGS_gen]
    refine ⟨?_, fun ⟨k, hk⟩ ↦ ⟨(k : ℕ) + 2, ⟨by omega, by omega⟩, hk⟩⟩
    rintro ⟨m, ⟨hm₂, hmn⟩, rfl⟩; exact ⟨⟨m - 2, by omega⟩, by dsimp only; congr 1; omega⟩
  rw [hset]; exact (symStandardOGS n).closure_range_gen

/-! ### Exchange laws for `t_q^{i_q} · t_p^{i_p}` and two-generator canonical forms -/

private def IsCycleStep (m r a b : ℕ) : Prop :=
  (a < r ∧ b = a + m - r) ∨ (r ≤ a ∧ a < m ∧ b = a - r) ∨ (m ≤ a ∧ b = a)
private lemma isCycleStep_symGenT_pow {n m r : ℕ} (hb : 1 ≤ m ∧ m ≤ n ∧ r ≤ m) (j : Fin n) :
    IsCycleStep m r (j : ℕ) (symOneLine (symGenT n m ^ r) j : ℕ) := by
  rw [symOneLine_symGenT_pow hb.1 hb.2.1 hb.2.2 j]; dsimp only [IsCycleStep]; split_ifs <;> omega
private lemma eq_of_cycleStep₂_three {n m₁ r₁ m₂ r₂ a₁ e₁ a₂ e₂ a₃ e₃ : ℕ}
    (h₁ : 1 ≤ m₁ ∧ m₁ ≤ n ∧ r₁ ≤ m₁) (h₂ : 1 ≤ m₂ ∧ m₂ ≤ n ∧ r₂ ≤ m₂)
    (g₁ : 1 ≤ a₁ ∧ a₁ ≤ n ∧ e₁ ≤ a₁) (g₂ : 1 ≤ a₂ ∧ a₂ ≤ n ∧ e₂ ≤ a₂)
    (g₃ : 1 ≤ a₃ ∧ a₃ ≤ n ∧ e₃ ≤ a₃)
    (heq : ∀ j y₁ y₂ x₁ x₂ x₃ : ℕ, IsCycleStep m₁ r₁ j y₁ → IsCycleStep m₂ r₂ y₁ y₂ →
      IsCycleStep a₁ e₁ j x₁ → IsCycleStep a₂ e₂ x₁ x₂ → IsCycleStep a₃ e₃ x₂ x₃ → y₂ = x₃) :
    symGenT n m₁ ^ r₁ * symGenT n m₂ ^ r₂ =
      symGenT n a₁ ^ e₁ * symGenT n a₂ ^ e₂ * symGenT n a₃ ^ e₃ := by
  rw [eq_iff_forall_symOneLine]; intro j; ext; simp only [symOneLine_mul]
  exact heq (j : ℕ) _ _ _ _ _ (isCycleStep_symGenT_pow h₁ j) (isCycleStep_symGenT_pow h₂ _)
    (isCycleStep_symGenT_pow g₁ j) (isCycleStep_symGenT_pow g₂ _) (isCycleStep_symGenT_pow g₃ _)

/-- Unified piecewise exchange law rewriting `t_q^{i_q} · t_p^{i_p}` for `2 ≤ p < q ≤ n`. -/
theorem symGenT_exchange {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q) :
    symGenT n q ^ iq * symGenT n p ^ ip =
      if p ≤ q - iq then symGenT n (iq + ip) ^ iq * symGenT n (p + iq) ^ ip * symGenT n q ^ iq
      else if ip ≤ q - iq then
        symGenT n iq ^ (p + iq - q) * symGenT n (iq + ip) ^ (q - p) * symGenT n q ^ (iq + ip)
      else symGenT n (p + iq - q) ^ (iq + ip - q) * symGenT n iq ^ (p - ip) *
        symGenT n q ^ (iq + ip - p) := by
  split_ifs with h₁ h₂ <;>
    refine eq_of_cycleStep₂_three (by omega) (by omega) (by omega) (by omega) (by omega)
      fun j y₁ y₂ x₁ x₂ x₃ hq hp s₁ s₂ s₃ ↦ ?_ <;>
    (rcases hq with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
      (rcases hp with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩; all_goals try omega) <;>
      (rcases s₁ with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩; all_goals try omega) <;>
      (rcases s₂ with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩; all_goals try omega) <;>
      (rcases s₃ with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega))

/-- First exchange law (`p ≤ q - i_q`) for `t_q^{i_q} · t_p^{i_p}`. -/
theorem symGenT_exchange_of_le_sub {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q) (hcase : p ≤ q - iq) :
    symGenT n q ^ iq * symGenT n p ^ ip =
      symGenT n (iq + ip) ^ iq * symGenT n (p + iq) ^ ip * symGenT n q ^ iq := by
  rw [symGenT_exchange hp₂ hpq hqn hip₁ hip hiq₁ hiq]; split_ifs; rfl

/-- Second exchange law (`i_p ≤ q - i_q ≤ p`) for `t_q^{i_q} · t_p^{i_p}`. -/
theorem symGenT_exchange_of_between {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q)
    (hlo : ip ≤ q - iq) (hhi : q - iq ≤ p) :
    symGenT n q ^ iq * symGenT n p ^ ip =
      symGenT n iq ^ (p + iq - q) * symGenT n (iq + ip) ^ (q - p) * symGenT n q ^ (iq + ip) := by
  rcases eq_or_lt_of_le hhi with heq | hlt
  · rw [symGenT_exchange_of_le_sub hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega),
      show p + iq - q = 0 by omega, show q - p = iq by omega, show p + iq = q by omega,
      pow_zero, one_mul, mul_assoc, ← pow_add, add_comm ip iq]
  · rw [symGenT_exchange hp₂ hpq hqn hip₁ hip hiq₁ hiq]; split_ifs <;> first | rfl | omega

/-- Third exchange law (`q - i_q ≤ i_p`) for `t_q^{i_q} · t_p^{i_p}`. -/
theorem symGenT_exchange_of_sub_le {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q) (hcase : q - iq ≤ ip) :
    symGenT n q ^ iq * symGenT n p ^ ip = symGenT n (p + iq - q) ^ (iq + ip - q) *
      symGenT n iq ^ (p - ip) * symGenT n q ^ (iq + ip - p) := by
  rcases eq_or_lt_of_le hcase with heq | hlt
  · rw [symGenT_exchange_of_between hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega) (by omega),
      show p + iq - q = p - ip by omega, show iq + ip - q = 0 by omega,
      show iq + ip - p = q - p by omega, show iq + ip = q by omega,
      symGenT_pow_self, mul_one, pow_zero, one_mul]
  · rw [symGenT_exchange hp₂ hpq hqn hip₁ hip hiq₁ hiq]; split_ifs <;> first | rfl | omega

/-- Boundary exchange law (`q - i_q = p`) giving two canonical generators. -/
theorem symGenT_exchange_of_sub_eq_left {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q)
    (heq : q - iq = p) : symGenT n q ^ iq * symGenT n p ^ ip =
      symGenT n (iq + ip) ^ iq * symGenT n q ^ (iq + ip) := by
  rw [symGenT_exchange_of_le_sub hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega),
    show p + iq = q by omega, mul_assoc, ← pow_add, add_comm ip iq]

/-- Boundary exchange law (`q - i_q = i_p`) giving two canonical generators. -/
theorem symGenT_exchange_of_sub_eq_right {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q)
    (heq : q - iq = ip) : symGenT n q ^ iq * symGenT n p ^ ip =
      symGenT n iq ^ (p - ip) * symGenT n q ^ (q - p) := by
  rw [symGenT_exchange_of_sub_le hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega),
    show iq + ip - q = 0 by omega, show iq + ip - p = q - p by omega, pow_zero, one_mul]

private lemma symOGS_support_card_of_pairwise {n : ℕ} (L : List (Fin (n - 1)))
    (exp : Fin (n - 1) → ℕ) (hL : L.Pairwise (· < ·))
    (hvalid : ∀ k : Fin (n - 1), exp k < (k : ℕ) + 2)
    (hsupp : ∀ k : Fin (n - 1), exp k ≠ 0 ↔ k ∈ L) :
    (Finset.univ.filter fun k : Fin (n - 1) ↦ ((symOGSEquiv n).symm
      ((L.map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ exp k).prod)).1 k ≠ 0).card =
      L.length := by
  rw [← symOGSEval_eq_prod_of_pairwise_lt hL (fun k hk ↦ not_imp_comm.mp (hsupp k).mp hk),
    symOGSEquiv_symm_apply_symOGSEval hvalid,
    show (Finset.univ.filter fun k : Fin (n - 1) ↦ exp k ≠ 0) = L.toFinset by
      ext k; simp [hsupp k], List.toFinset_card_of_nodup (hL.imp ne_of_lt)]
private lemma symOGS_support_card_two {n a b ea eb : ℕ} (ha₂ : 2 ≤ a) (hab : a < b) (hbn : b ≤ n)
    (hea₀ : 0 < ea) (hea : ea < a) (heb₀ : 0 < eb) (heb : eb < b) :
    (Finset.univ.filter fun k : Fin (n - 1) ↦
      ((symOGSEquiv n).symm (symGenT n a ^ ea * symGenT n b ^ eb)).1 k ≠ 0).card = 2 := by
  let ka : Fin (n - 1) := ⟨a - 2, by omega⟩; let kb : Fin (n - 1) := ⟨b - 2, by omega⟩
  have hkab : ka < kb := Fin.lt_def.mpr (by dsimp [ka, kb]; omega)
  let exp : Fin (n - 1) → ℕ :=
    fun k ↦ if (k : ℕ) = a - 2 then ea else if (k : ℕ) = b - 2 then eb else 0
  have hcard := symOGS_support_card_of_pairwise [ka, kb] exp (by simp [hkab])
    (fun k ↦ by dsimp only [exp]; split_ifs <;> omega) (fun k ↦ by
      simp only [exp, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, ka, kb]
      split_ifs <;> omega)
  rwa [show ([ka, kb].map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ exp k).prod =
      symGenT n a ^ ea * symGenT n b ^ eb by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, exp, ka, kb,
      Nat.sub_add_cancel ha₂, Nat.sub_add_cancel (by omega : 2 ≤ b)]
    split_ifs <;> first | rfl | omega] at hcard
private lemma symOGS_support_card_three {n a b c ea eb ec : ℕ} (ha₂ : 2 ≤ a) (hab : a < b)
    (hbc : b < c) (hcn : c ≤ n) (hea₀ : 0 < ea) (hea : ea < a) (heb₀ : 0 < eb) (heb : eb < b)
    (hec₀ : 0 < ec) (hec : ec < c) :
    (Finset.univ.filter fun k : Fin (n - 1) ↦ ((symOGSEquiv n).symm
      (symGenT n a ^ ea * symGenT n b ^ eb * symGenT n c ^ ec)).1 k ≠ 0).card = 3 := by
  let ka : Fin (n - 1) := ⟨a - 2, by omega⟩; let kb : Fin (n - 1) := ⟨b - 2, by omega⟩
  let kc : Fin (n - 1) := ⟨c - 2, by omega⟩
  have hkab : ka < kb := Fin.lt_def.mpr (by dsimp [ka, kb]; omega)
  have hkbc : kb < kc := Fin.lt_def.mpr (by dsimp [kb, kc]; omega)
  let exp : Fin (n - 1) → ℕ := fun k ↦ if (k : ℕ) = a - 2 then ea
    else if (k : ℕ) = b - 2 then eb else if (k : ℕ) = c - 2 then ec else 0
  have hcard := symOGS_support_card_of_pairwise [ka, kb, kc] exp
    (by simp [hkab, hkbc, lt_trans hkab hkbc])
    (fun k ↦ by dsimp only [exp]; split_ifs <;> omega) (fun k ↦ by
      simp only [exp, List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, ka, kb, kc]
      split_ifs <;> omega)
  rwa [show ([ka, kb, kc].map fun k : Fin (n - 1) ↦ symGenT n ((k : ℕ) + 2) ^ exp k).prod =
      symGenT n a ^ ea * symGenT n b ^ eb * symGenT n c ^ ec by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
      exp, ka, kb, kc, Nat.sub_add_cancel ha₂, Nat.sub_add_cancel (by omega : 2 ≤ b),
      Nat.sub_add_cancel (by omega : 2 ≤ c)]
    split_ifs <;> first | rfl | omega] at hcard

/-- Exact count of nonzero canonical OGS exponents in `t_q^{i_q} · t_p^{i_p}` (`2 ≤ p < q ≤ n`):
`2` when `q - i_q = p` or `q - i_q = i_p`, and `3` otherwise. -/
theorem card_support_symOGS_exchange {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q) (hqn : q ≤ n)
    (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q) :
    (Finset.univ.filter fun k : Fin (n - 1) ↦
      ((symOGSEquiv n).symm (symGenT n q ^ iq * symGenT n p ^ ip)).1 k ≠ 0).card =
      if q - iq = p ∨ q - iq = ip then 2 else 3 := by
  split_ifs with hboundary
  · rcases hboundary with hp_eq | hip_eq
    · rw [symGenT_exchange_of_sub_eq_left hp₂ hpq hqn hip₁ hip hiq₁ hiq hp_eq]
      exact symOGS_support_card_two (by omega) (by omega) hqn (by omega) (by omega)
        (by omega) (by omega)
    · rw [symGenT_exchange_of_sub_eq_right hp₂ hpq hqn hip₁ hip hiq₁ hiq hip_eq]
      exact symOGS_support_card_two (by omega) hiq hqn (by omega) (by omega) (by omega) (by omega)
  · rcases lt_or_gt_of_ne (Ne.symm (not_or.mp hboundary).1) with h₁ | h_gt₁
    · rw [symGenT_exchange_of_le_sub hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega)]
      exact symOGS_support_card_three (by omega) (by omega) (by omega) hqn
        (by omega) (by omega) (by omega) (by omega) (by omega) hiq
    · rcases lt_or_gt_of_ne (Ne.symm (not_or.mp hboundary).2) with h₂ | h₃
      · rw [symGenT_exchange_of_between hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega) (by omega)]
        exact symOGS_support_card_three (by omega) (by omega) (by omega) hqn
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [symGenT_exchange_of_sub_le hp₂ hpq hqn hip₁ hip hiq₁ hiq (by omega)]
        exact symOGS_support_card_three (by omega) (by omega) hiq hqn
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The canonical OGS presentation of `t_q^{i_q} · t_p^{i_p}` (`2 ≤ p < q ≤ n`, `1 ≤ i_p < p`,
`1 ≤ i_q < q`) involves nonzero powers of exactly two distinct canonical generators if and only if
`q - i_q = p` or `q - i_q = i_p`. -/
theorem card_support_symOGS_exchange_eq_two_iff {n p q ip iq : ℕ} (hp₂ : 2 ≤ p) (hpq : p < q)
    (hqn : q ≤ n) (hip₁ : 1 ≤ ip) (hip : ip < p) (hiq₁ : 1 ≤ iq) (hiq : iq < q) :
    (Finset.univ.filter fun k : Fin (n - 1) ↦
      ((symOGSEquiv n).symm (symGenT n q ^ iq * symGenT n p ^ ip)).1 k ≠ 0).card = 2 ↔
      q - iq = p ∨ q - iq = ip := by
  rw [card_support_symOGS_exchange hp₂ hpq hqn hip₁ hip hiq₁ hiq]; split_ifs with h <;> simp [h]

end Papers.arxiv_2205_00596
