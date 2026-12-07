module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. L. Polyakov, "A note on the Canonical
   Ramsey Theorem and Ramsey ultrafilters", arXiv:2203.10293 (v2),
   https://arxiv.org/abs/2203.10293. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
public import PaperLib.Order.Filter.FubiniSum
public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Data.Nat.Pairing

/-!
# Ramsey Ultrafilters, $n$-ary Ultrafilter Extensions, and Iterated Products

This module formalizes the ultrafilter foundations and the congruence lemma for $n$-ary
ultrafilter extensions from Section 2 of N. L. Polyakov, *"A note on the Canonical Ramsey Theorem
and Ramsey ultrafilters"* (`arXiv:2203.10293v2`), under standard Lean axioms.

## Main declarations

- `IsRamsey`, `IsRKMinimal`, `isSelective_iff_inj_or_const`, `isSelective_iff_isRKMinimal`,
  `isRamsey_iff_isSelective`, `isRamsey_iff_isRKMinimal`: Ramsey ultrafilters, Rudin–Keisler
  minimal ultrafilters, and the classical equivalence between Ramsey, selective, and minimal
  ultrafilters on $\mathbb{N}$ under standard Lean axioms.
- `ultraExt`, `ultraExt_zero`, `ultraExt_succ`, `mem_ultraExt_succ_iff`,
  `ultraExt_one_eq_map`, `map_ultraExt`, `ultraExt_rudinKeislerEquiv_of_injective`: recursive
  $n$-ary ultrafilter extensions of maps $\alpha^n \to \beta$, membership characterization,
  Saveliev's composition law, and Rudin–Keisler equivalence of injective extensions.
- `tupleEncode`, `tupleEncode_injective`, `ultraPow`,
  `ultraPow_rudinKeislerEquiv_of_injective`, `ultraPow_one_rudinKeislerEquiv`,
  `ultraPow_succ_rudinKeislerEquiv`, `rudinKeislerLe_ultraPow`, `rudinKeislerLt_ultraPow`:
  pairing-based tuple encoding, iterated Rudin–Keisler powers $u^{\times m}$, comparison with
  Fubini products, and strict Rudin–Keisler inequalities $u <_{\mathrm{RK}} u^{\times m}$ for
  $m \ge 2$ and free $u$.
- `ultraExt_eq_of_eventually_eq`: invariance of diagonal $n$-ary ultrafilter extensions
  $\widetilde{f}(u, \ldots, u)$ under agreement on strictly increasing tuples from a member of a
  free ultrafilter $u$, together with positive and sharpness witnesses on `Filter.hyperfilter ℕ`
  and principal ultrafilters.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2203.10293v2`,
lines 582–622 and 656–698):
- Ramsey, selective, and Rudin–Keisler minimal ultrafilters (Section 2, paragraphs 1–3):
  `IsRamsey`, `IsRKMinimal`, `isSelective_iff_inj_or_const`, `isSelective_iff_isRKMinimal`,
  `isRamsey_iff_isSelective`, `isRamsey_iff_isRKMinimal`.
- $n$-ary ultrafilter extensions and iterated products (Section 2, paragraphs 5–6):
  `ultraExt`, `ultraExt_zero`, `ultraExt_succ`, `mem_ultraExt_succ_iff`,
  `ultraExt_one_eq_map`, `map_ultraExt`, `ultraExt_rudinKeislerEquiv_of_injective`, `tupleEncode`,
  `ultraPow`, `ultraPow_rudinKeislerEquiv_of_injective`, `ultraPow_one_rudinKeislerEquiv`,
  `ultraPow_succ_rudinKeislerEquiv`, `rudinKeislerLe_ultraPow`, `rudinKeislerLt_ultraPow`.
- Proposition 1 (, lines 656–698): `ultraExt_eq_of_eventually_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10293

/-! ### 1. Ramsey, Selective, and Minimal Ultrafilters -/

section RamseyAndMinimal

/-- A nonprincipal ultrafilter `u` on `ℕ` is *Ramsey* if for every `n ≥ 1` and every finite
partition `P` of the `n`-element subsets of `ℕ`, `u` contains a set `X` whose `n`-element subsets
all lie in a single piece `S ∈ P`. -/
def IsRamsey (u : Ultrafilter ℕ) : Prop :=
  u.IsFree ∧ ∀ n ≥ 1, ∀ P : Set (Set (Finset ℕ)),
    P.Finite → ⋃₀ P = Finset.kSubsets Set.univ n → P.PairwiseDisjoint id →
      ∃ X ∈ u, ∃ S ∈ P, Finset.kSubsets X n ⊆ S

/-- Definitional unfolding of `IsRamsey`. -/
lemma isRamsey_def (u : Ultrafilter ℕ) :
    IsRamsey u = (u.IsFree ∧ ∀ n ≥ 1, ∀ P : Set (Set (Finset ℕ)),
      P.Finite → ⋃₀ P = Finset.kSubsets Set.univ n → P.PairwiseDisjoint id →
        ∃ X ∈ u, ∃ S ∈ P, Finset.kSubsets X n ⊆ S) :=
  rfl

/-- Logical equivalence unfolding `IsRamsey`. -/
@[simp, grind =]
lemma isRamsey_iff {u : Ultrafilter ℕ} :
    IsRamsey u ↔ u.IsFree ∧ ∀ n ≥ 1, ∀ P : Set (Set (Finset ℕ)),
      P.Finite → ⋃₀ P = Finset.kSubsets Set.univ n → P.PairwiseDisjoint id →
        ∃ X ∈ u, ∃ S ∈ P, Finset.kSubsets X n ⊆ S :=
  Iff.rfl

/-- Every Ramsey ultrafilter on `ℕ` is free. -/
lemma IsRamsey.isFree {u : Ultrafilter ℕ} (hu : IsRamsey u) : u.IsFree :=
  hu.1

/-- An ultrafilter `u` on `ℕ` is *Rudin–Keisler minimal* if it is free and every ultrafilter `v`
Rudin–Keisler below `u` is either principal or has `u` Rudin–Keisler below `v`. -/
def IsRKMinimal (u : Ultrafilter ℕ) : Prop :=
  u.IsFree ∧ ∀ v : Ultrafilter ℕ, v.RudinKeislerLe u → ¬ v.IsFree ∨ u.RudinKeislerLe v

/-- Definitional unfolding of `IsRKMinimal`. -/
lemma isRKMinimal_def (u : Ultrafilter ℕ) :
    IsRKMinimal u =
      (u.IsFree ∧ ∀ v : Ultrafilter ℕ, v.RudinKeislerLe u → ¬ v.IsFree ∨ u.RudinKeislerLe v) :=
  rfl

/-- Logical equivalence unfolding `IsRKMinimal`. -/
@[simp, grind =]
lemma isRKMinimal_iff {u : Ultrafilter ℕ} :
    IsRKMinimal u ↔
      u.IsFree ∧ ∀ v : Ultrafilter ℕ, v.RudinKeislerLe u → ¬ v.IsFree ∨ u.RudinKeislerLe v :=
  Iff.rfl

/-- Every Rudin–Keisler minimal ultrafilter on `ℕ` is free. -/
lemma IsRKMinimal.isFree {u : Ultrafilter ℕ} (hu : IsRKMinimal u) : u.IsFree :=
  hu.1

/-- Characterization of selective ultrafilters on `ℕ` in terms of injectivity or constancy on a
member set. -/
theorem isSelective_iff_inj_or_const (u : Ultrafilter ℕ) :
    u.IsSelective ↔
      u.IsFree ∧ ∀ f : ℕ → ℕ, ∃ X ∈ u, Set.InjOn f X ∨ ∃ c : ℕ, ∀ x ∈ X, f x = c := by
  rw [Ultrafilter.isSelective_iff_isFree_and_forall]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  refine ⟨fun h ↦ ?_, fun ⟨X, hXu, hX⟩ ↦ ?_⟩
  · rcases h with hbd | hinj
    · have hnotnon : ¬ (u : Filter ℕ).IsNonconstantMod f := fun hnon ↦
        (Ultrafilter.not_isBoundedMod_iff_isNonconstantMod u f).mpr hnon hbd
      obtain ⟨c, hc⟩ :=
        (Ultrafilter.not_isNonconstantMod_iff_exists_eventuallyEq_const u f).mp hnotnon
      exact ⟨{x : ℕ | f x = c}, hc, Or.inr ⟨c, fun _ hx ↦ hx⟩⟩
    · obtain ⟨X, hXu, hXinj⟩ := Filter.isInjMod_iff.mp hinj
      exact ⟨X, hXu, Or.inl hXinj⟩
  · rcases hX with hXinj | ⟨c, hc⟩
    · exact Or.inr (Filter.isInjMod_iff.mpr ⟨X, hXu, hXinj⟩)
    · exact Or.inl (Filter.isBoundedMod_iff.mpr
        ⟨c, Filter.mem_of_superset hXu fun x hx ↦ le_of_eq (hc x hx)⟩)

/-- An ultrafilter on `ℕ` is selective if and only if it is Rudin–Keisler minimal among free
ultrafilters. -/
theorem isSelective_iff_isRKMinimal (u : Ultrafilter ℕ) :
    u.IsSelective ↔ IsRKMinimal u := by
  rw [Ultrafilter.isSelective_iff_isFree_and_forall, isRKMinimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsel v hvle ↦ ?_, fun hmin g ↦ ?_⟩
  · rcases Ultrafilter.rudinKeislerLe_iff.mp hvle with ⟨π, rfl⟩
    rcases hsel π with hbd | hinj
    · left
      intro hvfree
      obtain ⟨c, hc⟩ := Filter.isBoundedMod_iff.mp hbd
      have hfin : ({y : ℕ | y ≤ c} : Set ℕ).Finite := Set.finite_le_nat c
      have hmem : ({y : ℕ | y ≤ c} : Set ℕ) ∈ Ultrafilter.map π u :=
        Ultrafilter.mem_map.mpr hc
      exact (Ultrafilter.isFree_iff_notMem_of_finite _).mp hvfree _ hfin hmem
    · right
      exact ((Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod π u).mpr hinj).rudinKeislerLe_symm
  · rcases hmin (Ultrafilter.map g u) (Ultrafilter.rudinKeislerLe_map g u) with hnotfree | hule
    · left
      rcases (Ultrafilter.map g u).le_cofinite_or_eq_pure with hcof | ⟨c, hpure⟩
      · exact (hnotfree ((Ultrafilter.isFree_iff _).mpr hcof)).elim
      · refine Filter.isBoundedMod_iff.mpr ⟨c, ?_⟩
        have hmem : ({c} : Set ℕ) ∈ Ultrafilter.map g u := by rw [hpure]; exact rfl
        exact Filter.mem_of_superset (Ultrafilter.mem_map.mp hmem) fun x hx ↦
          le_of_eq (Set.mem_singleton_iff.mp hx)
    · right
      exact (Ultrafilter.rudinKeislerEquiv_map_iff_isInjMod g u).mp
        (Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.mp
          ⟨Ultrafilter.rudinKeislerLe_map g u, hule⟩)

universe u in
/-- Coloring characterization of Ramsey ultrafilters on `ℕ`. -/
theorem isRamsey_iff_forall_coloring (u : Ultrafilter ℕ) :
    IsRamsey u ↔ u.IsFree ∧ ∀ n ≥ 1, ∀ (κ : Type u) [Finite κ] (c : Finset ℕ → κ),
      ∃ X ∈ u, ∃ i : κ, ∀ e ∈ Finset.kSubsets X n, c e = i := by
  classical
  rw [isRamsey_iff]
  refine and_congr_right fun _ ↦ ⟨fun hP n hn κ _ c ↦ ?_, fun hC n hn P hPfin hPcov hPdisj ↦ ?_⟩
  · let P : Set (Set (Finset ℕ)) :=
      (fun i : κ ↦ {e ∈ Finset.kSubsets Set.univ n | c e = i}) '' Set.univ
    have hPfin : P.Finite := Set.finite_univ.image _
    have hPcov : ⋃₀ P = Finset.kSubsets Set.univ n := by
      ext e
      simp only [P, Set.mem_sUnion, Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq,
        exists_exists_eq_and]
      exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c e, he, rfl⟩⟩
    have hPdisj : P.PairwiseDisjoint id := by
      rintro _ ⟨i₁, -, rfl⟩ _ ⟨i₂, -, rfl⟩ hne
      dsimp only [Function.onFun, id]
      rw [Set.disjoint_left]
      rintro e ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (by rw [← h1, h2])
    obtain ⟨X, hXu, S, ⟨i, -, rfl⟩, hXS⟩ := hP n hn P hPfin hPcov hPdisj
    exact ⟨X, hXu, i, fun e he ↦ (hXS he).2⟩
  · obtain ⟨e₀, he₀⟩ := Finset.nonempty_kSubsets (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) n
    have he₀_sU : e₀ ∈ ⋃₀ P := hPcov ▸ he₀
    obtain ⟨S₀, hS₀P, -⟩ := Set.mem_sUnion.mp he₀_sU
    have : Finite P := hPfin.to_subtype
    let c : Finset ℕ → ULift.{u} P := fun e ↦
      ULift.up (if he : e ∈ ⋃₀ P then
        ⟨(Set.mem_sUnion.mp he).choose, (Set.mem_sUnion.mp he).choose_spec.1⟩
      else ⟨S₀, hS₀P⟩)
    obtain ⟨X, hXu, ⟨⟨S, hSP⟩⟩, hXc⟩ := hC n hn (ULift.{u} P) c
    refine ⟨X, hXu, S, hSP, fun e he ↦ ?_⟩
    have heU : e ∈ ⋃₀ P := hPcov ▸ Finset.kSubsets_mono (Set.subset_univ X) he
    have hceq : (c e).down = ⟨S, hSP⟩ := congrArg ULift.down (hXc e he)
    have hchoose : (Set.mem_sUnion.mp heU).choose = S := by
      have := congrArg Subtype.val hceq
      simpa only [c, dite_eq_left heU] using this
    exact hchoose ▸ (Set.mem_sUnion.mp heU).choose_spec.2

private lemma isSelective_exists_diagonal_mem {u : Ultrafilter ℕ} (hu : u.IsSelective)
    (A : ℕ → Set ℕ) (hAu : ∀ n : ℕ, A n ∈ u) :
    ∃ X ∈ u, ∀ x ∈ X, ∀ y ∈ X, x < y → y ∈ A x := by
  classical
  obtain ⟨X₀, hX₀u, hfin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hu.isPPoint).2 A hAu
  let M : ℕ → ℕ := fun x ↦ (hfin x).toFinset.sup id + 1
  have hM_mem : ∀ x y : ℕ, y ∈ X₀ → M x ≤ y → y ∈ A x := by
    intro x y hyX₀ hMy
    by_contra hyAx
    have hmem : y ∈ (hfin x).toFinset := (Set.Finite.mem_toFinset (hfin x)).mpr ⟨hyX₀, hyAx⟩
    have hle : y ≤ (hfin x).toFinset.sup id := Finset.le_sup (f := id) hmem
    exact absurd hMy (not_le_of_gt (Nat.lt_succ_of_le hle))
  let b : ℕ → ℕ := fun m ↦
    Nat.rec 0 (fun _ acc ↦ max (acc + 1) ((Finset.range acc).sup M + 1)) m
  have hb0 : b 0 = 0 := rfl
  have hb_strict : StrictMono b := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (b k)) (le_max_left _ _)
  have hM_lt_b : ∀ k x : ℕ, x < b k → M x < b (k + 1) := by
    intro k x hx
    have hsup : M x ≤ (Finset.range (b k)).sup M :=
      Finset.le_sup (f := M) (Finset.mem_range.mpr hx)
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hsup) (le_max_right _ _)
  let I : ℕ → Set ℕ := fun k ↦ Set.Ico (b k) (b (k + 1))
  have hgt_id : ∀ k : ℕ, k ≤ b k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hb_strict (Nat.lt_succ_self k)))
  have hpart : Filter.IsFiniteNatPartition I := by
    refine Filter.isFiniteNatPartition_iff.mpr ⟨fun _ ↦ Set.finite_Ico _ _, ?_, ?_⟩
    · intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨hx₁l, hx₁r⟩ ⟨hx₂l, hx₂r⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : b (k₁ + 1) ≤ b k₂ := hb_strict.monotone hlt
        omega
      · have hle : b (k₂ + 1) ≤ b k₁ := hb_strict.monotone hgt
        omega
    · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
      have hex : ∃ k : ℕ, x < b (k + 1) :=
        ⟨x, lt_of_le_of_lt (hgt_id x) (hb_strict (Nat.lt_succ_self x))⟩
      refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with hk0 | hkpos
      · rw [hk0, hb0]
        exact Nat.zero_le x
      · have hmin : ¬ x < b (Nat.find hex - 1 + 1) :=
          Nat.find_min hex (Nat.sub_lt hkpos zero_lt_one)
        rw [Nat.sub_add_cancel hkpos] at hmin
        exact Nat.le_of_not_lt hmin
  obtain ⟨Y, hYu, hsel⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hu.isQPoint).2 I hpart
  let E₀ : Set ℕ := ⋃ k : ℕ, I (2 * k)
  let E₁ : Set ℕ := ⋃ k : ℕ, I (2 * k + 1)
  have hcovE : E₀ ∪ E₁ = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp
      ((Filter.isFiniteNatPartition_iff.mp hpart).2.2 ▸ Set.mem_univ x)
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨m, by simpa only [two_mul] using hxk⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨m, hxk⟩)
  have hE_union : E₀ ∪ E₁ ∈ u := by rw [hcovE]; exact Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.mp hE_union with hE₀u | hE₁u
  · refine ⟨X₀ ∩ Y ∩ E₀, Filter.inter_mem (Filter.inter_mem hX₀u hYu) hE₀u, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨k₁, hxI⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨k₂, hyI⟩ := Set.mem_iUnion.mp hy.2
    have hkne : k₁ ≠ k₂ := by
      rintro rfl
      have hcard : (Y ∩ I (2 * k₁)).ncard ≤ 1 := hsel (2 * k₁)
      have hfinI : (Y ∩ I (2 * k₁)).Finite := (Set.finite_Ico _ _).subset Set.inter_subset_right
      have heq := (Set.ncard_le_one_iff hfinI).mp hcard ⟨hx.1.2, hxI⟩ ⟨hy.1.2, hyI⟩
      omega
    have hklt : k₁ < k₂ := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact hlt
      · have hle : b (2 * k₂ + 1) ≤ b (2 * k₁) :=
          hb_strict.monotone (by omega : 2 * k₂ + 1 ≤ 2 * k₁)
        have hbx : b (2 * k₁) ≤ x := hxI.1
        have hby : y < b (2 * k₂ + 1) := hyI.2
        omega
    have hx_lt : x < b (2 * k₁ + 1) := hxI.2
    have hby : b (2 * k₁ + 2) ≤ y :=
      (hb_strict.monotone (by omega : 2 * k₁ + 2 ≤ 2 * k₂)).trans hyI.1
    exact hM_mem x y hy.1.1 (le_of_lt (lt_of_lt_of_le (hM_lt_b (2 * k₁ + 1) x hx_lt) hby))
  · refine ⟨X₀ ∩ Y ∩ E₁, Filter.inter_mem (Filter.inter_mem hX₀u hYu) hE₁u, fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨k₁, hxI⟩ := Set.mem_iUnion.mp hx.2
    obtain ⟨k₂, hyI⟩ := Set.mem_iUnion.mp hy.2
    have hkne : k₁ ≠ k₂ := by
      rintro rfl
      have hcard : (Y ∩ I (2 * k₁ + 1)).ncard ≤ 1 := hsel (2 * k₁ + 1)
      have hfinI : (Y ∩ I (2 * k₁ + 1)).Finite := (Set.finite_Ico _ _).subset Set.inter_subset_right
      have heq := (Set.ncard_le_one_iff hfinI).mp hcard ⟨hx.1.2, hxI⟩ ⟨hy.1.2, hyI⟩
      omega
    have hklt : k₁ < k₂ := by
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · exact hlt
      · have hle : b (2 * k₂ + 2) ≤ b (2 * k₁ + 1) :=
          hb_strict.monotone (by omega : 2 * k₂ + 2 ≤ 2 * k₁ + 1)
        have hbx : b (2 * k₁ + 1) ≤ x := hxI.1
        have hby : y < b (2 * k₂ + 2) := hyI.2
        omega
    have hx_lt : x < b (2 * k₁ + 2) := hxI.2
    have hby : b (2 * k₁ + 3) ≤ y :=
      (hb_strict.monotone (by omega : 2 * k₁ + 3 ≤ 2 * k₂ + 1)).trans hyI.1
    exact hM_mem x y hy.1.1 (le_of_lt (lt_of_lt_of_le (hM_lt_b (2 * k₁ + 2) x hx_lt) hby))

private lemma isSelective_coloring_homogeneous {u : Ultrafilter ℕ} (hu : u.IsSelective) :
    ∀ (n : ℕ) (κ : Type*) [Finite κ] (c : Finset ℕ → κ),
      ∃ X ∈ u, ∃ i : κ, ∀ e ∈ Finset.kSubsets X n, c e = i := by
  intro n
  induction n with
  | zero =>
    intro κ _ c
    refine ⟨Set.univ, Filter.univ_mem, c ∅, fun e he ↦ ?_⟩
    rw [Finset.kSubsets_zero, Set.mem_singleton_iff] at he
    rw [he]
  | succ n ih =>
    intro κ _ c
    have hstep : ∀ a : ℕ, ∃ A ∈ u, ∃ i : κ, ∀ d ∈ Finset.kSubsets A n, c (insert a d) = i :=
      fun a ↦ ih κ (fun d ↦ c (insert a d))
    choose A hAu col hAmono using hstep
    let B : ℕ → Set ℕ := fun a ↦ A a ∩ {y : ℕ | a < y}
    have hBu : ∀ a : ℕ, B a ∈ u := fun a ↦
      Filter.inter_mem (hAu a) (hu.isFree.le_atTop (Filter.eventually_gt_atTop a))
    have hcol_mem : ∃ i₀ : κ, {a : ℕ | col a = i₀} ∈ u := by
      have huniv : (⋃ i ∈ (Set.univ : Set κ), {a : ℕ | col a = i}) ∈ u := by
        have hEq : (⋃ i ∈ (Set.univ : Set κ), {a : ℕ | col a = i}) = Set.univ := by
          ext a; simp
        rw [hEq]
        exact Filter.univ_mem
      obtain ⟨i₀, -, hi₀⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv
      exact ⟨i₀, hi₀⟩
    obtain ⟨i₀, hZ⟩ := hcol_mem
    obtain ⟨Y, hYu, hdiag⟩ := isSelective_exists_diagonal_mem hu B hBu
    refine ⟨Y ∩ {a : ℕ | col a = i₀}, Filter.inter_mem hYu hZ, i₀, fun e he ↦ ?_⟩
    rw [Finset.mem_kSubsets] at he
    have hene : e.Nonempty := Finset.card_pos.mp (by omega)
    let a : ℕ := e.min' hene
    let d : Finset ℕ := e.erase a
    have hae : a ∈ e := Finset.min'_mem e hene
    have haX : a ∈ Y ∩ {a : ℕ | col a = i₀} := he.1 hae
    have hd_sub : (d : Set ℕ) ⊆ A a := by
      intro y hy
      have hye : y ∈ e := Finset.erase_subset a e hy
      have hyne : y ≠ a := (Finset.mem_erase.mp hy).1
      have hle : a ≤ y := Finset.min'_le e y hye
      have hlt : a < y := lt_of_le_of_ne hle hyne.symm
      exact (hdiag a haX.1 y (he.1 hye).1 hlt).1
    have hd_card : d.card = n := by
      dsimp only [d]
      have h1 := Finset.card_erase_add_one hae
      omega
    have hins : insert a d = e := Finset.insert_erase hae
    have hd_mem : d ∈ Finset.kSubsets (A a) n := Finset.mem_kSubsets.mpr ⟨hd_sub, hd_card⟩
    rw [← hins, hAmono a d hd_mem]
    exact haX.2

/-- An ultrafilter on `ℕ` is Ramsey if and only if it is selective. -/
theorem isRamsey_iff_isSelective (u : Ultrafilter ℕ) :
    IsRamsey u ↔ u.IsSelective := by
  refine ⟨fun hR ↦ (isSelective_iff_inj_or_const u).mpr ⟨hR.isFree, fun f ↦ ?_⟩, fun hS ↦ ?_⟩
  · let S₀ : Set (Finset ℕ) := {e ∈ Finset.kSubsets Set.univ 2 | ∀ x ∈ e, ∀ y ∈ e, f x = f y}
    let S₁ : Set (Finset ℕ) :=
      {e ∈ Finset.kSubsets Set.univ 2 | ¬ ∀ x ∈ e, ∀ y ∈ e, f x = f y}
    let P : Set (Set (Finset ℕ)) := {S₀, S₁}
    have hPfin : P.Finite := (Set.finite_singleton S₁).insert S₀
    have hPcov : ⋃₀ P = Finset.kSubsets Set.univ 2 := by
      ext e
      simp only [P, Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, S₀, S₁, Set.mem_ofPred_eq]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ by
        by_cases hc : ∀ x ∈ e, ∀ y ∈ e, f x = f y
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩⟩
    have hPdisj : P.PairwiseDisjoint id := by
      rintro A hA B hB hne
      dsimp only [Function.onFun, id]
      rw [Set.disjoint_left]
      intro e heA heB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact hne rfl
      · exact heB.2 heA.2
      · exact heA.2 heB.2
      · exact hne rfl
    obtain ⟨X, hXu, S, hSP, hXS⟩ := hR.2 2 (by omega) P hPfin hPcov hPdisj
    refine ⟨X, hXu, ?_⟩
    rcases hSP with rfl | rfl
    · right
      obtain ⟨x₀, hx₀⟩ := Filter.nonempty_of_mem hXu
      refine ⟨f x₀, fun x hx ↦ ?_⟩
      by_cases hxx₀ : x = x₀
      · rw [hxx₀]
      · have he : ({x, x₀} : Finset ℕ) ∈ Finset.kSubsets X 2 := by
          rw [Finset.mem_kSubsets]
          refine ⟨fun z hz ↦ ?_, Finset.card_pair hxx₀⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact (hXS he).2 x (Finset.mem_insert_self x {x₀}) x₀
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₀))
    · left
      intro x hx y hy hfx
      by_contra hxy
      have he : ({x, y} : Finset ℕ) ∈ Finset.kSubsets X 2 := by
        rw [Finset.mem_kSubsets]
        refine ⟨fun z hz ↦ ?_, Finset.card_pair hxy⟩
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      refine (hXS he).2 fun a ha b hb ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact hfx
      · exact hfx.symm
      · rfl
  · exact (isRamsey_iff_forall_coloring.{0} u).mpr
      ⟨hS.isFree, fun n _ κ _ c ↦ isSelective_coloring_homogeneous hS n κ c⟩

/-- An ultrafilter on `ℕ` is Ramsey if and only if it is Rudin–Keisler minimal among free
ultrafilters. -/
theorem isRamsey_iff_isRKMinimal (u : Ultrafilter ℕ) :
    IsRamsey u ↔ IsRKMinimal u :=
  (isRamsey_iff_isSelective u).trans (isSelective_iff_isRKMinimal u)

/-- Negative witness: no principal ultrafilter `pure n` on `ℕ` is Ramsey. -/
theorem not_isRamsey_pure (n : ℕ) : ¬ IsRamsey (pure n : Ultrafilter ℕ) :=
  fun h ↦ Ultrafilter.not_isFree_pure n h.isFree

/-- Negative witness: no principal ultrafilter `pure n` on `ℕ` is Rudin–Keisler minimal. -/
theorem not_isRKMinimal_pure (n : ℕ) : ¬ IsRKMinimal (pure n : Ultrafilter ℕ) :=
  fun h ↦ Ultrafilter.not_isFree_pure n h.isFree

/-- Unconditional witness under standard Lean axioms: there exists a free ultrafilter on `ℕ`
that is not Ramsey. -/
theorem exists_isFree_and_not_isRamsey : ∃ u : Ultrafilter ℕ, u.IsFree ∧ ¬ IsRamsey u := by
  obtain ⟨u, hfree, hnsel⟩ := Ultrafilter.exists_isFree_and_not_isSelective
  exact ⟨u, hfree, fun hR ↦ hnsel ((isRamsey_iff_isSelective u).mp hR)⟩

/-- Unconditional witness under standard Lean axioms: there exists a free ultrafilter on `ℕ`
that is not Rudin–Keisler minimal. -/
theorem exists_isFree_and_not_isRKMinimal : ∃ u : Ultrafilter ℕ, u.IsFree ∧ ¬ IsRKMinimal u := by
  obtain ⟨u, hfree, hnR⟩ := exists_isFree_and_not_isRamsey
  exact ⟨u, hfree, fun hM ↦ hnR ((isRamsey_iff_isRKMinimal u).mpr hM)⟩

end RamseyAndMinimal

/-! ### 2. $n$-ary Ultrafilter Extensions -/

section UltraExt

/-- The $n$-ary ultrafilter extension $\widetilde{f}(u_0, \ldots, u_{n-1})$ of a map
$f : \alpha^n \to \beta$ along an $n$-tuple of ultrafilters `u : Fin n → Ultrafilter α`, defined
recursively on `n`. -/
def ultraExt {α β : Type*} :
    ∀ {n : ℕ}, ((Fin n → α) → β) → (Fin n → Ultrafilter α) → Ultrafilter β
  | 0, f, _ => pure (f ![])
  | _ + 1, f, u =>
    (u 0).bind fun x ↦ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)

/-- Base case (`n = 0`) of `ultraExt`: the extension of a nullary map `f` is `pure (f ![])`. -/
@[simp]
lemma ultraExt_zero {α β : Type*} (f : (Fin 0 → α) → β) (u : Fin 0 → Ultrafilter α) :
    ultraExt f u = pure (f ![]) :=
  rfl

/-- Recursive step (`n + 1`) of `ultraExt`. -/
lemma ultraExt_succ {α β : Type*} {n : ℕ} (f : (Fin (n + 1) → α) → β)
    (u : Fin (n + 1) → Ultrafilter α) :
    ultraExt f u = (u 0).bind fun x ↦ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u) :=
  rfl

/-- Set-membership form of the recursive step for `ultraExt` in terms of members of `u 0`. -/
lemma mem_ultraExt_succ_iff {α β : Type*} {n : ℕ} {f : (Fin (n + 1) → α) → β}
    {u : Fin (n + 1) → Ultrafilter α} {S : Set β} :
    S ∈ ultraExt f u ↔
      ∀ X ∈ u 0, ∃ x ∈ X, S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u) := by
  change ({x : α | S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)} ∈ u 0) ↔ _
  refine ⟨fun h X hX ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem (Filter.inter_mem h hX)
    exact ⟨x, hx2, hx1⟩
  · by_contra hnot
    obtain ⟨x, hxc, hx⟩ := h _ ((u 0).compl_mem_iff_notMem.mpr hnot)
    exact hxc hx

/-- At arity `n = 1`, `ultraExt f u` coincides with the unary pushforward `Ultrafilter.map` along
`u 0`. -/
theorem ultraExt_one_eq_map {α β : Type*} (f : (Fin 1 → α) → β)
    (u : Fin 1 → Ultrafilter α) :
    ultraExt f u = (u 0).map (fun x ↦ f ![x]) := by
  ext S
  rw [ultraExt_succ, Ultrafilter.mem_map]
  have hcons : ∀ x : α, Fin.cons x (![] : Fin 0 → α) = ![x] := fun x ↦ by
    funext i; fin_cases i; rfl
  have hEq :
      {x : α | S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)} =
        {x : α | f ![x] ∈ S} := by
    ext x
    dsimp only [Set.mem_ofPred_eq]
    rw [ultraExt_zero, Ultrafilter.mem_pure, hcons]
  change {x : α | S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)} ∈ u 0 ↔
    (fun x ↦ f ![x]) ⁻¹' S ∈ u 0
  rw [hEq]
  rfl

/-- At arity `n = 1`, the extension of `fun xs ↦ g (xs 0)` along `fun _ ↦ u` equals
`Ultrafilter.map g u`. -/
theorem ultraExt_one_comp_zero {α β : Type*} (g : α → β) (u : Ultrafilter α) :
    ultraExt (fun xs : Fin 1 → α ↦ g (xs 0)) (fun _ ↦ u) = u.map g := by
  rw [ultraExt_one_eq_map]
  rfl

/-- The $n$-ary ultrafilter extension of any constant function `fun _ ↦ c` is `pure c`. -/
@[simp]
theorem ultraExt_const {α β : Type*} :
    ∀ {n : ℕ} (c : β) (u : Fin n → Ultrafilter α),
      ultraExt (fun _ : Fin n → α ↦ c) u = pure c
  | 0, c, u => ultraExt_zero _ u
  | _ + 1, c, u => by
    rw [ultraExt_succ]
    ext S
    change {x : α | S ∈ ultraExt (fun _ ↦ c) (Fin.tail u)} ∈ u 0 ↔ S ∈ (pure c : Ultrafilter β)
    have hconst : ∀ x : α, S ∈ ultraExt (fun _ ↦ c) (Fin.tail u) ↔
        S ∈ (pure c : Ultrafilter β) := fun _ ↦ by
      rw [ultraExt_const c (Fin.tail u)]
    by_cases hSc : S ∈ (pure c : Ultrafilter β)
    · have hEq : {x : α | S ∈ ultraExt (fun _ ↦ c) (Fin.tail u)} = Set.univ := by
        ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ (hconst x).mpr hSc⟩
      rw [hEq]
      exact ⟨fun _ ↦ hSc, fun _ ↦ Filter.univ_mem⟩
    · have hEq : {x : α | S ∈ ultraExt (fun _ ↦ c) (Fin.tail u)} = ∅ := by
        ext x; exact ⟨fun hx ↦ hSc ((hconst x).mp hx), False.elim⟩
      rw [hEq]
      exact ⟨fun hmem ↦ (Filter.empty_notMem (u 0 : Filter α) hmem).elim, fun h ↦ (hSc h).elim⟩

/-- Saveliev's composition law: postcomposing `ultraExt f u` with a unary map `h` equals
`ultraExt (h ∘ f) u`. -/
@[simp]
theorem map_ultraExt {α β γ : Type*} (h : β → γ) :
    ∀ {n : ℕ} (f : (Fin n → α) → β) (u : Fin n → Ultrafilter α),
      Ultrafilter.map h (ultraExt f u) = ultraExt (h ∘ f) u
  | 0, f, u => by
    rw [ultraExt_zero, ultraExt_zero, Ultrafilter.map_pure]
    rfl
  | n + 1, f, u => by
    ext S
    rw [Ultrafilter.mem_map, ultraExt_succ, ultraExt_succ]
    change ({x : α | h ⁻¹' S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)} ∈ u 0) ↔
      ({x : α | S ∈ ultraExt (fun xs ↦ (h ∘ f) (Fin.cons x xs)) (Fin.tail u)} ∈ u 0)
    have hEq :
        {x : α | h ⁻¹' S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)} =
          {x : α | S ∈ ultraExt (fun xs ↦ (h ∘ f) (Fin.cons x xs)) (Fin.tail u)} := by
      ext x
      dsimp only [Set.mem_ofPred_eq]
      rw [← Ultrafilter.mem_map, map_ultraExt h]
      rfl
    rw [hEq]

/-- Evaluating `ultraExt` on a tuple of principal ultrafilters `fun i ↦ pure (a i)` yields
`pure (f a)`. -/
@[simp]
theorem ultraExt_pure {α β : Type*} :
    ∀ {n : ℕ} (f : (Fin n → α) → β) (a : Fin n → α),
      ultraExt f (fun i ↦ pure (a i)) = pure (f a)
  | 0, f, a => by
    rw [ultraExt_zero]
    exact congrArg (fun xs ↦ (pure (f xs) : Ultrafilter β)) (Subsingleton.elim ![] a)
  | _ + 1, f, a => by
    rw [ultraExt_succ]
    have hpb :
        (pure (a 0) : Ultrafilter α).bind
            (fun x ↦ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail fun i ↦ pure (a i))) =
          ultraExt (fun xs ↦ f (Fin.cons (a 0) xs)) (fun i ↦ pure (a i.succ)) := by
      ext S
      rfl
    rw [hpb]
    exact (ultraExt_pure (fun xs ↦ f (Fin.cons (a 0) xs)) (fun i ↦ a i.succ)).trans
      (congrArg (fun xs ↦ (pure (f xs) : Ultrafilter β)) (Fin.cons_self_tail a))

/-- If a set `S` contains `f xs` whenever each `xs i` lies in `X i ∈ u i`, then `S ∈ ultraExt f u`.
-/
lemma mem_ultraExt_of_forall {α β : Type*} :
    ∀ {n : ℕ} {f : (Fin n → α) → β} {u : Fin n → Ultrafilter α} {X : Fin n → Set α}
      (_ : ∀ i, X i ∈ u i) {S : Set β} (_ : ∀ xs : Fin n → α, (∀ i, xs i ∈ X i) → f xs ∈ S),
      S ∈ ultraExt f u
  | 0, f, _, _, _, S, hS => by
    rw [ultraExt_zero, Ultrafilter.mem_pure]
    exact hS ![] fun i ↦ Fin.elim0 i
  | _ + 1, f, u, X, hXu, S, hS => by
    rw [ultraExt_succ]
    change {x : α | S ∈ ultraExt (fun xs ↦ f (Fin.cons x xs)) (Fin.tail u)} ∈ u 0
    refine Filter.mem_of_superset (hXu 0) fun x hx ↦ ?_
    exact mem_ultraExt_of_forall (fun i ↦ hXu i.succ) fun xs hxs ↦
      hS (Fin.cons x xs) (Fin.cases hx hxs)

/-- The range of `f` always belongs to `ultraExt f u`. -/
theorem range_mem_ultraExt {α β : Type*} {n : ℕ} (f : (Fin n → α) → β)
    (u : Fin n → Ultrafilter α) :
    Set.range f ∈ ultraExt f u :=
  mem_ultraExt_of_forall (X := fun _ ↦ Set.univ) (fun _ ↦ Filter.univ_mem) fun xs _ ↦ ⟨xs, rfl⟩

/-- Any two injective $n$-ary maps yield Rudin–Keisler equivalent ultrafilter extensions on the same
tuple `u : Fin n → Ultrafilter α`. -/
theorem ultraExt_rudinKeislerEquiv_of_injective {α β γ : Type*} {n : ℕ}
    {f : (Fin n → α) → β} {g : (Fin n → α) → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (u : Fin n → Ultrafilter α) :
    (ultraExt f u).RudinKeislerEquiv (ultraExt g u) := by
  classical
  have hne : Nonempty (Fin n → α) := by
    cases n with
    | zero => exact ⟨![]⟩
    | succ _ =>
      obtain ⟨a₀⟩ := Filter.nonempty_of_neBot (f := (u 0 : Filter α))
      exact ⟨fun _ ↦ a₀⟩
  obtain ⟨x₀⟩ := hne
  let h : β → γ := fun y ↦ if hy : ∃ x : Fin n → α, f x = y then g hy.choose else g x₀
  have hh_comp : h ∘ f = g := by
    funext x
    have hex : ∃ x' : Fin n → α, f x' = f x := ⟨x, rfl⟩
    change (if hy : ∃ x', f x' = f x then g hy.choose else g x₀) = g x
    rw [dite_eq_left hex, hf hex.choose_spec]
  have hmap : Ultrafilter.map h (ultraExt f u) = ultraExt g u := by
    rw [map_ultraExt, hh_comp]
  have hinj : Set.InjOn h (Set.range f) := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hEq
    have hx₁ : h (f x₁) = g x₁ := congrFun hh_comp x₁
    have hx₂ : h (f x₂) = g x₂ := congrFun hh_comp x₂
    exact congrArg f (hg (hx₁.symm.trans (hEq.trans hx₂)))
  exact Ultrafilter.RudinKeislerEquiv.symm ⟨h, Set.range f, range_mem_ultraExt f u, hinj, hmap⟩

end UltraExt

/-! ### 3. Pairing Tuple Encoding and Iterated Rudin–Keisler Powers -/

section UltraPow

/-- Explicit recursive pairing encoding `(Fin n → ℕ) → ℕ` using `Nat.pair`. -/
def tupleEncode : ∀ n : ℕ, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, xs => Nat.pair (xs 0) (tupleEncode n (Fin.tail xs))

/-- Evaluating `tupleEncode` at arity `0`. -/
@[simp]
lemma tupleEncode_zero (xs : Fin 0 → ℕ) : tupleEncode 0 xs = 0 :=
  rfl

/-- Evaluating `tupleEncode` at successor arity `n + 1`. -/
@[simp]
lemma tupleEncode_succ {n : ℕ} (xs : Fin (n + 1) → ℕ) :
    tupleEncode (n + 1) xs = Nat.pair (xs 0) (tupleEncode n (Fin.tail xs)) :=
  rfl

/-- Injectivity of `tupleEncode n` for every arity `n : ℕ`. -/
theorem tupleEncode_injective (n : ℕ) : Function.Injective (tupleEncode n) := by
  induction n with
  | zero =>
    intro xs₁ xs₂ _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro xs₁ xs₂ hEq
    rw [tupleEncode_succ, tupleEncode_succ, Nat.pair_eq_pair] at hEq
    rw [← Fin.cons_self_tail xs₁, ← Fin.cons_self_tail xs₂, hEq.1, ih hEq.2]

/-- The $m$-fold Rudin–Keisler power $u^{\times m}$ on $\mathbb{N}$, defined as
`ultraExt (tupleEncode m) (fun _ ↦ u)`. -/
def ultraPow (u : Ultrafilter ℕ) (m : ℕ) : Ultrafilter ℕ :=
  ultraExt (tupleEncode m) (fun _ ↦ u)

/-- Definitional unfolding of `ultraPow`. -/
lemma ultraPow_def (u : Ultrafilter ℕ) (m : ℕ) :
    ultraPow u m = ultraExt (tupleEncode m) (fun _ ↦ u) :=
  rfl

/-- At exponent `0`, `ultraPow u 0 = pure 0`. -/
@[simp]
theorem ultraPow_zero (u : Ultrafilter ℕ) : ultraPow u 0 = pure 0 :=
  rfl

/-- Any injective $m$-ary extension along `u` is Rudin–Keisler equivalent to `ultraPow u m`. -/
theorem ultraPow_rudinKeislerEquiv_of_injective {m : ℕ} {f : (Fin m → ℕ) → ℕ}
    (hf : Function.Injective f) (u : Ultrafilter ℕ) :
    (ultraExt f (fun _ ↦ u)).RudinKeislerEquiv (ultraPow u m) :=
  ultraExt_rudinKeislerEquiv_of_injective hf (tupleEncode_injective m) (fun _ ↦ u)

/-- At exponent `1`, `ultraPow u 1` is Rudin–Keisler equivalent to `u`. -/
theorem ultraPow_one_rudinKeislerEquiv (u : Ultrafilter ℕ) :
    (ultraPow u 1).RudinKeislerEquiv u := by
  have h1 : ultraPow u 1 = u.map (fun x ↦ tupleEncode 1 ![x]) :=
    ultraExt_one_eq_map (tupleEncode 1) (fun _ ↦ u)
  rw [h1]
  refine ⟨fun x ↦ tupleEncode 1 ![x], Set.univ, Filter.univ_mem, ?_, rfl⟩
  intro x _ y _ hEq
  have hfn : (![x] : Fin 1 → ℕ) = ![y] := tupleEncode_injective 1 hEq
  exact congrFun hfn 0

/-- Pushing `u.fubiniProd (ultraPow u m)` forward along `Nat.pairEquiv` yields `ultraPow u (m + 1)`.
-/
theorem map_pairEquiv_fubiniProd_ultraPow (u : Ultrafilter ℕ) (m : ℕ) :
    Ultrafilter.map Nat.pairEquiv (u.fubiniProd (ultraPow u m)) = ultraPow u (m + 1) := by
  ext S
  rw [Ultrafilter.mem_map, Ultrafilter.mem_fubiniProd_iff]
  nth_rw 2 [ultraPow_def]
  rw [ultraExt_succ]
  have htail : Fin.tail (fun _ : Fin (m + 1) ↦ u) = fun _ : Fin m ↦ u := rfl
  rw [htail]
  change {x : ℕ | {y : ℕ | Nat.pair x y ∈ S} ∈ ultraPow u m} ∈ u ↔
    {x : ℕ | S ∈ ultraExt (fun xs ↦ Nat.pair x (tupleEncode m xs)) (fun _ ↦ u)} ∈ u
  have hEq :
      {x : ℕ | {y : ℕ | Nat.pair x y ∈ S} ∈ ultraPow u m} =
        {x : ℕ | S ∈ ultraExt (fun xs ↦ Nat.pair x (tupleEncode m xs)) (fun _ ↦ u)} := by
    ext x
    dsimp only [Set.mem_ofPred_eq]
    change S ∈ Ultrafilter.map (Nat.pair x) (ultraPow u m) ↔
      S ∈ ultraExt (fun xs ↦ Nat.pair x (tupleEncode m xs)) (fun _ ↦ u)
    rw [ultraPow_def, map_ultraExt]
    rfl
  rw [hEq]

/-- At successor exponent `m + 1`, `ultraPow u (m + 1)` is Rudin–Keisler equivalent to the Fubini
product `u.fubiniProd (ultraPow u m)`. -/
theorem ultraPow_succ_rudinKeislerEquiv (u : Ultrafilter ℕ) (m : ℕ) :
    (ultraPow u (m + 1)).RudinKeislerEquiv (u.fubiniProd (ultraPow u m)) := by
  rw [← map_pairEquiv_fubiniProd_ultraPow u m]
  exact Ultrafilter.RudinKeislerEquiv.of_equiv Nat.pairEquiv (u.fubiniProd (ultraPow u m))

/-- For `1 ≤ m`, `u` is Rudin–Keisler reducible to `ultraPow u m`. -/
theorem rudinKeislerLe_ultraPow {u : Ultrafilter ℕ} {m : ℕ} (hm : 1 ≤ m) :
    u.RudinKeislerLe (ultraPow u m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact (Ultrafilter.rudinKeislerLe_fubiniProd_left u (ultraPow u k)).trans
    (ultraPow_succ_rudinKeislerEquiv u k).symm.rudinKeislerLe

/-- For any free ultrafilter `u` on `ℕ` and `2 ≤ m`, `u` is strictly Rudin–Keisler below
`ultraPow u m`. -/
theorem rudinKeislerLt_ultraPow {u : Ultrafilter ℕ} (hu : u.IsFree) {m : ℕ} (hm : 2 ≤ m) :
    u.RudinKeislerLt (ultraPow u m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk : 1 ≤ k := by omega
  exact (rudinKeislerLe_ultraPow hk).trans_lt
    ((Ultrafilter.rudinKeislerLt_fubiniProd_right hu (ultraPow u k)).trans_le
      (ultraPow_succ_rudinKeislerEquiv u k).symm.rudinKeislerLe)

/-- Sharpness of `2 ≤ m` in `rudinKeislerLt_ultraPow`: `u` is not strictly Rudin–Keisler below
`ultraPow u 1`. -/
theorem not_rudinKeislerLt_ultraPow_one (u : Ultrafilter ℕ) :
    ¬ u.RudinKeislerLt (ultraPow u 1) :=
  fun h ↦ h.not_rudinKeislerEquiv (ultraPow_one_rudinKeislerEquiv u).symm

/-- Sharpness of `u.IsFree` in `rudinKeislerLt_ultraPow`: `pure 0` is not strictly Rudin–Keisler
below `ultraPow (pure 0) 2`. -/
theorem not_rudinKeislerLt_ultraPow_pure_two :
    ¬ (pure 0 : Ultrafilter ℕ).RudinKeislerLt (ultraPow (pure 0 : Ultrafilter ℕ) 2) := by
  intro h
  have hle : (ultraPow (pure 0 : Ultrafilter ℕ) 2).RudinKeislerLe (pure 0 : Ultrafilter ℕ) := by
    refine Ultrafilter.rudinKeislerLe_iff.mpr ⟨fun _ ↦ tupleEncode 2 (fun _ ↦ 0), ?_⟩
    rw [ultraPow_def, ultraExt_pure]
    ext S
    simp
  exact h.not_rudinKeislerLe hle

end UltraPow

/-! ### 4. Congruence on Strictly Increasing Tuples -/

section Congruence

private lemma ultraExt_eq_of_eventually_eq_step {u : Ultrafilter ℕ} (hu : u.IsFree)
    {n m k : ℕ} {f : (Fin (n + 1) → ℕ) → ℕ} {g : (Fin m → ℕ) → ℕ}
    {p : Fin (n + 1) → Fin k} {q : Fin m → Fin k}
    (hp : StrictMono p) (hq : StrictMono q)
    (hpq : ∀ hm : 0 < m, p 0 ≤ q ⟨0, hm⟩)
    {X : Set ℕ} (hXu : X ∈ u)
    (hfg : ∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i ∈ X) → f (x ∘ p) = g (x ∘ q))
    (ih : ∀ {n₁ m₁ k₁ : ℕ} {f₁ : (Fin n₁ → ℕ) → ℕ} {g₁ : (Fin m₁ → ℕ) → ℕ}
      {p₁ : Fin n₁ → Fin k₁} {q₁ : Fin m₁ → Fin k₁},
      n₁ + m₁ < (n + 1) + m → StrictMono p₁ → StrictMono q₁ → ∀ {X₁ : Set ℕ}, X₁ ∈ u →
      (∀ x : Fin k₁ → ℕ, StrictMono x → (∀ i, x i ∈ X₁) → f₁ (x ∘ p₁) = g₁ (x ∘ q₁)) →
      ultraExt f₁ (fun _ ↦ u) = ultraExt g₁ (fun _ ↦ u)) :
    ultraExt f (fun _ ↦ u) = ultraExt g (fun _ ↦ u) := by
  let r : ℕ := (p 0).1
  have hrk : r < k := (p 0).2
  let k' : ℕ := k - (r + 1)
  have hXinf : X.Infinite :=
    fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu X hfin hXu
  let t : Fin r → ℕ := fun j ↦ Nat.nth (· ∈ X) j.1
  have ht_strict : StrictMono t := fun j₁ j₂ hj ↦ Nat.nth_strictMono hXinf hj
  have ht_mem : ∀ j : Fin r, t j ∈ X := fun j ↦ Nat.nth_mem_of_infinite hXinf j.1
  let M : ℕ := if r = 0 then 0 else Nat.nth (· ∈ X) r
  have ht_lt_M : ∀ j : Fin r, t j < M := by
    intro j
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · exact Fin.elim0 (hr0 ▸ j)
    · have hrne : r ≠ 0 := Nat.ne_of_gt hrpos
      change Nat.nth (· ∈ X) j.1 < M
      rw [show M = Nat.nth (· ∈ X) r from ite_eq_right hrne]
      exact Nat.nth_strictMono hXinf j.2
  let Xgood : Set ℕ := X ∩ {y : ℕ | M ≤ y}
  have hXgood : Xgood ∈ u := Filter.inter_mem hXu (hu.le_atTop (Filter.eventually_ge_atTop M))
  let p' : Fin n → Fin k' := fun i ↦
    ⟨(p i.succ).1 - (r + 1), by
      have hlt : r < (p i.succ).1 := hp (Fin.succ_pos i)
      have hbound : (p i.succ).1 < k := (p i.succ).2
      dsimp only [k']
      omega⟩
  have hp' : StrictMono p' := by
    intro i₁ i₂ hi
    have hlt : (p i₁.succ).1 < (p i₂.succ).1 := hp (Fin.succ_lt_succ_iff.mpr hi)
    have h1 : r < (p i₁.succ).1 := hp (Fin.succ_pos i₁)
    change (p i₁.succ).1 - (r + 1) < (p i₂.succ).1 - (r + 1)
    omega
  have assemble : ∀ (y : ℕ) (hy : y ∈ Xgood) (x' : Fin k' → ℕ),
      StrictMono x' → (∀ j, x' j ∈ X ∩ {z : ℕ | y < z}) →
      ∃ x : Fin k → ℕ, StrictMono x ∧ (∀ i, x i ∈ X) ∧
        x ∘ p = Fin.cons y (x' ∘ p') ∧
        ∀ (i : Fin k) (hi : r < i.1), x i = x' ⟨i.1 - (r + 1), by
          have hik : i.1 < k := i.2
          dsimp only [k']
          omega⟩ := by
    intro y hy x' hx'_strict hx'_mem
    let x : Fin k → ℕ := fun i ↦
      if h1 : i.1 < r then t ⟨i.1, h1⟩
      else if h2 : i.1 = r then y
      else x' ⟨i.1 - (r + 1), by
        have hik : i.1 < k := i.2
        dsimp only [k']
        omega⟩
    have hx_strict : StrictMono x := by
      intro i₁ i₂ hi
      have hlt : i₁.1 < i₂.1 := hi
      dsimp only [x]
      by_cases h1a : i₁.1 < r
      · rw [dite_eq_left h1a]
        by_cases h1b : i₂.1 < r
        · rw [dite_eq_left h1b]
          exact ht_strict hlt
        · rw [dite_eq_right h1b]
          by_cases h2b : i₂.1 = r
          · rw [dite_eq_left h2b]
            exact lt_of_lt_of_le (ht_lt_M ⟨i₁.1, h1a⟩) hy.2
          · rw [dite_eq_right h2b]
            exact lt_trans (lt_of_lt_of_le (ht_lt_M ⟨i₁.1, h1a⟩) hy.2) (hx'_mem _).2
      · rw [dite_eq_right h1a]
        have hrnot : ¬ i₂.1 < r := by omega
        have hrne : i₂.1 ≠ r := by omega
        rw [dite_eq_right hrnot, dite_eq_right hrne]
        by_cases h2a : i₁.1 = r
        · rw [dite_eq_left h2a]
          exact (hx'_mem _).2
        · rw [dite_eq_right h2a]
          exact hx'_strict (by
            change i₁.1 - (r + 1) < i₂.1 - (r + 1)
            omega)
    have hx_mem : ∀ i : Fin k, x i ∈ X := by
      intro i
      dsimp only [x]
      by_cases h1 : i.1 < r
      · rw [dite_eq_left h1]; exact ht_mem _
      · rw [dite_eq_right h1]
        by_cases h2 : i.1 = r
        · rw [dite_eq_left h2]; exact hy.1
        · rw [dite_eq_right h2]; exact (hx'_mem _).1
    have hxp : x ∘ p = Fin.cons y (x' ∘ p') := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [Function.comp_apply, Fin.cons_zero, x]
        have hrnot : ¬ (p 0).1 < r := Nat.lt_irrefl r
        rw [dite_eq_right hrnot, dite_eq_left (rfl : (p 0).1 = r)]
      · intro i'
        simp only [Function.comp_apply, Fin.cons_succ, x]
        have hlt : r < (p i'.succ).1 := hp (Fin.succ_pos i')
        have hrnot : ¬ (p i'.succ).1 < r := by omega
        have hrne : (p i'.succ).1 ≠ r := by omega
        rw [dite_eq_right hrnot, dite_eq_right hrne]
    have hxq_hi : ∀ (i : Fin k) (hi : r < i.1), x i = x' ⟨i.1 - (r + 1), by
        have hik : i.1 < k := i.2
        dsimp only [k']
        omega⟩ := by
      intro i hi
      dsimp only [x]
      have h1 : ¬ i.1 < r := by omega
      have h2 : i.1 ≠ r := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
    exact ⟨x, hx_strict, hx_mem, hxp, hxq_hi⟩
  have htail : Fin.tail (fun _ : Fin (n + 1) ↦ u) = fun _ : Fin n ↦ u := rfl
  by_cases hm_lt : ∀ hm : 0 < m, p 0 < q ⟨0, hm⟩
  · let q' : Fin m → Fin k' := fun j ↦
      ⟨(q j).1 - (r + 1), by
        have hlt0 : p 0 < q ⟨0, Nat.zero_lt_of_lt j.2⟩ := hm_lt (Nat.zero_lt_of_lt j.2)
        have hle : q ⟨0, Nat.zero_lt_of_lt j.2⟩ ≤ q j := hq.monotone (Nat.zero_le j.1)
        have hlt : r < (q j).1 := lt_of_lt_of_le hlt0 hle
        have hbound : (q j).1 < k := (q j).2
        dsimp only [k']
        omega⟩
    have hq' : StrictMono q' := by
      intro j₁ j₂ hj
      have hlt : (q j₁).1 < (q j₂).1 := hq hj
      have hlt0 : p 0 < q ⟨0, Nat.zero_lt_of_lt j₁.2⟩ := hm_lt (Nat.zero_lt_of_lt j₁.2)
      have hle : q ⟨0, Nat.zero_lt_of_lt j₁.2⟩ ≤ q j₁ := hq.monotone (Nat.zero_le j₁.1)
      have h1 : r < (q j₁).1 := lt_of_lt_of_le hlt0 hle
      change (q j₁).1 - (r + 1) < (q j₂).1 - (r + 1)
      omega
    have hfiber : ∀ y ∈ Xgood,
        ultraExt (fun xs ↦ f (Fin.cons y xs)) (fun _ ↦ u) = ultraExt g (fun _ ↦ u) := by
      intro y hy
      let Xy : Set ℕ := X ∩ {z : ℕ | y < z}
      have hXy : Xy ∈ u := Filter.inter_mem hXu (hu.le_atTop (Filter.eventually_gt_atTop y))
      refine ih (by omega : n + m < (n + 1) + m) hp' hq' hXy fun x' hx'_strict hx'_mem ↦ ?_
      obtain ⟨x, hx_strict, hx_mem, hxp, hxq_hi⟩ := assemble y hy x' hx'_strict hx'_mem
      have hxq : x ∘ q = x' ∘ q' := by
        funext j
        have hlt0 : p 0 < q ⟨0, Nat.zero_lt_of_lt j.2⟩ := hm_lt (Nat.zero_lt_of_lt j.2)
        have hle : q ⟨0, Nat.zero_lt_of_lt j.2⟩ ≤ q j := hq.monotone (Nat.zero_le j.1)
        exact hxq_hi (q j) (lt_of_lt_of_le hlt0 hle)
      have hval := hfg x hx_strict hx_mem
      rw [hxp, hxq] at hval
      exact hval
    ext S
    rw [ultraExt_succ, htail]
    change {y : ℕ | S ∈ ultraExt (fun xs ↦ f (Fin.cons y xs)) (fun _ ↦ u)} ∈ u ↔
      S ∈ ultraExt g (fun _ ↦ u)
    refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
    · obtain ⟨y, hyS, hygood⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS hXgood)
      exact (hfiber y hygood) ▸ hyS
    · refine Filter.mem_of_superset hXgood fun y hygood ↦ ?_
      dsimp only [Set.mem_ofPred_eq]
      rw [hfiber y hygood]
      exact hS
  · push Not at hm_lt
    obtain ⟨hm, hqp⟩ := hm_lt
    have hpq0 : p 0 = q ⟨0, hm⟩ := le_antisymm (hpq hm) hqp
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have hpq0' : p 0 = q 0 := hpq0
    let q' : Fin m' → Fin k' := fun j ↦
      ⟨(q j.succ).1 - (r + 1), by
        have hlt0 : q 0 < q j.succ := hq (Fin.succ_pos j)
        rw [← hpq0'] at hlt0
        have hlt : r < (q j.succ).1 := hlt0
        have hbound : (q j.succ).1 < k := (q j.succ).2
        dsimp only [k']
        omega⟩
    have hq' : StrictMono q' := by
      intro j₁ j₂ hj
      have hlt : (q j₁.succ).1 < (q j₂.succ).1 := hq (Fin.succ_lt_succ_iff.mpr hj)
      have hlt0 : q 0 < q j₁.succ := hq (Fin.succ_pos j₁)
      rw [← hpq0'] at hlt0
      have h1 : r < (q j₁.succ).1 := hlt0
      change (q j₁.succ).1 - (r + 1) < (q j₂.succ).1 - (r + 1)
      omega
    have hfiber : ∀ y ∈ Xgood,
        ultraExt (fun xs ↦ f (Fin.cons y xs)) (fun _ ↦ u) =
          ultraExt (fun ys ↦ g (Fin.cons y ys)) (fun _ ↦ u) := by
      intro y hy
      let Xy : Set ℕ := X ∩ {z : ℕ | y < z}
      have hXy : Xy ∈ u := Filter.inter_mem hXu (hu.le_atTop (Filter.eventually_gt_atTop y))
      refine ih (by omega : n + m' < (n + 1) + (m' + 1)) hp' hq' hXy
        fun x' hx'_strict hx'_mem ↦ ?_
      obtain ⟨x, hx_strict, hx_mem, hxp, hxq_hi⟩ := assemble y hy x' hx'_strict hx'_mem
      have hxq : x ∘ q = Fin.cons y (x' ∘ q') := by
        funext j
        refine Fin.cases ?_ ?_ j
        · simp only [Function.comp_apply, Fin.cons_zero, ← hpq0']
          have h0 : x (p 0) = y := by
            simpa only [Function.comp_apply, Fin.cons_zero] using congrFun hxp 0
          exact h0
        · intro j'
          simp only [Function.comp_apply, Fin.cons_succ]
          have hlt0 : q 0 < q j'.succ := hq (Fin.succ_pos j')
          rw [← hpq0'] at hlt0
          exact hxq_hi (q j'.succ) hlt0
      have hval := hfg x hx_strict hx_mem
      rw [hxp, hxq] at hval
      exact hval
    ext S
    rw [ultraExt_succ, ultraExt_succ, htail]
    have htail_g : Fin.tail (fun _ : Fin (m' + 1) ↦ u) = fun _ : Fin m' ↦ u := rfl
    rw [htail_g]
    change {y : ℕ | S ∈ ultraExt (fun xs ↦ f (Fin.cons y xs)) (fun _ ↦ u)} ∈ u ↔
      {y : ℕ | S ∈ ultraExt (fun ys ↦ g (Fin.cons y ys)) (fun _ ↦ u)} ∈ u
    refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
    · refine Filter.mem_of_superset (Filter.inter_mem hS hXgood) fun y ⟨hyS, hygood⟩ ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hyS ⊢
      rw [← hfiber y hygood]
      exact hyS
    · refine Filter.mem_of_superset (Filter.inter_mem hS hXgood) fun y ⟨hyS, hygood⟩ ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hyS ⊢
      rw [hfiber y hygood]
      exact hyS

/-- **Congruence of diagonal ultrafilter extensions**: if `u` is a free ultrafilter on `ℕ`, `p`
and `q` are strictly increasing index maps into `Fin k`, and `f (x ∘ p) = g (x ∘ q)` holds for
every strictly increasing `k`-tuple `x` taking values in some `X ∈ u`, then the diagonal
ultrafilter extensions `ultraExt f (fun _ ↦ u)` and `ultraExt g (fun _ ↦ u)` are equal. -/
theorem ultraExt_eq_of_eventually_eq {u : Ultrafilter ℕ} (hu : u.IsFree) {n m k : ℕ}
    {f : (Fin n → ℕ) → ℕ} {g : (Fin m → ℕ) → ℕ} {p : Fin n → Fin k} {q : Fin m → Fin k}
    (hp : StrictMono p) (hq : StrictMono q) {X : Set ℕ} (hXu : X ∈ u)
    (hfg : ∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i ∈ X) → f (x ∘ p) = g (x ∘ q)) :
    ultraExt f (fun _ ↦ u) = ultraExt g (fun _ ↦ u) := by
  have hmain : ∀ N : ℕ, ∀ {n m k : ℕ} {f : (Fin n → ℕ) → ℕ} {g : (Fin m → ℕ) → ℕ}
      {p : Fin n → Fin k} {q : Fin m → Fin k},
      n + m = N → StrictMono p → StrictMono q → ∀ {X : Set ℕ}, X ∈ u →
      (∀ x : Fin k → ℕ, StrictMono x → (∀ i, x i ∈ X) → f (x ∘ p) = g (x ∘ q)) →
      ultraExt f (fun _ ↦ u) = ultraExt g (fun _ ↦ u) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro n m k f g p q hsum hp hq X hXu hfg
      have ih' : ∀ {n₁ m₁ k₁ : ℕ} {f₁ : (Fin n₁ → ℕ) → ℕ} {g₁ : (Fin m₁ → ℕ) → ℕ}
          {p₁ : Fin n₁ → Fin k₁} {q₁ : Fin m₁ → Fin k₁},
          n₁ + m₁ < n + m → StrictMono p₁ → StrictMono q₁ → ∀ {X₁ : Set ℕ}, X₁ ∈ u →
          (∀ x : Fin k₁ → ℕ, StrictMono x → (∀ i, x i ∈ X₁) → f₁ (x ∘ p₁) = g₁ (x ∘ q₁)) →
          ultraExt f₁ (fun _ ↦ u) = ultraExt g₁ (fun _ ↦ u) := by
        intro n₁ m₁ k₁ f₁ g₁ p₁ q₁ hlt hp₁ hq₁ X₁ hX₁u hfg₁
        exact ih (n₁ + m₁) (hsum ▸ hlt) rfl hp₁ hq₁ hX₁u hfg₁
      cases n with
      | zero =>
        cases m with
        | zero =>
          have hXinf : X.Infinite :=
            fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu X hfin hXu
          let x : Fin k → ℕ := fun i ↦ Nat.nth (· ∈ X) i.1
          have hx_strict : StrictMono x := fun i₁ i₂ hi ↦ Nat.nth_strictMono hXinf hi
          have hx_mem : ∀ i : Fin k, x i ∈ X := fun i ↦ Nat.nth_mem_of_infinite hXinf i.1
          have hval := hfg x hx_strict hx_mem
          have hxp : x ∘ p = ![] := by funext i; exact Fin.elim0 i
          have hxq : x ∘ q = ![] := by funext i; exact Fin.elim0 i
          rw [hxp, hxq] at hval
          rw [ultraExt_zero, ultraExt_zero, hval]
        | succ m' =>
          symm
          exact ultraExt_eq_of_eventually_eq_step hu hq hp (fun hm ↦ Fin.elim0 ⟨0, hm⟩) hXu
            (fun x hxs hxX ↦ (hfg x hxs hxX).symm)
            (by intro n₁ m₁ k₁ f₁ g₁ p₁ q₁ hlt; exact ih' (by omega))
      | succ n' =>
        cases m with
        | zero =>
          exact ultraExt_eq_of_eventually_eq_step hu hp hq (fun hm ↦ absurd hm (Nat.not_lt_zero 0))
            hXu hfg ih'
        | succ m' =>
          rcases le_or_gt (p 0) (q 0) with hpq | hqp
          · exact ultraExt_eq_of_eventually_eq_step hu hp hq (fun _ ↦ hpq) hXu hfg ih'
          · symm
            exact ultraExt_eq_of_eventually_eq_step hu hq hp (fun _ ↦ le_of_lt hqp) hXu
              (fun x hxs hxX ↦ (hfg x hxs hxX).symm)
              (by intro n₁ m₁ k₁ f₁ g₁ p₁ q₁ hlt; exact ih' (by omega))
  exact hmain (n + m) rfl hp hq hXu hfg

/-- Positive witness for `ultraExt_eq_of_eventually_eq` on `Filter.hyperfilter ℕ`: dropping the
first coordinate of a binary map `(x₀, x₁) ↦ g ![x₁]` gives the same extension as the unary map
`g`. -/
theorem ultraExt_hyperfilter_proj_snd (g : (Fin 1 → ℕ) → ℕ) :
    ultraExt (fun xs : Fin 2 → ℕ ↦ g ![xs 1]) (fun _ ↦ Filter.hyperfilter ℕ) =
      ultraExt g (fun _ ↦ Filter.hyperfilter ℕ) := by
  let p : Fin 2 → Fin 2 := ![0, 1]
  let q : Fin 1 → Fin 2 := ![1]
  have hp : StrictMono p := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p]
  have hq : StrictMono q := fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (by decide)
  refine ultraExt_eq_of_eventually_eq (Ultrafilter.isFree_hyperfilter ℕ) hp hq
    (X := Set.univ) Filter.univ_mem fun x _ _ ↦ ?_
  have h1 : (x ∘ p) 1 = x 1 := rfl
  have h2 : x ∘ q = ![x 1] := by funext i; fin_cases i; rfl
  rw [h1, h2]

/-- Sharpness of `hu : u.IsFree` in `ultraExt_eq_of_eventually_eq`: the congruence fails for the
principal ultrafilter `pure 0`. -/
theorem not_ultraExt_eq_pure_zero :
    ultraExt (fun _ : Fin 1 → ℕ ↦ (1 : ℕ)) (fun _ ↦ (pure 0 : Ultrafilter ℕ)) ≠
      ultraExt (fun _ : Fin 0 → ℕ ↦ (0 : ℕ)) (fun _ ↦ (pure 0 : Ultrafilter ℕ)) := by
  intro hEq
  have hmem : ({1} : Set ℕ) ∈
      ultraExt (fun _ : Fin 1 → ℕ ↦ (1 : ℕ)) (fun _ ↦ (pure 0 : Ultrafilter ℕ)) := by
    rw [ultraExt_one_eq_map, Ultrafilter.mem_map]
    simp
  rw [hEq, ultraExt_zero, Ultrafilter.mem_pure] at hmem
  exact absurd (Set.mem_singleton_iff.mp hmem) (by omega)

end Congruence

end Papers.arxiv_2203_10293
