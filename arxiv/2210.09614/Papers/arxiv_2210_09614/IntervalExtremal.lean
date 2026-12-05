module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.Additive.PollardDenseConvolution
public import Papers.arxiv_2210_09614.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extremal Interval Property for Restricted Tuple Counts (`arXiv:2210.09614v1`, Section 3)

Formalization of Section 3 (`\label{s:intopt}`) and Proposition 1 (`\label{p:intopt}`) from
Vsevolod F. Lev and Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».restrictedTupleCount_succ_eq_sum_higherRepCount`:
  representation-count expansion `\label{e:Ax1}` of $T^{(k+1)}_D(A)$.
* `Papers.«arxiv-2210.09614».restrictedTupleCount_succ_eq_sum_inter`:
  inductive slice expansion `\label{e:Ax2}` of $T^{(k+1)}_D(A)$.
* `Papers.«arxiv-2210.09614».convex_higherRepCount_initInterval`:
  convexity `\label{l:conv}` of $n \mapsto R^{(k)}_{J_n}(d_1, \dots, d_{k-1})$ for
  $1 \le n \le p - 1$.
* `Papers.«arxiv-2210.09614».weaklySubmajorizedBy_inter_card_centeredInterval`:
  weak submajorization of $\{|A \cap (a + D)| : a \in A\}$ by
  $\{|\overline{A} \cap (a + \overline{D})| : a \in \overline{A}\}$ via Pollard's theorem.
* `Papers.«arxiv-2210.09614».restrictedTupleCount_two_le_centeredInterval`:
  unconditional $k = 2$ case of Proposition 1 (`\label{p:intopt}`),
  $T^{(2)}_D(A) \le T^{(2)}_{\overline{D}}(\overline{A})$.
* `Papers.«arxiv-2210.09614».restrictedTupleCount_le_centeredInterval`:
  Proposition 1 (`\label{p:intopt}`), $T^{(k)}_D(A) \le T^{(k)}_{\overline{D}}(\overline{A})$
  under $k \le 2$ or the non-wraparound interval condition $2|A| + |D| \le 2p + 1$.
* `Papers.«arxiv-2210.09614».counterexample_intopt_proof_step_wraparound`:
  counterexample at $p = 7$, $k = 2$, $|A| = 6$, $|D| = 5$ to the displayed slice-identification
  inequality in the proof of Proposition 1 (`main.tex:478-479`).

## Source correspondence

* Section 1 (`\label{s:intro}`): Proposition 1 (`\label{p:intopt}`) proved in Section 3.
* Section 3 (`\label{s:intopt}`): Lemma 1 (`\label{e:id}`, `\label{e:Ax1}`, `\label{e:Ax2}`),
  Lemma 2 (`\label{l:conv}`), and Proposition 1 (`\label{p:intopt}`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2210_09614

section TupleIdentities

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma tuple_diff_mem_succ_iff {k : ℕ} {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D)
    (a : Fin (k + 1) → G) :
    (∀ i j : Fin (k + 1), a i - a j ∈ D) ↔
      (∀ i : Fin k, a (Fin.last k) - a i.castSucc ∈ D) ∧
        (∀ i j : Fin k, a i.castSucc - a j.castSucc ∈ D) := by
  refine ⟨fun h ↦ ⟨fun i ↦ h (Fin.last k) i.castSucc, fun i j ↦ h i.castSucc j.castSucc⟩, ?_⟩
  rintro ⟨hlast, hinit⟩ i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simpa using h0
  · exact hlast j'
  · have hmem : -(a (Fin.last k) - a i'.castSucc) ∈ -D :=
      Finset.mem_neg.mpr ⟨a (Fin.last k) - a i'.castSucc, hlast i', rfl⟩
    rw [hneg] at hmem
    rwa [show -(a (Fin.last k) - a i'.castSucc) = a i'.castSucc - a (Fin.last k) by abel] at hmem
  · exact hinit i' j'

/-- Identity `\label{e:Ax1}` of Lemma 1 (`\label{e:id}`): expansion of $T^{(k+1)}_D(A)$ as a sum
of higher representation counts $R^{(k+1)}_A(d_1, \dots, d_k)$. -/
theorem restrictedTupleCount_succ_eq_sum_higherRepCount {k : ℕ}
    {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D) (A : Finset G) :
    restrictedTupleCount (k + 1) D A =
      ∑ d ∈ (Fintype.piFinset (fun _ : Fin k ↦ D)).filter
        (fun d ↦ ∀ i j : Fin k, d i - d j ∈ D), higherRepCount (k + 1) A d := by
  rw [restrictedTupleCount_def]
  let Dk := (Fintype.piFinset (fun _ : Fin k ↦ D)).filter
    (fun d ↦ ∀ i j : Fin k, d i - d j ∈ D)
  have hsum : ∑ d ∈ Dk, higherRepCount (k + 1) A d =
      (Dk.sigma fun d ↦ A.filter fun x ↦ ∀ i : Fin k, x - d i ∈ A).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [higherRepCount_def]; rfl
  rw [hsum]
  refine Finset.card_bij
    (fun (a : Fin (k + 1) → G) _ ↦
      (⟨fun i : Fin k ↦ a (Fin.last k) - a i.castSucc, a (Fin.last k)⟩ : Σ _ : Fin k → G, G))
    ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
    obtain ⟨hlast, hinit⟩ := (tuple_diff_mem_succ_iff h0 hneg a).mp ha.2
    rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_filter]
    refine ⟨⟨hlast, fun i j ↦ ?_⟩, ha.1 (Fin.last k), fun i ↦ ?_⟩
    · rw [show (a (Fin.last k) - a i.castSucc) - (a (Fin.last k) - a j.castSucc) =
        a j.castSucc - a i.castSucc by abel]
      exact hinit j i
    · rw [show a (Fin.last k) - (a (Fin.last k) - a i.castSucc) = a i.castSucc by abel]
      exact ha.1 i.castSucc
  · intro a₁ _ a₂ _ h
    have hx : a₁ (Fin.last k) = a₂ (Fin.last k) := congr_arg Sigma.snd h
    have hd := (Sigma.mk.inj_iff.mp h).1
    ext i; refine Fin.lastCases hx (fun i' ↦ ?_) i
    have hi := congr_fun hd i'; rw [hx] at hi; exact sub_right_inj.mp hi
  · intro dx hdx
    rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_filter] at hdx
    rcases hdx with ⟨⟨hdD, hdd⟩, hxA, hxdA⟩
    refine ⟨Fin.snoc (fun i : Fin k ↦ dx.2 - dx.1 i) dx.2,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Fin.lastCases (by simpa using hxA) (fun i' ↦ by simpa using hxdA i') i,
        (tuple_diff_mem_succ_iff h0 hneg _).mpr ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩, ?_⟩
    · simp only [Fin.snoc_last, Fin.snoc_castSucc, sub_sub_cancel]; exact hdD i
    · simp only [Fin.snoc_castSucc]
      rw [show (dx.2 - dx.1 i) - (dx.2 - dx.1 j) = dx.1 j - dx.1 i by abel]; exact hdd j i
    · ext <;> simp

/-- Identity `\label{e:Ax2}` of Lemma 1 (`\label{e:id}`): recursive slice decomposition of
$T^{(k+1)}_D(A)$ over $a \in A$. -/
theorem restrictedTupleCount_succ_eq_sum_inter {k : ℕ}
    {D : Finset G} (h0 : (0 : G) ∈ D) (hneg : -D = D) (A : Finset G) :
    restrictedTupleCount (k + 1) D A =
      ∑ a ∈ A, restrictedTupleCount k D (A ∩ (a +ᵥ D)) := by
  rw [restrictedTupleCount_def]
  have hsum : ∑ a ∈ A, restrictedTupleCount k D (A ∩ (a +ᵥ D)) =
      (A.sigma fun a ↦ (Fintype.piFinset (fun _ : Fin k ↦ A ∩ (a +ᵥ D))).filter
        fun b ↦ ∀ i j : Fin k, b i - b j ∈ D).card := by
    rw [Finset.card_sigma]; rfl
  rw [hsum]
  refine Finset.card_bij
    (fun (a : Fin (k + 1) → G) _ ↦ (⟨a (Fin.last k), Fin.init a⟩ : Σ _ : G, Fin k → G))
    ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
    obtain ⟨hlast, hinit⟩ := (tuple_diff_mem_succ_iff h0 hneg a).mp ha.2
    rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨ha.1 (Fin.last k), fun i ↦ Finset.mem_inter.mpr ⟨ha.1 i.castSucc, ?_⟩, hinit⟩
    have hmem : -(a (Fin.last k) - a i.castSucc) ∈ -D :=
      Finset.mem_neg.mpr ⟨a (Fin.last k) - a i.castSucc, hlast i, rfl⟩
    rw [hneg] at hmem
    refine Finset.mem_vadd_finset.mpr ⟨-(a (Fin.last k) - a i.castSucc), hmem, ?_⟩
    dsimp only [vadd_eq_add]; abel
  · intro a₁ _ a₂ _ h
    have hx : a₁ (Fin.last k) = a₂ (Fin.last k) := congr_arg Sigma.fst h
    have hinit : Fin.init a₁ = Fin.init a₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    ext i; exact Fin.lastCases hx (fun i' ↦ congr_fun hinit i') i
  · intro ab hab
    rw [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hab
    rcases hab with ⟨haA, hb_mem, hbb⟩
    refine ⟨Fin.snoc ab.2 ab.1,
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Fin.lastCases (by simpa using haA)
          (fun i' ↦ by simpa using (Finset.mem_inter.mp (hb_mem i')).1) i,
        (tuple_diff_mem_succ_iff h0 hneg _).mpr ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩, ?_⟩
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      obtain ⟨d, hdD, hda⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp (hb_mem i)).2
      have hsub : ab.1 - ab.2 i = -d := by rw [← hda]; dsimp only [vadd_eq_add]; abel
      rw [hsub, ← hneg]; exact Finset.mem_neg.mpr ⟨d, hdD, rfl⟩
    · simp only [Fin.snoc_castSucc]; exact hbb i j
    · ext <;> simp [Fin.init_snoc]

end TupleIdentities

section InitIntervalConvexity

private lemma zmod_intCast_eq_imp_eq {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hlo : -(p : ℤ) < b - a) (hhi : b - a < (p : ℤ))
    (hab : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hab
  have hq0 : q = 0 := by
    rcases le_or_gt q (-1) with hq1 | hq1
    · have := mul_le_mul_of_nonneg_left hq1 hp_pos.le; linarith only [hq, hlo, this]
    rcases le_or_gt 1 q with hq2 | hq2
    · have := mul_le_mul_of_nonneg_left hq2 hp_pos.le; linarith only [hq, hhi, this]
    omega
  rw [hq0, mul_zero] at hq; omega

private lemma mem_initIntervalZMod_iff {p n : ℕ} {x : ZMod p} :
    x ∈ initIntervalZMod p n ↔ ∃ z : ℤ, 1 ≤ z ∧ z ≤ (n : ℤ) ∧ (z : ZMod p) = x := by
  change x ∈ (Finset.Icc (1 : ℤ) (n : ℤ)).image Int.cast ↔ _
  simp only [Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun ⟨z, ⟨h1, h2⟩, hx⟩ ↦ ⟨z, h1, h2, hx⟩, fun ⟨z, h1, h2, hx⟩ ↦ ⟨z, ⟨h1, h2⟩, hx⟩⟩

private lemma initIntervalZMod_mono {p m n : ℕ} (hmn : m ≤ n) :
    initIntervalZMod p m ⊆ initIntervalZMod p n := fun _ hx ↦ by
  obtain ⟨z, hz1, hz2, rfl⟩ := mem_initIntervalZMod_iff.mp hx
  exact mem_initIntervalZMod_iff.mpr ⟨z, hz1, by omega, rfl⟩

private lemma add_one_mem_initIntervalZMod_succ {p n : ℕ} {x : ZMod p}
    (hx : x ∈ initIntervalZMod p n) : x + 1 ∈ initIntervalZMod p (n + 1) := by
  obtain ⟨z, hz1, hz2, rfl⟩ := mem_initIntervalZMod_iff.mp hx
  exact mem_initIntervalZMod_iff.mpr ⟨z + 1, by omega, by omega, by push_cast; rfl⟩

private lemma mem_initIntervalZMod_pred_of_mem_and_add_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn2 : 2 ≤ n) (hnp : n ≤ p - 1) {x : ZMod p}
    (hx : x ∈ initIntervalZMod p n) (hx1 : x + 1 ∈ initIntervalZMod p n) :
    x ∈ initIntervalZMod p (n - 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨a, ha1, ha2, rfl⟩ := mem_initIntervalZMod_iff.mp hx
  obtain ⟨b, hb1, hb2, hb_eq⟩ := mem_initIntervalZMod_iff.mp hx1
  have hab := zmod_intCast_eq_imp_eq (by omega) (by omega)
    (show ((a + 1 : ℤ) : ZMod p) = (b : ZMod p) by push_cast; exact hb_eq.symm)
  exact mem_initIntervalZMod_iff.mpr ⟨a, ha1, by omega, rfl⟩

/-- Lemma 2 (`\label{l:conv}`): for fixed $d_1, \dots, d_{k-1} \in \mathbb{Z}/p\mathbb{Z}$, the
sequence $n \mapsto R^{(k)}_{J_n}(d_1, \dots, d_{k-1})$ is convex for $1 \le n \le p - 1$. -/
theorem convex_higherRepCount_initInterval {p : ℕ} [Fact p.Prime] (k : ℕ)
    (d : Fin (k - 1) → ZMod p) {n : ℕ} (hn2 : 2 ≤ n) (hnp : n ≤ p - 2) :
    higherRepCount k (initIntervalZMod p n) d + higherRepCount k (initIntervalZMod p n) d ≤
      higherRepCount k (initIntervalZMod p (n - 1)) d +
        higherRepCount k (initIntervalZMod p (n + 1)) d := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let B : ℕ → Finset (ZMod p) := fun m ↦
    (initIntervalZMod p m).filter fun x ↦ ∀ i : Fin (k - 1), x - d i ∈ initIntervalZMod p m
  have hB_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → B m₁ ⊆ B m₂ := fun h x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨initIntervalZMod_mono h hx.1, fun i ↦ initIntervalZMod_mono h (hx.2 i)⟩
  have hB_shift : ∀ m : ℕ, ∀ x ∈ B m, x + 1 ∈ B (m + 1) := fun m x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨add_one_mem_initIntervalZMod_succ hx.1, fun i ↦ ?_⟩
    rw [show (x + 1) - d i = (x - d i) + 1 by ring]
    exact add_one_mem_initIntervalZMod_succ (hx.2 i)
  have hB_back : ∀ x ∈ B n, x + 1 ∈ B n → x ∈ B (n - 1) := fun x hx hx1 ↦ by
    rw [Finset.mem_filter] at hx hx1 ⊢
    refine ⟨mem_initIntervalZMod_pred_of_mem_and_add_one hn2 (by omega) hx.1 hx1.1, fun i ↦ ?_⟩
    exact mem_initIntervalZMod_pred_of_mem_and_add_one hn2 (by omega) (hx.2 i)
      ((show (x - d i) + 1 = (x + 1) - d i by ring) ▸ hx1.2 i)
  have hdiff_le : (B n \ B (n - 1)).card ≤ (B (n + 1) \ B n).card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ x + 1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ add_right_cancel h)
    simp only [Finset.mem_coe, Finset.mem_sdiff] at hx ⊢
    exact ⟨hB_shift n x hx.1, fun hx1 ↦ hx.2 (hB_back x hx.1 hx1)⟩
  rw [Finset.card_sdiff_of_subset (hB_mono (by omega : n - 1 ≤ n)),
    Finset.card_sdiff_of_subset (hB_mono (by omega : n ≤ n + 1))] at hdiff_le
  have hcard : ∀ m, (B m).card = higherRepCount k (initIntervalZMod p m) d := fun _ ↦ rfl
  rw [← hcard n, ← hcard (n - 1), ← hcard (n + 1)]
  have hle1 := Finset.card_le_card (hB_mono (by omega : n - 1 ≤ n))
  have hle2 := Finset.card_le_card (hB_mono (by omega : n ≤ n + 1))
  omega

private lemma initIntervalZMod_prime_eq_univ {p : ℕ} [Fact p.Prime] :
    initIntervalZMod p p = Finset.univ := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  ext x; simp only [Finset.mem_univ, iff_true]
  by_cases hx : x.val = 0
  · refine mem_initIntervalZMod_iff.mpr ⟨(p : ℤ), by omega, le_rfl, ?_⟩
    rw [(ZMod.val_eq_zero x).mp hx, Int.cast_natCast]; exact ZMod.natCast_self p
  · have := ZMod.val_lt x
    refine mem_initIntervalZMod_iff.mpr ⟨(x.val : ℤ), by omega, by omega, ?_⟩
    rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x

private lemma initIntervalZMod_pred_prime_eq_erase_zero {p : ℕ} [Fact p.Prime] :
    initIntervalZMod p (p - 1) = Finset.univ.erase 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_initIntervalZMod_iff]
  refine ⟨?_, fun hx0 ↦ ?_⟩
  · rintro ⟨z, hz1, hz2, rfl⟩ h0
    have := zmod_intCast_eq_imp_eq (by omega) (by omega)
      (by simpa using h0 : (z : ZMod p) = ((0 : ℤ) : ZMod p))
    omega
  · have hval : x.val ≠ 0 := fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
    have := ZMod.val_lt x
    exact ⟨(x.val : ℤ), by omega, by omega, by rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x⟩

private lemma initIntervalZMod_sub_two_prime_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) :
    initIntervalZMod p (p - 2) = (Finset.univ.erase 0).erase (-1) := by
  ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_initIntervalZMod_iff]
  refine ⟨?_, fun ⟨hxm1, hx0⟩ ↦ ?_⟩
  · rintro ⟨z, hz1, hz2, rfl⟩
    refine ⟨fun hm1 ↦ ?_, fun h0 ↦ ?_⟩
    · have := zmod_intCast_eq_imp_eq (by omega) (by omega)
        (by simpa using hm1 : (z : ZMod p) = ((-1 : ℤ) : ZMod p))
      omega
    · have := zmod_intCast_eq_imp_eq (by omega) (by omega)
        (by simpa using h0 : (z : ZMod p) = ((0 : ℤ) : ZMod p))
      omega
  · have hval0 : x.val ≠ 0 := fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
    have hval_ne : x.val ≠ p - 1 := fun hval ↦ hxm1 <| by
      have h1 : x = ((p - 1 : ℕ) : ZMod p) := by rw [← hval, ZMod.natCast_zmod_val]
      rw [h1, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]; ring
    have := ZMod.val_lt x
    exact ⟨(x.val : ℤ), by omega, by omega, by rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val x⟩

private lemma convex_higherRepCount_initInterval_pred_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (k : ℕ) (d : Fin (k - 1) → ZMod p) :
    higherRepCount k (initIntervalZMod p (p - 1)) d +
      higherRepCount k (initIntervalZMod p (p - 1)) d ≤
        higherRepCount k (initIntervalZMod p (p - 2)) d +
          higherRepCount k (initIntervalZMod p p) d := by
  rw [higherRepCount_def, higherRepCount_def, higherRepCount_def,
    initIntervalZMod_prime_eq_univ, initIntervalZMod_pred_prime_eq_erase_zero,
    initIntervalZMod_sub_two_prime_eq hp3]
  let S : Finset (ZMod p) := insert 0 (Finset.univ.image d)
  have hBp : (Finset.univ.filter fun a : ZMod p ↦
      ∀ i : Fin (k - 1), a - d i ∈ (Finset.univ : Finset (ZMod p))).card = p := by
    rw [Finset.filter_eq_self.mpr (fun _ _ _ ↦ Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hBp1 : ((Finset.univ.erase (0 : ZMod p)).filter fun a ↦
      ∀ i : Fin (k - 1), a - d i ∈ Finset.univ.erase 0).card = p - S.card := by
    have heq : (Finset.univ.erase (0 : ZMod p)).filter
        (fun a ↦ ∀ i : Fin (k - 1), a - d i ∈ Finset.univ.erase 0) = Finset.univ \ S := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, S, Finset.mem_insert, Finset.mem_image, true_and, not_or, not_exists]
      exact ⟨fun ⟨ha0, had⟩ ↦ ⟨ha0, fun i hdi ↦ had i (sub_eq_zero.mpr hdi.symm)⟩,
        fun ⟨ha0, had⟩ ↦ ⟨ha0, fun i hsub ↦ had i (sub_eq_zero.mp hsub).symm⟩⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, ZMod.card]
  have hBp2 : (((Finset.univ.erase (0 : ZMod p)).erase (-1)).filter fun a ↦
      ∀ i : Fin (k - 1), a - d i ∈ (Finset.univ.erase 0).erase (-1)).card =
        p - (S ∪ ((-1 : ZMod p) +ᵥ S)).card := by
    have hmem_union : ∀ s : ZMod p, s ∈ S ∪ ((-1 : ZMod p) +ᵥ S) ↔
        s = 0 ∨ (∃ i : Fin (k - 1), d i = s) ∨ s = -1 ∨ (∃ i : Fin (k - 1), -1 + d i = s) := by
      intro s
      simp only [Finset.mem_union, Finset.mem_vadd_finset, vadd_eq_add, S, Finset.mem_insert,
        Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro ((rfl | ⟨i, rfl⟩) | ⟨t, rfl | ⟨i, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))
      · rintro (rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
        · exact Or.inr ⟨0, Or.inl rfl, by ring⟩
        · exact Or.inr ⟨d i, Or.inr ⟨i, rfl⟩, rfl⟩
    have heq : ((Finset.univ.erase (0 : ZMod p)).erase (-1)).filter
        (fun a ↦ ∀ i : Fin (k - 1), a - d i ∈ (Finset.univ.erase 0).erase (-1)) =
          Finset.univ \ (S ∪ ((-1 : ZMod p) +ᵥ S)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_sdiff, hmem_union]
      refine ⟨fun ⟨⟨ham1, ha0⟩, had⟩ ↦ ⟨trivial, fun hnot ↦ ?_⟩, fun ⟨_, hnot⟩ ↦ ?_⟩
      · rcases hnot with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
        · exact ha0 rfl
        · exact (had i).2 (sub_self _)
        · exact ham1 rfl
        · exact (had i).1 (by ring)
      · push Not at hnot; rcases hnot with ⟨ha0, had0, ham1, hadm1⟩
        exact ⟨⟨ham1, ha0⟩, fun i ↦
          ⟨fun hsub ↦ hadm1 i (by rw [← hsub]; ring),
           fun hsub ↦ had0 i (sub_eq_zero.mp hsub).symm⟩⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
  rw [hBp, hBp1, hBp2]
  have hS_le : S.card ≤ p := (Finset.card_le_univ S).trans_eq (ZMod.card p)
  have hunion_le : (S ∪ ((-1 : ZMod p) +ᵥ S)).card ≤ S.card + S.card :=
    (Finset.card_union_le _ _).trans_eq (by rw [Finset.card_vadd_finset])
  omega

end InitIntervalConvexity

section LevTheorem1

private lemma mem_centeredIntervalZ_iff {n : ℕ} (hn : 1 ≤ n) (z : ℤ) :
    z ∈ centeredIntervalZ n ↔ -(((n - 1) / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (((n / 2 : ℕ) : ℤ)) := by
  change z ∈ (if n = 0 then ∅
    else Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n / 2 : ℕ) : ℤ))) ↔ _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Finset.mem_Icc]

private lemma mem_centeredIntervalZMod_iff {p n : ℕ} (hn : 1 ≤ n) {y : ZMod p} :
    y ∈ centeredIntervalZMod p n ↔
      ∃ z : ℤ, -(((n - 1) / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (((n / 2 : ℕ) : ℤ)) ∧ (z : ZMod p) = y := by
  change y ∈ (centeredIntervalZ n).image Int.cast ↔ _
  simp only [Finset.mem_image, mem_centeredIntervalZ_iff hn]
  exact ⟨fun ⟨z, ⟨h1, h2⟩, hy⟩ ↦ ⟨z, h1, h2, hy⟩, fun ⟨z, h1, h2, hy⟩ ↦ ⟨z, ⟨h1, h2⟩, hy⟩⟩

private lemma mem_centeredIntervalZ_of_odd {n : ℕ} (hn : Odd n) (z : ℤ) :
    z ∈ centeredIntervalZ n ↔ -(((n - 1) / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (((n - 1) / 2 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := hn; rw [mem_centeredIntervalZ_iff (by omega)]; omega

private lemma mem_centeredIntervalZMod_of_odd {p n : ℕ} (hn : Odd n) {y : ZMod p} :
    y ∈ centeredIntervalZMod p n ↔
      ∃ z : ℤ, -(((n - 1) / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (((n - 1) / 2 : ℕ) : ℤ) ∧
        (z : ZMod p) = y := by
  change y ∈ (centeredIntervalZ n).image Int.cast ↔ _
  simp only [Finset.mem_image, mem_centeredIntervalZ_of_odd hn]
  exact ⟨fun ⟨z, ⟨h1, h2⟩, hy⟩ ↦ ⟨z, h1, h2, hy⟩, fun ⟨z, h1, h2, hy⟩ ↦ ⟨z, ⟨h1, h2⟩, hy⟩⟩

private lemma centeredIntervalZ_subset_of_le {m n : ℕ} (hmn : m ≤ n) :
    centeredIntervalZ m ⊆ centeredIntervalZ n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · change (if (0 : ℕ) = 0 then (∅ : Finset ℤ) else _) ⊆ centeredIntervalZ n; simp
  intro z hz; rw [mem_centeredIntervalZ_iff (by omega)] at hz ⊢; omega

private lemma centeredIntervalZMod_subset_of_le {p m n : ℕ} (hmn : m ≤ n) :
    centeredIntervalZMod p m ⊆ centeredIntervalZMod p n :=
  Finset.image_subset_image (centeredIntervalZ_subset_of_le hmn)

private lemma inter_centeredIntervalZMod_card {p m₁ m₂ : ℕ} (hm₁ : m₁ ≤ p) :
    (centeredIntervalZMod p m₁ ∩ centeredIntervalZMod p m₂).card = min m₁ m₂ := by
  rcases le_total m₁ m₂ with hle | hle
  · rw [min_eq_left hle, Finset.inter_eq_left.mpr (centeredIntervalZMod_subset_of_le hle),
      card_centeredIntervalZMod hm₁]
  · rw [min_eq_right hle, Finset.inter_eq_right.mpr (centeredIntervalZMod_subset_of_le hle),
      card_centeredIntervalZMod (hle.trans hm₁)]

private lemma odd_card_of_zero_mem_neg_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    {D : Finset (ZMod p)} (h0 : (0 : ZMod p) ∈ D) (hneg : -D = D) : Odd D.card := by
  have hp : p.Prime := Fact.out
  have hno_fix : ∀ x ∈ D.erase 0, -x ≠ x := fun x hx hxx ↦ by
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    have h2x : ((2 * x.val : ℕ) : ZMod p) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, two_mul]; nth_rw 1 [← hxx]; exact neg_add_cancel x
    rcases hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff (2 * x.val) p).mp h2x) with h2 | hx_dvd
    · have := Nat.le_of_dvd (by omega) h2; omega
    · have hval0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hx_dvd
      rw [ZMod.natCast_zmod_val] at hval0; exact hx0 hval0
  let D₁ := (D.erase 0).filter fun x ↦ x.val < (-x).val
  let D₂ := (D.erase 0).filter fun x ↦ (-x).val < x.val
  have hunion : D.erase 0 = D₁ ∪ D₂ := by
    ext x; simp only [D₁, D₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_or_gt_of_ne (fun hv ↦ hno_fix x hx (ZMod.val_injective p hv.symm)) with hlt | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hgt⟩
  have hdisj : Disjoint D₁ D₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard_eq : D₁.card = D₂.card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ (fun _ _ _ _ h ↦ neg_injective h) ?_
    · intro x hx; rw [Finset.mem_filter, Finset.mem_erase] at hx ⊢
      have hmemD : -x ∈ D := by rw [← hneg]; exact Finset.mem_neg.mpr ⟨x, hx.1.2, rfl⟩
      exact ⟨⟨neg_ne_zero.mpr hx.1.1, hmemD⟩, by simpa using hx.2⟩
    · intro y hy; rw [Finset.mem_filter, Finset.mem_erase] at hy
      have hmemD : -y ∈ D := by rw [← hneg]; exact Finset.mem_neg.mpr ⟨y, hy.1.2, rfl⟩
      exact ⟨-y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hy.1.1, hmemD⟩,
        by simpa using hy.2⟩, neg_neg y⟩
  have herase_card : (D.erase 0).card = 2 * D₁.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]; omega
  have hcard : D.card = (D.erase 0).card + 1 := (Finset.card_erase_add_one h0).symm
  exact ⟨D₁.card, by omega⟩

private lemma sum_inter_vadd_eq_sum_popularAdd {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A' A D : Finset G) :
    ∑ a ∈ A', (A ∩ (a +ᵥ D)).card =
      ∑ r ∈ Finset.Icc 1 (min A'.card D.card), (A ∩ A'.popularAdd D r).card := by
  have hstep1 : ∑ a ∈ A', (A ∩ (a +ᵥ D)).card = ∑ x ∈ A, A'.addConvolution D x := by
    have hcard : ∀ a ∈ A', (A ∩ (a +ᵥ D)).card = ∑ x ∈ A, if x - a ∈ D then 1 else 0 := fun a _ ↦ by
      rw [show A ∩ (a +ᵥ D) = A.filter (fun x ↦ x ∈ a +ᵥ D) by ext x; simp, Finset.card_filter]
      congr 1; ext x; simp only [Finset.mem_vadd_finset, vadd_eq_add]
      exact if_congr ⟨fun ⟨d, hd, hda⟩ ↦ (show x - a = d by rw [← hda]; abel) ▸ hd,
        fun hxa ↦ ⟨x - a, hxa, by abel⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_add_eq]
    refine Finset.card_bij (fun a _ ↦ (a, x - a)) ?_ (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) ?_
    · intro a ha; rw [Finset.mem_filter] at ha
      rw [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha.1, ha.2⟩, add_sub_cancel a x⟩
    · intro ad had; rw [Finset.mem_filter, Finset.mem_product] at had
      have h2 : x - ad.1 = ad.2 := sub_eq_of_eq_add (had.2.symm.trans (add_comm _ _))
      exact ⟨ad.1, Finset.mem_filter.mpr ⟨had.1.1, h2 ▸ had.1.2⟩, Prod.ext rfl h2⟩
  rw [hstep1]
  have hstep2 : ∑ x ∈ A, A'.addConvolution D x =
      ∑ x ∈ A, ∑ r ∈ Finset.Icc 1 (min A'.card D.card),
        if r ≤ A'.addConvolution D x then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hle := le_min (Finset.addConvolution_le_card_left (A := A') (B := D) (x := x))
      Finset.addConvolution_le_card_right
    rw [Finset.sum_boole, Nat.cast_id,
      show (Finset.Icc 1 (min A'.card D.card)).filter (fun r ↦ r ≤ A'.addConvolution D x) =
        Finset.Icc 1 (A'.addConvolution D x) by
          ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Nat.card_Icc]; omega
  rw [hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_inter,
    Finset.mem_popularAdd_of_pos (Finset.mem_Icc.mp hr).1]

private def pollardCap (p h nD r : ℕ) : ℕ := r * min p (h + nD - r)
private def pollardStep (p h nD r : ℕ) : ℕ := pollardCap p h nD r - pollardCap p h nD (r - 1)

private lemma pollardCap_mono_le {p h nD r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ min h nD) :
    pollardCap p h nD (r - 1) ≤ pollardCap p h nD r := by
  have hrh : r ≤ h := hrm.trans (min_le_left h nD)
  have hrD : r ≤ nD := hrm.trans (min_le_right h nD)
  rw [pollardCap, pollardCap]
  rcases le_total p (h + nD - r) with hp1 | hp1
  · rw [min_eq_left hp1, min_eq_left (by omega : p ≤ h + nD - (r - 1))]
    exact Nat.mul_le_mul_right p (by omega)
  · rw [min_eq_right hp1]
    rcases le_total p (h + nD - (r - 1)) with hp2 | hp2
    · rw [min_eq_left hp2]
      cases r with | zero => omega | succ r' =>
        simp only [Nat.add_sub_cancel] at hp2 ⊢
        zify [show r' + 1 ≤ h + nD by omega]
        have : (p : ℤ) ≤ ((h : ℤ) + (nD : ℤ) - ((r' : ℤ) + 1)) + 1 := by omega
        have : (0 : ℤ) ≤ (r' : ℤ) := by omega
        have : (0 : ℤ) ≤ (h : ℤ) + (nD : ℤ) - ((r' : ℤ) + 1) := by omega
        nlinarith
    · rw [min_eq_right hp2]
      cases r with | zero => omega | succ r' =>
        simp only [Nat.add_sub_cancel]
        zify [show r' + 1 ≤ h + nD by omega, show r' ≤ h + nD by omega]; nlinarith

private lemma pollardStep_antitone {p h nD r₁ r₂ : ℕ} (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂)
    (hr2m : r₂ ≤ min h nD) : pollardStep p h nD r₂ ≤ pollardStep p h nD r₁ := by
  have hstep : ∀ r, 1 ≤ r → r + 1 ≤ min h nD →
      pollardStep p h nD (r + 1) ≤ pollardStep p h nD r := by
    intro r hr hrm1
    have hrh : r + 1 ≤ h := hrm1.trans (min_le_left h nD)
    have hrD : r + 1 ≤ nD := hrm1.trans (min_le_right h nD)
    have hp_diff : ∀ m : ℕ, 1 ≤ m → m * p - (m - 1) * p = p := fun m hm ↦ by
      cases m with | zero => omega | succ m' =>
        have : (m' + 1) * p = m' * p + p := by ring
        simp only [Nat.add_sub_cancel]; omega
    have hp_diff' : (r + 1) * p - r * p = p := by
      have := hp_diff (r + 1) (by omega); simp only [Nat.add_sub_cancel] at this; exact this
    simp only [pollardStep, pollardCap, Nat.add_sub_cancel]
    rcases le_total p (h + nD - (r + 1)) with hp1 | hp1
    · rw [min_eq_left hp1, min_eq_left (by omega : p ≤ h + nD - r),
        min_eq_left (by omega : p ≤ h + nD - (r - 1)), hp_diff', hp_diff r hr]
    · rw [min_eq_right hp1]
      rcases le_total p (h + nD - r) with hp0 | hp0
      · rw [min_eq_left hp0, min_eq_left (by omega : p ≤ h + nD - (r - 1)), hp_diff r hr]
        have : (r + 1) * (h + nD - (r + 1)) ≤ r * p + p := by nlinarith
        omega
      · rw [min_eq_right hp0]
        rcases le_total p (h + nD - (r - 1)) with hpm | hpm
        · rw [min_eq_left hpm]
          have h1 : (r + 1) * (h + nD - (r + 1)) ≤ r * (h + nD - r) + (h + nD - 2 * r - 1) := by
            zify [show r + 1 ≤ h + nD by omega, show r ≤ h + nD by omega,
              show 2 * r ≤ h + nD by omega, show 1 ≤ h + nD - 2 * r by omega]
            have : (0 : ℤ) ≤ (r : ℤ) := by omega
            nlinarith
          have h2 : (r - 1) * p + (h + nD - 2 * r - 1) ≤ r * (h + nD - r) := by
            zify [show r ≤ h + nD by omega, show 2 * r ≤ h + nD by omega,
              show 1 ≤ h + nD - 2 * r by omega, show 1 ≤ r by omega]
            have : (0 : ℤ) ≤ (r : ℤ) := by omega
            have : (p : ℤ) ≤ (h : ℤ) + (nD : ℤ) - ((r : ℤ) - 1) := by omega
            nlinarith
          omega
        · rw [min_eq_right hpm]
          have h1 : (r + 1) * (h + nD - (r + 1)) + (r - 1) * (h + nD - (r - 1)) ≤
              2 * (r * (h + nD - r)) := by
            zify [show r ≤ h + nD by omega, show r + 1 ≤ h + nD by omega,
              show 1 ≤ r by omega, show r - 1 ≤ h + nD by omega]; nlinarith
          have ha := pollardCap_mono_le (p := p) (h := h) (nD := nD) (r := r) hr (by omega)
          have hb := pollardCap_mono_le (p := p) (h := h) (nD := nD) (r := r + 1) (by omega) hrm1
          simp only [pollardCap, min_eq_right hp0, min_eq_right hpm, min_eq_right hp1,
            Nat.add_sub_cancel] at ha hb
          omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr12
  induction d with
  | zero => simp
  | succ d ih => exact (hstep (r₁ + d) (by omega) hr2m).trans (ih (by omega) (by omega))

private lemma sum_pollardStep_Icc {p h nD m k : ℕ} (hm : m ≤ min h nD) (hk : k ≤ m) :
    ∑ r ∈ Finset.Icc (m - k + 1) m, pollardStep p h nD r =
      pollardCap p h nD m - pollardCap p h nD (m - k) := by
  induction k with
  | zero => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_zero, Nat.sub_self]
  | succ k ih =>
    have hsplit : Finset.Icc (m - (k + 1) + 1) m = insert (m - k) (Finset.Icc (m - k + 1) m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m - k ∉ Finset.Icc (m - k + 1) m := by simp only [Finset.mem_Icc]; omega
    have hsub_eq : m - k - 1 = m - (k + 1) := by omega
    rw [hsplit, Finset.sum_insert hnot, ih (by omega), pollardStep, hsub_eq]
    have hle1 := pollardCap_mono_le (p := p) (h := h) (nD := nD) (r := m - k) (by omega) (by omega)
    rw [hsub_eq] at hle1
    have hle2 : pollardCap p h nD (m - k) ≤ pollardCap p h nD m := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m - k ≤ m by omega)
      have hmono : ∀ t, m - k + t ≤ m →
          pollardCap p h nD (m - k) ≤ pollardCap p h nD (m - k + t) := fun t ht ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          exact (iht (by omega)).trans
            (pollardCap_mono_le (by omega) ((by omega : m - k + t + 1 ≤ m).trans hm))
      simpa [← hd] using hmono d (by omega)
    omega

private lemma pollardCap_min_eq {p h nD : ℕ} (hh : h ≤ p) (hnD : nD ≤ p) :
    pollardCap p h nD (min h nD) = h * nD := by
  rw [pollardCap]
  rcases le_total h nD with hle | hle
  · rw [min_eq_left hle, Nat.add_sub_cancel_left, min_eq_right hnD]
  · rw [min_eq_right hle, Nat.add_sub_cancel, min_eq_right hh, mul_comm]

private lemma concaveOn_min_const (C : ℝ) : ConcaveOn ℝ Set.univ (fun t : ℝ ↦ min C t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_min ?_ (add_le_add (mul_le_mul_of_nonneg_left (min_le_right C x) ha)
    (mul_le_mul_of_nonneg_left (min_le_right C y) hb))
  calc a * min C x + b * min C y
      ≤ a * C + b * C := add_le_add (mul_le_mul_of_nonneg_left (min_le_left C x) ha)
          (mul_le_mul_of_nonneg_left (min_le_left C y) hb)
    _ = C := by rw [← add_mul, hab, one_mul]

private lemma sum_fin_eq_sum_Icc (m : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin m, f (i.val + 1)) = ∑ r ∈ Finset.Icc 1 m, f r :=
  Finset.sum_bij (fun i _ ↦ i.val + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun (i : Fin m) _ (j : Fin m) _ h ↦ Fin.ext (by omega))
    (fun r hr ↦ ⟨⟨r - 1, by have := Finset.mem_Icc.mp hr; omega⟩, Finset.mem_univ _,
      Nat.sub_add_cancel (Finset.mem_Icc.mp hr).1⟩)
    (fun _ _ ↦ rfl)

private lemma sum_min_card_popularAdd_le_pollard {p : ℕ} [Fact p.Prime]
    {A' D : Finset (ZMod p)} (C : ℕ) :
    ∑ r ∈ Finset.Icc 1 (min A'.card D.card), min C (A'.popularAdd D r).card ≤
      ∑ r ∈ Finset.Icc 1 (min A'.card D.card), min C (pollardStep p A'.card D.card r) := by
  let m := min A'.card D.card
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [m, hm0]
  have hA'_le_p : A'.card ≤ p := (Finset.card_le_univ A').trans_eq (ZMod.card p)
  have hD_le_p : D.card ≤ p := (Finset.card_le_univ D).trans_eq (ZMod.card p)
  let u : Fin m → ℝ := fun i ↦ ((A'.popularAdd D (i.val + 1)).card : ℝ)
  let v : Fin m → ℝ := fun i ↦ (pollardStep p A'.card D.card (i.val + 1) : ℝ)
  have hu_anti : Antitone u := fun i j hij ↦ by
    dsimp only [u]; have := i.isLt; have := j.isLt
    exact_mod_cast Finset.card_le_card (Finset.popularAdd_anti (by omega : i.val + 1 ≤ j.val + 1))
  have hv_anti : Antitone v := fun i j hij ↦ by
    dsimp only [v]; have := i.isLt; have := j.isLt
    exact_mod_cast pollardStep_antitone (by omega) (by omega : i.val + 1 ≤ j.val + 1) (by omega)
  have hsum_u_nat : ∑ r ∈ Finset.Icc 1 m, (A'.popularAdd D r).card = A'.card * D.card := by
    rw [Finset.sum_card_popularAdd_univ]
    have hmin : ∀ x : ZMod p, min m (A'.addConvolution D x) = A'.addConvolution D x := fun x ↦
      min_eq_right (le_min Finset.addConvolution_le_card_left Finset.addConvolution_le_card_right)
    simp_rw [hmin, Finset.sum_addConvolution_eq_mul]
  have htot_u : (∑ i : Fin m, u i) = ((A'.card * D.card : ℕ) : ℝ) := by
    rw [sum_fin_eq_sum_Icc m (fun r ↦ ((A'.popularAdd D r).card : ℝ)), ← Nat.cast_sum, hsum_u_nat]
  have htot_v : (∑ i : Fin m, v i) = ((A'.card * D.card : ℕ) : ℝ) := by
    have hsum_v :=
      sum_pollardStep_Icc (p := p) (h := A'.card) (nD := D.card) le_rfl (le_rfl : m ≤ m)
    rw [Nat.sub_self, Nat.zero_add, pollardCap_min_eq hA'_le_p hD_le_p,
      show pollardCap p A'.card D.card 0 = 0 by simp [pollardCap], Nat.sub_zero] at hsum_v
    rw [sum_fin_eq_sum_Icc m (fun r ↦ (pollardStep p A'.card D.card r : ℝ)),
      ← Nat.cast_sum, hsum_v]
  have hmaj : TauCeti.MajorizedBy v u := by
    rw [TauCeti.majorizedBy_iff_weaklySupermajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySupermajorizedBy_def.mpr fun k ↦ ?_, htot_v.trans htot_u.symm⟩
    rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.incSort v)]
    set k' := min k m
    have hk' : k' ≤ m := min_le_right k m
    have hprefix_anti : ∀ (w : Fin m → ℝ) (f : ℕ → ℕ), Antitone w →
        (∀ i : Fin m, w i = (f (i.val + 1) : ℝ)) →
        TauCeti.prefixSum k' (TauCeti.incSort w) =
          ((∑ r ∈ Finset.Icc (m - k' + 1) m, f r : ℕ) : ℝ) := fun w f hw hwf ↦ by
      rw [TauCeti.incSort_eq_decSort_rev, TauCeti.decSort_eq_self_of_antitone hw,
        TauCeti.prefixSum_def, Nat.cast_sum]
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ m - i.val)
        (fun (i : Fin m) hi ↦ Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega, by omega⟩)
        (fun (i : Fin m) _ (j : Fin m) _ h ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega))
        (fun r hr ↦ by
          have := Finset.mem_Icc.mp hr
          exact ⟨⟨m - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩)
        (fun (i : Fin m) _ ↦ by
          dsimp only [Function.comp_apply]; rw [hwf, Fin.val_rev]; congr 2; have := i.isLt; omega)
    rw [hprefix_anti u (fun r ↦ (A'.popularAdd D r).card) hu_anti (fun _ ↦ rfl),
      hprefix_anti v (pollardStep p A'.card D.card) hv_anti (fun _ ↦ rfl)]
    have hpol := ZMod.pollard (p := p) (A := A') (B := D) (r := m - k')
      ((by omega : m - k' ≤ m).trans (min_le_left _ _))
      ((by omega : m - k' ≤ m).trans (min_le_right _ _))
    have hsplit_u : ∑ r ∈ Finset.Icc 1 (m - k'), (A'.popularAdd D r).card +
        ∑ r ∈ Finset.Icc (m - k' + 1) m, (A'.popularAdd D r).card = A'.card * D.card := by
      have hun : Finset.Icc 1 (m - k') ∪ Finset.Icc (m - k' + 1) m = Finset.Icc 1 m := by
        ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdis : Disjoint (Finset.Icc 1 (m - k')) (Finset.Icc (m - k' + 1) m) :=
        Finset.disjoint_left.mpr fun r h1 h2 ↦ by
          have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
      rw [← Finset.sum_union hdis, hun]; exact hsum_u_nat
    have hsv := sum_pollardStep_Icc (p := p) (h := A'.card) (nD := D.card) le_rfl hk'
    rw [pollardCap_min_eq hA'_le_p hD_le_p] at hsv
    change pollardCap p A'.card D.card (m - k') ≤ _ at hpol
    change ∑ r ∈ Finset.Icc (m - k' + 1) m, pollardStep p A'.card D.card r =
      A'.card * D.card - pollardCap p A'.card D.card (m - k') at hsv
    exact_mod_cast (by omega :
      ∑ r ∈ Finset.Icc (m - k' + 1) m, (A'.popularAdd D r).card ≤
        ∑ r ∈ Finset.Icc (m - k' + 1) m, pollardStep p A'.card D.card r)
  have hkar := hmaj.sum_comp_ge_of_concaveOn (concaveOn_min_const (C : ℝ)) (fun _ ↦ Set.mem_univ _)
  have hcast : ∀ (w : Fin m → ℝ) (f : ℕ → ℕ), (∀ i : Fin m, w i = (f (i.val + 1) : ℝ)) →
      (∑ i : Fin m, min (C : ℝ) (w i)) =
        ((∑ r ∈ Finset.Icc 1 m, min C (f r) : ℕ) : ℝ) := fun w f hwf ↦ by
    simp_rw [fun i : Fin m ↦ show min (C : ℝ) (w i) = ((min C (f (i.val + 1)) : ℕ) : ℝ) by
      rw [hwf, Nat.cast_min]]
    exact (sum_fin_eq_sum_Icc m fun r ↦ ((min C (f r) : ℕ) : ℝ)).trans (Nat.cast_sum _ _).symm
  rw [hcast u (fun r ↦ (A'.popularAdd D r).card) (fun _ ↦ rfl),
    hcast v (pollardStep p A'.card D.card) (fun _ ↦ rfl)] at hkar
  exact_mod_cast hkar

private lemma zmod_intCast_add_self (p : ℕ) (z : ℤ) :
    ((z + (p : ℤ) : ℤ) : ZMod p) = ((z : ℤ) : ZMod p) := by push_cast; simp

private lemma zmod_intCast_sub_self (p : ℕ) (z : ℤ) :
    ((z - (p : ℤ) : ℤ) : ZMod p) = ((z : ℤ) : ZMod p) := by push_cast; simp

private lemma card_lt_of_shifted_Icc_cases {p hL hR d₀ r z₀ : ℤ} {W : Finset ℤ}
    (hr_sum : 2 * r ≤ hL + hR + 2 * d₀ + 2) (hwrap : hL + hR + 2 * d₀ + 2 - r < p)
    (hz_lo : -hL - d₀ ≤ z₀) (hz_hi : z₀ ≤ hR + d₀)
    (hz_out : z₀ < -hL - d₀ + r - 1 ∨ hR + d₀ - r + 1 < z₀)
    (hW_mem : ∀ u ∈ W,
      (u ∈ Finset.Icc (-hL) (z₀ + d₀) ∧ z₀ ≤ -hL - d₀ + r - 2) ∨
      (u ∈ Finset.Icc (z₀ - d₀) hR ∧ hR + d₀ - r + 2 ≤ z₀) ∨
      (u ∈ Finset.Icc (-hL) (z₀ - p + d₀) ∧ z₀ - p ≤ -hL - d₀ + r - 2) ∨
      (u ∈ Finset.Icc (z₀ + p - d₀) hR ∧ hR + d₀ - r + 2 ≤ z₀ + p)) :
    (W.card : ℤ) < r := by
  have hpair_card : ∀ (a₁ b₁ a₂ b₂ : ℤ), W ⊆ Finset.Icc a₁ b₁ ∪ Finset.Icc a₂ b₂ →
      (W.card : ℤ) ≤ max 0 (b₁ + 1 - a₁) + max 0 (b₂ + 1 - a₂) := fun a₁ b₁ a₂ b₂ hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Int.card_Icc, Int.card_Icc] at hle
    have hle_z : (W.card : ℤ) ≤
        ((b₁ + 1 - a₁).toNat : ℤ) + ((b₂ + 1 - a₂).toNat : ℤ) := by exact_mod_cast hle
    omega
  by_cases hz_low : z₀ ≤ -hL - d₀ + r - 2
  · have hc := hpair_card (-hL) (z₀ + d₀) (z₀ + p - d₀) hR fun u hu ↦ by
      rcases hW_mem u hu with h1 | h2 | h3 | h4
      · exact Finset.mem_union_left _ h1.1
      · exfalso; omega
      · exfalso; obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp h3.1; omega
      · exact Finset.mem_union_right _ h4.1
    omega
  · have hc := hpair_card (-hL) (z₀ - p + d₀) (z₀ - d₀) hR fun u hu ↦ by
      rcases hW_mem u hu with h1 | h2 | h3 | h4
      · exfalso; exact hz_low h1.2
      · exact Finset.mem_union_right _ h2.1
      · exact Finset.mem_union_left _ h3.1
      · exfalso; obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp h4.1; omega
    omega

private lemma card_inter_popularAdd_centeredInterval {p : ℕ} [Fact p.Prime]
    {nA nD h r : ℕ} (hnA : nA ≤ p) (hnD : nD ≤ p) (hD_odd : Odd nD)
    (hh : h ≤ nA) (hr1 : 1 ≤ r) (hrm : r ≤ min h nD) :
    ((centeredIntervalZMod p nA) ∩
        (centeredIntervalZMod p h).popularAdd (centeredIntervalZMod p nD) r).card =
      min nA (pollardStep p h nD r) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2_int : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hrh : r ≤ h := hrm.trans (min_le_left h nD)
  have hrD : r ≤ nD := hrm.trans (min_le_right h nD)
  let A'₀ := centeredIntervalZMod p h
  let D₀ := centeredIntervalZMod p nD
  have hA'₀_card : A'₀.card = h := card_centeredIntervalZMod (hh.trans hnA)
  have hD₀_card : D₀.card = nD := card_centeredIntervalZMod hnD
  have hD₀_neg : -D₀ = D₀ := neg_centeredIntervalZMod_of_odd p hD_odd
  by_cases hwrap : p ≤ h + nD - r
  · have hstep_eq : pollardStep p h nD r = p := by
      rw [pollardStep, pollardCap, pollardCap, min_eq_left hwrap,
        min_eq_left (by omega : p ≤ h + nD - (r - 1))]
      cases r with | zero => omega | succ r' =>
        have : (r' + 1) * p = r' * p + p := by ring
        simp only [Nat.add_sub_cancel]; omega
    have hpop_univ : A'₀.popularAdd D₀ r = Finset.univ := by
      ext y; simp only [Finset.mem_popularAdd_of_pos hr1, Finset.mem_univ, iff_true,
        ← Finset.card_add_eq]
      have hcard_conv : ((A'₀ ×ˢ D₀).filter fun ad ↦ ad.1 + ad.2 = y).card =
          (A'₀ ∩ (y +ᵥ D₀)).card := by
        refine Finset.card_bij (fun ad _ ↦ ad.1) ?_ ?_ ?_
        · intro ad had; rw [Finset.mem_filter, Finset.mem_product] at had
          refine Finset.mem_inter.mpr ⟨had.1.1, Finset.mem_vadd_finset.mpr ⟨-ad.2, ?_, ?_⟩⟩
          · rw [← hD₀_neg]; exact Finset.mem_neg.mpr ⟨ad.2, had.1.2, rfl⟩
          · dsimp only [vadd_eq_add]; rw [← had.2]; abel
        · intro ad₁ had₁ ad₂ had₂ h1; rw [Finset.mem_filter] at had₁ had₂
          have hsum : ad₁.1 + ad₁.2 = ad₂.1 + ad₂.2 := had₁.2.trans had₂.2.symm
          rw [h1] at hsum; exact Prod.ext h1 (add_left_cancel hsum)
        · intro a ha
          obtain ⟨d, hdD, hda⟩ := Finset.mem_vadd_finset.mp (Finset.mem_inter.mp ha).2
          refine ⟨(a, -d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_inter.mp ha).1, ?_⟩, ?_⟩, rfl⟩
          · rw [← hD₀_neg]; exact Finset.mem_neg.mpr ⟨d, hdD, rfl⟩
          · rw [← hda]; dsimp only [vadd_eq_add]; abel
      rw [hcard_conv]
      have hunion_le := (Finset.card_le_univ (A'₀ ∪ (y +ᵥ D₀))).trans_eq (ZMod.card p)
      have hinc_exc := Finset.card_union_add_card_inter A'₀ (y +ᵥ D₀)
      rw [Finset.card_vadd_finset, hA'₀_card, hD₀_card] at hinc_exc; omega
    rw [hpop_univ, Finset.inter_univ, card_centeredIntervalZMod hnA, hstep_eq, min_eq_left hnA]
  · push Not at hwrap
    set L : ℕ := h + nD - 2 * r + 1
    have hL1 : 1 ≤ L := by omega
    have hLp : L ≤ p := by omega
    have hstep_eq : pollardStep p h nD r = L := by
      have hmono := pollardCap_mono_le (p := p) (h := h) (nD := nD) hr1 hrm
      rw [pollardCap, pollardCap, min_eq_right (by omega : h + nD - r ≤ p),
        min_eq_right (by omega : h + nD - (r - 1) ≤ p)] at hmono
      rw [pollardStep, pollardCap, pollardCap, min_eq_right (by omega : h + nD - r ≤ p),
        min_eq_right (by omega : h + nD - (r - 1) ≤ p)]
      dsimp only [L]
      zify [hmono, show 2 * r ≤ h + nD by omega, show r ≤ h + nD by omega,
        show r - 1 ≤ h + nD by omega, show 1 ≤ r by omega]; ring
    have hpop_eq : A'₀.popularAdd D₀ r = centeredIntervalZMod p L := by
      set hL : ℤ := (((h - 1) / 2 : ℕ) : ℤ)
      set hR : ℤ := ((h / 2 : ℕ) : ℤ)
      set d₀ : ℤ := (((nD - 1) / 2 : ℕ) : ℤ)
      have hhL : hL = (((h - 1) / 2 : ℕ) : ℤ) := rfl
      have hhR : hR = ((h / 2 : ℕ) : ℤ) := rfl
      have hd₀ : d₀ = (((nD - 1) / 2 : ℕ) : ℤ) := rfl
      have hhL0 : 0 ≤ hL := Nat.cast_nonneg _
      have hhR0 : 0 ≤ hR := Nat.cast_nonneg _
      have hd₀0 : 0 ≤ d₀ := Nat.cast_nonneg _
      have hhLR : hL ≤ hR := by omega
      have hnD_eq : (nD : ℤ) = 2 * d₀ + 1 := by obtain ⟨m, hm⟩ := hD_odd; omega
      have hh_eq : hL + hR + 1 = (h : ℤ) := by omega
      have hL_lo : -(((L - 1) / 2 : ℕ) : ℤ) = -hL - d₀ + (r : ℤ) - 1 := by omega
      have hL_hi : ((L / 2 : ℕ) : ℤ) = hR + d₀ - (r : ℤ) + 1 := by omega
      have hwrap_z : hL + hR + 2 * d₀ + 2 - (r : ℤ) < (p : ℤ) := by omega
      have hr_le_p : (r : ℤ) ≤ (p : ℤ) := by omega
      have hr_sum_z : 2 * (r : ℤ) ≤ hL + hR + 2 * d₀ + 2 := by omega
      clear_value L hL hR d₀
      ext y; simp only [Finset.mem_popularAdd_of_pos hr1]
      refine ⟨?_, ?_⟩
      · intro hconv; by_contra hnotL
        rw [← Finset.card_add_eq] at hconv
        obtain ⟨ad₀, had₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hconv)
        rw [Finset.mem_filter, Finset.mem_product] at had₀
        obtain ⟨u₀, hu₀_lo, hu₀_hi, hu₀_eq⟩ :=
          (mem_centeredIntervalZMod_iff (by omega : 1 ≤ h)).mp had₀.1.1
        obtain ⟨w₀, hw₀_lo, hw₀_hi, hw₀_eq⟩ :=
          (mem_centeredIntervalZMod_of_odd hD_odd).mp had₀.1.2
        rw [← hhL] at hu₀_lo; rw [← hhR] at hu₀_hi; rw [← hd₀] at hw₀_lo hw₀_hi
        set z₀ : ℤ := u₀ + w₀
        have hz₀_bounds : -hL - d₀ ≤ z₀ ∧ z₀ ≤ hR + d₀ := by omega
        have hy_eq_z₀ : ((z₀ : ℤ) : ZMod p) = y := by
          simp only [z₀, Int.cast_add, hu₀_eq, hw₀_eq, had₀.2]
        let W : Finset ℤ := (centeredIntervalZ h).filter fun u ↦
          ∃ w ∈ centeredIntervalZ nD, ((u + w : ℤ) : ZMod p) = ((z₀ : ℤ) : ZMod p)
        let F := (A'₀ ×ˢ D₀).filter fun ad ↦ ad.1 + ad.2 = ((z₀ : ℤ) : ZMod p)
        have hconv_le_W : F.card ≤ W.card := by
          let pick : ZMod p × ZMod p → ℤ := fun ad ↦
            if had : ad.1 ∈ A'₀ then
              Classical.choose ((mem_centeredIntervalZMod_iff (by omega : 1 ≤ h)).mp had)
            else 0
          refine Finset.card_le_card_of_injOn pick
            (fun ad had ↦ ?_) (fun ad₁ had₁ ad₂ had₂ heq ↦ ?_)
          · have had' := Finset.mem_filter.mp had
            have had1 := (Finset.mem_product.mp had'.1).1
            have hspec := Classical.choose_spec
              ((mem_centeredIntervalZMod_iff (by omega : 1 ≤ h)).mp had1)
            obtain ⟨w, hw1, hw2, hweq⟩ :=
              (mem_centeredIntervalZMod_of_odd hD_odd).mp (Finset.mem_product.mp had'.1).2
            simp only [pick, had1, ↓reduceDIte]
            refine Finset.mem_filter.mpr
              ⟨(mem_centeredIntervalZ_iff (by omega : 1 ≤ h) _).mpr ⟨hspec.1, hspec.2.1⟩,
                ⟨w, (mem_centeredIntervalZ_of_odd hD_odd _).mpr ⟨hw1, hw2⟩, ?_⟩⟩
            push_cast; rw [hspec.2.2, hweq, had'.2]
          · have had₁' := Finset.mem_filter.mp had₁
            have had₂' := Finset.mem_filter.mp had₂
            have h1 := (Finset.mem_product.mp had₁'.1).1
            have h2 := (Finset.mem_product.mp had₂'.1).1
            simp only [pick, h1, h2, ↓reduceDIte] at heq
            have hs1 := (Classical.choose_spec
              ((mem_centeredIntervalZMod_iff (by omega : 1 ≤ h)).mp h1)).2.2
            have hs2 := (Classical.choose_spec
              ((mem_centeredIntervalZMod_iff (by omega : 1 ≤ h)).mp h2)).2.2
            have ha12 : ad₁.1 = ad₂.1 := by rw [← hs1, heq, hs2]
            have hsum := had₁'.2.trans had₂'.2.symm; rw [ha12] at hsum
            exact Prod.ext ha12 (add_left_cancel hsum)
        have hnot_int : ∀ z : ℤ, ((z : ℤ) : ZMod p) = ((z₀ : ℤ) : ZMod p) →
            z < -hL - d₀ + (r : ℤ) - 1 ∨ hR + d₀ - (r : ℤ) + 1 < z := fun z hz_mod ↦ by
          by_contra hmid; push Not at hmid; apply hnotL
          rw [← hy_eq_z₀, ← hz_mod]
          exact (mem_centeredIntervalZMod_iff hL1).mpr ⟨z, by omega, by omega, rfl⟩
        have hz₀_out := hnot_int z₀ rfl
        have hW_mem : ∀ u ∈ W,
            (u ∈ Finset.Icc (-hL) (z₀ + d₀) ∧ z₀ ≤ -hL - d₀ + (r : ℤ) - 2) ∨
            (u ∈ Finset.Icc (z₀ - d₀) hR ∧ hR + d₀ - (r : ℤ) + 2 ≤ z₀) ∨
            (u ∈ Finset.Icc (-hL) (z₀ - (p : ℤ) + d₀) ∧
              z₀ - (p : ℤ) ≤ -hL - d₀ + (r : ℤ) - 2) ∨
            (u ∈ Finset.Icc (z₀ + (p : ℤ) - d₀) hR ∧
              hR + d₀ - (r : ℤ) + 2 ≤ z₀ + (p : ℤ)) := fun u hu ↦ by
          rcases Finset.mem_filter.mp hu with ⟨hu_int, w, hw, hmod⟩
          rw [mem_centeredIntervalZ_iff (by omega : 1 ≤ h)] at hu_int
          rw [mem_centeredIntervalZ_of_odd hD_odd] at hw
          rcases hu_int with ⟨hu1, hu2⟩; rw [← hhL] at hu1; rw [← hhR] at hu2
          rcases hw with ⟨hw1, hw2⟩; rw [← hd₀] at hw1 hw2
          obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (u + w) z₀ p).mp hmod
          have hq_cases : q = -1 ∨ q = 0 ∨ q = 1 := by
            rcases le_or_gt q (-2) with hq1 | hq1
            · have hmul := mul_le_mul_of_nonneg_left hq1 (by omega : (0 : ℤ) ≤ p)
              linarith only [hq, hu1, hu2, hw1, hw2, hz₀_bounds.1, hz₀_bounds.2,
                hwrap_z, hr_sum_z, hmul]
            rcases le_or_gt 2 q with hq2 | hq2
            · have hmul := mul_le_mul_of_nonneg_left hq2 (by omega : (0 : ℤ) ≤ p)
              linarith only [hq, hu1, hu2, hw1, hw2, hz₀_bounds.1, hz₀_bounds.2,
                hwrap_z, hr_sum_z, hmul]
            omega
          rcases hq_cases with rfl | rfl | rfl
          · have hzw : u + w = z₀ + (p : ℤ) := by linarith only [hq]
            rcases hnot_int (z₀ + (p : ℤ)) (zmod_intCast_add_self p z₀) with hlow | hhigh
            · exfalso; omega
            · exact Or.inr (Or.inr (Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, hu2⟩, by omega⟩))
          · have hzw : u + w = z₀ := by linarith only [hq]
            rcases hz₀_out with hlow | hhigh
            · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨hu1, by omega⟩, by omega⟩
            · exact Or.inr (Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, hu2⟩, by omega⟩)
          · have hzw : u + w = z₀ - (p : ℤ) := by linarith only [hq]
            rcases hnot_int (z₀ - (p : ℤ)) (zmod_intCast_sub_self p z₀) with hlow | hhigh
            · exact Or.inr (Or.inr (Or.inl ⟨Finset.mem_Icc.mpr ⟨hu1, by omega⟩, by omega⟩))
            · exfalso; omega
        have hW_lt := card_lt_of_shifted_Icc_cases hr_sum_z hwrap_z
          hz₀_bounds.1 hz₀_bounds.2 hz₀_out hW_mem
        have hconv' : r ≤ F.card := by dsimp only [F]; rwa [hy_eq_z₀]
        omega
      · intro hyL
        obtain ⟨z, hzL1, hzL2, rfl⟩ := (mem_centeredIntervalZMod_iff hL1).mp hyL
        rw [hL_lo] at hzL1; rw [hL_hi] at hzL2; clear hL_lo hL_hi
        rw [← Finset.card_add_eq]
        set u₀ : ℤ := max (-hL) (z - d₀)
        have hu₀_ge1 : -hL ≤ u₀ := le_max_left _ _
        have hu₀_ge2 : z - d₀ ≤ u₀ := le_max_right _ _
        have hu₀_le : u₀ ≤ hR - (r : ℤ) + 1 := max_le (by omega) (by omega)
        have hu₀_le2 : u₀ ≤ z + d₀ - (r : ℤ) + 1 := max_le (by omega) (by omega)
        clear_value u₀
        let f : ℤ → ZMod p × ZMod p := fun j ↦
          (((u₀ + j : ℤ) : ZMod p), ((z - (u₀ + j) : ℤ) : ZMod p))
        have hinj : Set.InjOn f (Finset.Icc (0 : ℤ) ((r : ℤ) - 1)) := by
          intro j₁ hj₁ j₂ hj₂ h12
          rw [Finset.coe_Icc, Set.mem_Icc] at hj₁ hj₂
          have hsub := zmod_intCast_eq_imp_eq (by omega) (by omega) (congr_arg Prod.fst h12)
          omega
        have hmaps : Set.MapsTo f (Finset.Icc (0 : ℤ) ((r : ℤ) - 1))
            ((A'₀ ×ˢ D₀).filter fun ad ↦ ad.1 + ad.2 = ((z : ℤ) : ZMod p)) := by
          intro j hj; rw [Finset.coe_Icc, Set.mem_Icc] at hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, f]
          exact ⟨⟨(mem_centeredIntervalZMod_iff (by omega : 1 ≤ h)).mpr
            ⟨u₀ + j, by omega, by omega, rfl⟩,
            (mem_centeredIntervalZMod_of_odd hD_odd).mpr
            ⟨z - (u₀ + j), by omega, by omega, rfl⟩⟩, by push_cast; ring⟩
        have hcard_Icc : (Finset.Icc (0 : ℤ) ((r : ℤ) - 1)).card = r := by rw [Int.card_Icc]; omega
        calc r = (Finset.Icc (0 : ℤ) ((r : ℤ) - 1)).card := hcard_Icc.symm
          _ ≤ ((A'₀ ×ˢ D₀).filter fun ad ↦ ad.1 + ad.2 = ((z : ℤ) : ZMod p)).card :=
              Finset.card_le_card_of_injOn f hmaps hinj
    rw [hpop_eq, inter_centeredIntervalZMod_card hnA, hstep_eq]

private lemma sum_inter_card_le_centeredInterval {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {A D : Finset (ZMod p)} (hD0 : (0 : ZMod p) ∈ D) (hDneg : -D = D)
    {A' : Finset (ZMod p)} (hA' : A' ⊆ A) :
    ∑ a ∈ A', (A ∩ (a +ᵥ D)).card ≤
      ∑ a ∈ centeredIntervalZMod p A'.card,
        (centeredIntervalZMod p A.card ∩ (a +ᵥ centeredIntervalZMod p D.card)).card := by
  have hnA : A.card ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hnD : D.card ≤ p := (Finset.card_le_univ D).trans_eq (ZMod.card p)
  have hD_odd : Odd D.card := odd_card_of_zero_mem_neg_eq (by omega) hD0 hDneg
  have hh : A'.card ≤ A.card := Finset.card_le_card hA'
  rw [sum_inter_vadd_eq_sum_popularAdd A' A D,
    sum_inter_vadd_eq_sum_popularAdd (centeredIntervalZMod p A'.card)
      (centeredIntervalZMod p A.card) (centeredIntervalZMod p D.card),
    card_centeredIntervalZMod (hh.trans hnA), card_centeredIntervalZMod hnD]
  calc ∑ r ∈ Finset.Icc 1 (min A'.card D.card), (A ∩ A'.popularAdd D r).card
      ≤ ∑ r ∈ Finset.Icc 1 (min A'.card D.card), min A.card (A'.popularAdd D r).card :=
          Finset.sum_le_sum fun _ _ ↦ le_min
            (Finset.card_le_card Finset.inter_subset_left)
            (Finset.card_le_card Finset.inter_subset_right)
    _ ≤ ∑ r ∈ Finset.Icc 1 (min A'.card D.card), min A.card (pollardStep p A'.card D.card r) :=
          sum_min_card_popularAdd_le_pollard A.card
    _ = ∑ r ∈ Finset.Icc 1 (min A'.card D.card),
          ((centeredIntervalZMod p A.card) ∩
            (centeredIntervalZMod p A'.card).popularAdd
              (centeredIntervalZMod p D.card) r).card :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hr' := Finset.mem_Icc.mp hr
            exact (card_inter_popularAdd_centeredInterval hnA hnD hD_odd hh hr'.1 hr'.2).symm

/-- Lev (2001) Theorem 1 (`\cite[Theorem~1]{b:l}`): for prime $p \ge 5$ and nonempty subsets
$A, D \subseteq \mathbb{Z}/p\mathbb{Z}$ with $0 \in D = (-D)$, the sequence
$\{|A \cap (a + D)| : a \in A\}$ is weakly submajorized by
$\{|\overline{A} \cap (a + \overline{D})| : a \in \overline{A}\}$. -/
theorem weaklySubmajorizedBy_inter_card_centeredInterval {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A D : Finset (ZMod p)} (hD0 : (0 : ZMod p) ∈ D) (hDneg : -D = D)
    (e : A ≃ Fin A.card) (e₀ : centeredIntervalZMod p A.card ≃ Fin A.card) :
    TauCeti.WeaklySubmajorizedBy
      (fun i : Fin A.card ↦ ((A ∩ ((e.symm i).1 +ᵥ D)).card : ℝ))
      (fun i : Fin A.card ↦
        ((centeredIntervalZMod p A.card ∩
          ((e₀.symm i).1 +ᵥ centeredIntervalZMod p D.card)).card : ℝ)) := by
  let x : Fin A.card → ℝ := fun i ↦ ((A ∩ ((e.symm i).1 +ᵥ D)).card : ℝ)
  let y : Fin A.card → ℝ := fun i ↦
    ((centeredIntervalZMod p A.card ∩
      ((e₀.symm i).1 +ᵥ centeredIntervalZMod p D.card)).card : ℝ)
  rw [TauCeti.weaklySubmajorizedBy_def]; intro k
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k (TauCeti.decSort y)]
  set h := min k A.card
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  let S : Finset (Fin A.card) := (Finset.univ.filter fun i : Fin A.card ↦ i.val < h).image σ
  have hScard : S.card = h := by
    rw [Finset.card_image_of_injective _ σ.injective]
    exact (Finset.card_bij (fun (i : Fin A.card) _ ↦ i.val)
      (fun (i : Fin A.card) hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ eq ↦ Fin.ext eq)
      (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans
      (Finset.card_range h)
  have hsumS : TauCeti.prefixSum h (TauCeti.decSort x) = ∑ i ∈ S, x i := by
    rw [TauCeti.prefixSum_def, Finset.sum_image (fun _ _ _ _ eq ↦ σ.injective eq), hσ]; rfl
  rw [hsumS]
  let A' : Finset (ZMod p) := S.map
    ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective⟩
  have hA'sub : A' ⊆ A := fun _ ha ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha; exact (e.symm i).2
  have hA'card : A'.card = h := by rw [Finset.card_map, hScard]
  have hsum_x : (∑ i ∈ S, x i) = ((∑ a ∈ A', (A ∩ (a +ᵥ D)).card : ℕ) : ℝ) := by
    rw [Finset.sum_map, Nat.cast_sum]; rfl
  let A'₀ : Finset (ZMod p) := centeredIntervalZMod p h
  have hA'₀_sub : A'₀ ⊆ centeredIntervalZMod p A.card :=
    centeredIntervalZMod_subset_of_le (min_le_right k A.card)
  let emb₀ : A'₀ ↪ Fin A.card :=
    ⟨fun a ↦ e₀ ⟨a.1, hA'₀_sub a.2⟩, fun _ _ ha ↦ Subtype.ext (Subtype.mk.inj (e₀.injective ha))⟩
  let S₀ : Finset (Fin A.card) := A'₀.attach.map emb₀
  have hS₀_card : S₀.card = h := by
    rw [Finset.card_map, Finset.card_attach,
      card_centeredIntervalZMod ((min_le_right k A.card).trans
        ((Finset.card_le_univ A).trans_eq (ZMod.card p)))]
  have hsum_y : ((∑ a ∈ A'₀,
      (centeredIntervalZMod p A.card ∩ (a +ᵥ centeredIntervalZMod p D.card)).card : ℕ) : ℝ) =
        ∑ i ∈ S₀, y i := by
    rw [Nat.cast_sum, ← Finset.sum_attach A'₀, Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change ((centeredIntervalZMod p A.card ∩ (a.1 +ᵥ centeredIntervalZMod p D.card)).card : ℝ) =
      ((centeredIntervalZMod p A.card ∩
        ((e₀.symm (e₀ ⟨a.1, hA'₀_sub a.2⟩)).1 +ᵥ centeredIntervalZMod p D.card)).card : ℝ)
    rw [e₀.symm_apply_apply]
  calc ∑ i ∈ S, x i
      = ((∑ a ∈ A', (A ∩ (a +ᵥ D)).card : ℕ) : ℝ) := hsum_x
    _ ≤ ((∑ a ∈ A'₀,
          (centeredIntervalZMod p A.card ∩
            (a +ᵥ centeredIntervalZMod p D.card)).card : ℕ) : ℝ) := by
        exact_mod_cast (hA'card ▸ sum_inter_card_le_centeredInterval hp hD0 hDneg hA'sub)
    _ = ∑ i ∈ S₀, y i := hsum_y
    _ ≤ TauCeti.prefixSum h (TauCeti.decSort y) :=
        hS₀_card ▸ TauCeti.sum_le_prefixSum_decSort y S₀

end LevTheorem1

section Proposition1

private noncomputable def affineEnvelope (p : ℕ) (g : ℕ → ℝ) (x : ℝ) : ℝ :=
  if hp : 0 < p then
    (Finset.range p).sup' (Finset.nonempty_range_iff.mpr hp.ne')
      fun i ↦ g i + (g (i + 1) - g i) * (x - (i : ℝ))
  else g 0

private lemma affineEnvelope_convexOn (p : ℕ) (g : ℕ → ℝ) :
    ConvexOn ℝ Set.univ (affineEnvelope p g) := by
  by_cases hp : 0 < p
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [affineEnvelope, hp, ↓reduceDIte, smul_eq_mul]
    rw [Finset.sup'_le_iff]; intro i hi
    have hlin : g i + (g (i + 1) - g i) * (a * x + b * y - (i : ℝ)) =
        a * (g i + (g (i + 1) - g i) * (x - (i : ℝ))) +
          b * (g i + (g (i + 1) - g i) * (y - (i : ℝ))) := by
      calc g i + (g (i + 1) - g i) * (a * x + b * y - (i : ℝ))
          = (a + b) * g i + (g (i + 1) - g i) * (a * x + b * y - (a + b) * (i : ℝ)) := by
            rw [hab, one_mul, one_mul]
        _ = a * (g i + (g (i + 1) - g i) * (x - (i : ℝ))) +
              b * (g i + (g (i + 1) - g i) * (y - (i : ℝ))) := by ring
    rw [hlin]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun j ↦ g j + (g (j + 1) - g j) * (x - j)) hi) ha)
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun j ↦ g j + (g (j + 1) - g j) * (y - j)) hi) hb)
  · have hfn : affineEnvelope p g = fun _ ↦ g 0 :=
      funext fun x ↦ by simp only [affineEnvelope, hp, ↓reduceDIte]
    rw [hfn]; exact convexOn_const (g 0) convex_univ

private lemma affineEnvelope_monotone {p : ℕ} {g : ℕ → ℝ} (hg : ∀ i < p, g i ≤ g (i + 1)) :
    Monotone (affineEnvelope p g) := by
  intro x y hxy
  by_cases hp : 0 < p
  · simp only [affineEnvelope, hp, ↓reduceDIte]
    rw [Finset.sup'_le_iff]; intro i hi
    have hslope := sub_nonneg.mpr (hg i (Finset.mem_range.mp hi))
    have hle : g i + (g (i + 1) - g i) * (x - (i : ℝ)) ≤
        g i + (g (i + 1) - g i) * (y - (i : ℝ)) := by
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hxy (i : ℝ)) hslope]
    exact hle.trans (Finset.le_sup' (f := fun j ↦ g j + (g (j + 1) - g j) * (y - j)) hi)
  · simp only [affineEnvelope, hp, ↓reduceDIte]; exact le_rfl

private lemma affineEnvelope_natCast (p : ℕ) (hp : 0 < p) {g : ℕ → ℝ}
    (hconv : ∀ i, i + 1 < p → g (i + 1) - g i ≤ g (i + 2) - g (i + 1))
    {n : ℕ} (hnp : n ≤ p) : affineEnvelope p g (n : ℝ) = g n := by
  have hslopes : ∀ {i j : ℕ}, i ≤ j → j < p → g (i + 1) - g i ≤ g (j + 1) - g j := by
    intro i j hij hjp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih => exact (ih (by omega) (by omega)).trans (hconv (i + d) (by omega))
  simp only [affineEnvelope, hp, ↓reduceDIte]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro i hi
    have hip : i < p := Finset.mem_range.mp hi
    rcases le_total i n with hin | hni
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hin
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := hslopes (show i ≤ i + d by omega) (by omega : i + d < p)
        have hcast : ((i + (d + 1) : ℕ) : ℝ) - (i : ℝ) =
            (((i + d : ℕ) : ℝ) - (i : ℝ)) + 1 := by push_cast; ring
        have hmul : (g (i + 1) - g i) * ((((i + d : ℕ) : ℝ) - (i : ℝ)) + 1) =
            (g (i + 1) - g i) * (((i + d : ℕ) : ℝ) - (i : ℝ)) + (g (i + 1) - g i) := by ring
        have ih' := ih (by omega) (by omega)
        change g i + (g (i + 1) - g i) * (((i + (d + 1) : ℕ) : ℝ) - (i : ℝ)) ≤ g (i + d + 1)
        rw [hcast, hmul]; linarith
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hni
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := hslopes (show n + d ≤ n + (d + 1) by omega) hip
        have hcast : ((n : ℕ) : ℝ) - ((n + (d + 1) : ℕ) : ℝ) =
            (((n : ℕ) : ℝ) - ((n + d : ℕ) : ℝ)) - 1 := by push_cast; ring
        have hmul :
            (g (n + (d + 1) + 1) - g (n + (d + 1))) * ((((n : ℕ) : ℝ) - ((n + d : ℕ) : ℝ)) - 1) =
              (g (n + (d + 1) + 1) - g (n + (d + 1))) * (((n : ℕ) : ℝ) - ((n + d : ℕ) : ℝ)) -
                (g (n + (d + 1) + 1) - g (n + (d + 1))) := by ring
        have ih' := ih (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
        have hgd : g (n + (d + 1)) = g (n + d + 1) := rfl
        have hgd2 : g (n + (d + 1) + 1) = g (n + d + 1 + 1) := rfl
        rw [hgd, hgd2] at hstep
        have hnonpos : ((n : ℝ) - ((n + d : ℕ) : ℝ)) ≤ 0 := by push_cast; linarith
        have hprod :
            (g (n + d + 1 + 1) - g (n + d + 1)) * ((n : ℝ) - ((n + d : ℕ) : ℝ)) ≤
              (g (n + d + 1) - g (n + d)) * ((n : ℝ) - ((n + d : ℕ) : ℝ)) :=
          mul_le_mul_of_nonpos_right hstep hnonpos
        rw [hcast, hmul, hgd, hgd2]; linarith
  · rcases lt_or_eq_of_le hnp with hlt | rfl
    · exact (show g n + (g (n + 1) - g n) * ((n : ℝ) - (n : ℝ)) = g n by ring) ▸
        Finset.le_sup' (f := fun j ↦ g j + (g (j + 1) - g j) * ((n : ℝ) - j))
          (Finset.mem_range.mpr hlt)
    · have hcast : ((n : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; ring
      have hval :
          g (n - 1) + (g (n - 1 + 1) - g (n - 1)) * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = g n := by
        rw [hcast, Nat.sub_add_cancel (by omega : 1 ≤ n)]; ring
      exact hval ▸ Finset.le_sup' (f := fun j ↦ g j + (g (j + 1) - g j) * ((n : ℝ) - j))
        (Finset.mem_range.mpr (by omega))

private lemma restrictedTupleCount_centeredInterval_eq_initInterval {p : ℕ} (k : ℕ)
    (D : Finset (ZMod p)) {n : ℕ} (hn : 1 ≤ n) :
    restrictedTupleCount k D (centeredIntervalZMod p n) =
      restrictedTupleCount k D (initIntervalZMod p n) := by
  rw [← vadd_centeredIntervalZMod_eq_initIntervalZMod p hn, restrictedTupleCount_vadd]

private lemma exists_vadd_centeredIntervalZMod_eq_inter {p : ℕ} [Fact p.Prime]
    {nA nD : ℕ} (hnA1 : 1 ≤ nA) (hD_odd : Odd nD) (hsum : 2 * nA + nD ≤ 2 * p + 1)
    {a : ZMod p} (ha : a ∈ centeredIntervalZMod p nA) :
    ∃ g : ZMod p,
      g +ᵥ centeredIntervalZMod p
        (centeredIntervalZMod p nA ∩ (a +ᵥ centeredIntervalZMod p nD)).card =
          centeredIntervalZMod p nA ∩ (a +ᵥ centeredIntervalZMod p nD) := by
  obtain ⟨x, hx1, hx2, rfl⟩ := (mem_centeredIntervalZMod_iff hnA1).mp ha
  obtain ⟨aL, haL⟩ : ∃ aL : ℤ, aL = ((nA - 1) / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨aR, haR⟩ : ∃ aR : ℤ, aR = (nA / 2 : ℕ) := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℤ, d₀ = ((nD - 1) / 2 : ℕ) := ⟨_, rfl⟩
  have hnD_eq : (nD : ℤ) = 2 * d₀ + 1 := by obtain ⟨m, hm⟩ := hD_odd; omega
  have ha_eq : aL + aR + 1 = (nA : ℤ) := by omega
  have hno_wrap : aL + aR + d₀ < (p : ℤ) := by omega
  set L : ℤ := max (-aL) (x - d₀)
  set R : ℤ := min aR (x + d₀)
  have hL1 : -aL ≤ L := le_max_left _ _; have hL2 : x - d₀ ≤ L := le_max_right _ _
  have hR1 : R ≤ aR := min_le_left _ _; have hR2 : R ≤ x + d₀ := min_le_right _ _
  have hxL : L ≤ x := max_le (by omega) (by omega); have hxR : x ≤ R := le_min (by omega) (by omega)
  set c : ℕ := (R - L + 1).toNat
  have hc_pos : 1 ≤ c := by omega
  have hc_eq : (c : ℤ) = R - L + 1 := by omega
  have hc_le_p : c ≤ p := by omega
  have hinter_eq :
      centeredIntervalZMod p nA ∩ (((x : ℤ) : ZMod p) +ᵥ centeredIntervalZMod p nD) =
        (Finset.Icc L R).image Int.cast := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add, Finset.mem_image,
      Finset.mem_Icc, mem_centeredIntervalZMod_iff hnA1, mem_centeredIntervalZMod_of_odd hD_odd]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, hu1, hu2, rfl⟩, _, ⟨w, hw1, hw2, rfl⟩, hyw⟩
      have := zmod_intCast_eq_imp_eq (by omega) (by omega)
        (show ((x + w : ℤ) : ZMod p) = (u : ZMod p) by push_cast; exact hyw)
      exact ⟨u, ⟨max_le (by omega) (by omega), le_min (by omega) (by omega)⟩, rfl⟩
    · rintro ⟨z, ⟨hzL, hzR⟩, rfl⟩
      exact ⟨⟨z, by omega, by omega, rfl⟩,
        ((z - x : ℤ) : ZMod p), ⟨z - x, by omega, by omega, rfl⟩, by push_cast; ring⟩
  have hcard_inter :
      (centeredIntervalZMod p nA ∩ (((x : ℤ) : ZMod p) +ᵥ centeredIntervalZMod p nD)).card = c := by
    rw [hinter_eq, Finset.card_image_of_injOn, Int.card_Icc]
    · omega
    · intro z₁ hz₁ z₂ hz₂ h12
      rw [Finset.coe_Icc, Set.mem_Icc] at hz₁ hz₂
      exact zmod_intCast_eq_imp_eq (by omega) (by omega) h12
  rw [hcard_inter, hinter_eq]
  let δ : ℤ := L + (((c - 1) / 2 : ℕ) : ℤ)
  refine ⟨((δ : ℤ) : ZMod p), ?_⟩
  ext y
  simp only [Finset.mem_vadd_finset, Finset.mem_image, Finset.mem_Icc, vadd_eq_add,
    mem_centeredIntervalZMod_iff hc_pos]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, hz1, hz2, rfl⟩, rfl⟩
    exact ⟨δ + z, ⟨by omega, by omega⟩, by push_cast; rfl⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨((z - δ : ℤ) : ZMod p), ⟨z - δ, by omega, by omega, rfl⟩, by push_cast; ring⟩

/-- Unconditional $k = 2$ case of Proposition 1 (`\label{p:intopt}`): for any prime $p \ge 5$ and
subsets $A, D \subseteq \mathbb{Z}/p\mathbb{Z}$ with $0 \in D = (-D)$, we have
$T^{(2)}_D(A) \le T^{(2)}_{\overline{D}}(\overline{A})$. -/
theorem restrictedTupleCount_two_le_centeredInterval {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A D : Finset (ZMod p)} (hD0 : (0 : ZMod p) ∈ D) (hDneg : -D = D) :
    restrictedTupleCount 2 D A ≤
      restrictedTupleCount 2 (centeredIntervalZMod p D.card) (centeredIntervalZMod p A.card) := by
  have hD : D.Nonempty := ⟨0, hD0⟩
  have hD_odd : Odd D.card := odd_card_of_zero_mem_neg_eq (by omega) hD0 hDneg
  let A₀ := centeredIntervalZMod p A.card
  let D₀ := centeredIntervalZMod p D.card
  have hD₀_0 : (0 : ZMod p) ∈ D₀ := zero_mem_centeredIntervalZMod p hD.card_pos
  have hD₀_neg : -D₀ = D₀ := neg_centeredIntervalZMod_of_odd p hD_odd
  calc restrictedTupleCount 2 D A
      = ∑ a ∈ A, restrictedTupleCount 1 D (A ∩ (a +ᵥ D)) :=
        restrictedTupleCount_succ_eq_sum_inter hD0 hDneg A
    _ = ∑ a ∈ A, (A ∩ (a +ᵥ D)).card :=
        Finset.sum_congr rfl fun a _ ↦ restrictedTupleCount_one hD0 _
    _ ≤ ∑ a ∈ A₀, (A₀ ∩ (a +ᵥ D₀)).card :=
        sum_inter_card_le_centeredInterval hp hD0 hDneg Finset.Subset.rfl
    _ = ∑ a ∈ A₀, restrictedTupleCount 1 D₀ (A₀ ∩ (a +ᵥ D₀)) :=
        Finset.sum_congr rfl fun a _ ↦ (restrictedTupleCount_one hD₀_0 _).symm
    _ = restrictedTupleCount 2 D₀ A₀ :=
        (restrictedTupleCount_succ_eq_sum_inter hD₀_0 hD₀_neg A₀).symm

/-- Proposition 1 (`\label{p:intopt}`): for any prime $p \ge 5$, integer $k \ge 1$, and nonempty
subsets $A, D \subseteq \mathbb{Z}/p\mathbb{Z}$ with $0 \in D = (-D)$ and either $k \le 2$ or
$2|A| + |D| \le 2p + 1$, we have $T^{(k)}_D(A) \le T^{(k)}_{\overline{D}}(\overline{A})$. -/
theorem restrictedTupleCount_le_centeredInterval {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {k : ℕ} (hk : 1 ≤ k) {A D : Finset (ZMod p)} (hA : A.Nonempty) (hD : D.Nonempty)
    (hD0 : (0 : ZMod p) ∈ D) (hDneg : -D = D)
    (hsum : k ≤ 2 ∨ 2 * A.card + D.card ≤ 2 * p + 1) :
    restrictedTupleCount k D A ≤
      restrictedTupleCount k (centeredIntervalZMod p D.card) (centeredIntervalZMod p A.card) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hnD : D.card ≤ p := (Finset.card_le_univ D).trans_eq (ZMod.card p)
  have hD_odd : Odd D.card := odd_card_of_zero_mem_neg_eq (by omega) hD0 hDneg
  let D₀ := centeredIntervalZMod p D.card
  have hD₀_0 : (0 : ZMod p) ∈ D₀ := zero_mem_centeredIntervalZMod p hD.card_pos
  have hD₀_neg : -D₀ = D₀ := neg_centeredIntervalZMod_of_odd p hD_odd
  rcases hsum with hk2 | hsum
  · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [restrictedTupleCount_one hD0 A, restrictedTupleCount_one hD₀_0,
        card_centeredIntervalZMod ((Finset.card_le_univ A).trans_eq (ZMod.card p))]
    · exact restrictedTupleCount_two_le_centeredInterval hp hD0 hDneg
  revert A hA
  induction k, hk using Nat.le_induction with
  | base =>
    intro A hA _
    rw [restrictedTupleCount_one hD0 A, restrictedTupleCount_one hD₀_0,
      card_centeredIntervalZMod ((Finset.card_le_univ A).trans_eq (ZMod.card p))]
  | succ k hk ih =>
    intro A hA hsum
    have hnA : A.card ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
    let g : ℕ → ℝ := fun n ↦ (restrictedTupleCount k D₀ (centeredIntervalZMod p n) : ℝ)
    have hg_mono : ∀ i < p, g i ≤ g (i + 1) := fun i _ ↦ by
      dsimp only [g]
      exact_mod_cast restrictedTupleCount_mono_right k D₀
        (centeredIntervalZMod_subset_of_le (Nat.le_succ i))
    have hg_conv : ∀ i, i + 1 < p → g (i + 1) - g i ≤ g (i + 2) - g (i + 1) := by
      intro i hip
      have hnat : restrictedTupleCount k D₀ (centeredIntervalZMod p (i + 1)) +
            restrictedTupleCount k D₀ (centeredIntervalZMod p (i + 1)) ≤
          restrictedTupleCount k D₀ (centeredIntervalZMod p i) +
            restrictedTupleCount k D₀ (centeredIntervalZMod p (i + 2)) := by
        rcases eq_or_ne i 0 with rfl | hi0
        · have h0_eq : restrictedTupleCount k D₀ (centeredIntervalZMod p 0) = 0 := by
            rw [restrictedTupleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a ha
            have h0 := Fintype.mem_piFinset.mp ha ⟨0, by omega⟩
            rw [Finset.card_eq_zero.mp (card_centeredIntervalZMod (Nat.zero_le p))] at h0
            exact absurd h0 (Finset.notMem_empty _)
          have h1_le : restrictedTupleCount k D₀ (centeredIntervalZMod p 1) ≤ 1 := by
            rw [restrictedTupleCount_def]
            exact (Finset.card_filter_le _ _).trans_eq (by
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                card_centeredIntervalZMod (by omega : 1 ≤ p), one_pow])
          have h2_ge : 2 ≤ restrictedTupleCount k D₀ (centeredIntervalZMod p 2) := by
            rw [restrictedTupleCount_def]
            let z₀ : ZMod p := ((0 : ℤ) : ZMod p)
            let z₁ : ZMod p := ((1 : ℤ) : ZMod p)
            have hz₀ : z₀ ∈ centeredIntervalZMod p 2 :=
              (mem_centeredIntervalZMod_iff (by omega)).mpr ⟨0, by omega, by omega, rfl⟩
            have hz₁ : z₁ ∈ centeredIntervalZMod p 2 :=
              (mem_centeredIntervalZMod_iff (by omega)).mpr ⟨1, by omega, by omega, rfl⟩
            have hne : (fun _ : Fin k ↦ z₀) ≠ (fun _ : Fin k ↦ z₁) := fun h ↦ by
              have := zmod_intCast_eq_imp_eq (by omega) (by omega) (congr_fun h ⟨0, by omega⟩)
              omega
            have hsub :
                ({(fun _ : Fin k ↦ z₀), (fun _ : Fin k ↦ z₁)} : Finset (Fin k → ZMod p)) ⊆
                  (Fintype.piFinset (fun _ : Fin k ↦ centeredIntervalZMod p 2)).filter
                    fun a ↦ ∀ j₁ j₂ : Fin k, a j₁ - a j₂ ∈ D₀ := by
              intro a ha; rw [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ hz₀,
                  fun _ _ ↦ by simpa using hD₀_0⟩
              · exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦ hz₁,
                  fun _ _ ↦ by simpa using hD₀_0⟩
            have hpair := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hpair
          change restrictedTupleCount k D₀ (centeredIntervalZMod p 1) +
            restrictedTupleCount k D₀ (centeredIntervalZMod p 1) ≤
            restrictedTupleCount k D₀ (centeredIntervalZMod p 0) +
              restrictedTupleCount k D₀ (centeredIntervalZMod p 2)
          rw [h0_eq]; omega
        · have hk_decomp : (k - 1) + 1 = k := Nat.sub_add_cancel hk
          rw [restrictedTupleCount_centeredInterval_eq_initInterval k D₀ (by omega : 1 ≤ i + 1),
            restrictedTupleCount_centeredInterval_eq_initInterval k D₀ (by omega : 1 ≤ i),
            restrictedTupleCount_centeredInterval_eq_initInterval k D₀ (by omega : 1 ≤ i + 2),
            ← hk_decomp,
            restrictedTupleCount_succ_eq_sum_higherRepCount hD₀_0 hD₀_neg,
            restrictedTupleCount_succ_eq_sum_higherRepCount hD₀_0 hD₀_neg,
            restrictedTupleCount_succ_eq_sum_higherRepCount hD₀_0 hD₀_neg,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun d _ ↦ ?_
          by_cases hlast : i + 2 = p
          · rw [hlast, show i + 1 = p - 1 by omega, show i = p - 2 by omega]
            exact convex_higherRepCount_initInterval_pred_prime (by omega) ((k - 1) + 1) d
          · simpa using convex_higherRepCount_initInterval ((k - 1) + 1) d
              (n := i + 1) (by omega) (by omega)
      have hreal : g (i + 1) + g (i + 1) ≤ g i + g (i + 2) := by dsimp only [g]; exact_mod_cast hnat
      linarith
    let t : ℝ → ℝ := affineEnvelope p g
    let A₀ := centeredIntervalZMod p A.card
    have hA₀_card : A₀.card = A.card := card_centeredIntervalZMod hnA
    let e : A ≃ Fin A.card := A.equivFin
    let e₀ : A₀ ≃ Fin A.card := A₀.equivFin.trans (finCongr hA₀_card)
    have hsum_t : (∑ i : Fin A.card, t ((A ∩ ((e.symm i).1 +ᵥ D)).card : ℝ)) ≤
        ∑ i : Fin A.card, t ((A₀ ∩ ((e₀.symm i).1 +ᵥ D₀)).card : ℝ) :=
      ((weaklySubmajorizedBy_inter_card_centeredInterval hp hD0 hDneg e e₀).comp_convexOn_mono
        (affineEnvelope_convexOn p g) ((affineEnvelope_monotone hg_mono).monotoneOn Set.univ)
        (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)).sum_le
    have htx : (∑ i : Fin A.card, t ((A ∩ ((e.symm i).1 +ᵥ D)).card : ℝ)) =
        ((∑ a ∈ A,
          restrictedTupleCount k D₀ (centeredIntervalZMod p (A ∩ (a +ᵥ D)).card) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← Finset.sum_attach A]
      refine Finset.sum_bij (fun i _ ↦ e.symm i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun a _ ↦ ⟨e a, Finset.mem_univ _, e.symm_apply_apply a⟩) fun i _ ↦ ?_
      exact affineEnvelope_natCast p hp0 hg_conv
        ((Finset.card_le_card Finset.inter_subset_left).trans hnA)
    have hty : (∑ i : Fin A.card, t ((A₀ ∩ ((e₀.symm i).1 +ᵥ D₀)).card : ℝ)) =
        ((∑ a ∈ A₀,
          restrictedTupleCount k D₀ (centeredIntervalZMod p (A₀ ∩ (a +ᵥ D₀)).card) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← Finset.sum_attach A₀]
      refine Finset.sum_bij (fun i _ ↦ e₀.symm i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e₀.symm.injective h)
        (fun a _ ↦ ⟨e₀ a, Finset.mem_univ _, e₀.symm_apply_apply a⟩) fun i _ ↦ ?_
      exact affineEnvelope_natCast p hp0 hg_conv
        (((Finset.card_le_card Finset.inter_subset_left).trans_eq hA₀_card).trans hnA)
    have hsum_nat :
        (∑ a ∈ A, restrictedTupleCount k D₀ (centeredIntervalZMod p (A ∩ (a +ᵥ D)).card)) ≤
          ∑ a ∈ A₀,
            restrictedTupleCount k D₀ (centeredIntervalZMod p (A₀ ∩ (a +ᵥ D₀)).card) := by
      rw [htx, hty] at hsum_t; exact_mod_cast hsum_t
    have hstep_A : ∑ a ∈ A, restrictedTupleCount k D (A ∩ (a +ᵥ D)) ≤
        ∑ a ∈ A, restrictedTupleCount k D₀ (centeredIntervalZMod p (A ∩ (a +ᵥ D)).card) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hne : (A ∩ (a +ᵥ D)).Nonempty :=
        ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_vadd_finset.mpr ⟨0, hD0, add_zero a⟩⟩⟩
      have hsub_le := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := a +ᵥ D))
      exact ih hne (by omega)
    have hstep_A₀ :
        ∑ a ∈ A₀, restrictedTupleCount k D₀ (centeredIntervalZMod p (A₀ ∩ (a +ᵥ D₀)).card) =
          ∑ a ∈ A₀, restrictedTupleCount k D₀ (A₀ ∩ (a +ᵥ D₀)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      obtain ⟨g₀, hg₀⟩ := exists_vadd_centeredIntervalZMod_eq_inter hA.card_pos hD_odd hsum ha
      conv_rhs => rw [← hg₀]
      rw [restrictedTupleCount_vadd]
    calc restrictedTupleCount (k + 1) D A
        = ∑ a ∈ A, restrictedTupleCount k D (A ∩ (a +ᵥ D)) :=
          restrictedTupleCount_succ_eq_sum_inter hD0 hDneg A
      _ ≤ ∑ a ∈ A, restrictedTupleCount k D₀ (centeredIntervalZMod p (A ∩ (a +ᵥ D)).card) :=
          hstep_A
      _ ≤ ∑ a ∈ A₀, restrictedTupleCount k D₀ (centeredIntervalZMod p (A₀ ∩ (a +ᵥ D₀)).card) :=
          hsum_nat
      _ = ∑ a ∈ A₀, restrictedTupleCount k D₀ (A₀ ∩ (a +ᵥ D₀)) := hstep_A₀
      _ = restrictedTupleCount (k + 1) D₀ A₀ :=
          (restrictedTupleCount_succ_eq_sum_inter hD₀_0 hD₀_neg A₀).symm

/-- Counterexample to the displayed Karamata-to-slice inequality (`main.tex:478-479`) in the proof
of Proposition 1 (`\label{p:intopt}`) when $2|A| + |D| > 2p + 1$: for $p = 7$, $k = 2$,
$A = \overline{A} = [-2, 3] \subseteq \mathbb{Z}/7\mathbb{Z}$ ($|A| = 6$), and
$D = \overline{D} = [-2, 2] \subseteq \mathbb{Z}/7\mathbb{Z}$ ($|D| = 5$), all hypotheses of
Proposition 1 hold, while $\sum_{a \in A} T^{(2)}_{\overline{D}}(\overline{A \cap (a + D)}) = 94$
exceeds
$\sum_{a \in \overline{A}} T^{(2)}_{\overline{D}}(\overline{A} \cap (a + \overline{D})) = 90$. -/
theorem counterexample_intopt_proof_step_wraparound :
    let p := 7
    let k := 2
    let A : Finset (ZMod 7) := centeredIntervalZMod 7 6
    let D : Finset (ZMod 7) := centeredIntervalZMod 7 5
    let Abar : Finset (ZMod 7) := centeredIntervalZMod 7 A.card
    let Dbar : Finset (ZMod 7) := centeredIntervalZMod 7 D.card
    Nat.Prime p ∧ 5 ≤ p ∧ 2 ≤ k ∧ A.Nonempty ∧ D.Nonempty ∧
      (0 : ZMod 7) ∈ D ∧ -D = D ∧
      (∑ a ∈ A, restrictedTupleCount k Dbar (centeredIntervalZMod 7 (A ∩ (a +ᵥ D)).card)) = 94 ∧
      (∑ a ∈ Abar, restrictedTupleCount k Dbar (Abar ∩ (a +ᵥ Dbar))) = 90 ∧
      ¬ ((∑ a ∈ A, restrictedTupleCount k Dbar (centeredIntervalZMod 7 (A ∩ (a +ᵥ D)).card)) ≤
        ∑ a ∈ Abar, restrictedTupleCount k Dbar (Abar ∩ (a +ᵥ Dbar))) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

end Proposition1

end Papers.arxiv_2210_09614
