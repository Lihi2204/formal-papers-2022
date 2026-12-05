module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allon Adir, Ehud Aharoni, Nir Drucker, Eyal
   Kushnir, Ramy Masalha, Michael Mirkin, Omri Soceanu, "Privacy-preserving record linkage using
   local sensitive hash and private set intersection", arXiv:2203.14284,
   https://arxiv.org/abs/2203.14284, DOI: https://doi.org/10.1007/978-3-031-16815-4_22. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2203_14284.LSH
public import Papers.arxiv_2203_14284.PPRL
public import Papers.arxiv_2203_14284.SecurityAssumptions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The LSH-PSI PPRL Protocol (Section 4, Figure 5, Theorem 1)

Formalizes Section 4 (`sec:solution`, Fig. `fig:pprlproto`, Theorem 1 `th:pprl`,
`main.tex:545-635`) of Adir et al., *Privacy-preserving record linkage using local sensitive hash
and private set intersection* (`arXiv:2203.14284`).

## Formalization analysis of Theorem 1 (`th:pprl`)

A formal audit of Figure 5 (`main.tex:560-605`) and Theorem 1 (`main.tex:617-630`) identifies
four discrepancies between the literal protocol specification and Definition 3 (`def:pprl`), each
witnessed below by a compiling counterexample on deduplicated datasets under standard Lean axioms:

1. **Step 4 permutation inversion (`literal_step4_perm_counterexample`)**: Step 1(b)
   (`main.tex:574`) places record $D_s(\pi_s(i))$ in block $i$, while Step 4 (`main.tex:597`)
   recovers $D_s(\pi_s^{-1}(i))$. Whenever $\pi_s^2 \ne \mathrm{id}$ (e.g. a 3-cycle on $N_s = 3$),
   Step 4 returns a non-matching record.
2. **Untagged cross-band collisions (`literal_step3_crossBand_counterexample`)**: Definition LSH
   uses a single signature hash $G$ across all $B$ bands, and Step 3 (`main.tex:589`) tests
   membership in the flat array $L_r''$. When band $j$ of $s$ coincides with band $j' \ne j$ of
   $r$, Step 3 declares a match even though `LSHMatch(s, r) = 0`.
3. **Intra-dataset LSH collision leakage (`literal_senderPrivacy_def3_refuted`,
   `literal_receiverPrivacy_internalCollision_refuted`)**: Even on deduplicated datasets of
   distinct records, because DH-PSI applies the deterministic map $x \mapsto sk_p \cdot H(x)$ to
   each entry of $L_p$, distinct records within $D_s$ (resp. within $D_r$, even when
   $res = \emptyset$) that share a band signature produce duplicate group elements in $L_s'$
   (resp. $L_r'$). Any simulator receiving only $N_s$ (resp. $(res, N_r)$) suffers distinguishing
   advantage at least $1/2$ against a deterministic collision test.
4. **Multi-band match multiplicity leakage (`literal_receiverPrivacy_bandCount_refuted`)**: For
   $B \ge 2$, even with zero internal collisions ($N_s = N_r = 1$), $P_s$ observes the exact number
   $h \in \{1, \dots, B\}$ of matching bands (as used in Appendix C.2.1, `main.tex:790`), exceeding
   the binary indicator `LSHMatch` in Definition 3 and yielding advantage at least $1/2$ against
   any simulator given only the binary match indicator.

We then prove the **sharp repaired theorems** unconditionally under standard Lean axioms:

* **Repaired correctness (`lshPsi_correct`, `lshPsi_pairOutput_correct`)**: With consistent
  permutation indexing (`D_s (π_s i)`), band-index separation (`H (j, sig)`), injective `H`, and
  nonzero keys in a prime-order group, LSH-PSI PPRL outputs the exact `LSHMatch` matched records
  and Definition 3's exact pair set `pprlIdealOutput`.
* **Repaired computational semi-honest privacy from `PrimeOrderGroupFamily.DDH`** (via
  `Cslib.Crypto.PrimeOrderGroupFamily`'s fixed-first-coordinate Multi-DDH rerandomization, using
  strictly nonzero uniform keys `(ZMod (F.order d))ˣ` with the exact `1 / q` statistical hop):
  - `lshPsi_sender_privacy_of_ddh`: when $L_s$ has no internal signature collisions, $P_r$'s ROM
    view is computationally indistinguishable from a PPT simulator knowing only `count n`.
  - `lshPsi_sender_leakagePrivacy_of_ddh`: for arbitrary $D_s$ (allowing internal collisions),
    $P_r$'s view is computationally indistinguishable from a PPT simulator knowing only the
    intra-dataset collision pattern `pat_s n`.
  - `lshPsi_receiver_leakagePrivacy_of_ddh`: for arbitrary $(D_s, D_r)$ and arbitrary $B \ge 1$,
    $P_s$'s full view `(sk_s, H-table, L_r', L_s'')` is computationally indistinguishable from a
    PPT simulator knowing only `(sk_s, pat_s n, pat_r n)` (the exact band-collision/intersection
    pattern), specializing to exact Definition 3 privacy when $B = 1$ and datasets are internally
    collision-free (`lshPsi_receiver_exactPrivacy_of_ddh`).

## Main definitions

* `Papers.arxiv_2203_14284.buildBandArray`, `Papers.arxiv_2203_14284.dhMaskArray`,
  `Papers.arxiv_2203_14284.dhRemaskArray`: Steps 1(b) and 2 of Figure 5.
* `Papers.arxiv_2203_14284.lshPsiLiteralMatchMatrix`,
  `Papers.arxiv_2203_14284.lshPsiLiteralOutput`: literal Figure 5 Steps 3–4.
* `Papers.arxiv_2203_14284.lshPsiSenderOutput`,
  `Papers.arxiv_2203_14284.lshPsiPairOutput`: repaired Steps 3–4 outputs.
* `Papers.arxiv_2203_14284.hasArrayCollision`, `Papers.arxiv_2203_14284.maskedArrayPMF`:
  concrete protocol view distributions and collision distinguisher.
* `Papers.arxiv_2203_14284.lshPsiSenderRealGame`, `Papers.arxiv_2203_14284.lshPsiSenderSimGame`,
  `Papers.arxiv_2203_14284.lshPsiSenderLeakageRealGame`,
  `Papers.arxiv_2203_14284.lshPsiSenderLeakageSimGame`,
  `Papers.arxiv_2203_14284.lshPsiReceiverLeakageRealGame`,
  `Papers.arxiv_2203_14284.lshPsiReceiverLeakageSimGame`: ROM computational security games over
  `Cslib.Crypto.PrimeOrderGroupFamily`.

## Main results

* `Papers.arxiv_2203_14284.literal_step4_perm_counterexample`,
  `Papers.arxiv_2203_14284.literal_step3_crossBand_counterexample`,
  `Papers.arxiv_2203_14284.literal_senderPrivacy_def3_refuted`,
  `Papers.arxiv_2203_14284.literal_receiverPrivacy_internalCollision_refuted`,
  `Papers.arxiv_2203_14284.literal_receiverPrivacy_bandCount_refuted`: counterexamples to
  literal Theorem 1 (`th:pprl`).
* `Papers.arxiv_2203_14284.lshPsi_correct`,
  `Papers.arxiv_2203_14284.lshPsi_pairOutput_correct`: sharp repaired correctness.
* `Papers.arxiv_2203_14284.lshPsi_sender_privacy_of_ddh`,
  `Papers.arxiv_2203_14284.lshPsi_sender_leakagePrivacy_of_ddh`,
  `Papers.arxiv_2203_14284.lshPsi_receiver_leakagePrivacy_of_ddh`,
  `Papers.arxiv_2203_14284.lshPsi_receiver_exactPrivacy_of_ddh`: sharp computational
  semi-honest privacy theorems proved from `PrimeOrderGroupFamily.DDH`.
-/

public section

namespace Papers.arxiv_2203_14284

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Part 1: LSH-PSI PPRL protocol steps (`fig:pprlproto`, `main.tex:560-605`) -/

section ProtocolMechanics

/-- Step 1(b) (`main.tex:574`): builds the permuted band-signature array $L_p$ of size
$N \times B$ with block $i$ containing `lsh (D (π i))`. -/
def buildBandArray {R Sig : Type*} {N B : ℕ}
    (lsh : R → Fin B → Sig) (D : Fin N → R) (π : Equiv.Perm (Fin N)) :
    Fin N × Fin B → Sig :=
  fun p ↦ lsh (D (π p.1)) p.2

/-- Step 2 masking (`main.tex:580-584`): hashes every entry of `L` via `H` and raises it to the
party's secret key `sk` (written additively as `sk • H (L p)`). -/
def dhMaskArray {Sig G : Type*} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {N B : ℕ}
    (H : Sig → G) (sk : ZMod q) (L : Fin N × Fin B → Sig) : Fin N × Fin B → G :=
  fun p ↦ sk • H (L p)

/-- Step 2 band-tagged masking: hashes `(bandIndex, sig)` via `H : Fin B × Sig → G` before
raising to `sk`, preventing cross-band collisions. -/
def dhBandTaggedMaskArray {Sig G : Type*} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {N B : ℕ}
    (H : Fin B × Sig → G) (sk : ZMod q) (L : Fin N × Fin B → Sig) : Fin N × Fin B → G :=
  fun p ↦ sk • H (p.2, L p)

/-- Step 2 second exponentiation (`main.tex:582-583`): applies `sk` pointwise to a masked array. -/
def dhRemaskArray {G : Type*} [AddCommGroup G] {q : ℕ} [Module (ZMod q) G] {N B : ℕ}
    (sk : ZMod q) (L' : Fin N × Fin B → G) : Fin N × Fin B → G :=
  fun p ↦ sk • L' p

/-- Literal Step 3 (`main.tex:588-591`): `M[i, j] = 1` iff $L_s''[i, j]$ appears anywhere in the
flat array $L_r''$. -/
def lshPsiLiteralMatchMatrix {G : Type*} [DecidableEq G] {N_s N_r B : ℕ}
    (L_s'' : Fin N_s × Fin B → G) (L_r'' : Fin N_r × Fin B → G) : Fin N_s × Fin B → ℕ :=
  fun p ↦ if ∃ q : Fin N_r × Fin B, L_s'' p = L_r'' q then 1 else 0

/-- Literal Step 4 (`main.tex:597-599`): outputs
$\{D_s[\pi_s^{-1}(i)] \mid 1 \le \sum_j M[i, j]\}$. -/
def lshPsiLiteralOutput {R : Type*} [DecidableEq R] {N_s B : ℕ}
    (D_s : Fin N_s → R) (π_s : Equiv.Perm (Fin N_s)) (M : Fin N_s × Fin B → ℕ) : Finset R :=
  (Finset.univ.filter fun i : Fin N_s ↦ 1 ≤ ∑ j : Fin B, M (i, j)).image fun i ↦ D_s (π_s.symm i)

/-- Repaired Step 4 sender-record output using consistent permutation indexing `D_s (π_s i)`
matching Step 1(b)'s `L_s[i] = LSH(D_s(π_s(i)))`. -/
def lshPsiSenderOutput {R : Type*} [DecidableEq R] {N_s B : ℕ}
    (D_s : Fin N_s → R) (π_s : Equiv.Perm (Fin N_s)) (M : Fin N_s × Fin B → ℕ) : Finset R :=
  (Finset.univ.filter fun i : Fin N_s ↦ 1 ≤ ∑ j : Fin B, M (i, j)).image fun i ↦ D_s (π_s i)

/-- Repaired Step 4 pair output matching Definition 3 (`def:pprl`, `main.tex:481`): pairs each
matched sender record `D_s (π_s i)` with the matched receiver record's encrypted band-signature
block `fun j ↦ L_r'' (k, j)`. -/
def lshPsiPairOutput {R G : Type*} [DecidableEq R] [DecidableEq G] {N_s N_r B : ℕ}
    (D_s : Fin N_s → R) (π_s : Equiv.Perm (Fin N_s))
    (L_s'' : Fin N_s × Fin B → G) (L_r'' : Fin N_r × Fin B → G) :
    Finset (R × (Fin B → G)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun ik : Fin N_s × Fin N_r ↦
    ∃ j : Fin B, L_s'' (ik.1, j) = L_r'' (ik.2, j)).image
    fun ik ↦ (D_s (π_s ik.1), fun j ↦ L_r'' (ik.2, j))

end ProtocolMechanics

/-! ### Part 2: Counterexamples to literal Figure 5 and Theorem 1 (`th:pprl`) -/

section Counterexamples

/-- **Counterexample 1 (Step 4 permutation inversion mismatch, `main.tex:574,597`)**:
on deduplicated datasets $D_s = [0, 1, 2]$ and $D_r = [1]$ over the prime-order group `ZMod 7`
with $B = 1$, nonzero keys $sk_s = 3, sk_r = 5$, injective hash $H = \mathrm{id}$, and 3-cycle
$\pi_s = (0 \mapsto 1 \mapsto 2 \mapsto 0)$, the unique `LSHMatch`-matching record of $D_s$ is
`1`, whereas literal Step 4 (`D_s (π_s.symm i)`) outputs `{2} ≠ {1}`. -/
theorem literal_step4_perm_counterexample :
    let D_s : Fin 3 → ZMod 7 := fun i ↦ (i.val : ZMod 7)
    let D_r : Fin 1 → ZMod 7 := fun _ ↦ (1 : ZMod 7)
    let lsh : ZMod 7 → Fin 1 → ZMod 7 := fun x _ ↦ x
    let π_s : Equiv.Perm (Fin 3) :=
      { toFun := fun i ↦ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        invFun := fun i ↦ ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun i ↦ by fin_cases i <;> decide }
    let L_s := buildBandArray lsh D_s π_s
    let L_r := buildBandArray lsh D_r (Equiv.refl (Fin 1))
    let L_s'' := dhRemaskArray (q := 7) 5 (dhMaskArray (q := 7) id 3 L_s)
    let L_r'' := dhRemaskArray (q := 7) 3 (dhMaskArray (q := 7) id 5 L_r)
    let M := lshPsiLiteralMatchMatrix L_s'' L_r''
    Function.Injective D_s ∧ Function.Injective D_r ∧
      ((Finset.univ.image D_s).filter fun s ↦
        ∃ k : Fin 1, lshMatch (lsh s) (lsh (D_r k)) = 1) = {(1 : ZMod 7)} ∧
      lshPsiLiteralOutput D_s π_s M = {(2 : ZMod 7)} ∧
      lshPsiLiteralOutput D_s π_s M ≠ {(1 : ZMod 7)} := by
  intro D_s D_r lsh π_s L_s L_r L_s'' L_r'' M
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton, lshMatch_eq_one_iff]
  constructor
  · rintro ⟨_, ⟨k, j, hj⟩⟩
    exact hj
  · rintro rfl
    exact ⟨⟨1, by decide⟩, ⟨0, 0, rfl⟩⟩

/-- **Counterexample 2 (Untagged cross-band collision in literal Step 3, `main.tex:387,589`)**:
with $B = 2$, $D_s = [0]$, $D_r = [1]$, `lsh 0 = [0, 1]` and `lsh 1 = [1, 2]` (no common signature
at the same band index, so `lshMatch = 0`), literal flat-array Step 3 matches band 1 of `0`
against band 0 of `1` and falsely outputs `{0}` instead of `∅`. -/
theorem literal_step3_crossBand_counterexample :
    let D_s : Fin 1 → Fin 2 := fun _ ↦ 0
    let D_r : Fin 1 → Fin 2 := fun _ ↦ 1
    let lsh : Fin 2 → Fin 2 → ZMod 7 := fun rec band ↦
      if rec = 0 then (if band = 0 then 0 else 1) else (if band = 0 then 1 else 2)
    let L_s := buildBandArray lsh D_s (Equiv.refl (Fin 1))
    let L_r := buildBandArray lsh D_r (Equiv.refl (Fin 1))
    let L_s'' := dhRemaskArray (q := 7) 5 (dhMaskArray (q := 7) id 3 L_s)
    let L_r'' := dhRemaskArray (q := 7) 3 (dhMaskArray (q := 7) id 5 L_r)
    let M := lshPsiLiteralMatchMatrix L_s'' L_r''
    lshMatch (lsh 0) (lsh 1) = 0 ∧
      lshPsiSenderOutput D_s (Equiv.refl (Fin 1)) M = {(0 : Fin 2)} ∧
      lshPsiLiteralOutput D_s (Equiv.refl (Fin 1)) M = {(0 : Fin 2)} := by
  intro D_s D_r lsh L_s L_r L_s'' L_r'' M
  refine ⟨(lshMatch_eq_zero_iff _ _).2 fun j ↦ by fin_cases j <;> decide,
    by decide, by decide⟩

/-- Deterministic collision distinguisher on a masked band-signature array: returns `true` iff two
distinct positions hold equal group elements. -/
def hasArrayCollision {N B : ℕ} {G : Type*} [DecidableEq G] (arr : Fin N × Fin B → G) : Bool :=
  decide (∃ p₁ p₂ : Fin N × Fin B, p₁ ≠ p₂ ∧ arr p₁ = arr p₂)

/-- The real distribution of the DH-PSI masked band array $L_p' = [sk_p \cdot H(L_p[i, j])]$
when secret key $sk_p$ is drawn uniformly from `(ZMod q)ˣ` (nonzero keys, for prime `q`) and
permutation $\pi_p$ is drawn uniformly from `Equiv.Perm (Fin N)`. -/
noncomputable def maskedArrayPMF {R Sig G : Type*} [AddCommGroup G] {q : ℕ} (hq : q.Prime)
    [Module (ZMod q) G] {N B : ℕ}
    (lsh : R → Fin B → Sig) (H : Sig → G) (D : Fin N → R) :
    PMF (Fin N × Fin B → G) :=
  have : NeZero q := ⟨hq.ne_zero⟩
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun sk ↦
    (PMF.uniformOfFintype (Equiv.Perm (Fin N))).bind fun π ↦
      PMF.pure (dhMaskArray (q := q) H sk.val (buildBandArray lsh D π))

private theorem hasArrayCollision_dhMaskArray {Sig G : Type*} [DecidableEq G]
    [AddCommGroup G] {q : ℕ} (hq : q.Prime) [Module (ZMod q) G] {N B : ℕ}
    {H : Sig → G} (hH : Function.Injective H) (sk : (ZMod q)ˣ) (L : Fin N × Fin B → Sig) :
    hasArrayCollision (dhMaskArray (q := q) H sk.val L) = true ↔
      ∃ p₁ p₂ : Fin N × Fin B, p₁ ≠ p₂ ∧ L p₁ = L p₂ := by
  have : Fact q.Prime := ⟨hq⟩
  have hsk : (sk.val : ZMod q) ≠ 0 := Units.ne_zero sk
  have hinj : Function.Injective (fun s : Sig ↦ sk.val • H s) :=
    (smul_right_injective G hsk).comp hH
  unfold hasArrayCollision
  rw [decide_eq_true_eq]
  simp only [dhMaskArray, hinj.eq_iff]

private theorem advantage_true_false_ge_half (g : Game) :
    (1 / 2 : ℝ≥0) ≤ max (Game.advantage (PMF.pure true) g) (Game.advantage (PMF.pure false) g) := by
  have hsum : (Game.advantage (PMF.pure true) g : ℝ) +
      (Game.advantage (PMF.pure false) g : ℝ) = 1 := by
    rw [Game.advantage_pure_true_left, Game.advantage_pure_false_left,
      Game.coe_failProbability, Game.coe_succProbability]
    have hadd := Game.succProbability_add_failProbability g
    have haddR : (Game.succProbability g : ℝ) + (Game.failProbability g : ℝ) = 1 := by
      exact_mod_cast hadd
    rw [Game.coe_succProbability, Game.coe_failProbability] at haddR
    linarith
  rw [← NNReal.coe_le_coe, NNReal.coe_max]
  have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [h12]
  rcases le_total (Game.advantage (PMF.pure true) g : ℝ)
      (Game.advantage (PMF.pure false) g : ℝ) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- **Counterexample 3 (Refutation of literal Definition 3 sender privacy, `th:pprl`,
`main.tex:483,617-625`)**: for any prime-order group $G$ (`hq : q.Prime`), any $B \ge 1$, and
any injective hash $H : \Sigma \to G$, if a deduplicated dataset $D_s^{(0)}$ of size $N_s = 2$
contains two distinct records sharing a band signature while a second deduplicated dataset
$D_s^{(1)}$ of the same size $N_s = 2$ has pairwise-distinct band signatures, then **every**
(even computationally unbounded) simulator `sim` knowing only $N_s = 2$ suffers distinguishing
advantage at least $1/2$ against the deterministic collision distinguisher `hasArrayCollision`. -/
theorem literal_senderPrivacy_def3_refuted {R Sig G : Type*} [DecidableEq G]
    [AddCommGroup G] {q : ℕ} (hq : q.Prime) [Module (ZMod q) G] {B : ℕ}
    {lsh : R → Fin B → Sig} {H : Sig → G} (hH : Function.Injective H)
    {D₀ D₁ : Fin 2 → R}
    (hcoll : ∃ p₁ p₂ : Fin 2 × Fin B, p₁ ≠ p₂ ∧ lsh (D₀ p₁.1) p₁.2 = lsh (D₀ p₂.1) p₂.2)
    (hnocoll : ∀ p₁ p₂ : Fin 2 × Fin B, lsh (D₁ p₁.1) p₁.2 = lsh (D₁ p₂.1) p₂.2 → p₁ = p₂)
    (sim : PMF (Fin 2 × Fin B → G)) :
    (1 / 2 : ℝ≥0) ≤
      max (Game.advantage ((maskedArrayPMF hq lsh H D₀).map hasArrayCollision)
            (sim.map hasArrayCollision))
          (Game.advantage ((maskedArrayPMF hq lsh H D₁).map hasArrayCollision)
            (sim.map hasArrayCollision)) := by
  have hreal0 : (maskedArrayPMF hq lsh H D₀).map hasArrayCollision = PMF.pure true := by
    simp only [maskedArrayPMF, PMF.map_bind, PMF.pure_map]
    have hpt : ∀ (sk : (ZMod q)ˣ) (π : Equiv.Perm (Fin 2)),
        hasArrayCollision (dhMaskArray (q := q) H sk.val (buildBandArray lsh D₀ π)) = true := by
      intro sk π
      rw [hasArrayCollision_dhMaskArray hq hH]
      obtain ⟨p₁, p₂, hne, heq⟩ := hcoll
      refine ⟨(π.symm p₁.1, p₁.2), (π.symm p₂.1, p₂.2), ?_, ?_⟩
      · intro h
        apply hne
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (π.symm.injective h1) h2
      · simpa [buildBandArray] using heq
    simp [hpt, PMF.bind_const]
  have hreal1 : (maskedArrayPMF hq lsh H D₁).map hasArrayCollision = PMF.pure false := by
    simp only [maskedArrayPMF, PMF.map_bind, PMF.pure_map]
    have hpt : ∀ (sk : (ZMod q)ˣ) (π : Equiv.Perm (Fin 2)),
        hasArrayCollision (dhMaskArray (q := q) H sk.val (buildBandArray lsh D₁ π)) = false := by
      intro sk π
      rw [Bool.eq_false_iff]
      intro htrue
      rw [hasArrayCollision_dhMaskArray hq hH] at htrue
      obtain ⟨p₁, p₂, hne, heq⟩ := htrue
      have heq' := hnocoll (π p₁.1, p₁.2) (π p₂.1, p₂.2) heq
      have ⟨hfst, hsnd⟩ := Prod.mk.inj heq'
      exact hne (Prod.ext (π.injective hfst) hsnd)
    simp [hpt, PMF.bind_const]
  rw [hreal0, hreal1]
  exact advantage_true_false_ge_half (sim.map hasArrayCollision)

/-- Concrete non-vacuous witness instantiating `literal_senderPrivacy_def3_refuted` on
deduplicated datasets of distinct records (`Function.Injective D₀`, `Function.Injective D₁`) over
`ZMod 7` with `B = 2` bands. -/
theorem literal_senderPrivacy_def3_refuted_witness :
    let h7 : Nat.Prime 7 := by decide
    let lsh : Fin 3 → Fin 2 → ZMod 7 := fun rec band ↦
      match rec.val, band.val with
      | 0, 0 => 1
      | 0, _ => 2
      | 1, 0 => 1
      | 1, _ => 3
      | _, 0 => 4
      | _, _ => 5
    let D₀ : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
    let D₁ : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
    Function.Injective D₀ ∧ Function.Injective D₁ ∧
      ∀ sim : PMF (Fin 2 × Fin 2 → ZMod 7),
        (1 / 2 : ℝ≥0) ≤
          max (Game.advantage ((maskedArrayPMF h7 lsh id D₀).map hasArrayCollision)
                (sim.map hasArrayCollision))
              (Game.advantage ((maskedArrayPMF h7 lsh id D₁).map hasArrayCollision)
                (sim.map hasArrayCollision)) := by
  intro h7 lsh D₀ D₁
  refine ⟨by decide, by decide, fun sim ↦ ?_⟩
  exact literal_senderPrivacy_def3_refuted h7 Function.injective_id
    ⟨(0, 0), (1, 0), by decide, by decide⟩ (by decide) sim

/-- **Counterexample 4a (Refutation of literal Definition 3 receiver privacy via internal
collisions among unmatched records, `th:pprl`, `main.tex:483,617-628`)**: even when $B = 1$ and
neither receiver dataset matches $D_s$ (so both produce identical ideal output `res = ∅` and
identical size `N_r = 2`), two deduplicated receiver datasets $D_r^{(0)}$ (with an internal LSH
collision) and $D_r^{(1)}$ (collision-free) induce advantage at least $1/2$ against any simulator
for $P_s$'s view of $L_r'$. -/
theorem literal_receiverPrivacy_internalCollision_refuted :
    let h7 : Nat.Prime 7 := by decide
    let lsh : Fin 4 → Fin 1 → ZMod 7 := fun rec _ ↦
      match rec.val with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | _ => 2
    let D_s : Fin 1 → Fin 4 := fun _ ↦ 0
    let D_r0 : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 2
    let D_r1 : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 3
    Function.Injective D_r0 ∧ Function.Injective D_r1 ∧
      (∀ i k, lshMatch (lsh (D_s i)) (lsh (D_r0 k)) = 0) ∧
      (∀ i k, lshMatch (lsh (D_s i)) (lsh (D_r1 k)) = 0) ∧
      ∀ sim : PMF (Fin 2 × Fin 1 → ZMod 7),
        (1 / 2 : ℝ≥0) ≤
          max (Game.advantage ((maskedArrayPMF h7 lsh id D_r0).map hasArrayCollision)
                (sim.map hasArrayCollision))
              (Game.advantage ((maskedArrayPMF h7 lsh id D_r1).map hasArrayCollision)
                (sim.map hasArrayCollision)) := by
  intro h7 lsh D_s D_r0 D_r1
  refine ⟨by decide, by decide,
    fun i k ↦ (lshMatch_eq_zero_iff _ _).2 fun j ↦ by
      fin_cases i; fin_cases k <;> (fin_cases j; decide),
    fun i k ↦ (lshMatch_eq_zero_iff _ _).2 fun j ↦ by
      fin_cases i; fin_cases k <;> (fin_cases j; decide),
    fun sim ↦ ?_⟩
  exact literal_senderPrivacy_def3_refuted h7 Function.injective_id
    ⟨(0, 0), (1, 0), by decide, by decide⟩ (by decide) sim

/-- Distinguisher counting whether a matched pair `(L_s'', L_r'')` agrees on at least 2 bands
(`main.tex:790`). -/
def hasAtLeastTwoBandMatches {G : Type*} [DecidableEq G] (p : (Fin 2 → G) × (Fin 2 → G)) : Bool :=
  decide (2 ≤ ∑ j : Fin 2, eqIndicator (p.1 j) (p.2 j))

/-- The real distribution of the pair of doubly-masked band vectors `(L_s'', L_r'')` seen by $P_s$
on single-record datasets $D_s = \{s\}$ and $D_r = \{r\}$ with $B = 2$ bands and nonzero keys. -/
noncomputable def singleRecordDoubleMaskPMF {R Sig G : Type*} [AddCommGroup G] {q : ℕ}
    (hq : q.Prime) [Module (ZMod q) G]
    (lsh : R → Fin 2 → Sig) (H : Sig → G) (s r : R) :
    PMF ((Fin 2 → G) × (Fin 2 → G)) :=
  have : NeZero q := ⟨hq.ne_zero⟩
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun sk_s ↦
    (PMF.uniformOfFintype (ZMod q)ˣ).bind fun sk_r ↦
      PMF.pure (fun j ↦ sk_r.val • (sk_s.val • H (lsh s j)),
        fun j ↦ sk_s.val • (sk_r.val • H (lsh r j)))

/-- **Counterexample 4b (Refutation of literal Definition 3 receiver privacy via multi-band
match count, `th:pprl`, `main.tex:483,617-628,790`)**: even with $N_s = N_r = 1$ (zero internal
collisions), for $B = 2$ bands, comparing a 1-band match (`lshMatch = 1`) against a 2-band match
(`lshMatch = 1`) yields identical binary linkage output, yet `hasAtLeastTwoBandMatches`
distinguishes the two real executions with advantage at least $1/2$ against every simulator. -/
theorem literal_receiverPrivacy_bandCount_refuted :
    let h7 : Nat.Prime 7 := by decide
    let lsh : Fin 3 → Fin 2 → ZMod 7 := fun rec band ↦
      match rec.val, band.val with
      | 0, 0 => 1
      | 0, _ => 2
      | 1, 0 => 1
      | 1, _ => 3
      | _, 0 => 1
      | _, _ => 2
    lshMatch (lsh 0) (lsh 1) = 1 ∧ lshMatch (lsh 0) (lsh 2) = 1 ∧
      ∀ sim : PMF ((Fin 2 → ZMod 7) × (Fin 2 → ZMod 7)),
        (1 / 2 : ℝ≥0) ≤
          max (Game.advantage
                ((singleRecordDoubleMaskPMF h7 lsh id 0 2).map hasAtLeastTwoBandMatches)
                (sim.map hasAtLeastTwoBandMatches))
              (Game.advantage
                ((singleRecordDoubleMaskPMF h7 lsh id 0 1).map hasAtLeastTwoBandMatches)
                (sim.map hasAtLeastTwoBandMatches)) := by
  intro h7 lsh
  refine ⟨(lshMatch_eq_one_iff _ _).2 ⟨0, rfl⟩, (lshMatch_eq_one_iff _ _).2 ⟨0, rfl⟩,
    fun sim ↦ ?_⟩
  have : Fact (Nat.Prime 7) := ⟨h7⟩
  have hmatch2 :
      (singleRecordDoubleMaskPMF h7 lsh id 0 2).map hasAtLeastTwoBandMatches =
        PMF.pure true := by
    simp only [singleRecordDoubleMaskPMF, PMF.map_bind, PMF.pure_map]
    have hpt : ∀ (sk_s sk_r : (ZMod 7)ˣ),
        hasAtLeastTwoBandMatches
          (fun j ↦ sk_r.val • (sk_s.val • lsh 0 j),
           fun j ↦ sk_s.val • (sk_r.val • lsh 2 j)) = true := by
      intro sk_s sk_r
      have hsame : ∀ j : Fin 2,
          sk_r.val • (sk_s.val • lsh 0 j) = sk_s.val • (sk_r.val • lsh 2 j) := by
        intro j
        have hl : lsh 0 j = lsh 2 j := by fin_cases j <;> rfl
        rw [hl, ← mul_smul, ← mul_smul, mul_comm]
      have h0 : eqIndicator (sk_r.val • (sk_s.val • lsh 0 0))
          (sk_s.val • (sk_r.val • lsh 2 0)) = 1 := (eqIndicator_eq_one_iff _ _).2 (hsame 0)
      have h1 : eqIndicator (sk_r.val • (sk_s.val • lsh 0 1))
          (sk_s.val • (sk_r.val • lsh 2 1)) = 1 := (eqIndicator_eq_one_iff _ _).2 (hsame 1)
      simp only [hasAtLeastTwoBandMatches, Fin.sum_univ_two, h0, h1]
      decide
    have hpt' : ∀ (sk_s sk_r : (ZMod 7)ˣ),
        PMF.pure (hasAtLeastTwoBandMatches
          (fun j ↦ sk_r.val • (sk_s.val • lsh 0 j),
           fun j ↦ sk_s.val • (sk_r.val • lsh 2 j))) = PMF.pure true :=
      fun sk_s sk_r ↦ congrArg PMF.pure (hpt sk_s sk_r)
    simp_rw [id_eq, hpt', PMF.bind_const]
  have hmatch1 :
      (singleRecordDoubleMaskPMF h7 lsh id 0 1).map hasAtLeastTwoBandMatches =
        PMF.pure false := by
    simp only [singleRecordDoubleMaskPMF, PMF.map_bind, PMF.pure_map]
    have hpt : ∀ (sk_s sk_r : (ZMod 7)ˣ),
        hasAtLeastTwoBandMatches
          (fun j ↦ sk_r.val • (sk_s.val • lsh 0 j),
           fun j ↦ sk_s.val • (sk_r.val • lsh 1 j)) = false := by
      intro sk_s sk_r
      have h0eq : sk_r.val • (sk_s.val • lsh 0 0) = sk_s.val • (sk_r.val • lsh 1 0) := by
        have hl : lsh 0 0 = lsh 1 0 := rfl
        rw [hl, ← mul_smul, ← mul_smul, mul_comm]
      have h1ne : sk_r.val • (sk_s.val • lsh 0 1) ≠ sk_s.val • (sk_r.val • lsh 1 1) := by
        intro heq
        have hprod : (sk_s.val * sk_r.val : ZMod 7) ≠ 0 :=
          mul_ne_zero (Units.ne_zero sk_s) (Units.ne_zero sk_r)
        have hsmul : (sk_s.val * sk_r.val) • lsh 0 1 = (sk_s.val * sk_r.val) • lsh 1 1 := by
          calc (sk_s.val * sk_r.val) • lsh 0 1
              = (sk_r.val * sk_s.val) • lsh 0 1 := by rw [mul_comm]
            _ = sk_r.val • (sk_s.val • lsh 0 1) := mul_smul _ _ _
            _ = sk_s.val • (sk_r.val • lsh 1 1) := heq
            _ = (sk_s.val * sk_r.val) • lsh 1 1 := (mul_smul _ _ _).symm
        have hl := smul_right_injective (ZMod 7) hprod hsmul
        exact absurd hl (by decide)
      have h0 : eqIndicator (sk_r.val • (sk_s.val • lsh 0 0))
          (sk_s.val • (sk_r.val • lsh 1 0)) = 1 := (eqIndicator_eq_one_iff _ _).2 h0eq
      have h1 : eqIndicator (sk_r.val • (sk_s.val • lsh 0 1))
          (sk_s.val • (sk_r.val • lsh 1 1)) = 0 := (eqIndicator_eq_zero_iff _ _).2 h1ne
      simp only [hasAtLeastTwoBandMatches, Fin.sum_univ_two, h0, h1]
      decide
    have hpt' : ∀ (sk_s sk_r : (ZMod 7)ˣ),
        PMF.pure (hasAtLeastTwoBandMatches
          (fun j ↦ sk_r.val • (sk_s.val • lsh 0 j),
           fun j ↦ sk_s.val • (sk_r.val • lsh 1 j))) = PMF.pure false :=
      fun sk_s sk_r ↦ congrArg PMF.pure (hpt sk_s sk_r)
    simp_rw [id_eq, hpt', PMF.bind_const]
  rw [hmatch2, hmatch1]
  exact advantage_true_false_ge_half (sim.map hasAtLeastTwoBandMatches)

end Counterexamples

/-! ### Part 3: Sharp Repaired Correctness of LSH-PSI PPRL (Theorem 1, Correctness) -/

section RepairedCorrectness

/-- **Repaired Correctness of LSH-PSI PPRL (Theorem 1, `th:pprl`, `main.tex:617-623`)**:
in any prime-order group (`[Fact q.Prime]`), with nonzero secret keys `sk_s, sk_r`, band-tagged
injective hash `H : Fin B × Sig → G`, arbitrary permutations `π_s, π_r`, and consistent Step 4
indexing `D_s (π_s i)`, the flat-array match matrix `M` equals `1` at `(i, j)` iff some receiver
record matches `D_s (π_s i)` on band `j`, and `lshPsiSenderOutput` returns the exact set of
sender records matching at least one receiver record under `lshMatch`. -/
theorem lshPsi_correct {R Sig G : Type*} [DecidableEq R] [DecidableEq Sig] [DecidableEq G]
    [AddCommGroup G] {q : ℕ} [Fact q.Prime] [Module (ZMod q) G] {N_s N_r B : ℕ}
    (lsh : R → Fin B → Sig) (H : Fin B × Sig → G) (hH : Function.Injective H)
    (D_s : Fin N_s → R) (D_r : Fin N_r → R)
    (π_s : Equiv.Perm (Fin N_s)) (π_r : Equiv.Perm (Fin N_r))
    {sk_s sk_r : ZMod q} (hsk_s : sk_s ≠ 0) (hsk_r : sk_r ≠ 0) :
    let L_s := buildBandArray lsh D_s π_s
    let L_r := buildBandArray lsh D_r π_r
    let L_s'' := dhRemaskArray (q := q) sk_r (dhBandTaggedMaskArray (q := q) H sk_s L_s)
    let L_r'' := dhRemaskArray (q := q) sk_s (dhBandTaggedMaskArray (q := q) H sk_r L_r)
    let M := lshPsiLiteralMatchMatrix L_s'' L_r''
    lshPsiSenderOutput D_s π_s M =
      (Finset.univ.image D_s).filter fun s ↦
        ∃ k : Fin N_r, lshMatch (lsh s) (lsh (D_r k)) = 1 := by
  intro L_s L_r L_s'' L_r'' M
  have hprod : sk_s * sk_r ≠ 0 := mul_ne_zero hsk_s hsk_r
  have hcell : ∀ (i : Fin N_s) (j : Fin B) (k : Fin N_r) (j' : Fin B),
      L_s'' (i, j) = L_r'' (k, j') ↔ j = j' ∧ lsh (D_s (π_s i)) j = lsh (D_r (π_r k)) j' := by
    intro i j k j'
    simp only [L_s'', L_r'', dhRemaskArray, dhBandTaggedMaskArray, L_s, L_r, buildBandArray]
    rw [← mul_smul, ← mul_smul, mul_comm sk_r sk_s]
    constructor
    · intro h
      have hpair := hH (smul_right_injective G hprod h)
      exact Prod.mk.inj hpair
    · rintro ⟨rfl, hsig⟩
      rw [hsig]
  have hM : ∀ (i : Fin N_s) (j : Fin B),
      M (i, j) = 1 ↔ ∃ k : Fin N_r, lsh (D_s (π_s i)) j = lsh (D_r (π_r k)) j := by
    intro i j
    simp only [M, lshPsiLiteralMatchMatrix]
    split_ifs with h
    · constructor
      · intro _
        obtain ⟨⟨k, j'⟩, hkj⟩ := h
        obtain ⟨rfl, hsig⟩ := (hcell i j k j').1 hkj
        exact ⟨k, hsig⟩
      · intro _; rfl
    · constructor
      · intro h0; cases h0
      · rintro ⟨k, hsig⟩
        exact absurd ⟨(k, j), (hcell i j k j).2 ⟨rfl, hsig⟩⟩ h
  have hM0 : ∀ (i : Fin N_s) (j : Fin B),
      M (i, j) = 0 ↔ ¬ ∃ k : Fin N_r, lsh (D_s (π_s i)) j = lsh (D_r (π_r k)) j := by
    intro i j
    simp only [M, lshPsiLiteralMatchMatrix]
    split_ifs with h
    · constructor
      · intro h0; cases h0
      · intro hnot
        obtain ⟨⟨k, j'⟩, hkj⟩ := h
        obtain ⟨rfl, hsig⟩ := (hcell i j k j').1 hkj
        exact absurd ⟨k, hsig⟩ hnot
    · constructor
      · rintro _ ⟨k, hsig⟩
        exact h ⟨(k, j), (hcell i j k j).2 ⟨rfl, hsig⟩⟩
      · intro _; rfl
  ext s
  simp only [lshPsiSenderOutput, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hsum, rfl⟩
    have hex : ∃ j : Fin B, M (i, j) = 1 := by
      by_contra hno
      push Not at hno
      have hzero : ∑ j : Fin B, M (i, j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hj : ¬ ∃ k, lsh (D_s (π_s i)) j = lsh (D_r (π_r k)) j := fun h ↦ hno j ((hM i j).2 h)
          exact (hM0 i j).2 hj
      omega
    obtain ⟨j, hj⟩ := hex
    obtain ⟨k, hsig⟩ := (hM i j).1 hj
    exact ⟨⟨π_s i, rfl⟩, ⟨π_r k, (lshMatch_eq_one_iff _ _).2 ⟨j, hsig⟩⟩⟩
  · rintro ⟨⟨i₀, rfl⟩, ⟨k₀, hmatch⟩⟩
    obtain ⟨j, hsig⟩ := (lshMatch_eq_one_iff _ _).1 hmatch
    refine ⟨π_s.symm i₀, ?_, by simp⟩
    have hMj : M (π_s.symm i₀, j) = 1 :=
      (hM (π_s.symm i₀) j).2 ⟨π_r.symm k₀, by simpa using hsig⟩
    calc 1 = M (π_s.symm i₀, j) := hMj.symm
      _ ≤ ∑ j' : Fin B, M (π_s.symm i₀, j') :=
        Finset.single_le_sum (f := fun j' ↦ M (π_s.symm i₀, j'))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- **Repaired Definition-3 Pair-Set Correctness of LSH-PSI PPRL (`def:pprl`, `th:pprl`)**:
recording the matched receiver record's doubly-masked band block `enc_r r j = (sk_s * sk_r) •
H (j, lsh r j)` produces the exact Definition 3 output `pprlIdealOutput`. -/
theorem lshPsi_pairOutput_correct {R Sig G : Type*} [DecidableEq R] [DecidableEq Sig]
    [DecidableEq G] [AddCommGroup G] {q : ℕ} [Fact q.Prime] [Module (ZMod q) G] {N_s N_r B : ℕ}
    (lsh : R → Fin B → Sig) (H : Fin B × Sig → G) (hH : Function.Injective H)
    (D_s : Fin N_s → R) (D_r : Fin N_r → R)
    (π_s : Equiv.Perm (Fin N_s)) (π_r : Equiv.Perm (Fin N_r))
    {sk_s sk_r : ZMod q} (hsk_s : sk_s ≠ 0) (hsk_r : sk_r ≠ 0) :
    let L_s := buildBandArray lsh D_s π_s
    let L_r := buildBandArray lsh D_r π_r
    let L_s'' := dhRemaskArray (q := q) sk_r (dhBandTaggedMaskArray (q := q) H sk_s L_s)
    let L_r'' := dhRemaskArray (q := q) sk_s (dhBandTaggedMaskArray (q := q) H sk_r L_r)
    let enc_r : R → (Fin B → G) := fun r j ↦ (sk_s * sk_r) • H (j, lsh r j)
    lshPsiPairOutput D_s π_s L_s'' L_r'' =
      pprlIdealOutput (fun s r ↦ lshMatch (lsh s) (lsh r)) enc_r
        (Finset.univ.image D_s) (Finset.univ.image D_r) := by
  intro L_s L_r L_s'' L_r'' enc_r
  have hprod : sk_s * sk_r ≠ 0 := mul_ne_zero hsk_s hsk_r
  have hL_r''_eq : ∀ (k : Fin N_r), (fun j ↦ L_r'' (k, j)) = enc_r (D_r (π_r k)) := by
    intro k
    funext j
    simp [L_r'', dhRemaskArray, dhBandTaggedMaskArray, L_r, buildBandArray, enc_r, mul_smul]
  have hband : ∀ (i : Fin N_s) (k : Fin N_r) (j : Fin B),
      L_s'' (i, j) = L_r'' (k, j) ↔ lsh (D_s (π_s i)) j = lsh (D_r (π_r k)) j := by
    intro i k j
    simp only [L_s'', L_r'', dhRemaskArray, dhBandTaggedMaskArray, L_s, L_r, buildBandArray]
    rw [← mul_smul, ← mul_smul, mul_comm sk_r sk_s]
    constructor
    · intro h
      exact (Prod.mk.inj (hH (smul_right_injective G hprod h))).2
    · intro h
      rw [h]
  ext ⟨s, c⟩
  rw [mem_pprlIdealOutput_iff]
  simp only [lshPsiPairOutput, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_self, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, k⟩, ⟨j, hj⟩, rfl, rfl⟩
    refine ⟨⟨π_s i, rfl⟩, D_r (π_r k), ⟨π_r k, rfl⟩,
      (lshMatch_eq_one_iff _ _).2 ⟨j, (hband i k j).1 hj⟩, (hL_r''_eq k).symm⟩
  · rintro ⟨⟨i₀, rfl⟩, r, ⟨k₀, rfl⟩, hmatch, rfl⟩
    obtain ⟨j, hj⟩ := (lshMatch_eq_one_iff _ _).1 hmatch
    refine ⟨(π_s.symm i₀, π_r.symm k₀), ⟨j, (hband _ _ j).2 (by simpa using hj)⟩,
      by simp, by simpa using hL_r''_eq (π_r.symm k₀)⟩

/-- Non-vacuity witness for `lshPsi_correct` and `lshPsi_pairOutput_correct` over `ZMod 11` with
a 3-cycle `π_s` and cross-band signature reuse (`lsh 0 0 = 0 = lsh 1 1`): band-tagged injective
hashing and consistent `D_s (π_s i)` indexing recover the exact matching set `{1}` and exact
`pprlIdealOutput`. -/
theorem lshPsi_correct_nonvacuous :
    let D_s : Fin 3 → Fin 3 := id
    let D_r : Fin 1 → Fin 3 := fun _ ↦ 1
    let lsh : Fin 3 → Fin 2 → Fin 3 := fun r b ↦
      if b = 0 then r else if r = 1 then 0 else 2
    let H : Fin 2 × Fin 3 → ZMod 11 := fun p ↦ ((3 * p.1.val + p.2.val : ℕ) : ZMod 11)
    let π_s : Equiv.Perm (Fin 3) :=
      { toFun := fun i ↦ ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        invFun := fun i ↦ ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
        left_inv := fun i ↦ by fin_cases i <;> decide
        right_inv := fun i ↦ by fin_cases i <;> decide }
    let L_s'' := dhRemaskArray (q := 11) 5
      (dhBandTaggedMaskArray (q := 11) H 3 (buildBandArray lsh D_s π_s))
    let L_r'' := dhRemaskArray (q := 11) 3
      (dhBandTaggedMaskArray (q := 11) H 5 (buildBandArray lsh D_r (Equiv.refl (Fin 1))))
    let enc_r : Fin 3 → (Fin 2 → ZMod 11) := fun r j ↦ ((3 * 5 : ZMod 11)) • H (j, lsh r j)
    lshPsiSenderOutput D_s π_s (lshPsiLiteralMatchMatrix L_s'' L_r'') = {(1 : Fin 3)} ∧
      lshPsiPairOutput D_s π_s L_s'' L_r'' =
        pprlIdealOutput (fun s r ↦ lshMatch (lsh s) (lsh r)) enc_r
          (Finset.univ.image D_s) (Finset.univ.image D_r) := by
  have h3 : (3 : ZMod 11) ≠ 0 := by decide
  have h5 : (5 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro D_s D_r lsh H π_s L_s'' L_r'' enc_r
  have hH : Function.Injective H := by decide
  refine ⟨?_, lshPsi_pairOutput_correct (q := 11) lsh H hH D_s D_r π_s (Equiv.refl _) h3 h5⟩
  rw [lshPsi_correct (q := 11) lsh H hH D_s D_r π_s (Equiv.refl _) h3 h5]
  ext s
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
    lshMatch_eq_one_iff]
  fin_cases s <;> simp [D_s, D_r, lsh]

end RepairedCorrectness

/-! ### Part 4: Sharp Computational Semi-Honest Privacy from `PrimeOrderGroupFamily.DDH` -/

section ComputationalDDHSecurity

/-- Exact total-variation bound between uniform nonzero keys `(ZMod q)ˣ` and uniform `ZMod q`
for prime `q`: replacing uniform `(ZMod q)ˣ` by uniform `ZMod q` changes any `Game`'s acceptance
probability by at most `1 / q`. -/
theorem advantage_uniformUnits_uniformZMod_le {q : ℕ} [Fact q.Prime] (k : ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u ↦ k u.val)
      ((PMF.uniformOfFintype (ZMod q)).bind k) ≤ (q : ℝ≥0)⁻¹ := by
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hq_ge : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
  have hq1R : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 0 < q - 1 := by omega
    exact Nat.cast_pos.2 this
  have hcard_units : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : q.Prime)]
  have hP1 : (Game.succProbability ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u ↦ k u.val) : ℝ) =
      (((q - 1 : ℕ) : ℝ)⁻¹) * ∑ u : (ZMod q)ˣ, (Game.succProbability (k u.val) : ℝ) := by
    rw [Game.coe_succProbability, PMF.bind_apply]
    have htsum : (∑' u : (ZMod q)ˣ, PMF.uniformOfFintype (ZMod q)ˣ u * k u.val true) =
        ∑ u : (ZMod q)ˣ, ((Fintype.card (ZMod q)ˣ : ℝ≥0∞)⁻¹ * k u.val true) := by
      rw [tsum_fintype]
      simp [PMF.uniformOfFintype_apply]
    rw [htsum, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard_units, ENNReal.toReal_sum (fun u _ ↦ PMF.apply_ne_top _ _)]
    simp [Game.coe_succProbability]
  have hP2 : (Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind k) : ℝ) =
      ((q : ℝ)⁻¹) * ∑ a : ZMod q, (Game.succProbability (k a) : ℝ) := by
    rw [Game.coe_succProbability, PMF.bind_apply]
    have htsum : (∑' a : ZMod q, PMF.uniformOfFintype (ZMod q) a * k a true) =
        ∑ a : ZMod q, ((Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ * k a true) := by
      rw [tsum_fintype]
      simp [PMF.uniformOfFintype_apply]
    rw [htsum, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ZMod.card, ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ _)]
    simp [Game.coe_succProbability]
  have hsum_split : (∑ a : ZMod q, (Game.succProbability (k a) : ℝ)) =
      (Game.succProbability (k 0) : ℝ) +
        ∑ u : (ZMod q)ˣ, (Game.succProbability (k u.val) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
    congr 1
    refine Finset.sum_bij (fun (a : ZMod q) ha ↦ Units.mk0 a (Finset.mem_erase.1 ha).1)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro a₁ _ a₂ _ h
      exact congrArg Units.val h
    · intro u _
      exact ⟨u.val, Finset.mem_erase.2 ⟨Units.ne_zero u, Finset.mem_univ _⟩, Units.ext rfl⟩
  have hsum_u : ∑ u : (ZMod q)ˣ, (Game.succProbability (k u.val) : ℝ) =
      ((q - 1 : ℕ) : ℝ) *
        (Game.succProbability ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u ↦ k u.val) : ℝ) := by
    rw [hP1, ← mul_assoc, mul_inv_cancel₀ hq1R.ne', one_mul]
  set p1 : ℝ := (Game.succProbability ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u ↦ k u.val) : ℝ)
  set p2 : ℝ := (Game.succProbability ((PMF.uniformOfFintype (ZMod q)).bind k) : ℝ)
  set p0 : ℝ := (Game.succProbability (k 0) : ℝ)
  have hdiff : p1 - p2 = (q : ℝ)⁻¹ * (p1 - p0) := by
    have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
    rw [hP2, hsum_split, hsum_u, hqsub]
    field_simp [hqR.ne']
    ring
  have hp1_0 : 0 ≤ p1 := NNReal.coe_nonneg _
  have hp1_1 : p1 ≤ 1 := by exact_mod_cast Game.succProbability_le_one _
  have hp0_0 : 0 ≤ p0 := NNReal.coe_nonneg _
  have hp0_1 : p0 ≤ 1 := by exact_mod_cast Game.succProbability_le_one _
  rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_inv, NNReal.coe_natCast]
  change |p1 - p2| ≤ (q : ℝ)⁻¹
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.2 hqR)]
  have habs : |p1 - p0| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc (q : ℝ)⁻¹ * |p1 - p0| ≤ (q : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.2 hqR.le)
    _ = (q : ℝ)⁻¹ := mul_one _

/-- Lookup expansion of a list of `(hashImage, maskedImage)` pairs along a collision-class pattern
`pat : List ℕ` (`pat[ℓ]` is the equivalence-class index of signature position `ℓ`). -/
def expandByPattern {α : Type*} (fallback : α) (table : List α) (pat : List ℕ) : List α :=
  pat.map fun idx ↦ table.getD idx fallback

private theorem list_getD_of_lt {α : Type*} (l : List α) (i : ℕ) (fb : α) (h : i < l.length) :
    l.getD i fb = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private theorem expandByPattern_range {α : Type*} (fb : α) (l : List α) :
    expandByPattern fb l (List.range l.length) = l := by
  apply List.ext_getElem
  · simp [expandByPattern]
  · intro i _ hi₂
    simp only [expandByPattern, List.getElem_map, List.getElem_range]
    exact list_getD_of_lt l i fb hi₂

private theorem map_expandByPattern {α β : Type*} (f : α → β) (fb : α) (table : List α)
    (pat : List ℕ) :
    (expandByPattern fb table pat).map f = pat.map fun idx ↦ (table.map f)[idx]?.getD (f fb) := by
  unfold expandByPattern
  rw [List.map_map]
  refine List.map_congr_left fun idx _ ↦ ?_
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
  by_cases hlt : idx < table.length
  · have hlt' : idx < (table.map f).length := by simpa using hlt
    rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt',
      Option.getD_some, Option.getD_some, List.getElem_map]
  · have hge : table.length ≤ idx := Nat.le_of_not_lt hlt
    have hge' : (table.map f).length ≤ idx := by simpa using hge
    rw [List.getElem?_eq_none hge, List.getElem?_eq_none hge',
      Option.getD_none, Option.getD_none]

/-- Distinguisher on a list of `(H(x_ℓ), sk • H(x_ℓ))` pairs for a `PrimeOrderGroupFamily`. -/
abbrev LSHPSISenderViewDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → (d : F.Desc) → List (F.Carrier d × F.Carrier d) → ProbComp Bool

/-- Encoding of inputs `(1^n, d, pairs)` to an `LSHPSISenderViewDistinguisher`. -/
def encSenderViewInput (F : PrimeOrderGroupFamily) :
    (Σ _ : ℕ, Σ d : F.Desc, List (F.Carrier d × F.Carrier d)) ↪ List Bool where
  toFun x := encPair encUnary (encPair F.encDesc encBits)
    (x.1, x.2.1, encList (F.encCarrierPair x.2.1) x.2.2)
  inj' a b h := by
    obtain ⟨n₁, d₁, l₁⟩ := a
    obtain ⟨n₂, d₂, l₂⟩ := b
    have h1 := (encPair encUnary (encPair F.encDesc encBits)).injective h
    obtain rfl : n₁ = n₂ := congrArg Prod.fst h1
    have h2 : (d₁, encList (F.encCarrierPair d₁) l₁) = (d₂, encList (F.encCarrierPair d₂) l₂) :=
      congrArg Prod.snd h1
    obtain rfl : d₁ = d₂ := congrArg Prod.fst h2
    have h3 : encList (F.encCarrierPair d₁) l₁ = encList (F.encCarrierPair d₁) l₂ :=
      congrArg Prod.snd h2
    obtain rfl : l₁ = l₂ := (encList (F.encCarrierPair d₁)).injective h3
    rfl

private theorem encSenderViewInput_apply (F : PrimeOrderGroupFamily)
    (x : Σ _ : ℕ, Σ d : F.Desc, List (F.Carrier d × F.Carrier d)) :
    encSenderViewInput F x =
      encPair encUnary (encPair F.encDesc encBits)
        (x.1, x.2.1, encList (F.encCarrierPair x.2.1) x.2.2) := rfl

/-- An `LSHPSISenderViewDistinguisher` is uniform strict PPT when it factors through a PPT
machine on encoded inputs `(1^n, d, encList (encCarrierPair d) pairs)`. -/
def LSHPSISenderViewDistinguisher.IsPPT {F : PrimeOrderGroupFamily}
    (D : LSHPSISenderViewDistinguisher F) : Prop :=
  IsPPTOn (encSenderViewInput F) encBool fun x ↦ D x.1 x.2.1 x.2.2

/-- **Real ROM sender-view game (nonzero keys, arbitrary collision pattern `pat`)**:
draws `d ← setup n`, uniform nonzero key `sk_s ← (ZMod (F.order d))ˣ`, independent uniform ROM
hash images `v_k = β_k • g` for the `distinctCount n` distinct band signatures, sets
`w_k = sk_s • v_k`, and expands `(v_k, w_k)` along `pat n`. -/
noncomputable def lshPsiSenderLeakageRealGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (distinctCount : ℕ → ℕ) (pat : ℕ → List ℕ)
    (D : LSHPSISenderViewDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let sk_s ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let tuple ← F.multiDDHRealTupleLaw d (Fin (distinctCount n)) sk_s.val
  ProbComp.eval (D n d (expandByPattern (0, 0) (List.ofFn tuple) (pat n)))

/-- **Ideal simulated ROM sender-view game (given ONLY `distinctCount` and collision pattern
`pat`)**: draws `d ← setup n`, independent uniform ROM hash images `v_k`, and independent uniform
simulated values `r_k`, expanding `(v_k, r_k)` along `pat n` without touching any sender record
or key. -/
noncomputable def lshPsiSenderLeakageSimGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (distinctCount : ℕ → ℕ) (pat : ℕ → List ℕ)
    (D : LSHPSISenderViewDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let tuple ← F.multiDDHRandomTupleLaw d (Fin (distinctCount n))
  ProbComp.eval (D n d (expandByPattern (0, 0) (List.ofFn tuple) (pat n)))

/-- Collision-free specialization (`pat n = List.range (count n)`): real ROM sender-view game
when all `count n = B n * N_s n` band signatures in $L_s$ are pairwise distinct. -/
noncomputable def lshPsiSenderRealGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : LSHPSISenderViewDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let sk_s ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let tuple ← F.multiDDHRealTupleLaw d (Fin (count n)) sk_s.val
  ProbComp.eval (D n d (List.ofFn tuple))

/-- Collision-free ideal simulated ROM sender-view game knowing ONLY `count n = B n * N_s n`. -/
noncomputable def lshPsiSenderSimGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : LSHPSISenderViewDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let tuple ← F.multiDDHRandomTupleLaw d (Fin (count n))
  ProbComp.eval (D n d (List.ofFn tuple))

/-- Core Multi-DDH reduction directly from `F.DDH setup` using `CslibFrontier`'s public
fixed-first-coordinate rerandomization machinery (`multiDDHRerandomizeLaw`,
`ddhFixedURerandomizeComp`). -/
private theorem multiDDH_pairList_negligible {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {count : ℕ → ℕ} (hDDH : DDH F setup)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : LSHPSISenderViewDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n ↦
      Game.advantage
        ((setup n).bind fun d ↦
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
            (F.multiDDHRealTupleLaw d (Fin (count n)) α).bind fun tuple ↦
              ProbComp.eval (D n d (List.ofFn tuple)))
        ((setup n).bind fun d ↦
          (F.multiDDHRandomTupleLaw d (Fin (count n))).bind fun tuple ↦
            ProbComp.eval (D n d (List.ofFn tuple))) := by
  let adv : F.DDHDistinguisher := fun n d u v w ↦ do
    let pairs ← OracleComp.replicate (count n) (F.ddhFixedURerandomizeComp n d u v w)
    D n d pairs
  have hadv_ppt : adv.IsPPT := by
    obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor (encSenderViewInput_apply F)
    have hddh_raw : ComputableInPolyTime
        (fun x : F.DDHInput ↦
          (x.secParam, x.groupParameters,
            F.encode x.groupParameters x.leftPublic,
            F.encode x.groupParameters x.rightPublic,
            F.encode x.groupParameters x.candidateShared))
        F.encDDHInput
        (encPair encUnary (encPair F.encDesc (encPair encBits (encPair encBits encBits)))) :=
      (ComputableInPolyTime.id' (encIn := F.encDDHInput)).of_enc_eq F.encDDHInput_apply
    have hn : ComputableInPolyTime (fun x : F.DDHInput ↦ x.secParam) F.encDDHInput encUnary :=
      (ComputableInPolyTime.fst _ _).comp hddh_raw
    have hs1 := (ComputableInPolyTime.snd _ _).comp hddh_raw
    have hd : ComputableInPolyTime (fun x : F.DDHInput ↦ x.groupParameters)
        F.encDDHInput F.encDesc := (ComputableInPolyTime.fst _ _).comp hs1
    have hs2 := (ComputableInPolyTime.snd _ _).comp hs1
    have hu : ComputableInPolyTime (fun x : F.DDHInput ↦ F.encode x.groupParameters x.leftPublic)
        F.encDDHInput encBits := (ComputableInPolyTime.fst _ _).comp hs2
    have hs3 := (ComputableInPolyTime.snd _ _).comp hs2
    have hv : ComputableInPolyTime (fun x : F.DDHInput ↦ F.encode x.groupParameters x.rightPublic)
        F.encDDHInput encBits := (ComputableInPolyTime.fst _ _).comp hs3
    have hw : ComputableInPolyTime
        (fun x : F.DDHInput ↦ F.encode x.groupParameters x.candidateShared)
        F.encDDHInput encBits := (ComputableInPolyTime.snd _ _).comp hs3
    have hrerand : IsPPTOn F.encDDHInput (encPair encBits encBits) fun x ↦
        (fun p ↦ (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
          F.ddhFixedURerandomizeComp x.secParam x.groupParameters
            x.leftPublic x.rightPublic x.candidateShared :=
      PrimeOrderGroupFamily.isPPTOn_encode_ddhFixedURerandomizeComp hn hd hu hv hw
    have hrep : IsPPTOn F.encDDHInput (encList (encPair encBits encBits)) fun x ↦
        OracleComp.replicate (count x.secParam)
          ((fun p ↦ (F.encode x.groupParameters p.1, F.encode x.groupParameters p.2)) <$>
            F.ddhFixedURerandomizeComp x.secParam x.groupParameters
              x.leftPublic x.rightPublic x.candidateShared) :=
      hrerand.replicate (hcount.comp hn)
    have hpost : IsPPTOn (encPair F.encDDHInput (encList (encPair encBits encBits))) encBool
        (fun p : F.DDHInput × List (List Bool × List Bool) ↦
          W (p.1.secParam, p.1.groupParameters, encList (encPair encBits encBits) p.2)) := by
      have hp1 : ComputableInPolyTime
          (fun p : F.DDHInput × List (List Bool × List Bool) ↦ p.1)
          (encPair F.encDDHInput (encList (encPair encBits encBits))) F.encDDHInput :=
        ComputableInPolyTime.fst _ _
      have hp2 : ComputableInPolyTime
          (fun p : F.DDHInput × List (List Bool × List Bool) ↦
            encList (encPair encBits encBits) p.2)
          (encPair F.encDDHInput (encList (encPair encBits encBits))) encBits :=
        (ComputableInPolyTime.snd _ _).of_enc_eq fun _ ↦ rfl
      exact hW.preprocess ((hn.comp hp1).prod ((hd.comp hp1).prod hp2))
    refine (hrep.bind_pair hpost).congr fun x ↦ ?_
    have hfun (pairs : List (F.Carrier x.groupParameters × F.Carrier x.groupParameters)) :
        D x.secParam x.groupParameters pairs =
          W (x.secParam, x.groupParameters,
            encList (encPair encBits encBits)
              (pairs.map fun p ↦ (F.encode x.groupParameters p.1,
                F.encode x.groupParameters p.2))) := by
      rw [← F.encList_encCarrierPair x.groupParameters pairs]
      exact hWD ⟨x.secParam, x.groupParameters, pairs⟩
    simp only [adv, OracleComp.replicate_map, bind_map_left, hfun]
  have hddh := hDDH adv hadv_ppt
  have hord := hDDH.negligible_expected_inv_order
  have hbound : ∀ n,
      Game.advantage
        ((setup n).bind fun d ↦
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
            (F.multiDDHRealTupleLaw d (Fin (count n)) α).bind fun tuple ↦
              ProbComp.eval (D n d (List.ofFn tuple)))
        ((setup n).bind fun d ↦
          (F.multiDDHRandomTupleLaw d (Fin (count n))).bind fun tuple ↦
            ProbComp.eval (D n d (List.ofFn tuple))) ≤
      Game.advantage (F.ddhRealGame setup adv n) (F.ddhRandomGame setup adv n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (4 * count n : ℝ≥0) / 2 ^ n := by
    intro n
    let test (d : F.Desc) (_u : F.Carrier d)
        (tuple : Fin (count n) → F.Carrier d × F.Carrier d) : Game :=
      ProbComp.eval (D n d (List.ofFn tuple))
    let exactReal : Game :=
      (setup n).bind fun d ↦
        (F.ddhRealTupleLaw d).bind fun (u, v, w) ↦
          (F.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind (test d u)
    let exactRandom : Game :=
      (setup n).bind fun d ↦
        (F.ddhRandomTupleLaw d).bind fun (u, v, w) ↦
          (F.multiDDHRerandomizeLaw d (Fin (count n)) u v w).bind (test d u)
    have hreal_eq :
        ((setup n).bind fun d ↦
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
            (F.multiDDHRealTupleLaw d (Fin (count n)) α).bind fun tuple ↦
              ProbComp.eval (D n d (List.ofFn tuple))) = exactReal := by
      congr 1; funext d
      exact (F.ddhRealTupleLaw_bind_multiDDHRerandomizeLaw d (Fin (count n)) (test d)).symm
    have hddh_real : F.ddhRealGame setup adv n =
        (setup n).bind fun d ↦
          (F.ddhRealTupleLaw d).bind fun (u, v, w) ↦
            ProbComp.eval (adv n d u v w) := by
      simp only [PrimeOrderGroupFamily.ddhRealGame, Game.withSetup, ddhRealExperiment,
        PrimeOrderGroupFamily.ddhRealTupleLaw, ProbComp.eval_uniform, pmf_norm]
    have hddh_rand : F.ddhRandomGame setup adv n =
        (setup n).bind fun d ↦
          (F.ddhRandomTupleLaw d).bind fun (u, v, w) ↦
            ProbComp.eval (adv n d u v w) := by
      simp only [PrimeOrderGroupFamily.ddhRandomGame, Game.withSetup, ddhRandomExperiment,
        PrimeOrderGroupFamily.ddhRandomTupleLaw, ProbComp.eval_uniform, pmf_norm]
    have hsamp_real : Game.advantage exactReal (F.ddhRealGame setup adv n) ≤
        (2 * count n : ℝ≥0) / 2 ^ n := by
      rw [hddh_real]
      refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d ↦
        Game.advantage_bind_le_nnreal (F.ddhRealTupleLaw d) _ _ fun ⟨u, v, w⟩ ↦ ?_
      rw [Game.advantage_comm]
      simpa only [adv, ProbComp.eval_bind, PMF.monad_bind_eq_bind, test] using
        F.advantage_replicate_ddhFixedURerandomizeComp_le (count n) n d u v w
          (fun pairs ↦ ProbComp.eval (D n d pairs))
    have hsamp_rand : Game.advantage (F.ddhRandomGame setup adv n) exactRandom ≤
        (2 * count n : ℝ≥0) / 2 ^ n := by
      rw [hddh_rand]
      refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d ↦
        Game.advantage_bind_le_nnreal (F.ddhRandomTupleLaw d) _ _ fun ⟨u, v, w⟩ ↦ ?_
      simpa only [adv, ProbComp.eval_bind, PMF.monad_bind_eq_bind, test] using
        F.advantage_replicate_ddhFixedURerandomizeComp_le (count n) n d u v w
          (fun pairs ↦ ProbComp.eval (D n d pairs))
    have hideal : Game.advantage exactRandom
        ((setup n).bind fun d ↦
          (F.multiDDHRandomTupleLaw d (Fin (count n))).bind fun tuple ↦
            ProbComp.eval (D n d (List.ofFn tuple))) ≤
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
      refine F.advantage_bind_le_expected_inv_order (setup n) _ _ fun d ↦ ?_
      have hconst : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
          (F.multiDDHRandomTupleLaw d (Fin (count n))).bind (test d (α • F.generator d))) =
          (F.multiDDHRandomTupleLaw d (Fin (count n))).bind fun tuple ↦
            ProbComp.eval (D n d (List.ofFn tuple)) := by
        simp [test, PMF.bind_const]
      rw [← hconst]
      exact F.advantage_ddhRandomTupleLaw_multiDDHRerandomizeLaw_le d (Fin (count n)) (test d)
    rw [hreal_eq]
    calc Game.advantage exactReal _
        ≤ Game.advantage exactReal (F.ddhRealGame setup adv n) +
            Game.advantage (F.ddhRealGame setup adv n) _ := Game.advantage_triangle _ _ _
      _ ≤ Game.advantage exactReal (F.ddhRealGame setup adv n) +
            (Game.advantage (F.ddhRealGame setup adv n) (F.ddhRandomGame setup adv n) +
              Game.advantage (F.ddhRandomGame setup adv n) _) :=
          add_le_add le_rfl (Game.advantage_triangle _ _ _)
      _ ≤ Game.advantage exactReal (F.ddhRealGame setup adv n) +
            (Game.advantage (F.ddhRealGame setup adv n) (F.ddhRandomGame setup adv n) +
              (Game.advantage (F.ddhRandomGame setup adv n) exactRandom +
                Game.advantage exactRandom _)) :=
          add_le_add le_rfl (add_le_add le_rfl (Game.advantage_triangle _ _ _))
      _ ≤ (2 * count n : ℝ≥0) / 2 ^ n +
            (Game.advantage (F.ddhRealGame setup adv n) (F.ddhRandomGame setup adv n) +
              ((2 * count n : ℝ≥0) / 2 ^ n +
                (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)) := by
          gcongr
      _ = Game.advantage (F.ddhRealGame setup adv n) (F.ddhRandomGame setup adv n) +
            (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
            (4 * count n : ℝ≥0) / 2 ^ n := by ring
  negligible using hbound

/-- **Sharp Repaired Sender Privacy with Exact Collision-Pattern Leakage (`th:pprl`, Privacy of
$P_s$)**: under `F.DDH setup` (in the ROM), for any polynomial-time computable distinct-signature
count `distinctCount` and collision-class pattern `pat`, $P_r$'s real ROM view with strictly
nonzero keys `(ZMod (F.order d))ˣ` is computationally indistinguishable from the ideal simulator
receiving ONLY `(distinctCount n, pat n)`. -/
theorem lshPsi_sender_leakagePrivacy_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {distinctCount : ℕ → ℕ} {pat : ℕ → List ℕ}
    (hDDH : DDH F setup)
    (hcount : ComputableInPolyTime distinctCount encUnary encUnary)
    (hpat_poly : ComputableInPolyTime pat encUnary (encList encUnary)) :
    Game.Indistinguishable
      (lshPsiSenderLeakageRealGame F setup distinctCount pat)
      (lshPsiSenderLeakageSimGame F setup distinctCount pat)
      LSHPSISenderViewDistinguisher.IsPPT := by
  intro D hD
  let D' : LSHPSISenderViewDistinguisher F := fun n d pairs ↦
    D n d (expandByPattern (0, 0) pairs (pat n))
  have hD'_ppt : D'.IsPPT := by
    let ES := Σ _ : ℕ, Σ d : F.Desc, List (F.Carrier d × F.Carrier d)
    have hraw : ComputableInPolyTime
        (fun x : ES ↦ (x.1, x.2.1, encList (F.encCarrierPair x.2.1) x.2.2))
        (encSenderViewInput F) (encPair encUnary (encPair F.encDesc encBits)) :=
      (ComputableInPolyTime.id' (encIn := encSenderViewInput F)).of_enc_eq fun _ ↦ rfl
    have hn : ComputableInPolyTime (fun x : ES ↦ x.1) (encSenderViewInput F) encUnary :=
      (ComputableInPolyTime.fst _ _).comp hraw
    have hsnd := (ComputableInPolyTime.snd encUnary (encPair F.encDesc encBits)).comp hraw
    have hd : ComputableInPolyTime (fun x : ES ↦ x.2.1) (encSenderViewInput F) F.encDesc :=
      (ComputableInPolyTime.fst _ _).comp hsnd
    have hpairs_raw : ComputableInPolyTime
        (fun x : ES ↦ encList (F.encCarrierPair x.2.1) x.2.2) (encSenderViewInput F) encBits :=
      (ComputableInPolyTime.snd _ _).comp hsnd
    have hpairs_list : ComputableInPolyTime
        (fun x : ES ↦ x.2.2.map fun p ↦ (F.encode x.2.1 p.1, F.encode x.2.1 p.2))
        (encSenderViewInput F) (encList (encPair encBits encBits)) :=
      hpairs_raw.of_enc_eq fun x ↦ (F.encList_encCarrierPair x.2.1 x.2.2).symm
    have hzero_pair : ComputableInPolyTime
        (fun x : ES ↦ (F.encode x.2.1 0, F.encode x.2.1 0))
        (encSenderViewInput F) (encPair encBits encBits) :=
      (F.computableInPolyTime_encode_zero hd).prod (F.computableInPolyTime_encode_zero hd)
    have hstep : ComputableInPolyTime
        (fun p : (List (List Bool × List Bool) × (List Bool × List Bool)) × ℕ ↦
          p.1.1[p.2]?.getD p.1.2)
        (encPair (encPair (encList (encPair encBits encBits)) (encPair encBits encBits)) encUnary)
        (encPair encBits encBits) := by
      fun_prop
    have hexp_list : ComputableInPolyTime
        (fun x : ES ↦ (pat x.1).map fun idx ↦
            (x.2.2.map fun p ↦ (F.encode x.2.1 p.1, F.encode x.2.1 p.2))[idx]?.getD
              (F.encode x.2.1 0, F.encode x.2.1 0))
        (encSenderViewInput F) (encList (encPair encBits encBits)) :=
      ComputableInPolyTime.mapWith hstep (hpairs_list.prod hzero_pair) (hpat_poly.comp hn)
    have hexp_enc : ComputableInPolyTime
        (fun x : ES ↦ encList (F.encCarrierPair x.2.1) (expandByPattern (0, 0) x.2.2 (pat x.1)))
        (encSenderViewInput F) encBits := by
      refine hexp_list.of_enc_eq fun x ↦ ?_
      change encList (F.encCarrierPair x.2.1) (expandByPattern (0, 0) x.2.2 (pat x.1)) = _
      rw [F.encList_encCarrierPair, map_expandByPattern]
    have hprep : ComputableInPolyTime
        (fun x : ES ↦ (⟨x.1, x.2.1, expandByPattern (0, 0) x.2.2 (pat x.1)⟩ : ES))
        (encSenderViewInput F) (encSenderViewInput F) :=
      (hn.prod (hd.prod hexp_enc)).of_enc_eq fun _ ↦ rfl
    exact hD.preprocess hprep
  have hmulti := multiDDH_pairList_negligible hDDH hcount D' hD'_ppt
  have hord := hDDH.negligible_expected_inv_order
  have hbound : ∀ n,
      Game.advantage (lshPsiSenderLeakageRealGame F setup distinctCount pat D n)
        (lshPsiSenderLeakageSimGame F setup distinctCount pat D n) ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage
          ((setup n).bind fun d ↦
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
              (F.multiDDHRealTupleLaw d (Fin (distinctCount n)) α).bind fun tuple ↦
                ProbComp.eval (D' n d (List.ofFn tuple)))
          ((setup n).bind fun d ↦
            (F.multiDDHRandomTupleLaw d (Fin (distinctCount n))).bind fun tuple ↦
              ProbComp.eval (D' n d (List.ofFn tuple))) := by
    intro n
    refine (Game.advantage_triangle _
      ((setup n).bind fun d ↦
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
          (F.multiDDHRealTupleLaw d (Fin (distinctCount n)) α).bind fun tuple ↦
            ProbComp.eval (D' n d (List.ofFn tuple))) _).trans ?_
    refine add_le_add ?_ le_rfl
    unfold lshPsiSenderLeakageRealGame
    simp only [PMF.monad_bind_eq_bind, D']
    exact F.advantage_bind_le_expected_inv_order (setup n) _ _ fun d ↦
      advantage_uniformUnits_uniformZMod_le fun α ↦
        (F.multiDDHRealTupleLaw d (Fin (distinctCount n)) α).bind fun tuple ↦
          ProbComp.eval (D n d (expandByPattern (0, 0) (List.ofFn tuple) (pat n)))
  negligible using hbound

/-- **Sharp Repaired Collision-Free Sender Privacy (`th:pprl`, Privacy of $P_s$ when `L_s` has
no internal signature collisions)**: under `F.DDH setup` (in the ROM), when all
`count n = B n * N_s n` signatures in $L_s$ are pairwise distinct, $P_r$'s real ROM view with
strictly nonzero keys is computationally indistinguishable from a PPT simulator knowing ONLY
`count n`. -/
theorem lshPsi_sender_privacy_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {count : ℕ → ℕ}
    (hDDH : DDH F setup)
    (hcount : ComputableInPolyTime count encUnary encUnary) :
    Game.Indistinguishable
      (lshPsiSenderRealGame F setup count)
      (lshPsiSenderSimGame F setup count)
      LSHPSISenderViewDistinguisher.IsPPT := by
  have hrange_poly : ComputableInPolyTime (fun n ↦ List.range (count n)) encUnary
      (encList encUnary) :=
    (ComputableInPolyTime.range).comp hcount
  have hleak := lshPsi_sender_leakagePrivacy_of_ddh (F := F) (setup := setup)
    (distinctCount := count) (pat := fun n ↦ List.range (count n)) hDDH hcount hrange_poly
  intro D hD
  refine (hleak D hD).congr fun n ↦ ?_
  have hreal_eq : lshPsiSenderRealGame F setup count D n =
      lshPsiSenderLeakageRealGame F setup count (fun m ↦ List.range (count m)) D n := by
    unfold lshPsiSenderRealGame lshPsiSenderLeakageRealGame
    simp only [PMF.monad_bind_eq_bind]
    congr 1; funext d; congr 1; funext sk; congr 1; funext tuple
    have hlist : expandByPattern (0, 0) (List.ofFn tuple) (List.range (count n)) =
        List.ofFn tuple := by
      simpa [List.length_ofFn] using expandByPattern_range (0, 0) (List.ofFn tuple)
    rw [hlist]
  have hsim_eq : lshPsiSenderSimGame F setup count D n =
      lshPsiSenderLeakageSimGame F setup count (fun m ↦ List.range (count m)) D n := by
    unfold lshPsiSenderSimGame lshPsiSenderLeakageSimGame
    simp only [PMF.monad_bind_eq_bind]
    congr 1; funext d; congr 1; funext tuple
    have hlist : expandByPattern (0, 0) (List.ofFn tuple) (List.range (count n)) =
        List.ofFn tuple := by
      simpa [List.length_ofFn] using expandByPattern_range (0, 0) (List.ofFn tuple)
    rw [hlist]
  rw [hreal_eq, hsim_eq]

/-- Distinguisher on $P_s$'s full ROM view `(1^n, d, sk_s, hashTable, L_r', L_s'')` in Step 2 of
Figure 5 (`main.tex:580-584`). -/
abbrev LSHPSIReceiverViewDistinguisher (F : PrimeOrderGroupFamily) : Type :=
  ℕ → (d : F.Desc) → ℕ → List (F.Carrier d) → List (F.Carrier d) → List (F.Carrier d) →
    ProbComp Bool

/-- Encoding of a list of group elements `List (F.Carrier d)`. -/
def encCarrierList (F : PrimeOrderGroupFamily) (d : F.Desc) : List (F.Carrier d) ↪ List Bool :=
  encList ⟨F.encode d, F.encode_injective d⟩

theorem encCarrierList_apply (F : PrimeOrderGroupFamily) (d : F.Desc) (l : List (F.Carrier d)) :
    encCarrierList F d l = encList encBits (l.map (F.encode d)) := by
  simp [encCarrierList, encList, List.flatMap_map, Function.comp_def]

/-- Encoding of inputs `(1^n, d, sk_s, hashTable, L_r', L_s'')` to an
`LSHPSIReceiverViewDistinguisher`. -/
def encReceiverViewInput (F : PrimeOrderGroupFamily) :
    (Σ _ : ℕ, Σ d : F.Desc,
      ℕ × List (F.Carrier d) × List (F.Carrier d) × List (F.Carrier d)) ↪ List Bool where
  toFun x := encPair encUnary
    (encPair F.encDesc (encPair encNat (encPair encBits (encPair encBits encBits))))
    (x.1, x.2.1, x.2.2.1,
      encCarrierList F x.2.1 x.2.2.2.1,
      encCarrierList F x.2.1 x.2.2.2.2.1,
      encCarrierList F x.2.1 x.2.2.2.2.2)
  inj' a b h := by
    obtain ⟨n₁, d₁, sk₁, ht₁, lr₁, ls₁⟩ := a
    obtain ⟨n₂, d₂, sk₂, ht₂, lr₂, ls₂⟩ := b
    have h1 := (encPair encUnary _).injective h
    obtain rfl : n₁ = n₂ := congrArg Prod.fst h1
    have h2 := congrArg Prod.snd h1
    obtain rfl : d₁ = d₂ := congrArg Prod.fst h2
    have h3 := congrArg Prod.snd h2
    obtain rfl : sk₁ = sk₂ := congrArg Prod.fst h3
    have h4 := congrArg Prod.snd h3
    obtain rfl : ht₁ = ht₂ := (encCarrierList F d₁).injective (congrArg Prod.fst h4)
    have h5 := congrArg Prod.snd h4
    obtain rfl : lr₁ = lr₂ := (encCarrierList F d₁).injective (congrArg Prod.fst h5)
    obtain rfl : ls₁ = ls₂ := (encCarrierList F d₁).injective (congrArg Prod.snd h5)
    rfl

/-- Efficiency predicate (`IsPPT`) for an `LSHPSIReceiverViewDistinguisher`. -/
def LSHPSIReceiverViewDistinguisher.IsPPT {F : PrimeOrderGroupFamily}
    (D : LSHPSIReceiverViewDistinguisher F) : Prop :=
  IsPPTOn (encReceiverViewInput F) encBool fun x ↦
    D x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

/-- **Real ROM game for $P_s$'s view (Privacy of $P_r$, `main.tex:580-584,627-628`)**:
given sender key `sk_s ← F.sampleExp n d` (drawn by $P_s$), receiver draws strictly nonzero key
`sk_r ← (ZMod (F.order d))ˣ`; the ROM assigns independent uniform group elements `v_u` to the
`distinctCount n` distinct signatures across $L_s \cup L_r$; $P_s$ sees its own key `sk_s`, the
hash table `v`, $L_r'[\ell] = sk_r \cdot v_{\mathrm{pat}_r[\ell]}$, and
$L_s''[\ell] = sk_r \cdot (sk_s \cdot v_{\mathrm{pat}_s[\ell]})$. -/
noncomputable def lshPsiReceiverLeakageRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (distinctCount : ℕ → ℕ) (pat_s pat_r : ℕ → List ℕ)
    (D : LSHPSIReceiverViewDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let sk_s ← ProbComp.eval (F.sampleExp n d)
  let sk_r ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let tuple ← F.multiDDHRealTupleLaw d (Fin (distinctCount n)) sk_r.val
  let pairs := List.ofFn tuple
  let hashTable := pairs.map Prod.fst
  let masked := pairs.map Prod.snd
  let L_r' := expandByPattern (0 : F.Carrier d) masked (pat_r n)
  let L_s'' := (expandByPattern (0 : F.Carrier d) masked (pat_s n)).map
    fun x ↦ (sk_s : ZMod (F.order d)) • x
  ProbComp.eval (D n d sk_s hashTable L_r' L_s'')

/-- **Ideal simulated ROM game for $P_s$'s view (given ONLY `sk_s` and the exact band-collision
and intersection pattern `(pat_s n, pat_r n)`)**: replaces `sk_r • v_u` by independent uniform
random group elements `r_u`, setting $L_r'[\ell] = r_{\mathrm{pat}_r[\ell]}$ and
$L_s''[\ell] = sk_s \cdot r_{\mathrm{pat}_s[\ell]}$. -/
noncomputable def lshPsiReceiverLeakageSimGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (distinctCount : ℕ → ℕ) (pat_s pat_r : ℕ → List ℕ)
    (D : LSHPSIReceiverViewDistinguisher F) (n : ℕ) : Game := do
  let d ← setup n
  let sk_s ← ProbComp.eval (F.sampleExp n d)
  let tuple ← F.multiDDHRandomTupleLaw d (Fin (distinctCount n))
  let pairs := List.ofFn tuple
  let hashTable := pairs.map Prod.fst
  let simMasked := pairs.map Prod.snd
  let L_r' := expandByPattern (0 : F.Carrier d) simMasked (pat_r n)
  let L_s'' := (expandByPattern (0 : F.Carrier d) simMasked (pat_s n)).map
    fun x ↦ (sk_s : ZMod (F.order d)) • x
  ProbComp.eval (D n d sk_s hashTable L_r' L_s'')

/-- **Sharp Repaired Receiver Privacy with Exact Band-Collision Leakage (`th:pprl`, Privacy of
$P_r$)**: under `F.DDH setup` (in the ROM), for arbitrary $B, R \ge 1$ and arbitrary datasets
$(D_s, D_r)$ with polynomial-time computable band-collision/intersection pattern
`(distinctCount, pat_s, pat_r)`, $P_s$'s real ROM view `(sk_s, hashTable, L_r', L_s'')` is
computationally indistinguishable from the ideal simulator knowing ONLY `(sk_s, pat_s, pat_r)`. -/
theorem lshPsi_receiver_leakagePrivacy_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {distinctCount : ℕ → ℕ} {pat_s pat_r : ℕ → List ℕ}
    (hDDH : DDH F setup)
    (hcount : ComputableInPolyTime distinctCount encUnary encUnary)
    (hpats_poly : ComputableInPolyTime pat_s encUnary (encList encUnary))
    (hpatr_poly : ComputableInPolyTime pat_r encUnary (encList encUnary)) :
    Game.Indistinguishable
      (lshPsiReceiverLeakageRealGame F setup distinctCount pat_s pat_r)
      (lshPsiReceiverLeakageSimGame F setup distinctCount pat_s pat_r)
      LSHPSIReceiverViewDistinguisher.IsPPT := by
  intro D hD
  let D' : LSHPSISenderViewDistinguisher F := fun n d pairs ↦ do
    let sk_s ← F.sampleExp n d
    let hashTable := pairs.map Prod.fst
    let masked := pairs.map Prod.snd
    let L_r' := expandByPattern (0 : F.Carrier d) masked (pat_r n)
    let L_s'' := (expandByPattern (0 : F.Carrier d) masked (pat_s n)).map
      fun x ↦ (sk_s : ZMod (F.order d)) • x
    D n d sk_s hashTable L_r' L_s''
  have hD'_ppt : D'.IsPPT := by
    let ES := Σ n : ℕ, Σ d : F.Desc, List (F.Carrier d × F.Carrier d)
    have hraw : ComputableInPolyTime
        (fun x : ES ↦ (x.1, x.2.1, encList (F.encCarrierPair x.2.1) x.2.2))
        (encSenderViewInput F) (encPair encUnary (encPair F.encDesc encBits)) :=
      (ComputableInPolyTime.id' (encIn := encSenderViewInput F)).of_enc_eq fun _ ↦ rfl
    have hn : ComputableInPolyTime (fun x : ES ↦ x.1) (encSenderViewInput F) encUnary :=
      (ComputableInPolyTime.fst _ _).comp hraw
    have hsnd := (ComputableInPolyTime.snd encUnary (encPair F.encDesc encBits)).comp hraw
    have hd : ComputableInPolyTime (fun x : ES ↦ x.2.1) (encSenderViewInput F) F.encDesc :=
      (ComputableInPolyTime.fst _ _).comp hsnd
    have hsample : IsPPTOn (encSenderViewInput F) encNat
        (fun x : ES ↦ F.sampleExp x.1 x.2.1) :=
      F.isPPTOn_sampleExp hn hd
    let EIn := encPair (encSenderViewInput F) encNat
    have hpost_prep : ComputableInPolyTime
        (fun p : ES × ℕ ↦
          let d := p.1.2.1
          let hashTable := p.1.2.2.map Prod.fst
          let masked := p.1.2.2.map Prod.snd
          let L_r' := expandByPattern (0 : F.Carrier d) masked (pat_r p.1.1)
          let L_s'' := (expandByPattern (0 : F.Carrier d) masked (pat_s p.1.1)).map
            fun x ↦ (p.2 : ZMod (F.order d)) • x
          (⟨p.1.1, d, p.2, hashTable, L_r', L_s''⟩ :
            Σ n : ℕ, Σ d : F.Desc,
              ℕ × List (F.Carrier d) × List (F.Carrier d) × List (F.Carrier d)))
        EIn (encReceiverViewInput F) := by
      have hp1 : ComputableInPolyTime (fun p : ES × ℕ ↦ p.1) EIn (encSenderViewInput F) :=
        ComputableInPolyTime.fst _ _
      have hsk : ComputableInPolyTime (fun p : ES × ℕ ↦ p.2) EIn encNat :=
        ComputableInPolyTime.snd _ _
      have hn' : ComputableInPolyTime (fun p : ES × ℕ ↦ p.1.1) EIn encUnary := hn.comp hp1
      have hd' : ComputableInPolyTime (fun p : ES × ℕ ↦ p.1.2.1) EIn F.encDesc := hd.comp hp1
      have hpairs_raw : ComputableInPolyTime
          (fun p : ES × ℕ ↦ encList (F.encCarrierPair p.1.2.1) p.1.2.2) EIn encBits :=
        ((ComputableInPolyTime.snd _ _).comp hsnd).comp hp1
      have hpairs_list : ComputableInPolyTime
          (fun p : ES × ℕ ↦
            p.1.2.2.map fun q ↦ (F.encode p.1.2.1 q.1, F.encode p.1.2.1 q.2))
          EIn (encList (encPair encBits encBits)) :=
        hpairs_raw.of_enc_eq fun p ↦ (F.encList_encCarrierPair p.1.2.1 p.1.2.2).symm
      have hproj1 : ComputableInPolyTime
          (fun z : Bool × (List Bool × List Bool) ↦ z.2.1)
          (encPair encBool (encPair encBits encBits)) encBits :=
        (ComputableInPolyTime.fst encBits encBits).comp
          (ComputableInPolyTime.snd encBool (encPair encBits encBits))
      have hproj2 : ComputableInPolyTime
          (fun z : Bool × (List Bool × List Bool) ↦ z.2.2)
          (encPair encBool (encPair encBits encBits)) encBits :=
        (ComputableInPolyTime.snd encBits encBits).comp
          (ComputableInPolyTime.snd encBool (encPair encBits encBits))
      have hhash_list : ComputableInPolyTime
          (fun p : ES × ℕ ↦ (p.1.2.2.map Prod.fst).map (F.encode p.1.2.1))
          EIn (encList encBits) := by
        refine (ComputableInPolyTime.mapWith hproj1
          (ComputableInPolyTime.const true) hpairs_list).of_enc_eq fun p ↦ ?_
        simp [List.map_map, Function.comp_def]
      have hmasked_list : ComputableInPolyTime
          (fun p : ES × ℕ ↦ (p.1.2.2.map Prod.snd).map (F.encode p.1.2.1))
          EIn (encList encBits) := by
        refine (ComputableInPolyTime.mapWith hproj2
          (ComputableInPolyTime.const true) hpairs_list).of_enc_eq fun p ↦ ?_
        simp [List.map_map, Function.comp_def]
      have hzero_enc : ComputableInPolyTime
          (fun p : ES × ℕ ↦ F.encode p.1.2.1 0) EIn encBits :=
        F.computableInPolyTime_encode_zero hd'
      have hget_step : ComputableInPolyTime
          (fun z : (List (List Bool) × List Bool) × ℕ ↦ z.1.1[z.2]?.getD z.1.2)
          (encPair (encPair (encList encBits) encBits) encUnary) encBits := by
        fun_prop
      have hLr_list : ComputableInPolyTime
          (fun p : ES × ℕ ↦
            (expandByPattern (0 : F.Carrier p.1.2.1)
              (p.1.2.2.map Prod.snd) (pat_r p.1.1)).map (F.encode p.1.2.1))
          EIn (encList encBits) := by
        refine (ComputableInPolyTime.mapWith hget_step
          (hmasked_list.prod hzero_enc) (hpatr_poly.comp hn')).of_enc_eq fun p ↦ ?_
        rw [map_expandByPattern]; rfl
      have hLs_unscaled : ComputableInPolyTime
          (fun p : ES × ℕ ↦
            (expandByPattern (0 : F.Carrier p.1.2.1)
              (p.1.2.2.map Prod.snd) (pat_s p.1.1)).map (F.encode p.1.2.1))
          EIn (encList encBits) := by
        refine (ComputableInPolyTime.mapWith hget_step
          (hmasked_list.prod hzero_enc) (hpats_poly.comp hn')).of_enc_eq fun p ↦ ?_
        rw [map_expandByPattern]; rfl
      have hLs_scaled : ComputableInPolyTime
          (fun p : ES × ℕ ↦
            ((expandByPattern (0 : F.Carrier p.1.2.1)
              (p.1.2.2.map Prod.snd) (pat_s p.1.1)).map
                fun x ↦ (p.2 : ZMod (F.order p.1.2.1)) • x).map (F.encode p.1.2.1))
          EIn (encList encBits) := by
        refine (ComputableInPolyTime.mapWith
          (f := fun z : (F.Desc × ℕ) × List Bool ↦ F.smul (z.1.1, z.1.2, z.2))
          (by fun_prop) (hd'.prod hsk) hLs_unscaled).of_enc_eq fun p ↦ ?_
        congr 1
        simp only [List.map_map, Function.comp_def]
        refine List.map_congr_left fun x _ ↦ ?_
        exact (F.smul_encode p.1.2.1 p.2 x).symm
      have hhash_enc : ComputableInPolyTime
          (fun p : ES × ℕ ↦ encCarrierList F p.1.2.1 (p.1.2.2.map Prod.fst)) EIn encBits :=
        hhash_list.of_enc_eq fun p ↦ encCarrierList_apply F p.1.2.1 _
      have hLr_enc : ComputableInPolyTime
          (fun p : ES × ℕ ↦
            encCarrierList F p.1.2.1
              (expandByPattern (0 : F.Carrier p.1.2.1)
                (p.1.2.2.map Prod.snd) (pat_r p.1.1))) EIn encBits :=
        hLr_list.of_enc_eq fun p ↦ encCarrierList_apply F p.1.2.1 _
      have hLs_enc : ComputableInPolyTime
          (fun p : ES × ℕ ↦
            encCarrierList F p.1.2.1
              ((expandByPattern (0 : F.Carrier p.1.2.1)
                (p.1.2.2.map Prod.snd) (pat_s p.1.1)).map
                  fun x ↦ (p.2 : ZMod (F.order p.1.2.1)) • x)) EIn encBits :=
        hLs_scaled.of_enc_eq fun p ↦ encCarrierList_apply F p.1.2.1 _
      exact (hn'.prod (hd'.prod (hsk.prod (hhash_enc.prod (hLr_enc.prod hLs_enc))))).of_enc_eq
        fun _ ↦ rfl
    exact (hsample.bind_pair (hD.preprocess hpost_prep)).congr fun _ ↦ rfl
  have hmulti := multiDDH_pairList_negligible hDDH hcount D' hD'_ppt
  have hord := hDDH.negligible_expected_inv_order
  have hbound : ∀ n,
      Game.advantage (lshPsiReceiverLeakageRealGame F setup distinctCount pat_s pat_r D n)
        (lshPsiReceiverLeakageSimGame F setup distinctCount pat_s pat_r D n) ≤
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        Game.advantage
          ((setup n).bind fun d ↦
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
              (F.multiDDHRealTupleLaw d (Fin (distinctCount n)) α).bind fun tuple ↦
                ProbComp.eval (D' n d (List.ofFn tuple)))
          ((setup n).bind fun d ↦
            (F.multiDDHRandomTupleLaw d (Fin (distinctCount n))).bind fun tuple ↦
              ProbComp.eval (D' n d (List.ofFn tuple))) := by
    intro n
    have hsim_eq : lshPsiReceiverLeakageSimGame F setup distinctCount pat_s pat_r D n =
        ((setup n).bind fun d ↦
          (F.multiDDHRandomTupleLaw d (Fin (distinctCount n))).bind fun tuple ↦
            ProbComp.eval (D' n d (List.ofFn tuple))) := by
      unfold lshPsiReceiverLeakageSimGame
      simp only [D', PMF.monad_bind_eq_bind, ProbComp.eval_bind]
      congr 1; funext d
      exact PMF.bind_comm _ _ _
    rw [hsim_eq]
    refine (Game.advantage_triangle _
      ((setup n).bind fun d ↦
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α ↦
          (F.multiDDHRealTupleLaw d (Fin (distinctCount n)) α).bind fun tuple ↦
            ProbComp.eval (D' n d (List.ofFn tuple))) _).trans ?_
    refine add_le_add ?_ le_rfl
    unfold lshPsiReceiverLeakageRealGame
    simp only [D', PMF.monad_bind_eq_bind, ProbComp.eval_bind]
    refine F.advantage_bind_le_expected_inv_order (setup n) _ _ fun d ↦ ?_
    rw [PMF.bind_comm (ProbComp.eval (F.sampleExp n d)) (PMF.uniformOfFintype (ZMod (F.order d))ˣ)]
    refine (advantage_uniformUnits_uniformZMod_le fun α ↦
      (ProbComp.eval (F.sampleExp n d)).bind fun sk_s ↦
        (F.multiDDHRealTupleLaw d (Fin (distinctCount n)) α).bind fun tuple ↦
          ProbComp.eval (D n d sk_s ((List.ofFn tuple).map Prod.fst)
            (expandByPattern 0 ((List.ofFn tuple).map Prod.snd) (pat_r n))
            ((expandByPattern 0 ((List.ofFn tuple).map Prod.snd) (pat_s n)).map
              fun x ↦ (sk_s : ZMod (F.order d)) • x))).trans_eq' ?_
    congr 1
    congr 1; funext α; exact PMF.bind_comm _ _ _
  negligible using hbound

/-- **Exact-Intersection Receiver Privacy for Collision-Free Single-Band / Exact DH-PSI**:
when $B = 1$ and neither $D_s$ nor $D_r$ has internal collisions, `pat_s n = List.range (N_s n)`
and `pat_r n` maps each receiver index either to its unique matching sender index (`< N_s n`) or
to a fresh index (`≥ N_s n`), so the ideal simulator depends ONLY on `(sk_s, intersection, N_r)`.
Direct specialization of `lshPsi_receiver_leakagePrivacy_of_ddh`. -/
theorem lshPsi_receiver_exactPrivacy_of_ddh {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {N_s distinctCount : ℕ → ℕ} {pat_r : ℕ → List ℕ}
    (hDDH : DDH F setup)
    (hNs : ComputableInPolyTime N_s encUnary encUnary)
    (hcount : ComputableInPolyTime distinctCount encUnary encUnary)
    (hpatr_poly : ComputableInPolyTime pat_r encUnary (encList encUnary)) :
    Game.Indistinguishable
      (lshPsiReceiverLeakageRealGame F setup distinctCount (fun n ↦ List.range (N_s n)) pat_r)
      (lshPsiReceiverLeakageSimGame F setup distinctCount (fun n ↦ List.range (N_s n)) pat_r)
      LSHPSIReceiverViewDistinguisher.IsPPT :=
  lshPsi_receiver_leakagePrivacy_of_ddh hDDH hcount (ComputableInPolyTime.range.comp hNs) hpatr_poly

end ComputationalDDHSecurity

end Papers.arxiv_2203_14284
