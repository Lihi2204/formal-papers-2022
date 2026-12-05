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

public import CslibFrontier.Crypto.Game
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Privacy-Preserving Record Linkage (PPRL) Definitions, Corollary 1, and Variants

Formalizes Section 3 (`sec:pprl`, `main.tex:457-544`), Appendix C's false-positive composition
(`main.tex:755`), and Section 4.1 (`sec:card`, `main.tex:636-648`) of Adir et al.,
*Privacy-preserving record linkage using local sensitive hash and private set intersection*
(`arXiv:2203.14284`).

## Main definitions

* `Papers.arxiv_2203_14284.pprlIdealOutput`: the ideal PPRL output
  $res = \{(s, Enc(r)) \mid s \in D_s, r \in D_r, I^\mu_t(s, r) = 1\}$ (`def:pprl`).
* `Papers.arxiv_2203_14284.TwoPartyProtocol`, `Papers.arxiv_2203_14284.PPRLCorrect`,
  `Papers.arxiv_2203_14284.PPRLPerfectPrivacy`, `Papers.arxiv_2203_14284.IsPPRL`:
  Definition 3 (`def:pprl`, `main.tex:475-485`).
* `Papers.arxiv_2203_14284.falsePositivePairs`,
  `Papers.arxiv_2203_14284.leakedReceiverRecords`,
  `Papers.arxiv_2203_14284.receiverLeakageFraction`: receiver leakage accounting for Corollary 1.
* `Papers.arxiv_2203_14284.revealingReceiverSet`,
  `Papers.arxiv_2203_14284.revealingSenderSet`, `Papers.arxiv_2203_14284.IsRevealingPPRL`:
  Definition 4 (Revealing PPRL, `def:rpprl`, `main.tex:495-505`).
* `Papers.arxiv_2203_14284.mutualPPRLSenderOutput`,
  `Papers.arxiv_2203_14284.mutualPPRLReceiverOutput`,
  `Papers.arxiv_2203_14284.IsMutualPPRL`: Definition 5 (Mutual PPRL, `def:mpprl`,
  `main.tex:511-525`).
* `Papers.arxiv_2203_14284.nPPRLIdealCount`, `Papers.arxiv_2203_14284.IsNPPRL`:
  Definition 6 (N-PPRL, `def:npprl`, `main.tex:531-541`).
* `Papers.arxiv_2203_14284.IntraInterPerm`, `Papers.arxiv_2203_14284.matchedRecordCount`:
  intra- and inter-record permutations for the N-PPRL construction (Section 4.1,
  `main.tex:642-647`).

## Main results

* `Papers.arxiv_2203_14284.corollary_pprl_leakage_bound`: Corollary 1 (`cor:priv`,
  `main.tex:487-489`) bounding $P_r$'s leaked fraction by $\tau \cdot |res| / N_r$.
* `Papers.arxiv_2203_14284.jaccard_lsh_composed_leakage_bound`: Appendix C composed
  false-positive rate bound $\tau \cdot \tau'$ (`main.tex:755`).
* `Papers.arxiv_2203_14284.revealingPPRL_decrypt_correct`: Section 3 revealing-PPRL
  construction via decryption of $u$ (`main.tex:508`).
* `Papers.arxiv_2203_14284.mutualPPRL_from_two_pprl`: Section 4.1 mutual PPRL from two runs
  of one-sided PPRL (`main.tex:640`).
* `Papers.arxiv_2203_14284.intraInterPerm_preserves_matchedRecordCount`: intra- and
  inter-record permutations preserve the count of matched sender records (`main.tex:642-647`).
* `Papers.arxiv_2203_14284.section41_flatPerm_ambiguous_example`: Section 4.1 distinguishing
  example (`main.tex:643-646`).
* `Papers.arxiv_2203_14284.matchedRecordCount_eq_nPPRLIdealCount_of_unique` and
  `Papers.arxiv_2203_14284.matchedRecordCount_lt_nPPRLIdealCount_example`: exact relation
  between matched-record count and Definition 6's matching-pair count $N_{s \cap r}$.
-/

public section

namespace Papers.arxiv_2203_14284

/-! ### Section 3: Definition 3 (PPRL) and Corollary 1 -/

section CorePPRL

variable {R C : Type*}

/-- The ideal PPRL output set
$res = \{(s, Enc(r)) \mid s \in D_s, r \in D_r, \mathrm{ind}(s, r) = 1\}$
from Definition 3 (`def:pprl`, `main.tex:481`). -/
def pprlIdealOutput [DecidableEq R] [DecidableEq C]
    (ind : R → R → ℕ) (enc : R → C) (D_s D_r : Finset R) : Finset (R × C) :=
  ((D_s ×ˢ D_r).filter fun p ↦ ind p.1 p.2 = 1).image fun p ↦ (p.1, enc p.2)

theorem mem_pprlIdealOutput_iff [DecidableEq R] [DecidableEq C]
    (ind : R → R → ℕ) (enc : R → C) (D_s D_r : Finset R) (s : R) (c : C) :
    (s, c) ∈ pprlIdealOutput ind enc D_s D_r ↔
      s ∈ D_s ∧ ∃ r ∈ D_r, ind s r = 1 ∧ enc r = c := by
  simp only [pprlIdealOutput, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨s', r'⟩, ⟨⟨hs', hr'⟩, hind⟩, rfl, rfl⟩
    exact ⟨hs', r', hr', hind, rfl⟩
  · rintro ⟨hs, r, hr, hind, rfl⟩
    exact ⟨(s, r), ⟨⟨hs, hr⟩, hind⟩, rfl, rfl⟩

/-- When `enc` is injective on `D_r`, `pprlIdealOutput` has the same cardinality as the set of
matching record pairs `{(s, r) ∈ D_s × D_r | ind s r = 1}`. -/
theorem card_pprlIdealOutput [DecidableEq R] [DecidableEq C]
    {ind : R → R → ℕ} {enc : R → C} {D_s D_r : Finset R}
    (henc : Set.InjOn enc (D_r : Set R)) :
    (pprlIdealOutput ind enc D_s D_r).card =
      ((D_s ×ˢ D_r).filter fun p ↦ ind p.1 p.2 = 1).card := by
  unfold pprlIdealOutput
  refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
  simp only [Prod.mk.injEq] at heq
  exact Prod.ext heq.1 (henc hp.1.2 hq.1.2 heq.2)

/-- A concrete randomized two-party linkage protocol on finite datasets `D_s, D_r : Finset R`,
recording the joint distribution of `(senderView, receiverView, senderOutput, receiverOutput)`. -/
@[ext] structure TwoPartyProtocol (R View_s View_r Out_s Out_r : Type*) where
  /-- Randomized execution mapping `(D_s, D_r)` to the joint distribution of both parties' views
  and outputs. -/
  exec : Finset R → Finset R → PMF (View_s × View_r × Out_s × Out_r)

/-- Correctness condition of Definition 3 (`def:pprl`, `main.tex:479-482`): on every execution in
the support, $P_s$ outputs `pprlIdealOutput ind enc D_s D_r`. -/
def PPRLCorrect [DecidableEq R] [DecidableEq C] {View_s View_r Out_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C)) Out_r)
    (ind : R → R → ℕ) (enc : R → C) : Prop :=
  ∀ D_s D_r : Finset R, ∀ t ∈ (P.exec D_s D_r).support,
    t.2.2.1 = pprlIdealOutput ind enc D_s D_r

/-- Perfect simulation-based semi-honest privacy for Definition 3 (`def:pprl`, `main.tex:483`):
$P_s$'s view is simulatable from `(D_s, res, |D_r|)`, and $P_r$'s view is simulatable from
`(D_r, |D_s|)`. -/
def PPRLPerfectPrivacy [DecidableEq R] [DecidableEq C] {View_s View_r Out_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C)) Out_r)
    (ind : R → R → ℕ) (enc : R → C) : Prop :=
  (∃ sim_s : Finset R → Finset (R × C) → ℕ → PMF View_s,
    ∀ D_s D_r : Finset R,
      (P.exec D_s D_r).map Prod.fst =
        sim_s D_s (pprlIdealOutput ind enc D_s D_r) D_r.card) ∧
  (∃ sim_r : Finset R → ℕ → PMF View_r,
    ∀ D_s D_r : Finset R,
      (P.exec D_s D_r).map (fun t ↦ t.2.1) = sim_r D_r D_s.card)

/-- **Definition 3 (PPRL)** (`def:pprl`, `main.tex:475-485`): a protocol satisfying both PPRL
correctness and PPRL privacy. -/
def IsPPRL [DecidableEq R] [DecidableEq C] {View_s View_r Out_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C)) Out_r)
    (ind : R → R → ℕ) (enc : R → C) : Prop :=
  PPRLCorrect P ind enc ∧ PPRLPerfectPrivacy P ind enc

/-! #### Corollary 1 (`cor:priv`, `main.tex:487-489`): Receiver Leakage Bound -/

/-- The reported matching pairs `{(s, r) ∈ D_s × D_r | ind s r = 1}`. -/
def reportedMatchPairs (ind : R → R → ℕ) (D_s D_r : Finset R) :
    Finset (R × R) :=
  (D_s ×ˢ D_r).filter fun p ↦ ind p.1 p.2 = 1

/-- The false-positive reported pairs: reported matches `(s, r)` whose records do not represent
the same underlying entity (`main.tex:473`). -/
def falsePositivePairs (ind : R → R → ℕ) (sameEntity : R → R → Prop)
    [DecidableRel sameEntity] (D_s D_r : Finset R) : Finset (R × R) :=
  (reportedMatchPairs ind D_s D_r).filter fun p ↦ ¬ sameEntity p.1 p.2

/-- The distinct records of $P_r$'s dataset $D_r$ exposed via at least one false-positive match. -/
def leakedReceiverRecords [DecidableEq R] (ind : R → R → ℕ) (sameEntity : R → R → Prop)
    [DecidableRel sameEntity] (D_s D_r : Finset R) : Finset R :=
  (falsePositivePairs ind sameEntity D_s D_r).image Prod.snd

/-- The fraction of $P_r$'s dataset $D_r$ leaked through false-positive matches. -/
noncomputable def receiverLeakageFraction [DecidableEq R] (ind : R → R → ℕ)
    (sameEntity : R → R → Prop) [DecidableRel sameEntity] (D_s D_r : Finset R) : ℝ :=
  ((leakedReceiverRecords ind sameEntity D_s D_r).card : ℝ) / (D_r.card : ℝ)

/-- **Corollary 1** (`cor:priv`, `main.tex:487-489`): if `enc` is injective on $D_r$ (so
$|res| = |\mathrm{reportedMatchPairs}|$), $D_r$ is nonempty ($N_r > 0$), and the false-positive
rate among reported matches is bounded by $\tau$ (`|FP| ≤ τ * |reported|`), then the leaked
fraction of $P_r$'s records is bounded by $\tau \cdot \frac{|res|}{N_r}$. -/
theorem corollary_pprl_leakage_bound [DecidableEq R] [DecidableEq C]
    {ind : R → R → ℕ} {enc : R → C} {sameEntity : R → R → Prop} [DecidableRel sameEntity]
    {D_s D_r : Finset R} {τ : ℝ}
    (hDr : D_r.Nonempty)
    (henc : Set.InjOn enc (D_r : Set R))
    (hfp : ((falsePositivePairs ind sameEntity D_s D_r).card : ℝ) ≤
      τ * ((reportedMatchPairs ind D_s D_r).card : ℝ)) :
    receiverLeakageFraction ind sameEntity D_s D_r ≤
      τ * ((pprlIdealOutput ind enc D_s D_r).card : ℝ) / (D_r.card : ℝ) := by
  have hNr_pos : (0 : ℝ) < (D_r.card : ℝ) := Nat.cast_pos.2 hDr.card_pos
  have hle_img : (leakedReceiverRecords ind sameEntity D_s D_r).card ≤
      (falsePositivePairs ind sameEntity D_s D_r).card :=
    Finset.card_image_le
  have hres : (pprlIdealOutput ind enc D_s D_r).card =
      (reportedMatchPairs ind D_s D_r).card :=
    card_pprlIdealOutput henc
  unfold receiverLeakageFraction
  rw [hres]
  refine div_le_div_of_nonneg_right ?_ hNr_pos.le
  exact (Nat.cast_le.2 hle_img).trans hfp

/-- Appendix C (`sec:jaccard`, `main.tex:755`): when the Jaccard-based matcher has false-positive
proportion at most $\tau$ on high-Jaccard pairs, and LSH-over-Jaccard has false-positive
proportion at most $\tau'$ among LSH-reported matches, the proportion of non-same-entity pairs
among all LSH matches whose Jaccard index is also below threshold is bounded by the product
$\tau \cdot \tau'$ (and the total LSH false-positive fraction is at most $\tau + \tau'$). -/
theorem jaccard_lsh_composed_leakage_bound {n_all n_lowJ n_fp_highJ n_fp_lowJ : ℕ}
    {τ τ' : ℝ}
    (hτ : 0 ≤ τ)
    (hlow : (n_lowJ : ℝ) ≤ τ' * (n_all : ℝ))
    (hfp_low : (n_fp_lowJ : ℝ) ≤ τ * (n_lowJ : ℝ))
    (hfp_high : (n_fp_highJ : ℝ) ≤ τ * (n_all : ℝ)) :
    (n_fp_lowJ : ℝ) ≤ (τ * τ') * (n_all : ℝ) ∧
      ((n_fp_highJ + n_fp_lowJ : ℕ) : ℝ) ≤ (τ + τ * τ') * (n_all : ℝ) := by
  have h1 : (n_fp_lowJ : ℝ) ≤ (τ * τ') * (n_all : ℝ) := by
    calc (n_fp_lowJ : ℝ) ≤ τ * (n_lowJ : ℝ) := hfp_low
      _ ≤ τ * (τ' * (n_all : ℝ)) := mul_le_mul_of_nonneg_left hlow hτ
      _ = (τ * τ') * (n_all : ℝ) := by ring
  refine ⟨h1, ?_⟩
  push_cast
  linarith

/-- Non-vacuity witness for Corollary 1 (`corollary_pprl_leakage_bound`): 4 receiver records,
2 reported matches (1 true positive, 1 false positive), $\tau = 1/2$, yielding exact leakage
fraction $1/4 = (1/2) \cdot (2 / 4)$. -/
theorem corollary_pprl_leakage_bound_nonvacuous :
    let D_s : Finset ℕ := {1, 2}
    let D_r : Finset ℕ := {1, 3, 4, 5}
    let ind : ℕ → ℕ → ℕ := fun s r ↦ if (s = 1 ∧ r = 1) ∨ (s = 2 ∧ r = 3) then 1 else 0
    let sameEntity : ℕ → ℕ → Prop := fun s r ↦ s = r
    receiverLeakageFraction ind sameEntity D_s D_r = 1 / 4 ∧
      receiverLeakageFraction ind sameEntity D_s D_r ≤
        (1 / 2 : ℝ) * ((pprlIdealOutput ind id D_s D_r).card : ℝ) / (D_r.card : ℝ) := by
  intro D_s D_r ind sameEntity
  have hle : receiverLeakageFraction ind sameEntity D_s D_r ≤
      (1 / 2 : ℝ) * ((pprlIdealOutput ind id D_s D_r).card : ℝ) / (D_r.card : ℝ) := by
    refine corollary_pprl_leakage_bound (by decide) (fun _ _ _ _ h ↦ h) ?_
    have hfp : (falsePositivePairs ind sameEntity D_s D_r).card = 1 := by decide
    have hrep : (reportedMatchPairs ind D_s D_r).card = 2 := by decide
    rw [hfp, hrep]
    norm_num
  refine ⟨?_, hle⟩
  unfold receiverLeakageFraction
  have hleak : (leakedReceiverRecords ind sameEntity D_s D_r).card = 1 := by decide
  have hcard : D_r.card = 4 := by decide
  rw [hleak, hcard]
  norm_num

/-! ### Section 3 & Section 4.1: Definitions 4–6 (Revealing, Mutual, and N-PPRL) -/

/-- The encrypted-record projection $u = \{Enc(r) \mid (s, Enc(r)) \in res\}$ learned by $P_r$ in
Definition 4 (Revealing PPRL, `def:rpprl`, `main.tex:499`). -/
def revealingReceiverSet [DecidableEq C] (res : Finset (R × C)) : Finset C :=
  res.image Prod.snd

/-- The revealed plaintext-ciphertext set $res' = \{(r, Enc(r)) \mid (s, Enc(r)) \in res\}$
learned by $P_s$ in Definition 4 (Revealing PPRL, `def:rpprl`, `main.tex:503`). -/
def revealingSenderSet [DecidableEq R] [DecidableEq C]
    (dec : C → R) (res : Finset (R × C)) : Finset (R × C) :=
  res.image fun p ↦ (dec p.2, p.2)

/-- **Definition 4 (Revealing PPRL)** (`def:rpprl`, `main.tex:495-505`): correctness of the
revealing extension where $P_r$ learns $u$ and $P_s$ learns `(res, res')`. -/
def IsRevealingPPRLCorrect [DecidableEq R] [DecidableEq C] {View_s View_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C) × Finset (R × C)) (Finset C))
    (ind : R → R → ℕ) (enc : R → C) (dec : C → R) : Prop :=
  ∀ D_s D_r : Finset R, ∀ t ∈ (P.exec D_s D_r).support,
    let res := pprlIdealOutput ind enc D_s D_r
    t.2.2.1 = (res, revealingSenderSet dec res) ∧ t.2.2.2 = revealingReceiverSet res

/-- Perfect simulation-based privacy for Definition 4 (Revealing PPRL, `def:rpprl`,
`main.tex:495-505`): $P_s$'s view is simulatable from `(D_s, res, res', |D_r|)` and $P_r$'s view
from `(D_r, u, |D_s|)`. -/
def RevealingPPRLPerfectPrivacy [DecidableEq R] [DecidableEq C] {View_s View_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C) × Finset (R × C)) (Finset C))
    (ind : R → R → ℕ) (enc : R → C) (dec : C → R) : Prop :=
  (∃ sim_s : Finset R → Finset (R × C) → Finset (R × C) → ℕ → PMF View_s,
    ∀ D_s D_r : Finset R,
      let res := pprlIdealOutput ind enc D_s D_r
      (P.exec D_s D_r).map Prod.fst = sim_s D_s res (revealingSenderSet dec res) D_r.card) ∧
  (∃ sim_r : Finset R → Finset C → ℕ → PMF View_r,
    ∀ D_s D_r : Finset R,
      let res := pprlIdealOutput ind enc D_s D_r
      (P.exec D_s D_r).map (fun t ↦ t.2.1) = sim_r D_r (revealingReceiverSet res) D_s.card)

/-- **Definition 4 (Revealing PPRL)** (`def:rpprl`, `main.tex:495-505`). -/
def IsRevealingPPRL [DecidableEq R] [DecidableEq C] {View_s View_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C) × Finset (R × C)) (Finset C))
    (ind : R → R → ℕ) (enc : R → C) (dec : C → R) : Prop :=
  IsRevealingPPRLCorrect P ind enc dec ∧ RevealingPPRLPerfectPrivacy P ind enc dec

/-- Section 3 revealing-PPRL construction (`main.tex:508`): when $P_s$ sends
$u = \mathrm{revealingReceiverSet}\;res$ to $P_r$ and $P_r$ decrypts each ciphertext $c \in u$
using `dec` (left-inverse to `enc` on $D_r$), the resulting set
`{(dec c, c) | c ∈ u}` equals `revealingSenderSet dec res` and contains precisely
`{(r, enc r) | r ∈ D_r, ∃ s ∈ D_s, ind s r = 1}`. -/
theorem revealingPPRL_decrypt_correct [DecidableEq R] [DecidableEq C]
    {ind : R → R → ℕ} {enc : R → C} {dec : C → R}
    {D_s D_r : Finset R} (hdec : ∀ r ∈ D_r, dec (enc r) = r) :
    let res := pprlIdealOutput ind enc D_s D_r
    (revealingReceiverSet res).image (fun c ↦ (dec c, c)) = revealingSenderSet dec res ∧
      ∀ r c, (r, c) ∈ revealingSenderSet dec res ↔
        r ∈ D_r ∧ c = enc r ∧ ∃ s ∈ D_s, ind s r = 1 := by
  intro res
  constructor
  · ext ⟨r, c⟩
    simp only [revealingReceiverSet, revealingSenderSet, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨c', ⟨p, hp, rfl⟩, rfl, rfl⟩
      exact ⟨p, hp, rfl, rfl⟩
    · rintro ⟨p, hp, rfl, rfl⟩
      exact ⟨p.2, ⟨p, hp, rfl⟩, rfl, rfl⟩
  · intro r c
    simp only [revealingSenderSet, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s, c'⟩, hmem, rfl, rfl⟩
      rw [mem_pprlIdealOutput_iff] at hmem
      obtain ⟨hs, r', hr', hind, rfl⟩ := hmem
      have hd : dec (enc r') = r' := hdec r' hr'
      simpa [hd] using show r' ∈ D_r ∧ enc r' = enc r' ∧ ∃ s ∈ D_s, ind s r' = 1 from
        ⟨hr', rfl, s, hs, hind⟩
    · rintro ⟨hr, rfl, s, hs, hind⟩
      refine ⟨(s, enc r), (mem_pprlIdealOutput_iff ind enc D_s D_r s (enc r)).2
        ⟨hs, r, hr, hind, rfl⟩, hdec r hr, rfl⟩

/-- Mutual PPRL sender output $res_s$ (`def:mpprl`, `main.tex:517`). -/
def mutualPPRLSenderOutput [DecidableEq R] [DecidableEq C]
    (ind : R → R → ℕ) (enc_r : R → C) (D_s D_r : Finset R) : Finset (R × C) :=
  pprlIdealOutput ind enc_r D_s D_r

/-- Mutual PPRL receiver output $res_r$ (`def:mpprl`, `main.tex:520`). -/
def mutualPPRLReceiverOutput [DecidableEq R] [DecidableEq C]
    (ind : R → R → ℕ) (enc_s : R → C) (D_s D_r : Finset R) : Finset (R × C) :=
  ((D_s ×ˢ D_r).filter fun p ↦ ind p.1 p.2 = 1).image fun p ↦ (p.2, enc_s p.1)

/-- **Definition 5 (Mutual PPRL)** (`def:mpprl`, `main.tex:511-525`): correctness condition for
mutual PPRL. -/
def IsMutualPPRLCorrect [DecidableEq R] [DecidableEq C] {View_s View_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C)) (Finset (R × C)))
    (ind : R → R → ℕ) (enc_s enc_r : R → C) : Prop :=
  ∀ D_s D_r : Finset R, ∀ t ∈ (P.exec D_s D_r).support,
    t.2.2.1 = mutualPPRLSenderOutput ind enc_r D_s D_r ∧
      t.2.2.2 = mutualPPRLReceiverOutput ind enc_s D_s D_r

/-- Perfect simulation-based privacy for Definition 5 (Mutual PPRL, `def:mpprl`,
`main.tex:523`): $P_s$ learns only `(res_s, |D_r|)` and $P_r$ learns only `(res_r, |D_s|)`. -/
def MutualPPRLPerfectPrivacy [DecidableEq R] [DecidableEq C] {View_s View_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C)) (Finset (R × C)))
    (ind : R → R → ℕ) (enc_s enc_r : R → C) : Prop :=
  (∃ sim_s : Finset R → Finset (R × C) → ℕ → PMF View_s,
    ∀ D_s D_r : Finset R,
      (P.exec D_s D_r).map Prod.fst =
        sim_s D_s (mutualPPRLSenderOutput ind enc_r D_s D_r) D_r.card) ∧
  (∃ sim_r : Finset R → Finset (R × C) → ℕ → PMF View_r,
    ∀ D_s D_r : Finset R,
      (P.exec D_s D_r).map (fun t ↦ t.2.1) =
        sim_r D_r (mutualPPRLReceiverOutput ind enc_s D_s D_r) D_s.card)

/-- **Definition 5 (Mutual PPRL)** (`def:mpprl`, `main.tex:511-525`). -/
def IsMutualPPRL [DecidableEq R] [DecidableEq C] {View_s View_r : Type*}
    (P : TwoPartyProtocol R View_s View_r (Finset (R × C)) (Finset (R × C)))
    (ind : R → R → ℕ) (enc_s enc_r : R → C) : Prop :=
  IsMutualPPRLCorrect P ind enc_s enc_r ∧ MutualPPRLPerfectPrivacy P ind enc_s enc_r

/-- Section 4.1 (`sec:card`, `main.tex:640`): for any symmetric similarity indicator
(`∀ s r, ind s r = ind r s`), running a one-sided PPRL protocol twice — once from $(P_s, P_r)$
with `enc_r` and once from $(P_r, P_s)$ with `enc_s` — yields the exact Mutual PPRL outputs
$(res_s, res_r)$. -/
theorem mutualPPRL_from_two_pprl [DecidableEq R] [DecidableEq C]
    {ind : R → R → ℕ} (hsym : ∀ s r, ind s r = ind r s)
    (enc_s enc_r : R → C) (D_s D_r : Finset R) :
    pprlIdealOutput ind enc_r D_s D_r = mutualPPRLSenderOutput ind enc_r D_s D_r ∧
      pprlIdealOutput ind enc_s D_r D_s = mutualPPRLReceiverOutput ind enc_s D_s D_r := by
  refine ⟨rfl, ?_⟩
  ext ⟨r, c⟩
  simp only [pprlIdealOutput, mutualPPRLReceiverOutput, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨r', s'⟩, ⟨⟨hr', hs'⟩, hind⟩, rfl, rfl⟩
    exact ⟨(s', r'), ⟨⟨hs', hr'⟩, by rwa [hsym]⟩, rfl, rfl⟩
  · rintro ⟨⟨s', r'⟩, ⟨⟨hs', hr'⟩, hind⟩, rfl, rfl⟩
    exact ⟨(r', s'), ⟨⟨hr', hs'⟩, by rwa [hsym]⟩, rfl, rfl⟩

/-- **Definition 6 (N-PPRL)** ideal output $N_{s \cap r} = |\{(s, r) \in D_s \times D_r \mid
I^\mu_t(s, r) = 1\}|$ (`def:npprl`, `main.tex:537`). -/
def nPPRLIdealCount (ind : R → R → ℕ) (D_s D_r : Finset R) : ℕ :=
  ((D_s ×ˢ D_r).filter fun p ↦ ind p.1 p.2 = 1).card

/-- Correctness condition of Definition 6 (N-PPRL, `def:npprl`, `main.tex:535-538`). -/
def IsNPPRLCorrect {View_s View_r Out_r : Type*}
    (P : TwoPartyProtocol R View_s View_r ℕ Out_r) (ind : R → R → ℕ) : Prop :=
  ∀ D_s D_r : Finset R, ∀ t ∈ (P.exec D_s D_r).support,
    t.2.2.1 = nPPRLIdealCount ind D_s D_r

/-- Perfect simulation-based privacy for Definition 6 (N-PPRL, `def:npprl`, `main.tex:539`):
$P_s$ learns only `(N_{s ∩ r}, |D_r|)` and $P_r$ learns only `|D_s|`. -/
def NPPRLPerfectPrivacy {View_s View_r Out_r : Type*}
    (P : TwoPartyProtocol R View_s View_r ℕ Out_r) (ind : R → R → ℕ) : Prop :=
  (∃ sim_s : Finset R → ℕ → ℕ → PMF View_s,
    ∀ D_s D_r : Finset R,
      (P.exec D_s D_r).map Prod.fst = sim_s D_s (nPPRLIdealCount ind D_s D_r) D_r.card) ∧
  (∃ sim_r : Finset R → ℕ → PMF View_r,
    ∀ D_s D_r : Finset R,
      (P.exec D_s D_r).map (fun t ↦ t.2.1) = sim_r D_r D_s.card)

/-- **Definition 6 (N-PPRL)** (`def:npprl`, `main.tex:531-541`). -/
def IsNPPRL {View_s View_r Out_r : Type*}
    (P : TwoPartyProtocol R View_s View_r ℕ Out_r) (ind : R → R → ℕ) : Prop :=
  IsNPPRLCorrect P ind ∧ NPPRLPerfectPrivacy P ind

/-- Non-vacuity witness showing Definitions 3–6 (`IsPPRL`, `IsRevealingPPRL`, `IsMutualPPRL`,
`IsNPPRL`) are each satisfiable by their respective ideal two-party functionalities. -/
theorem pprl_definitions_nonvacuous (ind : ℕ → ℕ → ℕ) :
    (∃ P : TwoPartyProtocol ℕ (Finset (ℕ × ℕ) × ℕ) ℕ (Finset (ℕ × ℕ)) Unit, IsPPRL P ind id) ∧
    (∃ P : TwoPartyProtocol ℕ ((Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) × ℕ) (Finset ℕ × ℕ)
      (Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) (Finset ℕ), IsRevealingPPRL P ind id id) ∧
    (∃ P : TwoPartyProtocol ℕ (Finset (ℕ × ℕ) × ℕ) (Finset (ℕ × ℕ) × ℕ)
      (Finset (ℕ × ℕ)) (Finset (ℕ × ℕ)), IsMutualPPRL P ind id id) ∧
    (∃ P : TwoPartyProtocol ℕ (ℕ × ℕ) ℕ ℕ Unit, IsNPPRL P ind) := by
  refine ⟨⟨⟨fun D_s D_r ↦ PMF.pure ((pprlIdealOutput ind id D_s D_r, D_r.card), D_s.card,
      pprlIdealOutput ind id D_s D_r, ())⟩, ?_, ?_⟩,
    ⟨⟨fun D_s D_r ↦
      let res := pprlIdealOutput ind id D_s D_r
      PMF.pure (((res, revealingSenderSet id res), D_r.card),
        (revealingReceiverSet res, D_s.card), (res, revealingSenderSet id res),
        revealingReceiverSet res)⟩, ?_, ?_⟩,
    ⟨⟨fun D_s D_r ↦
      PMF.pure ((mutualPPRLSenderOutput ind id D_s D_r, D_r.card),
        (mutualPPRLReceiverOutput ind id D_s D_r, D_s.card),
        mutualPPRLSenderOutput ind id D_s D_r, mutualPPRLReceiverOutput ind id D_s D_r)⟩, ?_, ?_⟩,
    ⟨⟨fun D_s D_r ↦ PMF.pure ((nPPRLIdealCount ind D_s D_r, D_r.card), D_s.card,
      nPPRLIdealCount ind D_s D_r, ())⟩, ?_, ?_⟩⟩
  · intro D_s D_r t ht
    rw [PMF.mem_support_pure_iff] at ht
    subst ht; rfl
  · exact ⟨⟨fun _ res nr ↦ PMF.pure (res, nr), fun _ _ ↦ by simp [PMF.pure_map]⟩,
      ⟨fun _ ns ↦ PMF.pure ns, fun _ _ ↦ by simp [PMF.pure_map]⟩⟩
  · intro D_s D_r t ht
    rw [PMF.mem_support_pure_iff] at ht
    subst ht; exact ⟨rfl, rfl⟩
  · exact ⟨⟨fun _ res res' nr ↦ PMF.pure ((res, res'), nr), fun _ _ ↦ by simp [PMF.pure_map]⟩,
      ⟨fun _ u ns ↦ PMF.pure (u, ns), fun _ _ ↦ by simp [PMF.pure_map]⟩⟩
  · intro D_s D_r t ht
    rw [PMF.mem_support_pure_iff] at ht
    subst ht; exact ⟨rfl, rfl⟩
  · exact ⟨⟨fun _ rs nr ↦ PMF.pure (rs, nr), fun _ _ ↦ by simp [PMF.pure_map]⟩,
      ⟨fun _ rr ns ↦ PMF.pure (rr, ns), fun _ _ ↦ by simp [PMF.pure_map]⟩⟩
  · intro D_s D_r t ht
    rw [PMF.mem_support_pure_iff] at ht
    subst ht; rfl
  · exact ⟨⟨fun _ cnt nr ↦ PMF.pure (cnt, nr), fun _ _ ↦ by simp [PMF.pure_map]⟩,
      ⟨fun _ ns ↦ PMF.pure ns, fun _ _ ↦ by simp [PMF.pure_map]⟩⟩

end CorePPRL

/-! ### Section 4.1: N-PPRL Intra- and Inter-Record Permutations (`main.tex:642-647`) -/

section NPPRLPermutations

/-- An intra- and inter-record permutation on $N$ blocks of $B$ band signatures
(`main.tex:642-647`): `intra` permutes the $N$ record blocks while keeping each block of $B$
signatures together, and `inter i` independently permutes the $B$ signatures inside block `i`. -/
@[ext] structure IntraInterPerm (N B : ℕ) where
  /-- Permutation across the $N$ record blocks. -/
  intra : Equiv.Perm (Fin N)
  /-- Per-record permutation across the $B$ band positions inside each block. -/
  inter : Fin N → Equiv.Perm (Fin B)

/-- The bijection on `Fin N × Fin B` induced by an `IntraInterPerm`. -/
def IntraInterPerm.toEquiv {N B : ℕ} (σ : IntraInterPerm N B) :
    Equiv.Perm (Fin N × Fin B) where
  toFun p := (σ.intra p.1, σ.inter p.1 p.2)
  invFun p := (σ.intra.symm p.1, (σ.inter (σ.intra.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The number of records $i \in \mathrm{Fin}\,N$ whose block of $B$ band-match indicators
contains at least one `1` (`main.tex:599,642-647`). -/
def matchedRecordCount {N B : ℕ} (M : Fin N × Fin B → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ ∃ j : Fin B, M (i, j) = 1).card

/-- Applying any intra- and inter-record permutation to the encrypted band-signature array
preserves the count of matched sender records (`main.tex:642-647`). -/
theorem intraInterPerm_preserves_matchedRecordCount {N B : ℕ}
    (σ : IntraInterPerm N B) (M : Fin N × Fin B → ℕ) :
    matchedRecordCount (fun p ↦ M (σ.toEquiv p)) = matchedRecordCount M := by
  unfold matchedRecordCount
  refine Finset.card_bij (fun i _ ↦ σ.intra i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨j, hj⟩ := hi
    exact ⟨σ.inter i j, hj⟩
  · intro i₁ _ i₂ _ h
    exact σ.intra.injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨j', hj'⟩ := hk
    refine ⟨σ.intra.symm k, ?_, σ.intra.apply_symm_apply k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(σ.inter (σ.intra.symm k)).symm j', ?_⟩
    simpa [IntraInterPerm.toEquiv] using hj'

/-- Section 4.1 distinguishing example (`main.tex:643-646`): two match matrices over `N = 2`
records and `B = 2` bands — Case 1 (`|LSH(s₁) ∩ LSH(r₁)| = 1` and `|LSH(s₂) ∩ LSH(r₂)| = 1`)
vs. Case 2 (`|LSH(s₁) ∩ LSH(r₁)| = 2` and `|LSH(s₂) ∩ LSH(r₂)| = 0`) — have identical flat sums
(`2 = 2`) and are related by a flat permutation of `Fin 2 × Fin 2`, yet have distinct
block-grouped matched-record counts (`2 ≠ 1`). -/
theorem section41_flatPerm_ambiguous_example :
    let M₁ : Fin 2 × Fin 2 → ℕ := fun p ↦ if p.2 = 0 then 1 else 0
    let M₂ : Fin 2 × Fin 2 → ℕ := fun p ↦ if p.1 = 0 then 1 else 0
    (∑ p : Fin 2 × Fin 2, M₁ p) = (∑ p : Fin 2 × Fin 2, M₂ p) ∧
      (∃ τ : Equiv.Perm (Fin 2 × Fin 2), ∀ p, M₁ (τ p) = M₂ p) ∧
      matchedRecordCount M₁ = 2 ∧ matchedRecordCount M₂ = 1 := by
  intro M₁ M₂
  refine ⟨by decide, ⟨Equiv.prodComm (Fin 2) (Fin 2), fun p ↦ rfl⟩, by decide, by decide⟩

/-- When every sender record $s \in D_s$ matches at most one receiver record $r \in D_r$
(1-to-1 entity linkage), the number of matched sender records equals Definition 6's matching-pair
count $N_{s \cap r}$. -/
theorem matchedRecordCount_eq_nPPRLIdealCount_of_unique {R : Type*}
    {ind : R → R → ℕ} {D_s D_r : Finset R}
    (huniq : ∀ s ∈ D_s, ∀ r₁ ∈ D_r, ∀ r₂ ∈ D_r, ind s r₁ = 1 → ind s r₂ = 1 → r₁ = r₂) :
    (D_s.filter fun s ↦ ∃ r ∈ D_r, ind s r = 1).card = nPPRLIdealCount ind D_s D_r := by
  unfold nPPRLIdealCount
  refine Finset.card_bij' (fun s hs ↦ (s, Classical.choose (Finset.mem_filter.1 hs).2))
    (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro s hs
    have hs' := Finset.mem_filter.1 hs
    have hspec := Classical.choose_spec hs'.2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs'.1, hspec.1⟩, hspec.2⟩
  · intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hprod := Finset.mem_product.1 hp'.1
    exact Finset.mem_filter.2 ⟨hprod.1, ⟨p.2, hprod.2, hp'.2⟩⟩
  · intro s _
    rfl
  · intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hprod := Finset.mem_product.1 hp'.1
    have hmem : p.1 ∈ D_s.filter fun s ↦ ∃ r ∈ D_r, ind s r = 1 :=
      Finset.mem_filter.2 ⟨hprod.1, ⟨p.2, hprod.2, hp'.2⟩⟩
    have hspec := Classical.choose_spec (Finset.mem_filter.1 hmem).2
    exact Prod.ext rfl (huniq p.1 hprod.1 _ hspec.1 p.2 hprod.2 hspec.2 hp'.2)

/-- Conversely, when one sender record matches two distinct receiver records, the matched-sender
record count (`1`) strictly undercounts Definition 6's matching-pair count $N_{s \cap r}$ (`2`).
-/
theorem matchedRecordCount_lt_nPPRLIdealCount_example :
    let D_s : Finset ℕ := {0}
    let D_r : Finset ℕ := {1, 2}
    let ind : ℕ → ℕ → ℕ := fun _ _ ↦ 1
    (D_s.filter fun s ↦ ∃ r ∈ D_r, ind s r = 1).card = 1 ∧
      nPPRLIdealCount ind D_s D_r = 2 := by
  decide

end NPPRLPermutations

end Papers.arxiv_2203_14284
