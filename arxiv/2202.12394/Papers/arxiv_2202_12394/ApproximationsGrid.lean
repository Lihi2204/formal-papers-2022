module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitri Martila, Stefan Groote, "Evaluation
   of the Gauss integral", arXiv:2202.12394 (v2), https://arxiv.org/abs/2202.12394, DOI:
   https://doi.org/10.3390/stats5020032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12394.Defs

import Papers.arxiv_2202_12394.BasicConcepts

/-!
# Certified Partition Grid and Fixed-Point Verifier for Eq. (12) / Eq. (18)

This module implements the tail-recursive natural-number fixed-point Taylor verifier and the
171-interval partition cover of $[2 \cdot 10^{-4}, 4]$ used to certify the Section 3/4 error bound
$\lvert P(t) - P(1.01, 1.23345, t) \rvert < 0.00024$ (`gauss.tex` Eq. (12) and Eq. (18)) in
`Papers/arxiv-2202.12394/Approximations.lean`.

## Main declarations

- `Papers.«arxiv-2202.12394».eq14ExpNegBounds` and
  `Papers.«arxiv-2202.12394».eq14ExpNegBounds_sound`
- `Papers.«arxiv-2202.12394».eq14ProbBounds` and
  `Papers.«arxiv-2202.12394».eq14ProbBounds_sound`
- `Papers.«arxiv-2202.12394».eq14CheckWit` and
  `Papers.«arxiv-2202.12394».eq14CheckWit_spec`
- `Papers.«arxiv-2202.12394».exists_eq14Wit_mem_Icc`
-/

public section

namespace Papers.arxiv_2202_12394

open MeasureTheory ProbabilityTheory Real Set

/-! ### Computable fixed-point parameters and evaluators -/

/-- Fixed-point scaling factor $10^{10}$ used for the Eq. (12) / Eq. (18) verifier. -/
def eq14ScaleS : ℕ := 10 ^ 10

theorem eq14ScaleS_def : eq14ScaleS = 10 ^ 10 := by rfl

/-- Scaled lower bound $\lfloor \sqrt{2/\pi} \cdot 10^{10} \rfloor = 7978845608$. -/
def eq14CLoS : ℕ := 7978845608

theorem eq14CLoS_def : eq14CLoS = 7978845608 := by rfl

/-- Scaled upper bound $\lceil \sqrt{2/\pi} \cdot 10^{10} \rceil = 7978845609$. -/
def eq14CHiS : ℕ := 7978845609

theorem eq14CHiS_def : eq14CHiS = 7978845609 := by rfl

/-- Exact numerator $10201$ of $k_1^2 = 1.01^2 = 10201 / 10000$. -/
def eq14K1Num : ℕ := 10201

theorem eq14K1Num_def : eq14K1Num = 10201 := by rfl

/-- Exact denominator $10000$ of $k_1^2 = 1.01^2 = 10201 / 10000$. -/
def eq14K1Den : ℕ := 10000

theorem eq14K1Den_def : eq14K1Den = 10000 := by rfl

/-- Exact numerator $608559561$ of $k_2^2 = 1.23345^2 = 608559561 / 400000000$. -/
def eq14K2Num : ℕ := 608559561

theorem eq14K2Num_def : eq14K2Num = 608559561 := by rfl

/-- Exact denominator $400000000$ of $k_2^2 = 1.23345^2 = 608559561 / 400000000$. -/
def eq14K2Den : ℕ := 400000000

theorem eq14K2Den_def : eq14K2Den = 400000000 := by rfl

private def expLoop (p q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, lo, hi, evenLo, evenHi, oddLo, oddHi => (lo, hi, evenLo, evenHi, oddLo, oddHi)
  | r + 1, j, lo, hi, evenLo, evenHi, oddLo, oddHi =>
    let j' := j + 1
    let den := j' * q
    let lo' := (lo * p) / den
    let hi' := (hi * p + den - 1) / den
    if j' % 2 = 0 then
      expLoop p q r j' lo' hi' (evenLo + lo') (evenHi + hi') oddLo oddHi
    else
      expLoop p q r j' lo' hi' evenLo evenHi (oddLo + lo') (oddHi + hi')

/-- Computable fixed-point lower and upper bounds on $e^{-p/q}$ using $2m$-term and
$(2m+1)$-term alternating Taylor truncations scaled by `eq14ScaleS`. -/
def eq14ExpNegBounds (m p q : ℕ) : ℕ × ℕ :=
  let st1 := expLoop p q (2 * m - 1) 0 eq14ScaleS eq14ScaleS eq14ScaleS eq14ScaleS 0 0
  let eLo := st1.2.2.1 - st1.2.2.2.2.2
  let st2 := expLoop p q 1 (2 * m - 1) st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2
  let eHi := st2.2.2.2.1 - st2.2.2.2.2.1
  (eLo, eHi)

private def tailLoop (p q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, lo, hi, evenLo, evenHi, oddLo, oddHi => (lo, hi, evenLo, evenHi, oddLo, oddHi)
  | r + 1, j, lo, hi, evenLo, evenHi, oddLo, oddHi =>
    let j' := j + 1
    let den := j' * q
    let lo' := (lo * p) / den
    let hi' := (hi * p + den - 1) / den
    let d := 2 * j' + 1
    let tLo := lo' / d
    let tHi := (hi' + d - 1) / d
    if j' % 2 = 0 then
      tailLoop p q r j' lo' hi' (evenLo + tLo) (evenHi + tHi) oddLo oddHi
    else
      tailLoop p q r j' lo' hi' evenLo evenHi (oddLo + tLo) (oddHi + tHi)

/-- Computable fixed-point lower and upper bounds on $P(t_{\mathrm{num}}/t_{\mathrm{den}})$ using
$2m$-term and $(2m+1)$-term Gaussian tail series scaled by `eq14ScaleS`. -/
def eq14ProbBounds (m tNum tDen : ℕ) : ℕ × ℕ :=
  let p := tNum * tNum
  let q := 2 * tDen * tDen
  let st1 := tailLoop p q (2 * m - 1) 0 eq14ScaleS eq14ScaleS eq14ScaleS eq14ScaleS 0 0
  let gLo := st1.2.2.1 - st1.2.2.2.2.2
  let st2 := tailLoop p q 1 (2 * m - 1) st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2
  let gHi := st2.2.2.2.1 - st2.2.2.2.2.1
  let pLo := (((gLo * eq14CLoS) / eq14ScaleS) * tNum) / tDen
  let pHi := (((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS) * tNum + tDen - 1) / tDen
  (pLo, pHi)

/-- Absolute difference on natural numbers. -/
def eq14AbsDiffNat (x y : ℕ) : ℕ :=
  if x ≥ y then x - y else y - x

theorem eq14AbsDiffNat_def (x y : ℕ) :
    eq14AbsDiffNat x y = if x ≥ y then x - y else y - x := by rfl

/-- Taylor truncation order `mP` used for `eq14ProbBounds` on interval upper endpoint `b`. -/
def eq14MP (b : ℕ) : ℕ :=
  if b ≤ 12000 then 9 else if b ≤ 22000 then 13 else if b ≤ 32000 then 18 else 22

theorem eq14MP_pos (b : ℕ) : 0 < eq14MP b := by
  dsimp [eq14MP]
  split_ifs <;> decide

/-- Taylor truncation order `mE` used for `eq14ExpNegBounds` on interval upper endpoint `b`. -/
def eq14ME (b : ℕ) : ℕ :=
  if b ≤ 12000 then 10 else if b ≤ 22000 then 15 else if b ≤ 32000 then 21 else 26

theorem eq14ME_pos (b : ℕ) : 0 < eq14ME b := by
  dsimp [eq14ME]
  split_ifs <;> decide

/-- Computable Boolean verifier checking that an interval witness tuple `(a, b, amLo, amHi, aaHi,
abLo)` certifies $\lvert P(t) - P(1.01, 1.23345, t) \rvert < 0.00024$ on
$[a/10^4, b/10^4]$. -/
def eq14CheckWit (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a := w.1
  let b := w.2.1
  let amLo := w.2.2.1
  let amHi := w.2.2.2.1
  let aaHi := w.2.2.2.2.1
  let abLo := w.2.2.2.2.2
  if decide (0 < a ∧ a < b ∧ 0 < aaHi ∧ 0 < abLo) then
    let m := a + b
    let mP := eq14MP b
    let mE := eq14ME b
    let pm := eq14ProbBounds mP m 20000
    let e1m := eq14ExpNegBounds mE (eq14K1Num * m * m) (2 * eq14K1Den * 20000 * 20000)
    let e2m := eq14ExpNegBounds mE (eq14K2Num * m * m) (2 * eq14K2Den * 20000 * 20000)
    let rmLo := eq14ScaleS * eq14ScaleS - ((e1m.2 + e2m.2 + 1) / 2) * eq14ScaleS
    let rmHi := eq14ScaleS * eq14ScaleS - ((e1m.1 + e2m.1) / 2) * eq14ScaleS
    let e1a := eq14ExpNegBounds mE (eq14K1Num * a * a) (2 * eq14K1Den * 10000 * 10000)
    let e2a := eq14ExpNegBounds mE (eq14K2Num * a * a) (2 * eq14K2Den * 10000 * 10000)
    let raHi := eq14ScaleS * eq14ScaleS - ((e1a.1 + e2a.1) / 2) * eq14ScaleS
    let e1b := eq14ExpNegBounds mE (eq14K1Num * b * b) (2 * eq14K1Den * 10000 * 10000)
    let e2b := eq14ExpNegBounds mE (eq14K2Num * b * b) (2 * eq14K2Den * 10000 * 10000)
    let rbLo := eq14ScaleS * eq14ScaleS - ((e1b.2 + e2b.2 + 1) / 2) * eq14ScaleS
    if decide (amLo * amLo ≤ rmLo ∧ rmHi ≤ amHi * amHi ∧
        raHi ≤ aaHi * aaHi ∧ abLo * abLo ≤ rbLo) then
      let ebLo := (eq14ExpNegBounds mE (b * b) (2 * 10000 * 10000)).1
      let eaHi := (eq14ExpNegBounds mE (a * a) (2 * 10000 * 10000)).2
      let dPLo := (eq14CLoS * ebLo) / eq14ScaleS
      let dPHi := (eq14CHiS * eaHi + eq14ScaleS - 1) / eq14ScaleS
      let ratioALo := (a * eq14ScaleS * eq14ScaleS) / (10000 * aaHi)
      let ratioBHi := (b * eq14ScaleS * eq14ScaleS + 10000 * abLo - 1) / (10000 * abLo)
      let sumKbLo := (eq14K1Num * e1b.1) / eq14K1Den + (eq14K2Num * e2b.1) / eq14K2Den
      let sumKaHi := (eq14K1Num * e1a.2 + eq14K1Den - 1) / eq14K1Den +
        (eq14K2Num * e2a.2 + eq14K2Den - 1) / eq14K2Den
      let dALo := (ratioALo * sumKbLo) / (4 * eq14ScaleS)
      let dAHi := (ratioBHi * sumKaHi + 4 * eq14ScaleS - 1) / (4 * eq14ScaleS)
      let errM := max (pm.2 - amLo) (amHi - pm.1)
      let derivBnd := max (eq14AbsDiffNat dPHi dALo) (eq14AbsDiffNat dAHi dPLo)
      let halfSpan := ((b - a) * derivBnd + 19999) / 20000
      decide (errM + halfSpan < 2400000)
    else false
  else false

/-- Unpacks the verified conditions implied by `eq14CheckWit w = true`. -/
theorem eq14CheckWit_spec {w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hw : eq14CheckWit w = true) :
    let a := w.1
    let b := w.2.1
    let amLo := w.2.2.1
    let amHi := w.2.2.2.1
    let aaHi := w.2.2.2.2.1
    let abLo := w.2.2.2.2.2
    let m := a + b
    let mP := eq14MP b
    let mE := eq14ME b
    let pm := eq14ProbBounds mP m 20000
    let e1m := eq14ExpNegBounds mE (eq14K1Num * m * m) (2 * eq14K1Den * 20000 * 20000)
    let e2m := eq14ExpNegBounds mE (eq14K2Num * m * m) (2 * eq14K2Den * 20000 * 20000)
    let e1a := eq14ExpNegBounds mE (eq14K1Num * a * a) (2 * eq14K1Den * 10000 * 10000)
    let e2a := eq14ExpNegBounds mE (eq14K2Num * a * a) (2 * eq14K2Den * 10000 * 10000)
    let e1b := eq14ExpNegBounds mE (eq14K1Num * b * b) (2 * eq14K1Den * 10000 * 10000)
    let e2b := eq14ExpNegBounds mE (eq14K2Num * b * b) (2 * eq14K2Den * 10000 * 10000)
    let ebLo := (eq14ExpNegBounds mE (b * b) (2 * 10000 * 10000)).1
    let eaHi := (eq14ExpNegBounds mE (a * a) (2 * 10000 * 10000)).2
    let dPLo := (eq14CLoS * ebLo) / eq14ScaleS
    let dPHi := (eq14CHiS * eaHi + eq14ScaleS - 1) / eq14ScaleS
    let ratioALo := (a * eq14ScaleS * eq14ScaleS) / (10000 * aaHi)
    let ratioBHi := (b * eq14ScaleS * eq14ScaleS + 10000 * abLo - 1) / (10000 * abLo)
    let sumKbLo := (eq14K1Num * e1b.1) / eq14K1Den + (eq14K2Num * e2b.1) / eq14K2Den
    let sumKaHi := (eq14K1Num * e1a.2 + eq14K1Den - 1) / eq14K1Den +
      (eq14K2Num * e2a.2 + eq14K2Den - 1) / eq14K2Den
    let dALo := (ratioALo * sumKbLo) / (4 * eq14ScaleS)
    let dAHi := (ratioBHi * sumKaHi + 4 * eq14ScaleS - 1) / (4 * eq14ScaleS)
    let errM := max (pm.2 - amLo) (amHi - pm.1)
    let derivBnd := max (eq14AbsDiffNat dPHi dALo) (eq14AbsDiffNat dAHi dPLo)
    let halfSpan := ((b - a) * derivBnd + 19999) / 20000
    (0 < a ∧ a < b ∧ 0 < aaHi ∧ 0 < abLo) ∧
      (amLo * amLo ≤ eq14ScaleS * eq14ScaleS - ((e1m.2 + e2m.2 + 1) / 2) * eq14ScaleS ∧
       eq14ScaleS * eq14ScaleS - ((e1m.1 + e2m.1) / 2) * eq14ScaleS ≤ amHi * amHi ∧
       eq14ScaleS * eq14ScaleS - ((e1a.1 + e2a.1) / 2) * eq14ScaleS ≤ aaHi * aaHi ∧
       abLo * abLo ≤ eq14ScaleS * eq14ScaleS - ((e1b.2 + e2b.2 + 1) / 2) * eq14ScaleS) ∧
      errM + halfSpan < 2400000 := by
  dsimp only [eq14CheckWit] at hw
  split_ifs at hw with hpre hsq
  simp only [decide_eq_true_eq] at hpre hsq hw
  exact ⟨hpre, hsq, hw⟩

/-! ### Partition witness list and kernel verification -/

private def eq14Chunk1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
   (2, 284, 113981577, 113982499, 1624808, 226347166),
   (284, 985, 505426542, 505426741, 226347609, 783892007),
   (985, 1440, 964148691, 964148801, 783892136, 1143913663),
   (1440, 1797, 1284556884, 1284556963, 1143913752, 1424798255),
   (1797, 2094, 1541132482, 1541132552, 1424798327, 1657134270),
   (2094, 2349, 1756448003, 1756448061, 1657134331, 1855483451),
   (2349, 2572, 1941850939, 1941850991, 1855483509, 2027983971),
   (2572, 2769, 2103871590, 2103871641, 2027984024, 2179561660),
   (2769, 2945, 2247010649, 2247010697, 2179561706, 2314291790),
   (2945, 3103, 2374545028, 2374545073, 2314291836, 2434655766),
   (3103, 3246, 2488934119, 2488934162, 2434655808, 2543090487),
   (3246, 3376, 2592215617, 2592215659, 2543090528, 2641236053),
   (3376, 3495, 2686015260, 2686015298, 2641236094, 2730703812),
   (3495, 3604, 2771556288, 2771556325, 2730703851, 2812330482),
   (3604, 3704, 2849668245, 2849668283, 2812330520, 2886938430),
   (3704, 3797, 2921538344, 2921538381, 2886938465, 2956078473),
   (3797, 3883, 2987965046, 2987965081, 2956078509, 3019799445),
   (3883, 3963, 3049365561, 3049365595, 3019799482, 3078885699),
   (3963, 4037, 3106150545, 3106150576, 3078885732, 3133375394),
   (4037, 4106, 3158724422, 3158724457, 3133375426, 3184038154),
   (4106, 4171, 3207851912, 3207851944, 3184038188, 3231633918),
   (4171, 4232, 3253923350, 3253923383, 3231633951, 3276184463),
   (4232, 4290, 3297324351, 3297324382, 3276184496, 3318438340),
   (4290, 4345, 3338436166, 3338436197, 3318438371, 3358410448),
   (4345, 4398, 3377636006, 3377636038, 3358410480, 3396839478),
   (4398, 4448, 3414935618, 3414935650, 3396839508, 3433011912),
   (4448, 4497, 3450707343, 3450707373, 3433011943, 3468383541),
   (4497, 4544, 3485320117, 3485320148, 3468383572, 3502238845),
   (4544, 4590, 3518780253, 3518780282, 3502238876, 3535304422),
   (4590, 4635, 3551452632, 3551452662, 3535304453, 3567584216)
  ]

private def eq14Chunk2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
   (4635, 4679, 3583341188, 3583341218, 3567584246, 3599082145),
   (4679, 4722, 3614449821, 3614449851, 3599082174, 3629802095),
   (4722, 4765, 3645138905, 3645138933, 3629802125, 3660460196),
   (4765, 4808, 3675765916, 3675765945, 3660460226, 3691056011),
   (4808, 4851, 3706330426, 3706330455, 3691056042, 3721589104),
   (4851, 4894, 3736831993, 3736832024, 3721589133, 3752059040),
   (4894, 4938, 3767623747, 3767623776, 3752059069, 3783171751),
   (4938, 4982, 3798702998, 3798703025, 3783171780, 3814217426),
   (4982, 5027, 3830067005, 3830067034, 3814217455, 3845898876),
   (5027, 5073, 3862064199, 3862064226, 3845898905, 3878210890),
   (5073, 5121, 3895039678, 3895039706, 3878210917, 3911848038),
   (5121, 5170, 3928985430, 3928985456, 3911848066, 3946101381),
   (5170, 5221, 3963893091, 3963893117, 3946101407, 3981661410),
   (5221, 5274, 4000101653, 4000101679, 3981661439, 4018516445),
   (5274, 5329, 4037599130, 4037599157, 4018516472, 4056654205),
   (5329, 5387, 4076718624, 4076718652, 4056654232, 4096752102),
   (5387, 5447, 4117443703, 4117443729, 4096752129, 4138101935),
   (5447, 5510, 4159757015, 4159757040, 4138101960, 4181375005),
   (5510, 5576, 4203982480, 4203982506, 4181375032, 4226548914),
   (5576, 5646, 4250437969, 4250437994, 4226548940, 4274280463),
   (5646, 5720, 4299434533, 4299434559, 4274280488, 4324536110),
   (5720, 5798, 4350937440, 4350937465, 4324536134, 4377279919),
   (5798, 5880, 4404909539, 4404909563, 4377279942, 4432473509),
   (5880, 5966, 4461311194, 4461311218, 4432473533, 4490075978),
   (5966, 6057, 4520433370, 4520433395, 4490076002, 4550708344),
   (6057, 6153, 4582557001, 4582557025, 4550708367, 4614313020),
   (6153, 6254, 4647622494, 4647622517, 4614313045, 4680828387),
   (6254, 6361, 4715893336, 4715893359, 4680828410, 4750840832),
   (6361, 6474, 4787619816, 4787619840, 4750840856, 4824266430),
   (6474, 6593, 4862715021, 4862715043, 4824266453, 4901015245)
  ]

private def eq14Chunk3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
   (6593, 6719, 4941405844, 4941405866, 4901015268, 4981628324),
   (6719, 6852, 5023902007, 5023902030, 4981628345, 5065986341),
   (6852, 6992, 5110079970, 5110079992, 5065986363, 5153961522),
   (6992, 7140, 5200118738, 5200118760, 5153961545, 5246036383),
   (7140, 7296, 5294175319, 5294175339, 5246036403, 5342045227),
   (7296, 7460, 5392078383, 5392078403, 5342045247, 5441811072),
   (7460, 7632, 5493645252, 5493645272, 5441811092, 5545145529),
   (7632, 7813, 5598978196, 5598978217, 5545145549, 5652437409),
   (7813, 8003, 5708151091, 5708151109, 5652437429, 5763449304),
   (8003, 8203, 5821207030, 5821207049, 5763449323, 5878500210),
   (8203, 8413, 5938155903, 5938155922, 5878500228, 5997295062),
   (8413, 8633, 6058694129, 6058694147, 5997295081, 6119521849),
   (8633, 8863, 6182501361, 6182501379, 6119521867, 6244852025),
   (8863, 9104, 6309507857, 6309507874, 6244852044, 6373469046),
   (9104, 9355, 6439343796, 6439343814, 6373469066, 6504461279),
   (9355, 9617, 6571623071, 6571623089, 6504461297, 6637956621),
   (9617, 9884, 6704702768, 6704702785, 6637956639, 6770586628),
   (9884, 10140, 6832945880, 6832945898, 6770586644, 6894511622),
   (10140, 10385, 6952688860, 6952688877, 6894511639, 7010139538),
   (10385, 10620, 7064563014, 7064563031, 7010139555, 7118319004),
   (10620, 10844, 7168938088, 7168938104, 7118319020, 7218952182),
   (10844, 11059, 7266388636, 7266388652, 7218952199, 7313269552),
   (11059, 11264, 7357453558, 7357453574, 7313269569, 7401134496),
   (11264, 11460, 7442428340, 7442428355, 7401134513, 7483264393),
   (11460, 11648, 7522004577, 7522004593, 7483264409, 7560325687),
   (11648, 11827, 7596423844, 7596423860, 7560325702, 7632144139),
   (11827, 11998, 7665916078, 7665916093, 7632144155, 7699345135),
   (11998, 12162, 7731084581, 7731084603, 7699345154, 7762510520),
   (12162, 12318, 7792113427, 7792113450, 7762510542, 7821434403),
   (12318, 12468, 7849362598, 7849362622, 7821434425, 7877031763)
  ]

private def eq14Chunk4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
   (12468, 12611, 7903169285, 7903169307, 7877031786, 7929072886),
   (12611, 12748, 7953670917, 7953670940, 7929072907, 7978055624),
   (12748, 12879, 8001173511, 8001173533, 7978055645, 8024097607),
   (12879, 13004, 8045791642, 8045791662, 8024097629, 8067310364),
   (13004, 13124, 8087803928, 8087803950, 8067310384, 8108136958),
   (13124, 13239, 8127472620, 8127472640, 8108136979, 8146661783),
   (13239, 13350, 8165044996, 8165045019, 8146661805, 8183292592),
   (13350, 13456, 8200592031, 8200592051, 8183292614, 8217768569),
   (13456, 13559, 8234341615, 8234341636, 8217768591, 8250799341),
   (13559, 13658, 8266509580, 8266509603, 8250799364, 8282113942),
   (13658, 13753, 8296988579, 8296988601, 8282113961, 8311766314),
   (13753, 13845, 8325985300, 8325985322, 8311766335, 8340113956),
   (13845, 13935, 8353848317, 8353848339, 8340113977, 8367496748),
   (13935, 14022, 8380608790, 8380608811, 8367496769, 8393641010),
   (14022, 14107, 8406296776, 8406296798, 8393641032, 8418876796),
   (14107, 14190, 8431087937, 8431087958, 8418876818, 8443227277),
   (14190, 14271, 8455005077, 8455005099, 8443227298, 8466714894),
   (14271, 14351, 8478213610, 8478213631, 8466714917, 8489646397),
   (14351, 14430, 8500871762, 8500871784, 8489646418, 8512033212),
   (14430, 14508, 8522990854, 8522990875, 8512033233, 8533886550),
   (14508, 14586, 8544720487, 8544720509, 8533886572, 8555492847),
   (14586, 14664, 8566203814, 8566203837, 8555492869, 8576853575),
   (14664, 14742, 8587442315, 8587442335, 8576853597, 8597970222),
   (14742, 14820, 8608437480, 8608437502, 8597970241, 8618844283),
   (14820, 14898, 8629190818, 8629190840, 8618844305, 8639477275),
   (14898, 14977, 8649834568, 8649834589, 8639477295, 8660130627),
   (14977, 15057, 8670494821, 8670494842, 8660130648, 8680796636),
   (15057, 15138, 8691163883, 8691163905, 8680796656, 8701467615),
   (15138, 15221, 8711960100, 8711960122, 8701467636, 8722386362),
   (15221, 15306, 8732995467, 8732995489, 8722386383, 8743535622)
  ]

private def eq14Chunk5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
   (15306, 15394, 8754375412, 8754375432, 8743535644, 8765141857),
   (15394, 15484, 8776077431, 8776077452, 8765141879, 8786936895),
   (15484, 15577, 8798078716, 8798078737, 8786936917, 8809139940),
   (15577, 15674, 8820591416, 8820591437, 8809139961, 8831955977),
   (15674, 15775, 8843697237, 8843697257, 8831955999, 8855345131),
   (15775, 15880, 8867355824, 8867355844, 8855345152, 8879266591),
   (15880, 15990, 8891637910, 8891637931, 8879266612, 8903900690),
   (15990, 16105, 8916605451, 8916605473, 8903900712, 8929192882),
   (16105, 16226, 8942311111, 8942311132, 8929192904, 8955300965),
   (16226, 16354, 8968903437, 8968903460, 8955300988, 8982364054),
   (16354, 16489, 8996408118, 8996408140, 8982364076, 9010296512),
   (16489, 16632, 9024839359, 9024839380, 9010296533, 9039210071),
   (16632, 16783, 9054199336, 9054199356, 9039210093, 9068999663),
   (16783, 16943, 9084477684, 9084477706, 9068999685, 9099747149),
   (16943, 17114, 9115837909, 9115837932, 9099747170, 9131694804),
   (17114, 17296, 9148317342, 9148317362, 9131694826, 9164680221),
   (17296, 17490, 9181839131, 9181839154, 9164680244, 9198709396),
   (17490, 17697, 9216395549, 9216395570, 9198709419, 9233760821),
   (17697, 17918, 9251950899, 9251950920, 9233760844, 9269784635),
   (17918, 18155, 9288519046, 9288519067, 9269784657, 9306855194),
   (18155, 18409, 9326071225, 9326071247, 9306855217, 9344843959),
   (18409, 18682, 9364534999, 9364535020, 9344843981, 9383731363),
   (18682, 18976, 9403861440, 9403861461, 9383731385, 9423439350),
   (18976, 19293, 9443942944, 9443942967, 9423439372, 9463831259),
   (19293, 19635, 9484613821, 9484613843, 9463831283, 9504713186),
   (19635, 20005, 9525708238, 9525708259, 9504713209, 9545944519),
   (20005, 20406, 9567043714, 9567043738, 9545944543, 9587302426),
   (20406, 20842, 9608405810, 9608405837, 9587302451, 9628578844),
   (20842, 21294, 9648544301, 9648544324, 9628578871, 9667579489),
   (21294, 21743, 9685601288, 9685601315, 9667579513, 9702772063)
  ]

private def eq14Chunk6 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [
   (21743, 22189, 9719017465, 9719017497, 9702772092, 9734485911),
   (22189, 22633, 9749143164, 9749143196, 9734485945, 9763089322),
   (22633, 23076, 9776323541, 9776323574, 9763089357, 9788905366),
   (23076, 23519, 9800861413, 9800861449, 9788905402, 9812217544),
   (23519, 23965, 9823069992, 9823070027, 9812217581, 9833364709),
   (23965, 24416, 9843232306, 9843232343, 9833364745, 9852578406),
   (24416, 24875, 9861578965, 9861579004, 9852578444, 9870087370),
   (24875, 25346, 9878330684, 9878330728, 9870087410, 9886103912),
   (25346, 25835, 9893701519, 9893701565, 9886103956, 9900842068),
   (25835, 26348, 9907867807, 9907867857, 9900842115, 9914443048),
   (26348, 26889, 9920916872, 9920916924, 9914443097, 9926945843),
   (26889, 27469, 9932945793, 9932945848, 9926945893, 9938496616),
   (27469, 28100, 9944060083, 9944060143, 9938496666, 9949163134),
   (28100, 28801, 9954333533, 9954333594, 9949163191, 9959020870),
   (28801, 29597, 9963808811, 9963808896, 9959020938, 9968080568),
   (29597, 30526, 9972480064, 9972480153, 9968080658, 9976317184),
   (30526, 31648, 9980294344, 9980294473, 9976317288, 9983648395),
   (31648, 33067, 9987136226, 9987136402, 9983648546, 9989924865),
   (33067, 34995, 9992822800, 9992823114, 9989925099, 9994929632),
   (34995, 37985, 9997090907, 9997091821, 9994930105, 9998364556),
   (37985, 40000, 9998903078, 9998906142, 9998366432, 9999272473)
  ]

private def allWits : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  eq14Chunk1 ++ eq14Chunk2 ++ eq14Chunk3 ++ eq14Chunk4 ++ eq14Chunk5 ++ eq14Chunk6

private def coveredChain : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | a, b, [] => decide (a = b)
  | a, b, w :: rest => decide (w.1 = a) && coveredChain w.2.1 b rest

private theorem checkChunk1 : eq14Chunk1.all eq14CheckWit = true := by rfl
private theorem checkChunk2 : eq14Chunk2.all eq14CheckWit = true := by rfl
private theorem checkChunk3 : eq14Chunk3.all eq14CheckWit = true := by rfl
private theorem checkChunk4 : eq14Chunk4.all eq14CheckWit = true := by rfl
private theorem checkChunk5 : eq14Chunk5.all eq14CheckWit = true := by rfl
private theorem checkChunk6 : eq14Chunk6.all eq14CheckWit = true := by rfl
private theorem coveredChain1 : coveredChain 2 4635 eq14Chunk1 = true := by rfl
private theorem coveredChain2 : coveredChain 4635 6593 eq14Chunk2 = true := by rfl
private theorem coveredChain3 : coveredChain 6593 12468 eq14Chunk3 = true := by rfl
private theorem coveredChain4 : coveredChain 12468 15306 eq14Chunk4 = true := by rfl
private theorem coveredChain5 : coveredChain 15306 21743 eq14Chunk5 = true := by rfl
private theorem coveredChain6 : coveredChain 21743 40000 eq14Chunk6 = true := by rfl

private lemma coveredChain_append {a b c : ℕ}
    {L₁ L₂ : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h1 : coveredChain a b L₁ = true) (h2 : coveredChain b c L₂ = true) :
    coveredChain a c (L₁ ++ L₂) = true := by
  induction L₁ generalizing a with
  | nil =>
    simp only [coveredChain, decide_eq_true_eq] at h1
    subst h1
    simpa using h2
  | cons w rest ih =>
    rw [List.cons_append]
    simp only [coveredChain, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

private theorem coveredChain_allWits : coveredChain 2 40000 allWits = true :=
  coveredChain_append
    (coveredChain_append
      (coveredChain_append
        (coveredChain_append
          (coveredChain_append coveredChain1 coveredChain2)
          coveredChain3)
        coveredChain4)
      coveredChain5)
    coveredChain6

private theorem allWits_all_checkWit : allWits.all eq14CheckWit = true := by
  simp only [allWits, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨checkChunk1, checkChunk2⟩, checkChunk3⟩, checkChunk4⟩, checkChunk5⟩, checkChunk6⟩

/-! ### Soundness of the fixed-point evaluators and interval cover -/

private noncomputable def seriesTerm (u : ℝ) (k : ℕ) : ℝ :=
  u ^ k / (k.factorial : ℝ)

private noncomputable def tailTerm (u : ℝ) (k : ℕ) : ℝ :=
  seriesTerm u k / ((2 * k + 1 : ℕ) : ℝ)

private noncomputable def evenPartSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if k % 2 = 0 then f k else 0

private noncomputable def oddPartSum (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), if k % 2 = 1 then f k else 0

private lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_ceil_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 := Nat.div_add_mod (a + b - 1) b
  rw [Nat.mul_comm b] at h1
  have h2 := Nat.mod_lt (a + b - 1) hb
  exact_mod_cast (by omega : a ≤ (a + b - 1) / b * b)

private lemma evenPartSum_sub_oddPartSum (f : ℕ → ℝ) (n : ℕ) :
    evenPartSum f n - oddPartSum f n = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * f k := by
  rw [evenPartSum, oddPartSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp only [hk, ↓reduceIte, zero_ne_one, sub_zero]
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
    simp [pow_mul]
  · simp only [hk, one_ne_zero, ↓reduceIte, zero_sub]
    have hpow : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hk)
    rw [hpow, neg_one_mul]

private lemma evenPartSum_succ_even (f : ℕ → ℝ) {j : ℕ} (hj : (j + 1) % 2 = 0) :
    evenPartSum f (j + 1) = evenPartSum f j + f (j + 1) ∧
      oddPartSum f (j + 1) = oddPartSum f j := by
  simp [evenPartSum, oddPartSum, Finset.sum_range_succ, hj]

private lemma evenPartSum_succ_odd (f : ℕ → ℝ) {j : ℕ} (hj : (j + 1) % 2 ≠ 0) :
    evenPartSum f (j + 1) = evenPartSum f j ∧
      oddPartSum f (j + 1) = oddPartSum f j + f (j + 1) := by
  have h1 : (j + 1) % 2 = 1 := by omega
  simp [evenPartSum, oddPartSum, Finset.sum_range_succ, h1]

private lemma seriesTerm_succ (u : ℝ) (j : ℕ) :
    seriesTerm u (j + 1) = seriesTerm u j * u / ((j + 1 : ℕ) : ℝ) := by
  simp only [seriesTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul]
  ring

private lemma seriesTerm_step_bounds {p q j lo hi : ℕ} (hq : 0 < q)
    (hlo : (lo : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) j)
    (hhi : seriesTerm ((p : ℝ) / q) j ≤ (hi : ℝ) / eq14ScaleS) :
    (((lo * p) / ((j + 1) * q) : ℕ) : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) (j + 1) ∧
      seriesTerm ((p : ℝ) / q) (j + 1) ≤
        (((hi * p + (j + 1) * q - 1) / ((j + 1) * q) : ℕ) : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by unfold eq14ScaleS; positivity
  have hden_pos : 0 < (j + 1) * q := Nat.mul_pos (Nat.succ_pos j) hq
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  refine ⟨?_, ?_⟩
  · have hdiv := nat_div_le_real_div (lo * p) ((j + 1) * q)
    have hdiv' : (((lo * p) / ((j + 1) * q) : ℕ) : ℝ) / eq14ScaleS ≤
        ((lo : ℝ) / eq14ScaleS) * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) := by
      calc (((lo * p) / ((j + 1) * q) : ℕ) : ℝ) / eq14ScaleS
          ≤ ((lo * p : ℕ) : ℝ) / (((j + 1) * q : ℕ) : ℝ) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
        _ = ((lo : ℝ) / eq14ScaleS) * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hq.ne', hS_pos.ne', hj1]
    have hmul : ((lo : ℝ) / eq14ScaleS) * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) ≤
        seriesTerm ((p : ℝ) / q) j * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) := by gcongr
    exact hdiv'.trans (hmul.trans_eq (seriesTerm_succ _ j).symm)
  · have hdiv := real_div_le_nat_ceil_div (a := hi * p) hden_pos
    have hdiv' : ((hi : ℝ) / eq14ScaleS) * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) ≤
        (((hi * p + (j + 1) * q - 1) / ((j + 1) * q) : ℕ) : ℝ) / eq14ScaleS := by
      calc ((hi : ℝ) / eq14ScaleS) * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ)
          = ((hi * p : ℕ) : ℝ) / (((j + 1) * q : ℕ) : ℝ) / eq14ScaleS := by
            push_cast; field_simp [hq.ne', hS_pos.ne', hj1]
        _ ≤ (((hi * p + (j + 1) * q - 1) / ((j + 1) * q) : ℕ) : ℝ) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
    have hmul : seriesTerm ((p : ℝ) / q) j * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) ≤
        ((hi : ℝ) / eq14ScaleS) * ((p : ℝ) / q) / ((j + 1 : ℕ) : ℝ) := by gcongr
    exact ((seriesTerm_succ _ j).trans_le hmul).trans hdiv'

private lemma expLoop_sound (p q : ℕ) (hq : 0 < q) :
    ∀ (r j lo hi evenLo evenHi oddLo oddHi : ℕ),
      (lo : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) j →
      seriesTerm ((p : ℝ) / q) j ≤ (hi : ℝ) / eq14ScaleS →
      (evenLo : ℝ) / eq14ScaleS ≤ evenPartSum (seriesTerm ((p : ℝ) / q)) j →
      evenPartSum (seriesTerm ((p : ℝ) / q)) j ≤ (evenHi : ℝ) / eq14ScaleS →
      (oddLo : ℝ) / eq14ScaleS ≤ oddPartSum (seriesTerm ((p : ℝ) / q)) j →
      oddPartSum (seriesTerm ((p : ℝ) / q)) j ≤ (oddHi : ℝ) / eq14ScaleS →
      let st := expLoop p q r j lo hi evenLo evenHi oddLo oddHi
      (st.1 : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) (j + r) ∧
        seriesTerm ((p : ℝ) / q) (j + r) ≤ (st.2.1 : ℝ) / eq14ScaleS ∧
        (st.2.2.1 : ℝ) / eq14ScaleS ≤ evenPartSum (seriesTerm ((p : ℝ) / q)) (j + r) ∧
        evenPartSum (seriesTerm ((p : ℝ) / q)) (j + r) ≤ (st.2.2.2.1 : ℝ) / eq14ScaleS ∧
        (st.2.2.2.2.1 : ℝ) / eq14ScaleS ≤ oddPartSum (seriesTerm ((p : ℝ) / q)) (j + r) ∧
        oddPartSum (seriesTerm ((p : ℝ) / q)) (j + r) ≤ (st.2.2.2.2.2 : ℝ) / eq14ScaleS := by
  intro r
  induction r with
  | zero =>
    intro j lo hi evenLo evenHi oddLo oddHi h1 h2 h3 h4 h5 h6
    simpa [expLoop] using ⟨h1, h2, h3, h4, h5, h6⟩
  | succ r ih =>
    intro j lo hi evenLo evenHi oddLo oddHi h1 h2 h3 h4 h5 h6
    obtain ⟨hterm_lo', hterm_hi'⟩ := seriesTerm_step_bounds hq h1 h2
    rw [show j + (r + 1) = (j + 1) + r by omega]
    by_cases hp : (j + 1) % 2 = 0
    · obtain ⟨he, ho⟩ := evenPartSum_succ_even (seriesTerm ((p : ℝ) / q)) hp
      simp only [expLoop, hp, ↓reduceIte]
      refine ih (j + 1) _ _ (evenLo + _) (evenHi + _) oddLo oddHi hterm_lo' hterm_hi' ?_ ?_
        (ho ▸ h5) (ho ▸ h6)
      · rw [he]; push_cast; rw [add_div]; linarith
      · rw [he]; push_cast; rw [add_div]; linarith
    · obtain ⟨he, ho⟩ := evenPartSum_succ_odd (seriesTerm ((p : ℝ) / q)) hp
      simp only [expLoop, hp, ↓reduceIte]
      refine ih (j + 1) _ _ evenLo evenHi (oddLo + _) (oddHi + _) hterm_lo' hterm_hi'
        (he ▸ h3) (he ▸ h4) ?_ ?_
      · rw [ho]; push_cast; rw [add_div]; linarith
      · rw [ho]; push_cast; rw [add_div]; linarith

private lemma tailLoop_sound (p q : ℕ) (hq : 0 < q) :
    ∀ (r j lo hi evenLo evenHi oddLo oddHi : ℕ),
      (lo : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) j →
      seriesTerm ((p : ℝ) / q) j ≤ (hi : ℝ) / eq14ScaleS →
      (evenLo : ℝ) / eq14ScaleS ≤ evenPartSum (tailTerm ((p : ℝ) / q)) j →
      evenPartSum (tailTerm ((p : ℝ) / q)) j ≤ (evenHi : ℝ) / eq14ScaleS →
      (oddLo : ℝ) / eq14ScaleS ≤ oddPartSum (tailTerm ((p : ℝ) / q)) j →
      oddPartSum (tailTerm ((p : ℝ) / q)) j ≤ (oddHi : ℝ) / eq14ScaleS →
      let st := tailLoop p q r j lo hi evenLo evenHi oddLo oddHi
      (st.1 : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) (j + r) ∧
        seriesTerm ((p : ℝ) / q) (j + r) ≤ (st.2.1 : ℝ) / eq14ScaleS ∧
        (st.2.2.1 : ℝ) / eq14ScaleS ≤ evenPartSum (tailTerm ((p : ℝ) / q)) (j + r) ∧
        evenPartSum (tailTerm ((p : ℝ) / q)) (j + r) ≤ (st.2.2.2.1 : ℝ) / eq14ScaleS ∧
        (st.2.2.2.2.1 : ℝ) / eq14ScaleS ≤ oddPartSum (tailTerm ((p : ℝ) / q)) (j + r) ∧
        oddPartSum (tailTerm ((p : ℝ) / q)) (j + r) ≤ (st.2.2.2.2.2 : ℝ) / eq14ScaleS := by
  intro r
  induction r with
  | zero =>
    intro j lo hi evenLo evenHi oddLo oddHi h1 h2 h3 h4 h5 h6
    simpa [tailLoop] using ⟨h1, h2, h3, h4, h5, h6⟩
  | succ r ih =>
    intro j lo hi evenLo evenHi oddLo oddHi h1 h2 h3 h4 h5 h6
    have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by unfold eq14ScaleS; positivity
    obtain ⟨hterm_lo', hterm_hi'⟩ := seriesTerm_step_bounds hq h1 h2
    set lo' := (lo * p) / ((j + 1) * q)
    set hi' := (hi * p + (j + 1) * q - 1) / ((j + 1) * q)
    set d := 2 * (j + 1) + 1
    have hd_pos : 0 < d := by omega
    have htail_lo' : ((lo' / d : ℕ) : ℝ) / eq14ScaleS ≤ tailTerm ((p : ℝ) / q) (j + 1) := by
      have hdiv := nat_div_le_real_div lo' d
      calc ((lo' / d : ℕ) : ℝ) / eq14ScaleS
          ≤ ((lo' : ℝ) / (d : ℝ)) / eq14ScaleS := div_le_div_of_nonneg_right hdiv hS_pos.le
        _ = ((lo' : ℝ) / eq14ScaleS) / (d : ℝ) := div_right_comm _ _ _
        _ ≤ seriesTerm ((p : ℝ) / q) (j + 1) / (d : ℝ) :=
            div_le_div_of_nonneg_right hterm_lo' (Nat.cast_nonneg d)
    have htail_hi' : tailTerm ((p : ℝ) / q) (j + 1) ≤
        (((hi' + d - 1) / d : ℕ) : ℝ) / eq14ScaleS := by
      have hdiv := real_div_le_nat_ceil_div (a := hi') hd_pos
      calc tailTerm ((p : ℝ) / q) (j + 1)
          = seriesTerm ((p : ℝ) / q) (j + 1) / (d : ℝ) := rfl
        _ ≤ ((hi' : ℝ) / eq14ScaleS) / (d : ℝ) :=
            div_le_div_of_nonneg_right hterm_hi' (Nat.cast_nonneg d)
        _ = ((hi' : ℝ) / (d : ℝ)) / eq14ScaleS := div_right_comm _ _ _
        _ ≤ (((hi' + d - 1) / d : ℕ) : ℝ) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
    rw [show j + (r + 1) = (j + 1) + r by omega]
    by_cases hp : (j + 1) % 2 = 0
    · obtain ⟨he, ho⟩ := evenPartSum_succ_even (tailTerm ((p : ℝ) / q)) hp
      simp only [tailLoop, hp, ↓reduceIte]
      refine ih (j + 1) lo' hi' (evenLo + lo' / d) (evenHi + (hi' + d - 1) / d)
        oddLo oddHi hterm_lo' hterm_hi' ?_ ?_ (ho ▸ h5) (ho ▸ h6)
      · rw [he]; push_cast; rw [add_div]; linarith
      · rw [he]; push_cast; rw [add_div]; linarith
    · obtain ⟨he, ho⟩ := evenPartSum_succ_odd (tailTerm ((p : ℝ) / q)) hp
      simp only [tailLoop, hp, ↓reduceIte]
      refine ih (j + 1) lo' hi' evenLo evenHi (oddLo + lo' / d)
        (oddHi + (hi' + d - 1) / d) hterm_lo' hterm_hi' (he ▸ h3) (he ▸ h4) ?_ ?_
      · rw [ho]; push_cast; rw [add_div]; linarith
      · rw [ho]; push_cast; rw [add_div]; linarith

private lemma expNegTaylorPoly_eq_sum (n : ℕ) (u : ℝ) :
    expNegTaylorPoly n u = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * seriesTerm u k := by
  rw [expNegTaylorPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [seriesTerm, ← neg_one_mul u, mul_pow]
  ring

/-- Soundness of `eq14ExpNegBounds`: for $m > 0$ and $q > 0$, the returned fixed-point pair
brackets $e^{-p/q}$ with denominator `eq14ScaleS`. -/
theorem eq14ExpNegBounds_sound {m p q : ℕ} (hm : 0 < m) (hq : 0 < q) :
    ((eq14ExpNegBounds m p q).1 : ℝ) / eq14ScaleS ≤ Real.exp (-((p : ℝ) / q)) ∧
      Real.exp (-((p : ℝ) / q)) ≤ ((eq14ExpNegBounds m p q).2 : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by unfold eq14ScaleS; positivity
  set u : ℝ := (p : ℝ) / q
  have hu : 0 ≤ u := by positivity
  have hbase0 : (eq14ScaleS : ℝ) / eq14ScaleS ≤ seriesTerm u 0 ∧
      seriesTerm u 0 ≤ (eq14ScaleS : ℝ) / eq14ScaleS := by
    simp [seriesTerm, hS_pos.ne']
  have hbaseE : (eq14ScaleS : ℝ) / eq14ScaleS ≤ evenPartSum (seriesTerm u) 0 ∧
      evenPartSum (seriesTerm u) 0 ≤ (eq14ScaleS : ℝ) / eq14ScaleS := by
    simp [evenPartSum, seriesTerm, hS_pos.ne']
  have hbaseO : ((0 : ℕ) : ℝ) / eq14ScaleS ≤ oddPartSum (seriesTerm u) 0 ∧
      oddPartSum (seriesTerm u) 0 ≤ ((0 : ℕ) : ℝ) / eq14ScaleS := by
    simp [oddPartSum]
  have h1 := expLoop_sound p q hq (2 * m - 1) 0 eq14ScaleS eq14ScaleS eq14ScaleS eq14ScaleS 0 0
    hbase0.1 hbase0.2 hbaseE.1 hbaseE.2 hbaseO.1 hbaseO.2
  rw [zero_add] at h1
  set st1 := expLoop p q (2 * m - 1) 0 eq14ScaleS eq14ScaleS eq14ScaleS eq14ScaleS 0 0
  have h2 := expLoop_sound p q hq 1 (2 * m - 1) st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
  rw [show 2 * m - 1 + 1 = 2 * m by omega] at h2
  set st2 := expLoop p q 1 (2 * m - 1) st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2
  have hpoly1 : (st1.2.2.1 : ℝ) / eq14ScaleS - (st1.2.2.2.2.2 : ℝ) / eq14ScaleS ≤
      expNegTaylorPoly (2 * m) u := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, expNegTaylorPoly_eq_sum,
      ← evenPartSum_sub_oddPartSum]
    linarith [h1.2.2.1, h1.2.2.2.2.2]
  have hpoly2 : expNegTaylorPoly (2 * m + 1) u ≤
      (st2.2.2.2.1 : ℝ) / eq14ScaleS - (st2.2.2.2.2.1 : ℝ) / eq14ScaleS := by
    rw [expNegTaylorPoly_eq_sum, ← evenPartSum_sub_oddPartSum]
    linarith [h2.2.2.2.1, h2.2.2.2.2.1]
  have hexp_lo := expNegTaylorPoly_even_le_exp_neg m hu
  have hexp_hi := exp_neg_le_expNegTaylorPoly_odd m hu
  refine ⟨?_, ?_⟩
  · dsimp only [eq14ExpNegBounds]
    by_cases hsub : st1.2.2.2.2.2 ≤ st1.2.2.1
    · rw [Nat.cast_sub hsub, sub_div]
      exact le_trans hpoly1 hexp_lo
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsub), Nat.cast_zero, zero_div]
      exact (exp_pos _).le
  · dsimp only [eq14ExpNegBounds]
    have hpos_diff :
        0 < (st2.2.2.2.1 : ℝ) / eq14ScaleS - (st2.2.2.2.2.1 : ℝ) / eq14ScaleS :=
      lt_of_lt_of_le (exp_pos _) (hexp_hi.trans hpoly2)
    have hsub : st2.2.2.2.2.1 ≤ st2.2.2.2.1 := by
      by_contra hnot
      have hle : (st2.2.2.2.1 : ℝ) ≤ (st2.2.2.2.2.1 : ℝ) := by exact_mod_cast le_of_not_ge hnot
      linarith [div_le_div_of_nonneg_right hle hS_pos.le]
    rw [Nat.cast_sub hsub, sub_div]
    exact hexp_hi.trans hpoly2

private lemma gaussianTailTaylorPoly_eq_mul_sum (n : ℕ) (t : ℝ) :
    gaussianTailTaylorPoly n t =
      t * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * tailTerm (t ^ 2 / 2) k := by
  rw [gaussianTailTaylorPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [tailTerm, seriesTerm, div_pow, pow_add, pow_one, ← pow_mul]
  have h2k1 : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
  have hfac : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp [h2k1, hfac]

private lemma gaussProb_eq_sqrt_two_div_pi_mul_integral (t : ℝ) :
    gaussProb t = Real.sqrt (2 / Real.pi) * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2) := by
  rw [gaussProb_eq_two_mul_integral_zero]
  have hcongr : (∫ x in (0 : ℝ)..t, stdNormalDensity x) =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ stdNormalDensity_apply x
  have h2pi : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [eq_mul_inv_iff_mul_eq₀ hs.ne', ← Real.sqrt_mul (by positivity),
      show (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 by field_simp [Real.pi_pos.ne'],
      Real.sqrt_sq zero_le_two]
  rw [hcongr, h2pi, mul_assoc]

/-- Soundness of `eq14ProbBounds`: for $m > 0$, $t_{\mathrm{num}} > 0$, and $t_{\mathrm{den}} > 0$,
the returned fixed-point pair brackets $P(t_{\mathrm{num}} / t_{\mathrm{den}})$ with denominator
`eq14ScaleS`. -/
theorem eq14ProbBounds_sound {m tNum tDen : ℕ} (hm : 0 < m) (htNum : 0 < tNum)
    (htDen : 0 < tDen) :
    ((eq14ProbBounds m tNum tDen).1 : ℝ) / eq14ScaleS ≤ gaussProb ((tNum : ℝ) / tDen) ∧
      gaussProb ((tNum : ℝ) / tDen) ≤ ((eq14ProbBounds m tNum tDen).2 : ℝ) / eq14ScaleS := by
  have hS_pos : (0 : ℝ) < (eq14ScaleS : ℝ) := by unfold eq14ScaleS; positivity
  set t : ℝ := (tNum : ℝ) / tDen
  have ht_pos : 0 < t := div_pos (Nat.cast_pos.mpr htNum) (Nat.cast_pos.mpr htDen)
  set p := tNum * tNum
  set q := 2 * tDen * tDen
  have hq : 0 < q := by positivity
  have hu_eq : (p : ℝ) / q = t ^ 2 / 2 := by
    dsimp only [p, q, t]
    push_cast
    ring
  have hbase0 : (eq14ScaleS : ℝ) / eq14ScaleS ≤ seriesTerm ((p : ℝ) / q) 0 ∧
      seriesTerm ((p : ℝ) / q) 0 ≤ (eq14ScaleS : ℝ) / eq14ScaleS := by
    simp [seriesTerm, hS_pos.ne']
  have hbaseE : (eq14ScaleS : ℝ) / eq14ScaleS ≤ evenPartSum (tailTerm ((p : ℝ) / q)) 0 ∧
      evenPartSum (tailTerm ((p : ℝ) / q)) 0 ≤ (eq14ScaleS : ℝ) / eq14ScaleS := by
    simp [evenPartSum, tailTerm, seriesTerm, hS_pos.ne']
  have hbaseO : ((0 : ℕ) : ℝ) / eq14ScaleS ≤ oddPartSum (tailTerm ((p : ℝ) / q)) 0 ∧
      oddPartSum (tailTerm ((p : ℝ) / q)) 0 ≤ ((0 : ℕ) : ℝ) / eq14ScaleS := by
    simp [oddPartSum]
  have h1 := tailLoop_sound p q hq (2 * m - 1) 0 eq14ScaleS eq14ScaleS eq14ScaleS eq14ScaleS 0 0
    hbase0.1 hbase0.2 hbaseE.1 hbaseE.2 hbaseO.1 hbaseO.2
  rw [zero_add] at h1
  set st1 := tailLoop p q (2 * m - 1) 0 eq14ScaleS eq14ScaleS eq14ScaleS eq14ScaleS 0 0
  have h2 := tailLoop_sound p q hq 1 (2 * m - 1) st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
  rw [show 2 * m - 1 + 1 = 2 * m by omega] at h2
  set st2 := tailLoop p q 1 (2 * m - 1) st1.1 st1.2.1 st1.2.2.1 st1.2.2.2.1
    st1.2.2.2.2.1 st1.2.2.2.2.2
  have hsum1 : (st1.2.2.1 : ℝ) / eq14ScaleS - (st1.2.2.2.2.2 : ℝ) / eq14ScaleS ≤
      ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * tailTerm (t ^ 2 / 2) k := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, ← evenPartSum_sub_oddPartSum, ← hu_eq]
    linarith [h1.2.2.1, h1.2.2.2.2.2]
  have hsum2 : ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * tailTerm (t ^ 2 / 2) k ≤
      (st2.2.2.2.1 : ℝ) / eq14ScaleS - (st2.2.2.2.2.1 : ℝ) / eq14ScaleS := by
    rw [← evenPartSum_sub_oddPartSum, ← hu_eq]
    linarith [h2.2.2.2.1, h2.2.2.2.2.1]
  set I := ∫ u in (0 : ℝ)..t, Real.exp (-u ^ 2 / 2)
  have hI_pos : 0 < I := by
    have hI_eq : I = Real.sqrt (2 * Real.pi) * (gaussProb t / 2) := by
      have h2pi : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
        have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        rw [eq_mul_inv_iff_mul_eq₀ hs.ne', ← Real.sqrt_mul (by positivity),
          show (2 / Real.pi) * (2 * Real.pi) = 2 ^ 2 by field_simp [Real.pi_pos.ne'],
          Real.sqrt_sq zero_le_two]
      have hgp : gaussProb t = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * I := by
        rw [gaussProb_eq_sqrt_two_div_pi_mul_integral, h2pi, mul_assoc]
      rw [hgp]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
    rw [hI_eq]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_pos (gaussProb_pos ht_pos) two_pos)
  have hIt_lo : t * ((st1.2.2.1 - st1.2.2.2.2.2 : ℕ) : ℝ) / eq14ScaleS ≤ I := by
    by_cases hsub : st1.2.2.2.2.2 ≤ st1.2.2.1
    · rw [Nat.cast_sub hsub, mul_div_assoc, sub_div]
      exact (mul_le_mul_of_nonneg_left hsum1 ht_pos.le).trans
        ((gaussianTailTaylorPoly_eq_mul_sum (2 * m) t).symm ▸
          gaussianTailTaylorPoly_even_le_integral m ht_pos.le)
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hsub), Nat.cast_zero, mul_zero, zero_div]
      exact hI_pos.le
  have hIt_hi : I ≤ t * ((st2.2.2.2.1 - st2.2.2.2.2.1 : ℕ) : ℝ) / eq14ScaleS := by
    have hI_le := (integral_le_gaussianTailTaylorPoly_odd m ht_pos.le).trans_eq
      (gaussianTailTaylorPoly_eq_mul_sum (2 * m + 1) t)
    have hpos_sum : 0 < (st2.2.2.2.1 : ℝ) / eq14ScaleS - (st2.2.2.2.2.1 : ℝ) / eq14ScaleS := by
      have : 0 < t * ((st2.2.2.2.1 : ℝ) / eq14ScaleS - (st2.2.2.2.2.1 : ℝ) / eq14ScaleS) :=
        lt_of_lt_of_le hI_pos (hI_le.trans (mul_le_mul_of_nonneg_left hsum2 ht_pos.le))
      exact pos_of_mul_pos_right this ht_pos.le
    have hsub : st2.2.2.2.2.1 ≤ st2.2.2.2.1 := by
      by_contra hnot
      have hle : (st2.2.2.2.1 : ℝ) ≤ (st2.2.2.2.2.1 : ℝ) := by exact_mod_cast le_of_not_ge hnot
      linarith [div_le_div_of_nonneg_right hle hS_pos.le]
    rw [Nat.cast_sub hsub, mul_div_assoc, sub_div]
    exact hI_le.trans (mul_le_mul_of_nonneg_left hsum2 ht_pos.le)
  have hc_lo : (eq14CLoS : ℝ) / eq14ScaleS < Real.sqrt (2 / Real.pi) := by
    rw [show (eq14CLoS : ℝ) / eq14ScaleS = 0.7978845608 by
      unfold eq14CLoS eq14ScaleS; norm_num]
    exact Real.sqrt_two_div_pi_gt
  have hc_hi : Real.sqrt (2 / Real.pi) < (eq14CHiS : ℝ) / eq14ScaleS := by
    rw [show (eq14CHiS : ℝ) / eq14ScaleS = 0.7978845609 by
      unfold eq14CHiS eq14ScaleS; norm_num]
    exact Real.sqrt_two_div_pi_lt
  set gLo := st1.2.2.1 - st1.2.2.2.2.2
  set gHi := st2.2.2.2.1 - st2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · dsimp only [eq14ProbBounds]
    have h1' : (((gLo * eq14CLoS / eq14ScaleS) * tNum / tDen : ℕ) : ℝ) / eq14ScaleS ≤
        ((gLo * eq14CLoS / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS * t := by
      have hdiv := nat_div_le_real_div ((gLo * eq14CLoS / eq14ScaleS) * tNum) tDen
      calc (((gLo * eq14CLoS / eq14ScaleS) * tNum / tDen : ℕ) : ℝ) / eq14ScaleS
          ≤ ((((gLo * eq14CLoS / eq14ScaleS) * tNum : ℕ) : ℝ) / tDen) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
        _ = ((gLo * eq14CLoS / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS * t := by
            dsimp [t]; push_cast; ring
    have h2' : ((gLo * eq14CLoS / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS ≤
        ((gLo : ℝ) / eq14ScaleS) * ((eq14CLoS : ℝ) / eq14ScaleS) := by
      have hdiv := nat_div_le_real_div (gLo * eq14CLoS) eq14ScaleS
      calc ((gLo * eq14CLoS / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS
          ≤ (((gLo * eq14CLoS : ℕ) : ℝ) / eq14ScaleS) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
        _ = ((gLo : ℝ) / eq14ScaleS) * ((eq14CLoS : ℝ) / eq14ScaleS) := by push_cast; ring
    have h3' : ((gLo : ℝ) / eq14ScaleS) * ((eq14CLoS : ℝ) / eq14ScaleS) * t ≤
        Real.sqrt (2 / Real.pi) * I := by
      calc ((gLo : ℝ) / eq14ScaleS) * ((eq14CLoS : ℝ) / eq14ScaleS) * t
          = ((eq14CLoS : ℝ) / eq14ScaleS) * (t * (gLo : ℝ) / eq14ScaleS) := by ring
        _ ≤ Real.sqrt (2 / Real.pi) * I :=
            mul_le_mul hc_lo.le hIt_lo (by positivity) (by positivity)
    exact h1'.trans ((mul_le_mul_of_nonneg_right h2' ht_pos.le).trans
      (h3'.trans_eq (gaussProb_eq_sqrt_two_div_pi_mul_integral t).symm))
  · dsimp only [eq14ProbBounds]
    have h1' : Real.sqrt (2 / Real.pi) * I ≤
        ((gHi : ℝ) / eq14ScaleS) * ((eq14CHiS : ℝ) / eq14ScaleS) * t := by
      calc Real.sqrt (2 / Real.pi) * I
          ≤ ((eq14CHiS : ℝ) / eq14ScaleS) * (t * (gHi : ℝ) / eq14ScaleS) :=
            mul_le_mul hc_hi.le hIt_hi hI_pos.le (by positivity)
        _ = ((gHi : ℝ) / eq14ScaleS) * ((eq14CHiS : ℝ) / eq14ScaleS) * t := by ring
    have h2' : ((gHi : ℝ) / eq14ScaleS) * ((eq14CHiS : ℝ) / eq14ScaleS) ≤
        (((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS := by
      have hdiv := real_div_le_nat_ceil_div (a := gHi * eq14CHiS) (b := eq14ScaleS)
        (by unfold eq14ScaleS; positivity)
      calc ((gHi : ℝ) / eq14ScaleS) * ((eq14CHiS : ℝ) / eq14ScaleS)
          = (((gHi * eq14CHiS : ℕ) : ℝ) / eq14ScaleS) / eq14ScaleS := by push_cast; ring
        _ ≤ (((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
    have h3' : (((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS * t ≤
        (((((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS) * tNum + tDen - 1) / tDen : ℕ) :
          ℝ) / eq14ScaleS := by
      have hdiv := real_div_le_nat_ceil_div
        (a := ((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS) * tNum) htDen
      calc (((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS : ℕ) : ℝ) / eq14ScaleS * t
          = (((((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS) * tNum : ℕ) : ℝ) / tDen) /
              eq14ScaleS := by
            dsimp [t]; push_cast; ring
        _ ≤ (((((gHi * eq14CHiS + eq14ScaleS - 1) / eq14ScaleS) * tNum + tDen - 1) / tDen : ℕ) :
              ℝ) / eq14ScaleS :=
            div_le_div_of_nonneg_right hdiv hS_pos.le
    rw [gaussProb_eq_sqrt_two_div_pi_mul_integral t]
    exact h1'.trans ((mul_le_mul_of_nonneg_right h2' ht_pos.le).trans h3')

private lemma coveredChain_le {a b : ℕ} :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      coveredChain a b L = true → L.all eq14CheckWit = true → a ≤ b := by
  intro L
  induction L generalizing a with
  | nil =>
    intro hcov _
    simp only [coveredChain, decide_eq_true_eq] at hcov
    exact hcov.le
  | cons w rest ih =>
    intro hcov hall
    simp only [coveredChain, Bool.and_eq_true, decide_eq_true_eq] at hcov
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hlt : w.1 < w.2.1 := (eq14CheckWit_spec hall.1).1.2.1
    exact (hcov.1 ▸ hlt.le).trans (ih hcov.2 hall.2)

private lemma mem_coveredChain {a b : ℕ} :
    ∀ L : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ),
      coveredChain a b L = true →
      L.all eq14CheckWit = true →
      a < b →
      ∀ {t : ℝ}, t ∈ Set.Icc ((a : ℝ) / 10000) ((b : ℝ) / 10000) →
        ∃ w, eq14CheckWit w = true ∧ t ∈ Set.Icc ((w.1 : ℝ) / 10000) ((w.2.1 : ℝ) / 10000) := by
  intro L
  induction L generalizing a with
  | nil =>
    intro hcov _ hab _ _
    simp only [coveredChain, decide_eq_true_eq] at hcov
    omega
  | cons w rest ih =>
    intro hcov hall hab t ht
    simp only [coveredChain, Bool.and_eq_true, decide_eq_true_eq] at hcov
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hwa, hrest⟩ := hcov
    obtain ⟨hw_ok, hall_rest⟩ := hall
    by_cases ht1 : t ≤ (w.2.1 : ℝ) / 10000
    · refine ⟨w, hw_ok, ?_, ht1⟩
      rw [hwa]
      exact ht.1
    · push Not at ht1
      have hw_le_b : w.2.1 ≤ b := coveredChain_le rest hrest hall_rest
      rcases eq_or_lt_of_le hw_le_b with heq | hlt
      · have hle : (b : ℝ) / 10000 < t := by rw [← heq]; exact ht1
        linarith [ht.2]
      · exact ih hrest hall_rest hlt ⟨ht1.le, ht.2⟩

/-- Every point $t \in [2 / 10000, 40000 / 10000]$ lies in an interval $[w.1 / 10000, w.2.1 /
10000]$ for some certified witness `w` with `eq14CheckWit w = true`. -/
theorem exists_eq14Wit_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc ((2 : ℝ) / 10000) ((40000 : ℝ) / 10000)) :
    ∃ w, eq14CheckWit w = true ∧ t ∈ Set.Icc ((w.1 : ℝ) / 10000) ((w.2.1 : ℝ) / 10000) :=
  mem_coveredChain allWits coveredChain_allWits allWits_all_checkWit (by decide) (by simpa using ht)

end Papers.arxiv_2202_12394
