module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2201_05704.TrigVerify

/-!
# Integer-Scaled Dual Certificates and Kernel Verification for Main Bounds

This module packages the explicit integer-scaled (`10^{-5}` parameter scale, `10^{-3}` box scale)
dual certificates for the Section 4 even-overlap lower bound (`3 / 8 ≤ ‖M‖_∞`) and the 15-box
covering partition of `[0, 1] × [0, 0.64] × [-0.64, 0.64]` proving `0.379005 ≤ μ`,
together with kernel-reducible `decide` proofs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_05704.sincCoeffLoZ`, `Papers.arxiv_2201_05704.sincCoeffHiZ`:
  `10^{-7}`-scale integer interval enclosure for `4 sin(m π / 2) / (m π)`.
* `Papers.arxiv_2201_05704.Sec4EvenCert`, `Papers.arxiv_2201_05704.sec4EvenCert`:
  Section 4 even-overlap certificate (`d_M = 9`, `R = 12`).
* `Papers.arxiv_2201_05704.DualCert`, `Papers.arxiv_2201_05704.InfeasCert`:
  integer-scaled dual and `f`-infeasibility box certificates and validity checkers.
* `Papers.arxiv_2201_05704.sec4EvenCert_valid`, `Papers.arxiv_2201_05704.t1Infeas14_valid`,
  `Papers.arxiv_2201_05704.t1DualCerts_valid`: kernel-checked `decide` validity theorems.
-/

namespace Papers.arxiv_2201_05704

@[expose] public section

/-- Verified `10^{-7}`-scale integer lower bound for `4 sin(m π / 2) / (m π)` (`1 ≤ m`). -/
def sincCoeffLoZ (m : ℕ) : ℤ :=
  if m = 0 ∨ m % 2 = 0 then 0
  else if (m - 1) / 2 % 2 = 0 then ((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℤ)
  else -((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℤ)

/-- Verified `10^{-7}`-scale integer upper bound for `4 sin(m π / 2) / (m π)` (`1 ≤ m`). -/
def sincCoeffHiZ (m : ℕ) : ℤ :=
  if m = 0 ∨ m % 2 = 0 then 0
  else if (m - 1) / 2 % 2 = 0 then ((ceilDivNat (4 * 10 ^ 15) (m * 314159265) : ℕ) : ℤ)
  else -((4 * 10 ^ 15 / (m * 314159266) : ℕ) : ℤ)

/-- Recursive `10^{-7}`-scale mode enclosure for Section 4 even cosine certificate `Φ(y / 2)`
on `[0, 4]`. -/
def sec4ModesAux (m : ℕ) : List ℤ → List (ℕ × ℤ × ℤ × ℤ × ℤ)
  | [] => []
  | c :: cs => (m, -(c * 100), -(c * 100), 0, 0) :: sec4ModesAux (m + 1) cs

/-- Section 4 even-overlap dual certificate (`10^{-5}` scalar/coeff scale, `y = 2x` on `[0, 4]`). -/
@[ext]
structure Sec4EvenCert where
  /-- Binary grid exponent `d_M` with `2^{d_M}` subintervals on `[0, 4]`. -/
  dM : ℕ
  /-- Constant dual multiplier `λ_0` in `10^{-5}` units. -/
  lam0Z : ℤ
  /-- Quadratic multiplier `λ_2 / 4` (for `y = 2x`) in `10^{-5}` units. -/
  lam2YZ : ℤ
  /-- Nonnegative cosine dual multipliers `c_1, …, c_R` in `10^{-5}` units. -/
  cs : List ℤ

/-- Integer secant validity check for `3 / 8 ≤ ‖M‖_∞` (`M` even) in `1 / (48 * 10^9)` units. -/
def Sec4EvenCert.isValid (cert : Sec4EvenCert) : Bool :=
  cert.dM ≤ 9 && 512 % 2 ^ cert.dM == 0 && cert.cs.all (fun c ↦ decide (0 ≤ c)) &&
    (let totY := secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
      0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs)
    decide ((9 : ℤ) * (totY : ℤ) ≤ (3 * cert.lam0Z + 2 * (4 * cert.lam2YZ)) * 80000))

/-- Recursive `10^{-7}`-scale mode intervals for `Φ(x)` on `[-2, 2]`. -/
def phiModesAux (m : ℕ) (muA2Z : ℤ) : List ℤ → List ℤ → List (ℕ × ℤ × ℤ × ℤ × ℤ)
  | a :: as, b :: bs =>
      let cVal := -(a * 100 - if m = 2 then 50 * muA2Z else 0)
      let sVal := b * 100
      (m, cVal, cVal, sVal, sVal) :: phiModesAux (m + 1) muA2Z as bs
  | _, _ => []

/-- Recursive `10^{-7}`-scale mode intervals for `Ψ(t)` on `[-1, 1]`. -/
def psiModesAux (m : ℕ) (etaPZ etaQZ : ℤ) :
    List ℤ → List ℤ → List ℤ → List ℤ → List (ℕ × ℤ × ℤ × ℤ × ℤ)
  | a :: as, b :: bs, u :: us, v :: vs =>
      let sLo := sincCoeffLoZ m
      let sHi := sincCoeffHiZ m
      let c1Lo := (a * sLo - 400 * a * u) / 100000 + (if m = 2 then etaPZ * 100 else 0)
      let c1Hi := ceilDivZ (a * sHi - 400 * a * u) 100000 + (if m = 2 then etaPZ * 100 else 0)
      let bSLo := if 0 ≤ b then b * sLo else b * sHi
      let bSHi := if 0 ≤ b then b * sHi else b * sLo
      let c2Lo := (bSLo - 400 * a * v) / 100000 + (if m = 2 then etaQZ * 100 else 0)
      let c2Hi := ceilDivZ (bSHi - 400 * a * v) 100000 + (if m = 2 then etaQZ * 100 else 0)
      (m, c1Lo, c1Hi, c2Lo, c2Hi) :: psiModesAux (m + 1) etaPZ etaQZ as bs us vs
  | _, _, _, _ => []

/-- Integer lower bound in `1 / (2 * 10^{11})` units for `(A x^2 + B x) / (2 * 10^5)` over
`x ∈ [loZ / 1000, hiZ / 1000]`. -/
def minQuadLB11 (A B loZ hiZ : ℤ) : ℤ :=
  let e1 := A * loZ * loZ + 1000 * B * loZ
  let e2 := A * hiZ * hiZ + 1000 * B * hiZ
  if 0 < A ∧ 2 * A * loZ ≤ -1000 * B ∧ -1000 * B ≤ 2 * A * hiZ then
    min (min e1 e2) ((-1000000 * B * B) / (4 * A))
  else min e1 e2

/-- Recursive sum `∑ α_m (u_m^2 + v_m^2)` in `10^{-15}` units. -/
def sumQuadZ : List ℤ → List ℤ → List ℤ → ℤ
  | a :: as, u :: us, v :: vs => a * (u * u + v * v) + sumQuadZ as us vs
  | _, _, _ => 0

/-- Integer-scaled dual certificate for a box `[h1Z, h2Z] × [p1Z, p2Z] × [q1Z, q2Z]` (`10^{-3}`
box coordinates, `10^{-5}` dual scalars and mode coefficients). -/
@[ext]
structure DualCert where
  /-- Lower bound `1000 * h_1`. -/
  h1Z : ℤ
  /-- Upper bound `1000 * h_2`. -/
  h2Z : ℤ
  /-- Lower bound `1000 * p_1`. -/
  p1Z : ℤ
  /-- Upper bound `1000 * p_2`. -/
  p2Z : ℤ
  /-- Lower bound `1000 * q_1`. -/
  q1Z : ℤ
  /-- Upper bound `1000 * q_2`. -/
  q2Z : ℤ
  /-- Binary grid exponent `d_M` on `[-2, 2]` (`2^{d_M}` subintervals). -/
  dM : ℕ
  /-- Binary grid exponent `d_f` on `[-1, 1]` (`2^{d_f}` subintervals). -/
  df : ℕ
  /-- `10^5 * λ_0`. -/
  lam0Z : ℤ
  /-- `10^5 * λ_1`. -/
  lam1Z : ℤ
  /-- `10^5 * μ_{h,-}`. -/
  muHlZ : ℤ
  /-- `10^5 * μ_{h,+}`. -/
  muHuZ : ℤ
  /-- `10^5 * μ_{A_2}`. -/
  muA2Z : ℤ
  /-- `10^5 * k_0`. -/
  k0Z : ℤ
  /-- `10^5 * η_h`. -/
  etaHZ : ℤ
  /-- `10^5 * η_p`. -/
  etaPZ : ℤ
  /-- `10^5 * η_q`. -/
  etaQZ : ℤ
  /-- `10^5 * α_m` (`≥ 0`), `m = 1, …, R`. -/
  alphas : List ℤ
  /-- `10^5 * β_m`, `m = 1, …, R`. -/
  betas : List ℤ
  /-- `10^5 * u_m`, `m = 1, …, R`. -/
  ums : List ℤ
  /-- `10^5 * v_m`, `m = 1, …, R`. -/
  vms : List ℤ

/-- Integral of `max 0 Φ` (`10^{-9}` units) on `[-2, 2]` for a `DualCert`. -/
def DualCert.totM (c : DualCert) : ℕ :=
  secantPolyGridSumZ c.dM (-2) 4 (2 ^ c.dM) c.lam0Z c.lam1Z (c.muHlZ - c.muHuZ)
    256 (512 / 2 ^ c.dM) (phiModesAux 1 c.muA2Z c.alphas c.betas)

/-- Integral of `max 0 Ψ` (`10^{-9}` units) on `[-1, 1]` for a `DualCert`. -/
def DualCert.totf (c : DualCert) : ℕ :=
  secantPolyGridSumZ c.df (-1) 2 (2 ^ c.df) c.k0Z c.etaHZ 0
    384 (256 / 2 ^ c.df) (psiModesAux 1 c.etaPZ c.etaQZ c.alphas c.betas c.ums c.vms)

/-- Unscaled numerator (`1 / (6 * 10^{15})` units) of the rigorous dual lower bound for `c`. -/
def DualCert.lhsScaled (c : DualCert) : ℤ :=
  let lam2Z := c.muHlZ - c.muHuZ
  let sumQ := sumQuadZ c.alphas c.ums c.vms
  let mh := minQuadLB11 lam2Z (2 * c.lam1Z - c.etaHZ) c.h1Z c.h2Z
  let mp := minQuadLB11 (-c.muA2Z) (2 * c.etaPZ) c.p1Z c.p2Z
  let mq := minQuadLB11 (-c.muA2Z) (2 * c.etaQZ) c.q1Z c.q2Z
  c.lam0Z * 60000000000 + lam2Z * 40000000000 + c.k0Z * 60000000000 -
    24 * sumQ - 6000000 * (c.totf : ℤ) + 30000 * (mh + mp + mq)

/-- Structural and numerical certificate check certifying `0.379005 ≤ overlapSupNorm f` on the
box of `c`. -/
def DualCert.isValid (c : DualCert) : Bool :=
  decide (c.h1Z ≤ c.h2Z ∧ c.p1Z ≤ c.p2Z ∧ c.q1Z ≤ c.q2Z) &&
    decide (c.dM ≤ 9 ∧ 512 % 2 ^ c.dM == 0 ∧ c.df ≤ 8 ∧ 256 % 2 ^ c.df == 0) &&
    decide (2 ≤ c.alphas.length ∧ c.betas.length = c.alphas.length ∧
      c.ums.length = c.alphas.length ∧ c.vms.length = c.alphas.length) &&
    c.alphas.all (fun a ↦ decide (0 ≤ a)) &&
    decide (0 < c.totM ∧ 2274030 * (c.totM : ℤ) ≤ c.lhsScaled)

/-- Integer-scaled pure-`f` infeasibility certificate on `[h1Z, h2Z] × [p1Z, p2Z] × [q1Z, q2Z]`
(`10^{-3}` box scale, `10^{-5}` coefficient scale). -/
@[ext]
structure InfeasCert where
  /-- Lower bound `1000 * h_1`. -/
  h1Z : ℤ
  /-- Upper bound `1000 * h_2`. -/
  h2Z : ℤ
  /-- Lower bound `1000 * p_1`. -/
  p1Z : ℤ
  /-- Upper bound `1000 * p_2`. -/
  p2Z : ℤ
  /-- Lower bound `1000 * q_1`. -/
  q1Z : ℤ
  /-- Upper bound `1000 * q_2`. -/
  q2Z : ℤ
  /-- Binary grid exponent `d_f` on `[-1, 1]` (`2^{d_f}` subintervals). -/
  df : ℕ
  /-- `10^5 * k_0`. -/
  k0Z : ℤ
  /-- `10^5 * η_h`. -/
  ehZ : ℤ
  /-- `10^5 * η_p`. -/
  epZ : ℤ
  /-- `10^5 * η_q`. -/
  eqZ : ℤ

/-- Integral upper bound (`10^{-9}` units) of `max 0 Ψ_0` on `[-1, 1]` for `InfeasCert`. -/
def InfeasCert.totf (c : InfeasCert) : ℕ :=
  secantPolyGridSumZ c.df (-1) 2 (2 ^ c.df) c.k0Z c.ehZ 0 384 (256 / 2 ^ c.df)
    [(2, c.epZ * 100, c.epZ * 100, c.eqZ * 100, c.eqZ * 100)]

/-- Exact `10^{-9}`-scale infeasibility gap check for `InfeasCert`. -/
def InfeasCert.isValid (c : InfeasCert) : Bool :=
  decide (c.h1Z ≤ c.h2Z ∧ c.p1Z ≤ c.p2Z ∧ c.q1Z ≤ c.q2Z ∧ c.df ≤ 8 ∧ 256 % 2 ^ c.df == 0) &&
    decide ((c.totf : ℤ) < c.k0Z * 10000 + min (-c.ehZ * c.h1Z * 5) (-c.ehZ * c.h2Z * 5) +
      min (c.epZ * c.p1Z * 10) (c.epZ * c.p2Z * 10) +
      min (c.eqZ * c.q1Z * 10) (c.eqZ * c.q2Z * 10))

/-- Verified Section 4 even-overlap dual certificate (`R = 12`, `K_M = 512` on `[0, 4]`). -/
def sec4EvenCert : Sec4EvenCert where
  dM := 9
  lam0Z := 124638
  lam2YZ := -18608
  cs :=
    [ 0, 61676, 34264, 20189, 5233, 1735, 0, 1121, 712, 571, 0, 0 ]

/-- Certificate 1 (`dual` on `[0.0, 0.5] × [0.0, 0.32] × [-0.64, -0.32]`). -/
def t1Dual01 : DualCert where
  h1Z := 0; h2Z := 500; p1Z := 0; p2Z := 320
  q1Z := -640; q2Z := -320; dM := 6; df := 5
  lam0Z := 45308; lam1Z := -7043; muHlZ := 0; muHuZ := 17039; muA2Z := 0
  k0Z := -566; etaHZ := -22606; etaPZ := 0; etaQZ := -47388
  alphas :=
    [ 0, 9486, 26917, 10235, 0, 0 ]
  betas :=
    [ 42955, 23444, 0, -16105, -7417, -1832 ]
  ums :=
    [ 0, 0, -10610, 0, 0, 0 ]
  vms :=
    [ 0, -16000, -15504, -635, 0, 0 ]

/-- Certificate 2 (`dual` on `[0.0, 0.5] × [0.0, 0.32] × [-0.32, 0.0]`). -/
def t1Dual02 : DualCert where
  h1Z := 0; h2Z := 500; p1Z := 0; p2Z := 320
  q1Z := -320; q2Z := 0; dM := 8; df := 7
  lam0Z := 56450; lam1Z := -3624; muHlZ := 0; muHuZ := 24326; muA2Z := 38819
  k0Z := -2051; etaHZ := -19411; etaPZ := 6211; etaQZ := -6211
  alphas :=
    [ 0, 0, 14636, 17924, 15118, 7710, 3896, 2599, 1443, 631 ]
  betas :=
    [ 17055, 10977, 3666, -9442, -10476, -6454, -235, 1514, 1193, 210 ]
  ums :=
    [ 0, 0, -134, -1533, 3252, 3109, -1866, -3262, 1636, 4471 ]
  vms :=
    [ 0, 0, -2658, -2656, -2158, -1254, -78, 1088, 1695, 1024 ]

/-- Certificate 3 (`dual` on `[0.0, 0.5] × [0.32, 0.64] × [-0.64, -0.32]`). -/
def t1Dual03 : DualCert where
  h1Z := 0; h2Z := 500; p1Z := 320; p2Z := 640
  q1Z := -640; q2Z := -320; dM := 6; df := 5
  lam0Z := 38952; lam1Z := -1074; muHlZ := 0; muHuZ := 11993; muA2Z := 0
  k0Z := -5899; etaHZ := -8144; etaPZ := 28821; etaQZ := -64324
  alphas :=
    [ 0, 20366, 25242, 0, 0, 0 ]
  betas :=
    [ 41640, 25144, -9703, -12675, -1995, -1731 ]
  ums :=
    [ 0, 16000, 160, 0, 0, 0 ]
  vms :=
    [ 0, -16000, -13947, 0, 0, 0 ]

/-- Certificate 4 (`dual` on `[0.0, 0.25] × [0.32, 0.48] × [-0.32, -0.16]`). -/
def t1Dual04 : DualCert where
  h1Z := 0; h2Z := 250; p1Z := 320; p2Z := 480
  q1Z := -320; q2Z := -160; dM := 6; df := 5
  lam0Z := 50550; lam1Z := -14647; muHlZ := 0; muHuZ := 21985; muA2Z := 0
  k0Z := -2988; etaHZ := -34791; etaPZ := 7439; etaQZ := -25234
  alphas :=
    [ 0, 0, 17560, 10346, 127, 240 ]
  betas :=
    [ 40769, 10544, 0, -13762, -6024, -488 ]
  ums :=
    [ 0, 16000, -441, -5366, -3416, 0 ]
  vms :=
    [ 0, -8000, -9544, -4538, -1348, 0 ]

/-- Certificate 5 (`dual` on `[0.0, 0.125] × [0.32, 0.48] × [-0.16, 0.0]`). -/
def t1Dual05 : DualCert where
  h1Z := 0; h2Z := 125; p1Z := 320; p2Z := 480
  q1Z := -160; q2Z := 0; dM := 9; df := 8
  lam0Z := 55774; lam1Z := -2198; muHlZ := 0; muHuZ := 24598; muA2Z := 23346
  k0Z := -2991; etaHZ := -7470; etaPZ := 9338; etaQZ := -1868
  alphas :=
    [ 0, 0, 19744, 24275, 13857, 6072, 0, 1696, 808, 1120, 12, 101 ]
  betas :=
    [ 6032, 2007, 211, -2677, -2063, 0, 230, 229, -646, 64, 100, 335 ]
  ums :=
    [ 0, 0, 1679, -2690, 2490, 6566, 0, -1578, -2432, 2360, 5827, 1141 ]
  vms :=
    [ 0, 0, -263, -328, -440, -527, 0, -710, -816, -897, -898, -588 ]

/-- Certificate 6 (`dual` on `[0.125, 0.25] × [0.32, 0.48] × [-0.16, 0.0]`). -/
def t1Dual06 : DualCert where
  h1Z := 125; h2Z := 250; p1Z := 320; p2Z := 480
  q1Z := -160; q2Z := 0; dM := 6; df := 5
  lam0Z := 52142; lam1Z := 15917; muHlZ := 0; muHuZ := 23320; muA2Z := 6533
  k0Z := -1828; etaHZ := -20827; etaPZ := 5016; etaQZ := -523
  alphas :=
    [ 0, 0, 14159, 8937, 0, 0 ]
  betas :=
    [ 13099, 40637, 8956, 0, -2574, 0 ]
  ums :=
    [ 0, 0, -2179, -4300, 5390, 13268 ]
  vms :=
    [ 0, 0, -3948, -2927, -3437, -3203 ]

/-- Certificate 7 (`dual` on `[0.0, 0.25] × [0.48, 0.64] × [-0.32, 0.0]`). -/
def t1Dual07 : DualCert where
  h1Z := 0; h2Z := 250; p1Z := 480; p2Z := 640
  q1Z := -320; q2Z := 0; dM := 6; df := 5
  lam0Z := 50693; lam1Z := 2928; muHlZ := 0; muHuZ := 23972; muA2Z := 0
  k0Z := -5611; etaHZ := -138; etaPZ := 24998; etaQZ := 0
  alphas :=
    [ 0, 10354, 23419, 19084, 0, 0 ]
  betas :=
    [ 0, 4537, 206, -15, 0, 0 ]
  ums :=
    [ 0, 24000, 4657, -6090, 0, 0 ]
  vms :=
    [ 0, 0, 22, -201, 0, 0 ]

/-- Certificate 8 (`dual` on `[0.25, 0.5] × [0.32, 0.64] × [-0.32, 0.0]`). -/
def t1Dual08 : DualCert where
  h1Z := 250; h2Z := 500; p1Z := 320; p2Z := 640
  q1Z := -320; q2Z := 0; dM := 6; df := 5
  lam0Z := 48835; lam1Z := 11500; muHlZ := 0; muHuZ := 20151; muA2Z := 0
  k0Z := -3599; etaHZ := -39556; etaPZ := 11118; etaQZ := 0
  alphas :=
    [ 0, 3039, 20098, 9691, 557, 74 ]
  betas :=
    [ 21806, 39587, 6695, -3055, -3584, -81 ]
  ums :=
    [ 0, 16000, -1304, -3993, 1302, 4360 ]
  vms :=
    [ 0, -7563, -1794, -773, -8134, -15810 ]

/-- Certificate 9 (`dual` on `[0.5, 1.0] × [0.0, 0.64] × [-0.64, 0.0]`). -/
def t1Dual09 : DualCert where
  h1Z := 500; h2Z := 1000; p1Z := 0; p2Z := 640
  q1Z := -640; q2Z := 0; dM := 6; df := 5
  lam0Z := 51370; lam1Z := 22570; muHlZ := 0; muHuZ := 24237; muA2Z := 0
  k0Z := -73; etaHZ := -13772; etaPZ := 17; etaQZ := 0
  alphas :=
    [ 0, 3040, 13058, 8903, 0, 1387 ]
  betas :=
    [ 7918, 42240, 6623, 0, -498, 0 ]
  ums :=
    [ 31789, 0, -10554, -55, 6484, 0 ]
  vms :=
    [ -14951, -11361, -713, -2737, -11699, 0 ]

/-- Certificate 10 (`dual` on `[0.0, 0.5] × [0.0, 0.32] × [0.0, 0.64]`). -/
def t1Dual10 : DualCert where
  h1Z := 0; h2Z := 500; p1Z := 0; p2Z := 320
  q1Z := 0; q2Z := 640; dM := 8; df := 7
  lam0Z := 59328; lam1Z := 15380; muHlZ := 0; muHuZ := 27456; muA2Z := 50805
  k0Z := -1048; etaHZ := -10293; etaPZ := 2946; etaQZ := 16258
  alphas :=
    [ 0, 0, 4916, 14812, 13389, 9901, 3331, 2601, 666, 864 ]
  betas :=
    [ -4428, 33127, 20801, 24019, 10223, 6071, 0, 0, -376, 93 ]
  ums :=
    [ 0, 0, 1693, 710, 3248, 1623, -1912, -2457, 393, 2581 ]
  vms :=
    [ 0, 0, 1436, -62, 37, 2316, 2255, -1815, -3899, 475 ]

/-- Certificate 11 (`dual` on `[0.0, 0.25] × [0.32, 0.48] × [0.0, 0.32]`). -/
def t1Dual11 : DualCert where
  h1Z := 0; h2Z := 250; p1Z := 320; p2Z := 480
  q1Z := 0; q2Z := 320; dM := 9; df := 8
  lam0Z := 55757; lam1Z := 8429; muHlZ := 0; muHuZ := 24515; muA2Z := 23848
  k0Z := -3067; etaHZ := 6898; etaPZ := 9539; etaQZ := 3816
  alphas :=
    [ 0, 0, 19952, 24373, 14306, 6041, 0, 1420, 782, 1041, 40, 60 ]
  betas :=
    [ -7183, 9670, 2294, 4487, 184, 0, -592, -497, -302, -747, -410, -362 ]
  ums :=
    [ 0, 0, 1716, -2639, 2504, 6590, 0, -1571, -2567, 2047, 5604, 1300 ]
  vms :=
    [ 0, 0, 57, 31, 15, 131, 0, 346, 164, 224, 1326, 3768 ]

/-- Certificate 12 (`dual` on `[0.0, 0.25] × [0.48, 0.64] × [0.0, 0.32]`). -/
def t1Dual12 : DualCert where
  h1Z := 0; h2Z := 250; p1Z := 480; p2Z := 640
  q1Z := 0; q2Z := 320; dM := 6; df := 5
  lam0Z := 50476; lam1Z := 2651; muHlZ := 0; muHuZ := 23623; muA2Z := 0
  k0Z := -5707; etaHZ := -604; etaPZ := 25163; etaQZ := 193
  alphas :=
    [ 0, 10284, 23778, 18777, 0, 0 ]
  betas :=
    [ 0, 3976, 0, -84, 0, 0 ]
  ums :=
    [ 0, 24000, 4614, -6220, 0, 0 ]
  vms :=
    [ 0, 0, 24, -72, 0, 0 ]

/-- Certificate 13 (`dual` on `[0.25, 0.5] × [0.32, 0.64] × [0.0, 0.32]`). -/
def t1Dual13 : DualCert where
  h1Z := 250; h2Z := 500; p1Z := 320; p2Z := 640
  q1Z := 0; q2Z := 320; dM := 6; df := 5
  lam0Z := 66158; lam1Z := 89014; muHlZ := 0; muHuZ := 52389; muA2Z := 0
  k0Z := -3525; etaHZ := 52387; etaPZ := 13894; etaQZ := 40445
  alphas :=
    [ 0, 13715, 0, 27097, 5676, 1263 ]
  betas :=
    [ -65963, 67992, 18940, 566, -345, -6254 ]
  ums :=
    [ 0, 16000, 0, 3896, -1351, -6205 ]
  vms :=
    [ 0, 0, 0, 3454, -7025, -5395 ]

/-- Certificate 14 (`infeas` on `[0.0, 0.5] × [0.32, 0.64] × [0.32, 0.64]`). -/
def t1Infeas14 : InfeasCert where
  h1Z := 0; h2Z := 500; p1Z := 320; p2Z := 640
  q1Z := 320; q2Z := 640; df := 6
  k0Z := -10153; ehZ := -500000; epZ := 203400; eqZ := 422739

/-- Certificate 15 (`dual` on `[0.5, 1.0] × [0.0, 0.64] × [0.0, 0.64]`). -/
def t1Dual15 : DualCert where
  h1Z := 500; h2Z := 1000; p1Z := 0; p2Z := 640
  q1Z := 0; q2Z := 640; dM := 6; df := 5
  lam0Z := 61660; lam1Z := 137171; muHlZ := 0; muHuZ := 62601; muA2Z := 0
  k0Z := -4157; etaHZ := -755905; etaPZ := 0; etaQZ := 484294
  alphas :=
    [ 0, 25771, 0, 63282, 0, 0 ]
  betas :=
    [ -117092, 95492, 7393, 0, -7204, -26568 ]
  ums :=
    [ 31832, 0, 0, 0, 0, 0 ]
  vms :=
    [ -13185, 0, 0, 31846, 0, 0 ]

/-- List of the 14 dual box certificates in the 15-box cover of Theorem 1. -/
def t1DualCerts : List DualCert :=
  [ t1Dual01, t1Dual02, t1Dual03, t1Dual04, t1Dual05, t1Dual06, t1Dual07, t1Dual08, t1Dual09,
    t1Dual10, t1Dual11, t1Dual12, t1Dual13, t1Dual15 ]

end

public section

@[simp]
theorem sec4ModesAux_nil (m : ℕ) : sec4ModesAux m [] = [] := by rfl

@[simp]
theorem sec4ModesAux_cons (m : ℕ) (c : ℤ) (cs : List ℤ) :
    sec4ModesAux m (c :: cs) =
      (m, -(c * 100), -(c * 100), 0, 0) :: sec4ModesAux (m + 1) cs := by rfl

theorem Sec4EvenCert.isValid_def (cert : Sec4EvenCert) :
    cert.isValid =
      (cert.dM ≤ 9 && 512 % 2 ^ cert.dM == 0 && cert.cs.all (fun c ↦ decide (0 ≤ c)) &&
        (let totY := secantPolyGridSumZ cert.dM 0 4 (2 ^ cert.dM) cert.lam0Z 0 cert.lam2YZ
          0 (512 / 2 ^ cert.dM) (sec4ModesAux 1 cert.cs)
        decide ((9 : ℤ) * (totY : ℤ) ≤
          (3 * cert.lam0Z + 2 * (4 * cert.lam2YZ)) * 80000))) := by rfl

@[simp]
theorem phiModesAux_nil_left (m : ℕ) (muA2Z : ℤ) (bs : List ℤ) :
    phiModesAux m muA2Z [] bs = [] := by rfl

@[simp]
theorem phiModesAux_nil_right (m : ℕ) (muA2Z : ℤ) (as : List ℤ) :
    phiModesAux m muA2Z as [] = [] := by cases as <;> rfl

@[simp]
theorem phiModesAux_cons (m : ℕ) (muA2Z a : ℤ) (as : List ℤ) (b : ℤ) (bs : List ℤ) :
    phiModesAux m muA2Z (a :: as) (b :: bs) =
      let cVal := -(a * 100 - if m = 2 then 50 * muA2Z else 0)
      let sVal := b * 100
      (m, cVal, cVal, sVal, sVal) :: phiModesAux (m + 1) muA2Z as bs := by rfl

@[simp]
theorem psiModesAux_nil_one (m : ℕ) (etaPZ etaQZ : ℤ) (bs us vs : List ℤ) :
    psiModesAux m etaPZ etaQZ [] bs us vs = [] := by rfl

@[simp]
theorem psiModesAux_nil_two (m : ℕ) (etaPZ etaQZ : ℤ) (as us vs : List ℤ) :
    psiModesAux m etaPZ etaQZ as [] us vs = [] := by cases as <;> rfl

@[simp]
theorem psiModesAux_nil_three (m : ℕ) (etaPZ etaQZ : ℤ) (as bs vs : List ℤ) :
    psiModesAux m etaPZ etaQZ as bs [] vs = [] := by cases as <;> cases bs <;> rfl

@[simp]
theorem psiModesAux_nil_four (m : ℕ) (etaPZ etaQZ : ℤ) (as bs us : List ℤ) :
    psiModesAux m etaPZ etaQZ as bs us [] = [] := by
  cases as <;> cases bs <;> cases us <;> rfl

@[simp]
theorem psiModesAux_cons (m : ℕ) (etaPZ etaQZ a : ℤ) (as : List ℤ)
    (b : ℤ) (bs : List ℤ) (u : ℤ) (us : List ℤ) (v : ℤ) (vs : List ℤ) :
    psiModesAux m etaPZ etaQZ (a :: as) (b :: bs) (u :: us) (v :: vs) =
      let sLo := sincCoeffLoZ m
      let sHi := sincCoeffHiZ m
      let c1Lo := (a * sLo - 400 * a * u) / 100000 + (if m = 2 then etaPZ * 100 else 0)
      let c1Hi := ceilDivZ (a * sHi - 400 * a * u) 100000 +
        (if m = 2 then etaPZ * 100 else 0)
      let bSLo := if 0 ≤ b then b * sLo else b * sHi
      let bSHi := if 0 ≤ b then b * sHi else b * sLo
      let c2Lo := (bSLo - 400 * a * v) / 100000 + (if m = 2 then etaQZ * 100 else 0)
      let c2Hi := ceilDivZ (bSHi - 400 * a * v) 100000 +
        (if m = 2 then etaQZ * 100 else 0)
      (m, c1Lo, c1Hi, c2Lo, c2Hi) :: psiModesAux (m + 1) etaPZ etaQZ as bs us vs := by rfl

theorem DualCert.totM_def (c : DualCert) :
    c.totM = secantPolyGridSumZ c.dM (-2) 4 (2 ^ c.dM) c.lam0Z c.lam1Z (c.muHlZ - c.muHuZ)
      256 (512 / 2 ^ c.dM) (phiModesAux 1 c.muA2Z c.alphas c.betas) := by rfl

theorem DualCert.totf_def (c : DualCert) :
    c.totf = secantPolyGridSumZ c.df (-1) 2 (2 ^ c.df) c.k0Z c.etaHZ 0
      384 (256 / 2 ^ c.df)
      (psiModesAux 1 c.etaPZ c.etaQZ c.alphas c.betas c.ums c.vms) := by rfl

theorem DualCert.lhsScaled_def (c : DualCert) :
    c.lhsScaled =
      (let lam2Z := c.muHlZ - c.muHuZ
      let sumQ := sumQuadZ c.alphas c.ums c.vms
      let mh := minQuadLB11 lam2Z (2 * c.lam1Z - c.etaHZ) c.h1Z c.h2Z
      let mp := minQuadLB11 (-c.muA2Z) (2 * c.etaPZ) c.p1Z c.p2Z
      let mq := minQuadLB11 (-c.muA2Z) (2 * c.etaQZ) c.q1Z c.q2Z
      c.lam0Z * 60000000000 + lam2Z * 40000000000 + c.k0Z * 60000000000 -
        24 * sumQ - 6000000 * (c.totf : ℤ) + 30000 * (mh + mp + mq)) := by rfl

theorem DualCert.isValid_def (c : DualCert) :
    c.isValid =
      (decide (c.h1Z ≤ c.h2Z ∧ c.p1Z ≤ c.p2Z ∧ c.q1Z ≤ c.q2Z) &&
        decide (c.dM ≤ 9 ∧ 512 % 2 ^ c.dM == 0 ∧ c.df ≤ 8 ∧ 256 % 2 ^ c.df == 0) &&
        decide (2 ≤ c.alphas.length ∧ c.betas.length = c.alphas.length ∧
          c.ums.length = c.alphas.length ∧ c.vms.length = c.alphas.length) &&
        c.alphas.all (fun a ↦ decide (0 ≤ a)) &&
        decide (0 < c.totM ∧ 2274030 * (c.totM : ℤ) ≤ c.lhsScaled)) := by rfl

theorem InfeasCert.totf_def (c : InfeasCert) :
    c.totf = secantPolyGridSumZ c.df (-1) 2 (2 ^ c.df) c.k0Z c.ehZ 0 384 (256 / 2 ^ c.df)
      [(2, c.epZ * 100, c.epZ * 100, c.eqZ * 100, c.eqZ * 100)] := by rfl

theorem InfeasCert.isValid_def (c : InfeasCert) :
    c.isValid =
      (decide (c.h1Z ≤ c.h2Z ∧ c.p1Z ≤ c.p2Z ∧ c.q1Z ≤ c.q2Z ∧ c.df ≤ 8 ∧ 256 % 2 ^ c.df == 0) &&
        decide ((c.totf : ℤ) < c.k0Z * 10000 + min (-c.ehZ * c.h1Z * 5) (-c.ehZ * c.h2Z * 5) +
          min (c.epZ * c.p1Z * 10) (c.epZ * c.p2Z * 10) +
          min (c.eqZ * c.q1Z * 10) (c.eqZ * c.q2Z * 10))) := by rfl

theorem sec4EvenCert_lam0Z : sec4EvenCert.lam0Z = 124638 := by rfl

theorem sec4EvenCert_lam2YZ : sec4EvenCert.lam2YZ = -18608 := by rfl

theorem t1DualCerts_def : t1DualCerts =
    [ t1Dual01, t1Dual02, t1Dual03, t1Dual04, t1Dual05, t1Dual06, t1Dual07, t1Dual08, t1Dual09,
      t1Dual10, t1Dual11, t1Dual12, t1Dual13, t1Dual15 ] := by rfl

theorem t1Infeas14_box :
    t1Infeas14.h1Z = 0 ∧ t1Infeas14.h2Z = 500 ∧ t1Infeas14.p1Z = 320 ∧
      t1Infeas14.p2Z = 640 ∧ t1Infeas14.q1Z = 320 ∧ t1Infeas14.q2Z = 640 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual01_box :
    t1Dual01.h1Z = 0 ∧ t1Dual01.h2Z = 500 ∧ t1Dual01.p1Z = 0 ∧
      t1Dual01.p2Z = 320 ∧ t1Dual01.q1Z = -640 ∧ t1Dual01.q2Z = -320 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual02_box :
    t1Dual02.h1Z = 0 ∧ t1Dual02.h2Z = 500 ∧ t1Dual02.p1Z = 0 ∧
      t1Dual02.p2Z = 320 ∧ t1Dual02.q1Z = -320 ∧ t1Dual02.q2Z = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual03_box :
    t1Dual03.h1Z = 0 ∧ t1Dual03.h2Z = 500 ∧ t1Dual03.p1Z = 320 ∧
      t1Dual03.p2Z = 640 ∧ t1Dual03.q1Z = -640 ∧ t1Dual03.q2Z = -320 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual04_box :
    t1Dual04.h1Z = 0 ∧ t1Dual04.h2Z = 250 ∧ t1Dual04.p1Z = 320 ∧
      t1Dual04.p2Z = 480 ∧ t1Dual04.q1Z = -320 ∧ t1Dual04.q2Z = -160 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual05_box :
    t1Dual05.h1Z = 0 ∧ t1Dual05.h2Z = 125 ∧ t1Dual05.p1Z = 320 ∧
      t1Dual05.p2Z = 480 ∧ t1Dual05.q1Z = -160 ∧ t1Dual05.q2Z = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual06_box :
    t1Dual06.h1Z = 125 ∧ t1Dual06.h2Z = 250 ∧ t1Dual06.p1Z = 320 ∧
      t1Dual06.p2Z = 480 ∧ t1Dual06.q1Z = -160 ∧ t1Dual06.q2Z = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual07_box :
    t1Dual07.h1Z = 0 ∧ t1Dual07.h2Z = 250 ∧ t1Dual07.p1Z = 480 ∧
      t1Dual07.p2Z = 640 ∧ t1Dual07.q1Z = -320 ∧ t1Dual07.q2Z = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual08_box :
    t1Dual08.h1Z = 250 ∧ t1Dual08.h2Z = 500 ∧ t1Dual08.p1Z = 320 ∧
      t1Dual08.p2Z = 640 ∧ t1Dual08.q1Z = -320 ∧ t1Dual08.q2Z = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual09_box :
    t1Dual09.h1Z = 500 ∧ t1Dual09.h2Z = 1000 ∧ t1Dual09.p1Z = 0 ∧
      t1Dual09.p2Z = 640 ∧ t1Dual09.q1Z = -640 ∧ t1Dual09.q2Z = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual10_box :
    t1Dual10.h1Z = 0 ∧ t1Dual10.h2Z = 500 ∧ t1Dual10.p1Z = 0 ∧
      t1Dual10.p2Z = 320 ∧ t1Dual10.q1Z = 0 ∧ t1Dual10.q2Z = 640 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual11_box :
    t1Dual11.h1Z = 0 ∧ t1Dual11.h2Z = 250 ∧ t1Dual11.p1Z = 320 ∧
      t1Dual11.p2Z = 480 ∧ t1Dual11.q1Z = 0 ∧ t1Dual11.q2Z = 320 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual12_box :
    t1Dual12.h1Z = 0 ∧ t1Dual12.h2Z = 250 ∧ t1Dual12.p1Z = 480 ∧
      t1Dual12.p2Z = 640 ∧ t1Dual12.q1Z = 0 ∧ t1Dual12.q2Z = 320 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual13_box :
    t1Dual13.h1Z = 250 ∧ t1Dual13.h2Z = 500 ∧ t1Dual13.p1Z = 320 ∧
      t1Dual13.p2Z = 640 ∧ t1Dual13.q1Z = 0 ∧ t1Dual13.q2Z = 320 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem t1Dual15_box :
    t1Dual15.h1Z = 500 ∧ t1Dual15.h2Z = 1000 ∧ t1Dual15.p1Z = 0 ∧
      t1Dual15.p2Z = 640 ∧ t1Dual15.q1Z = 0 ∧ t1Dual15.q2Z = 640 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Kernel check of `sec4EvenCert`. -/
theorem sec4EvenCert_valid : sec4EvenCert.isValid = true := by decide

/-- Kernel check of `t1Infeas14`. -/
theorem t1Infeas14_valid : t1Infeas14.isValid = true := by decide

/-- Kernel check of `t1Dual01`. -/
theorem t1Dual01_valid : t1Dual01.isValid = true := by decide

/-- Kernel check of `t1Dual02`. -/
theorem t1Dual02_valid : t1Dual02.isValid = true := by decide

/-- Kernel check of `t1Dual03`. -/
theorem t1Dual03_valid : t1Dual03.isValid = true := by decide

/-- Kernel check of `t1Dual04`. -/
theorem t1Dual04_valid : t1Dual04.isValid = true := by decide

/-- Kernel check of `t1Dual05`. -/
theorem t1Dual05_valid : t1Dual05.isValid = true := by decide

/-- Kernel check of `t1Dual06`. -/
theorem t1Dual06_valid : t1Dual06.isValid = true := by decide

/-- Kernel check of `t1Dual07`. -/
theorem t1Dual07_valid : t1Dual07.isValid = true := by decide

/-- Kernel check of `t1Dual08`. -/
theorem t1Dual08_valid : t1Dual08.isValid = true := by decide

/-- Kernel check of `t1Dual09`. -/
theorem t1Dual09_valid : t1Dual09.isValid = true := by decide

/-- Kernel check of `t1Dual10`. -/
theorem t1Dual10_valid : t1Dual10.isValid = true := by decide

/-- Kernel check of `t1Dual11`. -/
theorem t1Dual11_valid : t1Dual11.isValid = true := by decide

/-- Kernel check of `t1Dual12`. -/
theorem t1Dual12_valid : t1Dual12.isValid = true := by decide

/-- Kernel check of `t1Dual13`. -/
theorem t1Dual13_valid : t1Dual13.isValid = true := by decide

/-- Kernel check of `t1Dual15`. -/
theorem t1Dual15_valid : t1Dual15.isValid = true := by decide

/-- Every entry in `t1DualCerts` passes `DualCert.isValid`. -/
theorem t1DualCerts_valid : ∀ c ∈ t1DualCerts, c.isValid = true := by
  intro c hc
  simp only [t1DualCerts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact t1Dual01_valid
  · exact t1Dual02_valid
  · exact t1Dual03_valid
  · exact t1Dual04_valid
  · exact t1Dual05_valid
  · exact t1Dual06_valid
  · exact t1Dual07_valid
  · exact t1Dual08_valid
  · exact t1Dual09_valid
  · exact t1Dual10_valid
  · exact t1Dual11_valid
  · exact t1Dual12_valid
  · exact t1Dual13_valid
  · exact t1Dual15_valid

end

end Papers.arxiv_2201_05704
