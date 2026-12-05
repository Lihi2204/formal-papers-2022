module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Fahad Khan, Khalid Saleem,
   Mohammed Alotaibi, Mohammad Mazyad Hazzazi, Eid Rehman, Aaqif Afzaal Abbasi, Muhammad Asif
   Gondal, "Construction and Optimization of TRNG Based Substitution Boxes for Block Encryption
   Algorithms", arXiv:2206.09424, https://arxiv.org/abs/2206.09424, DOI:
   https://doi.org/10.32604/cmc.2022.027655. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09424.Algorithms
public import Papers.arxiv_2206_09424.Avalanche
public import Papers.arxiv_2206_09424.BitTree
public import Papers.arxiv_2206_09424.Cryptanalysis
public import Papers.arxiv_2206_09424.Defs
public import Papers.arxiv_2206_09424.Nonlinearity
public import Papers.arxiv_2206_09424.PackedEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Paper S-Box Tables and Kernel-Verified Metrics (`arXiv:2206.09424`)

This module encodes the four concrete `16 × 16` substitution boxes published in Khan et al.
(`arXiv:2206.09424`) — Table 1a (`sbox1`), Table 1b (`sbox2`), Table 1c (`sbox3`), and Appendix B
(`sboxAppendixB`) — and formally proves their cryptographic properties purely inside the Lean 4
kernel (under standard Lean axioms, with zero `native_decide` and zero `sorry`).

## Main definitions

* `Papers.arxiv_2206_09424.sbox1`, `Papers.arxiv_2206_09424.sbox2`,
  `Papers.arxiv_2206_09424.sbox3`, `Papers.arxiv_2206_09424.sboxAppendixB`: the four `8`-bit
  S-boxes from Tables 1a–1c and Appendix B.
* `Papers.arxiv_2206_09424.sbox1Perm`, `Papers.arxiv_2206_09424.sbox2Perm`,
  `Papers.arxiv_2206_09424.sbox3Perm`, `Papers.arxiv_2206_09424.sboxAppendixBPerm`: their
  verified `BijectiveSBox 8` permutations.

## Main results

* `sbox1_bijective`, `sbox2_bijective`, `sbox3_bijective`, `sboxAppendixB_bijective`: all four
  published S-boxes are genuine bijections.
* `onePointCrossoverLeft_sbox1_sbox2_not_bijective`: concrete verification of Section 3.3's
  observation that one-point crossover of bijective S-boxes breaks bijectivity (`child[37] =
  child[130] = 210`).
* `sbox1_meanNonlinearity` (`= 421 / 4 = 105.25`), `sbox2_meanNonlinearity` (`= 209 / 2 = 104.5`),
  `sbox3_meanNonlinearity` (`= 433 / 4 = 108.25`), `sboxAppendixB_meanNonlinearity`
  (`= 209 / 2 = 104.5`): exact coordinate and mean nonlinearities (Sections 3.2 & 4.1).
* `sbox3_sacMean` (`= 1027 / 2048 ≈ 0.501465`) and `sbox3_sacOffset` (`= 59 / 2048 ≈ 0.028809`):
  exact SAC values for Optimized Sbox-3 (Section 4.2).
* `sbox3_bicSacMean` (`= 7159 / 14336 ≈ 0.499372`): exact average BIC-SAC score for Optimized
  Sbox-3 (Section 4.3).
* `sbox3_rgbSpn16_bijective`: concrete instantiation of the 16-round RGB SPN image cipher with
  Optimized Sbox-3 (Section 4.6).

Full 255-component LP verification (`sbox3_minNonlinearity`, `sbox3_linearApproxProb`) and full
255-row DDT verification (`sbox1_maxDiffProb`, `sbox3_maxDiffProb`) live in the sibling modules
`LinearTable`, `DiffTableSbox1`, and `DiffTableSbox3`.
-/

public section

namespace Papers.arxiv_2206_09424

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.SPN Finset

/-! ### Exact `16 × 16` S-Box Tables (Tables 1a, 1b, 1c, Appendix B) -/

/-- Table 1a: Proposed Sbox-1 (`paper.md:79–103`) stored as a `BitTree ℕ 8`. -/
@[expose]
def sbox1Tree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 155 253  60 189  42 238  93 209 202 129 164  75 240  85 151 254)
    (BitTree.mk16  44 138 251  28 223 230  95  62 231 121 149  31 180  57 161  73)
    (BitTree.mk16 203  72  84 227 218 210  56 243 245 190 135   9  69 255 219 166)
    (BitTree.mk16 140 198 239 225 250 143 120  63 134 103 186 207   2  64  27 144)
    (BitTree.mk16 241  37 108  92  98  65 220  79   4 249 228  24 205  10 102 156)
    (BitTree.mk16   8 122 119 185 188  58 236 216 226  17 217  13  35 237  78 242)
    (BitTree.mk16  80  33 127 125  14  83 192  66 221 169  48 112  59 100 146  74)
    (BitTree.mk16 199  97 141  52 173 107 224  68  55 152 247 110 157 181 170 196)
    (BitTree.mk16 131  32 104  86  96 128  50 208 158 244 214 159 234 142  22 118)
    (BitTree.mk16  81  43   6  89 187   7 177  67 204 171   5 235 195 123   0 139)
    (BitTree.mk16 109   3 178 172  18  54  76  53  99  88 212  46  21  39  15 201)
    (BitTree.mk16 101  87 246 184 165 233 105 179 232 206  49  70 252 126 191 147)
    (BitTree.mk16 114  71 229  26   1  29 132 248  91 154  25 211  16 106  34 111)
    (BitTree.mk16 116 183 168 117 193  51  47 137 115 200 174 153 133  20 213 194)
    (BitTree.mk16  45  40 124 150 130  11  77 175  12 222  19 160  30 182  82  41)
    (BitTree.mk16  61 113  36 167  38 136 145 163  90  94 162  23 215 176 197 148)

private def sbox1InvTree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 158 196  60 161  72 154 146 149  80  43  77 229 232  91 100 174)
    (BitTree.mk16 204  89 164 234 221 172 142 251  75 202 195  62  19 197 236  27)
    (BitTree.mk16 129  97 206  92 242  65 244 173 225 239   4 145  16 224 171 214)
    (BitTree.mk16 106 186 134 213 115 167 165 120  38  29  85 108   2 240  23  55)
    (BitTree.mk16  61  69 103 151 119  44 187 193  33  31 111  11 166 230  94  71)
    (BitTree.mk16  96 144 238 101  34  13 131 177 169 147 248 200  67   6 249  22)
    (BitTree.mk16 132 113  68 168 109 176  78  57 130 182 205 117  66 160 123 207)
    (BitTree.mk16 107 241 192 216 208 211 143  82  54  25  81 157 226  99 189  98)
    (BitTree.mk16 133   9 228 128 198 220  56  42 245 215  17 159  48 114 141  53)
    (BitTree.mk16  63 246 110 191 255  26 227  14 121 219 201   0  79 124 136 139)
    (BitTree.mk16 235  30 250 247  10 180  47 243 210 105 126 153 163 116 218 231)
    (BitTree.mk16 253 150 162 183  28 125 237 209 179  83  58 148  84   3  41 190)
    (BitTree.mk16 102 212 223 156 127 254  49 112 217 175   8  32 152  76 185  59)
    (BitTree.mk16 135   7  37 203 170 222 138 252  87  90  36  46  70 104 233  20)
    (BitTree.mk16 118  51  88  35  74 194  21  24 184 181 140 155  86  93   5  50)
    (BitTree.mk16  12  64  95  39 137  40 178 122 199  73  52  18 188   1  15  45)

/-- Table 1b: Proposed Sbox-2 (`paper.md:107–126`) stored as a `BitTree ℕ 8`. -/
@[expose]
def sbox2Tree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 211 238  81 126  89 185 244  26 139 143  23  73 209 102 132 120)
    (BitTree.mk16  34 174  78 159 165 114 138 181  10  28 221 250  44 189 110 191)
    (BitTree.mk16 155 128 223  75 164  72 214 108  25 245 201 213   2 109 178 144)
    (BitTree.mk16 216  96 123 196 197 121 150  86  35 169  27  90 166 163  56 158)
    (BitTree.mk16 117 147  15   6  47  17 100 252  57  79 156 212 198 218 131 162)
    (BitTree.mk16 101 186  30 104 242 202 146 122 133 253 103 130  87  16 192 168)
    (BitTree.mk16  54 205 125 149  33 107 153  32 129 179  12 173 251 157 195  42)
    (BitTree.mk16 224 227  20 207 180  36 145  84 231 200 255  61  97  43 170  91)
    (BitTree.mk16  11  49 210 148 204  24  13 215  52  46 183 193 171 154 222  88)
    (BitTree.mk16 137  94  85  40 167  95 140  45 106 237  99  74 234 175  21 151)
    (BitTree.mk16   4 119  77 184 105  92  83 243 177 226  51 134  39 182  68 236)
    (BitTree.mk16  82 118 248   0  70 247  55  67  37   8 230 136  48 208 188 142)
    (BitTree.mk16  41 232 246 235  71 113 127  69   5 116  22 249  64  80  93  50)
    (BitTree.mk16  53 219   1 161  76 160 172 176 225  63 152 254 187 115  98 239)
    (BitTree.mk16  31  29  62 220  18 112 206 194 229 241 240 217 228 111 141  38)
    (BitTree.mk16 135 203   3 233  19  65  14 190 199  58  66  59  60   9 124   7)

private def sbox2InvTree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 179 210  44 242 160 200  67 255 185 253  24 128 106 134 246  66)
    (BitTree.mk16  93  69 228 244 114 158 202  10 133  40   7  58  25 225  82 224)
    (BitTree.mk16 103 100  16  56 117 184 239 172 147 192 111 125  28 151 137  68)
    (BitTree.mk16 188 129 207 170 136 208  96 182  62  72 249 251 252 123 226 217)
    (BitTree.mk16 204 245 250 183 174 199 180 196  37  11 155  35 212 162  18  73)
    (BitTree.mk16 205   2 176 166 119 146  55  92 143   4  59 127 165 206 145 149)
    (BitTree.mk16  49 124 222 154  70  80  13  90  83 164 152 101  39  45  30 237)
    (BitTree.mk16 229 197  21 221 201  64 177 161  15  53  87  50 254  98   3 198)
    (BitTree.mk16  33 104  91  78  14  88 171 240 187 144  22   8 150 238 191   9)
    (BitTree.mk16  47 118  86  65 131  99  54 159 218 102 141  32  74 109  63  19)
    (BitTree.mk16 213 211  79  61  36  20  60 148  95  57 126 140 214 107  17 157)
    (BitTree.mk16 215 168  46 105 116  23 173 138 163   5  81 220 190  29 247  31)
    (BitTree.mk16  94 139 231 110  51  52  76 248 121  42  85 241 132  97 230 115)
    (BitTree.mk16 189  12 130   0  75  43  38 135  48 235  77 209 227  26 142  34)
    (BitTree.mk16 112 216 169 113 236 232 186 120 193 243 156 195 175 153   1 223)
    (BitTree.mk16 234 233  84 167   6  41 194 181 178 203  27 108  71  89 219 122)

/-- Table 1c: Optimized Sbox-3 (`paper.md:131–150`) stored as a `BitTree ℕ 8`. -/
@[expose]
def sbox3Tree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 162   5 201 199 126 220 204   9 155 242   2  39 166 221 133  15)
    (BitTree.mk16  63 192  73 164 254  23  11 185 247  34  98 149  40  22  96  33)
    (BitTree.mk16 176  75 113  53  50 165  44  29 132 156 169 206 225  85   0 208)
    (BitTree.mk16  36 103  64 218 198 122 137 136 104 159 118  88 154  32 193  57)
    (BitTree.mk16 183 135 160  24 228 152 234 172  17 177 232  70 175 210  14  31)
    (BitTree.mk16 142 188 227 141 151  76 219 131 119 197 212 251  65 100  97 145)
    (BitTree.mk16 190  68 158 110 214  61 146 116   3 238 101  49 181  54 239  92)
    (BitTree.mk16 179 147  30 143 109 170 223 215 157  51 250 106 153  13 241  79)
    (BitTree.mk16 129 140  78  18 248   6 196 252  58  89 184 134 115  59 203 124)
    (BitTree.mk16  81 112 195  84  74 235  82  28 105 243 237 230  95 173  80  94)
    (BitTree.mk16 138  83  66  12  38  45  87  10 191 121  86  99 189 217 249 168)
    (BitTree.mk16 236 102 231   1 205 107  62 202 233 253  27  56 144  72   8 125)
    (BitTree.mk16 167  55 128  25 255 229 187 178  35 246 171 226  26 240  47  16)
    (BitTree.mk16 211  77 117  41  20  67 123 180 111  91 174 224   7  46  52 127)
    (BitTree.mk16 120 108 182 244 222 207 150  60 130 148  42 139 194  93  21 216)
    (BitTree.mk16 209 161  48 245   4  37  19  43 114  90  69 213 186  71 163 200)

private def sbox3InvTree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16  46 179  10 104 244   1 133 220 190   7 167  22 163 125  78  15)
    (BitTree.mk16 207  72 131 246 212 238  29  21  67 195 204 186 151  39 114  79)
    (BitTree.mk16  61  31  25 200  48 245 164  11  28 211 234 247  38 165 221 206)
    (BitTree.mk16 242 107  36 121 222  35 109 193 187  63 136 141 231 101 182  16)
    (BitTree.mk16  50  92 162 213  97 250  75 253 189  18 148  33  85 209 130 127)
    (BitTree.mk16 158 144 150 161 147  45 170 166  59 137 249 217 111 237 159 156)
    (BitTree.mk16  30  94  26 171  93 106 177  49  56 152 123 181 225 116  99 216)
    (BitTree.mk16 145  34 248 140 103 210  58  88 224 169  53 214 143 191   4 223)
    (BitTree.mk16 194 128 232  87  40  14 139  65  55  54 160 235 129  83  80 115)
    (BitTree.mk16 188  95 102 113 233  27 230  84  69 124  60   8  41 120  98  57)
    (BitTree.mk16  66 241   0 254  19  37  12 192 175  42 117 202  71 157 218  76)
    (BitTree.mk16  32  73 199 112 215 108 226  64 138  23 252 198  81 172  96 168)
    (BitTree.mk16  17  62 236 146 134  89  52   3 255   2 183 142   6 180  43 229)
    (BitTree.mk16  47 240  77 208  90 251 100 119 239 173  51  86   5  13 228 118)
    (BitTree.mk16 219  44 203  82  68 197 155 178  74 184  70 149 176 154 105 110)
    (BitTree.mk16 205 126   9 153 227 243 201  24 132 174 122  91 135 185  20 196)

/-- Appendix B: Sample TRNG-based S-box (`paper.md:473–492`) stored as a `BitTree ℕ 8`. -/
@[expose]
def sboxAppendixBTree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 147  81  50  43  92 245 182  30 237  34  42  39  53 246 219 188)
    (BitTree.mk16   1 221 161  76 158 213 160 197 185 164 184 251 223  99  47  27)
    (BitTree.mk16 172 107 146  83 176 180 171 183 109  56 225  80  64 155 173  63)
    (BitTree.mk16  15 105 235 163 230 234 193  82  89 177 117 152 216 110 137  91)
    (BitTree.mk16 162 133 174 122 102 129 108 169  72 116 113 254  22 121  68 204)
    (BitTree.mk16 249 187  12 115  69  54  95   5 126  94  17  24  77 250  86 154)
    (BitTree.mk16 222  98  11 165 101  33  87  85 226  25 179 168 201 224 239  70)
    (BitTree.mk16  31 138 149  96 208 181 106 209 100 215  88   8 139 210  29 104)
    (BitTree.mk16  40  62  36  52  44  49 220  21 227 218  74 231  18 112 212 150)
    (BitTree.mk16 206 192 189 211 153 127  10 194 229   6 103  45 134 241 240 217)
    (BitTree.mk16 214 178  75 142 120  16 252 144 228  55 136 242 118   2 195  71)
    (BitTree.mk16 202 186  13  28 243 166 148  84 111 141  67 170 167 132  51 123)
    (BitTree.mk16  93  37  38 248 145  79 135 175  32  78 156 238 203 236  61 232)
    (BitTree.mk16  23 130 143   3  90  35 233  46 196 151  48 159  19  20 119  65)
    (BitTree.mk16  73  14 131 200  97 190 128 157 244 205  26 207 125 199  41 140)
    (BitTree.mk16  58  57   4  66 253  59 247  60 114   9 198 255 124 191   7   0)

private def sboxAppendixBInvTree : BitTree ℕ 8 :=
  BitTree.mk256
    (BitTree.mk16 255  16 173 211 242  87 153 254 123 249 150  98  82 178 225  48)
    (BitTree.mk16 165  90 140 220 221 135  76 208  91 105 234  31 179 126   7 112)
    (BitTree.mk16 200 101   9 213 130 193 194  11 128 238  10   3 132 155 215  30)
    (BitTree.mk16 218 133   2 190 131  12  85 169  41 241 240 245 247 206 129  47)
    (BitTree.mk16  44 223 243 186  78  84 111 175  72 224 138 162  19  92 201 197)
    (BitTree.mk16  43   1  55  35 183 103  94 102 122  56 212  63   4 192  89  86)
    (BitTree.mk16 115 228  97  29 120 100  68 154 127  49 118  33  70  40  61 184)
    (BitTree.mk16 141  74 248  83  73  58 172 222 164  77  67 191 252 236  88 149)
    (BitTree.mk16 230  69 209 226 189  65 156 198 170  62 113 124 239 185 163 210)
    (BitTree.mk16 167 196  34   0 182 114 143 217  59 148  95  45 202 231  20 219)
    (BitTree.mk16  22  18  64  51  25  99 181 188 107  71 187  38  32  46  66 199)
    (BitTree.mk16  36  57 161 106  37 117   6  39  26  24 177  81  15 146 229 253)
    (BitTree.mk16 145  54 151 174 216  23 250 237 227 108 176 204  79 233 144 235)
    (BitTree.mk16 116 119 125 147 142  21 160 121  60 159 137  14 134  17  96  28)
    (BitTree.mk16 109  42 104 136 168 152  52 139 207 214  53  50 205   8 203 110)
    (BitTree.mk16 158 157 171 180 232   5  13 246 195  80  93  27 166 244  75 251)

/-- All entries of `sbox1Tree` are `< 256`. -/
theorem sbox1Tree_lt : sbox1Tree.allLt256 = true := Eq.refl true

/-- All entries of `sbox2Tree` are `< 256`. -/
theorem sbox2Tree_lt : sbox2Tree.allLt256 = true := Eq.refl true

/-- All entries of `sbox3Tree` are `< 256`. -/
theorem sbox3Tree_lt : sbox3Tree.allLt256 = true := Eq.refl true

/-- All entries of `sboxAppendixBTree` are `< 256`. -/
theorem sboxAppendixBTree_lt : sboxAppendixBTree.allLt256 = true := Eq.refl true

/-- Byte-level function for Table 1a (Proposed Sbox-1). -/
def sbox1Byte (x : Byte) : Byte := BitTree.byteFunOfNatTree sbox1Tree x

/-- Byte-level function for Table 1b (Proposed Sbox-2). -/
def sbox2Byte (x : Byte) : Byte := BitTree.byteFunOfNatTree sbox2Tree x

/-- Byte-level function for Table 1c (Optimized Sbox-3). -/
def sbox3Byte (x : Byte) : Byte := BitTree.byteFunOfNatTree sbox3Tree x

/-- Byte-level function for Appendix B (Sample TRNG-based S-box). -/
def sboxAppendixBByte (x : Byte) : Byte := BitTree.byteFunOfNatTree sboxAppendixBTree x

/-- Canonical `SBox 8 8` for Table 1a (Proposed Sbox-1). -/
def sbox1 : SBox 8 8 := BitTree.sboxOfNatTree sbox1Tree

/-- Canonical `SBox 8 8` for Table 1b (Proposed Sbox-2). -/
def sbox2 : SBox 8 8 := BitTree.sboxOfNatTree sbox2Tree

/-- Canonical `SBox 8 8` for Table 1c (Optimized Sbox-3). -/
def sbox3 : SBox 8 8 := BitTree.sboxOfNatTree sbox3Tree

/-- Canonical `SBox 8 8` for Appendix B (Sample TRNG-based S-box). -/
def sboxAppendixB : SBox 8 8 := BitTree.sboxOfNatTree sboxAppendixBTree

/-- Evaluation equation for `sbox1`. -/
theorem sbox1_eq : sbox1 = BitTree.sboxOfNatTree sbox1Tree := by rfl

/-- Evaluation equation for `sbox2`. -/
theorem sbox2_eq : sbox2 = BitTree.sboxOfNatTree sbox2Tree := by rfl

/-- Evaluation equation for `sbox3`. -/
theorem sbox3_eq : sbox3 = BitTree.sboxOfNatTree sbox3Tree := by rfl

/-- Evaluation equation for `sboxAppendixB`. -/
theorem sboxAppendixB_eq : sboxAppendixB = BitTree.sboxOfNatTree sboxAppendixBTree := by rfl

/-! ### Verified Bijectivity of All Four Published S-Boxes -/

/-- Table 1a (Proposed Sbox-1) is bijective on `Byte`. -/
theorem sbox1Byte_bijective : Function.Bijective sbox1Byte :=
  BitTree.bijective_of_invNatTree sbox1Tree sbox1InvTree sbox1Tree_lt (by rfl)

/-- Table 1b (Proposed Sbox-2) is bijective on `Byte`. -/
theorem sbox2Byte_bijective : Function.Bijective sbox2Byte :=
  BitTree.bijective_of_invNatTree sbox2Tree sbox2InvTree sbox2Tree_lt (by rfl)

/-- Table 1c (Optimized Sbox-3) is bijective on `Byte`. -/
theorem sbox3Byte_bijective : Function.Bijective sbox3Byte :=
  BitTree.bijective_of_invNatTree sbox3Tree sbox3InvTree sbox3Tree_lt (by rfl)

/-- Appendix B (Sample TRNG-based S-box) is bijective on `Byte`. -/
theorem sboxAppendixBByte_bijective : Function.Bijective sboxAppendixBByte :=
  BitTree.bijective_of_invNatTree sboxAppendixBTree sboxAppendixBInvTree sboxAppendixBTree_lt
    (by rfl)

/-- Table 1a (Proposed Sbox-1) is a bijective `8`-bit S-box. -/
theorem sbox1_bijective : Function.Bijective sbox1 :=
  (bijective_sboxOfByteFun_iff sbox1Byte).mpr sbox1Byte_bijective

/-- Table 1b (Proposed Sbox-2) is a bijective `8`-bit S-box. -/
theorem sbox2_bijective : Function.Bijective sbox2 :=
  (bijective_sboxOfByteFun_iff sbox2Byte).mpr sbox2Byte_bijective

/-- Table 1c (Optimized Sbox-3) is a bijective `8`-bit S-box. -/
theorem sbox3_bijective : Function.Bijective sbox3 :=
  (bijective_sboxOfByteFun_iff sbox3Byte).mpr sbox3Byte_bijective

/-- Appendix B (Sample TRNG-based S-box) is a bijective `8`-bit S-box. -/
theorem sboxAppendixB_bijective : Function.Bijective sboxAppendixB :=
  (bijective_sboxOfByteFun_iff sboxAppendixBByte).mpr sboxAppendixBByte_bijective

/-- Bijective `BijectiveSBox 8` permutation for Table 1a (Proposed Sbox-1). -/
noncomputable def sbox1Perm : BijectiveSBox 8 := Equiv.ofBijective sbox1 sbox1_bijective

/-- Bijective `BijectiveSBox 8` permutation for Table 1b (Proposed Sbox-2). -/
noncomputable def sbox2Perm : BijectiveSBox 8 := Equiv.ofBijective sbox2 sbox2_bijective

/-- Bijective `BijectiveSBox 8` permutation for Table 1c (Optimized Sbox-3). -/
noncomputable def sbox3Perm : BijectiveSBox 8 := Equiv.ofBijective sbox3 sbox3_bijective

/-- Underlying `SBox 8 8` of `sbox3Perm` is `sbox3`. -/
theorem coe_sbox3Perm : (sbox3Perm : SBox 8 8) = sbox3 := by rfl

/-- Bijective `BijectiveSBox 8` permutation for Appendix B. -/
noncomputable def sboxAppendixBPerm : BijectiveSBox 8 :=
  Equiv.ofBijective sboxAppendixB sboxAppendixB_bijective

/-- **Section 3.3 Crossover Non-Bijectivity Witness (`paper.md:186`)**: one-point midpoint
crossover of the two bijective paper S-boxes `sbox1Byte` and `sbox2Byte` is not bijective, as
indices `37` and `130` both map to `210`. -/
theorem onePointCrossoverLeft_sbox1_sbox2_not_bijective :
    ¬ Function.Bijective (onePointCrossoverLeft sbox1Byte sbox2Byte) := by
  intro hbij
  have h37 : onePointCrossoverLeft sbox1Byte sbox2Byte 37 = 210 := by
    apply Fin.ext
    rw [onePointCrossoverLeft_apply]
    have hlt : (37 : Byte).val < 128 := by decide
    simp only [hlt, ↓reduceIte, sbox1Byte]
    rw [BitTree.val_byteFunOfNatTree sbox1Tree_lt, ← BitTree.getFast8_eq_getNat8]
    rfl
  have h130 : onePointCrossoverLeft sbox1Byte sbox2Byte 130 = 210 := by
    apply Fin.ext
    rw [onePointCrossoverLeft_apply]
    have hge : ¬ ((130 : Byte).val < 128) := by decide
    simp only [hge, ↓reduceIte, sbox2Byte]
    rw [BitTree.val_byteFunOfNatTree sbox2Tree_lt, ← BitTree.getFast8_eq_getNat8]
    rfl
  have heq : (37 : Byte) = 130 := hbij.1 (h37.trans h130.symm)
  exact absurd heq (by decide)

/-! ### Exact Coordinate and Mean Nonlinearities (Sections 3.2 & 4.1) -/

private theorem coord_maxAbsWalshNat_eq (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (w : Fin 8) (M : ℕ) (hle : t.walshAllLe (2 ^ w.val) M = true)
    (heq : t.walshAnyEq (2 ^ w.val) M = true) :
    maxAbsWalshNat (coordFunc (BitTree.sboxOfNatTree t) w) = M := by
  have hpowLt : 2 ^ w.val < 256 := by
    have hw := w.isLt
    have hle' : 2 ^ w.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set β : Byte := ⟨2 ^ w.val, hpowLt⟩
  have hunit : (BitString.equivFin 8).symm β = unitVec w := by
    rw [← BitTree.natToBitString8_eq_equivFin_symm, BitTree.unitVec_eq_natToBitString8]
  rw [← componentFunc_unitVec, ← hunit]
  exact BitTree.maxAbsWalshNat_eq_of_walshAllLe_and_anyEq t ht β M hle heq

private theorem coord_nonlinearity_eq (t : BitTree ℕ 8) (ht : t.allLt256 = true)
    (w : Fin 8) (M : ℕ) (hle : t.walshAllLe (2 ^ w.val) M = true)
    (heq : t.walshAnyEq (2 ^ w.val) M = true) :
    nonlinearity (coordFunc (BitTree.sboxOfNatTree t) w) = ((2 : ℝ) ^ 8 - (M : ℝ)) / 2 :=
  nonlinearity_eq_of_maxAbsWalshNat (by omega) _ (coord_maxAbsWalshNat_eq t ht w M hle heq)

/-- Exact coordinate nonlinearities of Table 1a (Proposed Sbox-1):
`[104, 102, 108, 108, 102, 106, 102, 110]`. -/
theorem sbox1_coord_nonlinearities :
    nonlinearity (coordFunc sbox1 0) = 104 ∧
    nonlinearity (coordFunc sbox1 1) = 102 ∧
    nonlinearity (coordFunc sbox1 2) = 108 ∧
    nonlinearity (coordFunc sbox1 3) = 108 ∧
    nonlinearity (coordFunc sbox1 4) = 102 ∧
    nonlinearity (coordFunc sbox1 5) = 106 ∧
    nonlinearity (coordFunc sbox1 6) = 102 ∧
    nonlinearity (coordFunc sbox1 7) = 110 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 0 48 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 1 52 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 2 40 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 3 40 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 4 52 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 5 44 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 6 52 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox1_eq, coord_nonlinearity_eq sbox1Tree sbox1Tree_lt 7 36 (Eq.refl true) (Eq.refl true)]
    norm_num

/-- **Section 3.2 (`paper.md:75`)**: mean coordinate nonlinearity of Table 1a (Proposed Sbox-1)
is `421 / 4 = 105.25` (truncated to `105` in the paper). -/
theorem sbox1_meanNonlinearity : sboxMeanNonlinearity sbox1 = 421 / 4 := by
  rcases sbox1_coord_nonlinearities with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [sboxMeanNonlinearity_eq, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- Exact coordinate nonlinearities of Table 1b (Proposed Sbox-2):
`[106, 102, 102, 102, 110, 106, 106, 102]`. -/
theorem sbox2_coord_nonlinearities :
    nonlinearity (coordFunc sbox2 0) = 106 ∧
    nonlinearity (coordFunc sbox2 1) = 102 ∧
    nonlinearity (coordFunc sbox2 2) = 102 ∧
    nonlinearity (coordFunc sbox2 3) = 102 ∧
    nonlinearity (coordFunc sbox2 4) = 110 ∧
    nonlinearity (coordFunc sbox2 5) = 106 ∧
    nonlinearity (coordFunc sbox2 6) = 106 ∧
    nonlinearity (coordFunc sbox2 7) = 102 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 0 44 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 1 52 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 2 52 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 3 52 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 4 36 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 5 44 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 6 44 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox2_eq, coord_nonlinearity_eq sbox2Tree sbox2Tree_lt 7 52 (Eq.refl true) (Eq.refl true)]
    norm_num

/-- **Section 3.2 (`paper.md:75`)**: mean coordinate nonlinearity of Table 1b (Proposed Sbox-2)
is `209 / 2 = 104.5` (truncated to `104` in the paper). -/
theorem sbox2_meanNonlinearity : sboxMeanNonlinearity sbox2 = 209 / 2 := by
  rcases sbox2_coord_nonlinearities with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [sboxMeanNonlinearity_eq, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- Exact coordinate nonlinearities of Table 1c (Optimized Sbox-3):
`[106, 106, 108, 108, 108, 110, 110, 110]`. -/
theorem sbox3_coord_nonlinearities :
    nonlinearity (coordFunc sbox3 0) = 106 ∧
    nonlinearity (coordFunc sbox3 1) = 106 ∧
    nonlinearity (coordFunc sbox3 2) = 108 ∧
    nonlinearity (coordFunc sbox3 3) = 108 ∧
    nonlinearity (coordFunc sbox3 4) = 108 ∧
    nonlinearity (coordFunc sbox3 5) = 110 ∧
    nonlinearity (coordFunc sbox3 6) = 110 ∧
    nonlinearity (coordFunc sbox3 7) = 110 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 0 44 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 1 44 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 2 40 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 3 40 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 4 40 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 5 36 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 6 36 (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sbox3_eq, coord_nonlinearity_eq sbox3Tree sbox3Tree_lt 7 36 (Eq.refl true) (Eq.refl true)]
    norm_num

/-- **Section 4.1 (`paper.md:208`)**: mean coordinate nonlinearity of Table 1c (Optimized Sbox-3)
is `433 / 4 = 108.25` (truncated to `108` in the paper). -/
theorem sbox3_meanNonlinearity : sboxMeanNonlinearity sbox3 = 433 / 4 := by
  rcases sbox3_coord_nonlinearities with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [sboxMeanNonlinearity_eq, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-- Exact coordinate nonlinearities of Appendix B (Sample TRNG-based S-box):
`[100, 110, 106, 104, 100, 108, 102, 106]`. -/
theorem sboxAppendixB_coord_nonlinearities :
    nonlinearity (coordFunc sboxAppendixB 0) = 100 ∧
    nonlinearity (coordFunc sboxAppendixB 1) = 110 ∧
    nonlinearity (coordFunc sboxAppendixB 2) = 106 ∧
    nonlinearity (coordFunc sboxAppendixB 3) = 104 ∧
    nonlinearity (coordFunc sboxAppendixB 4) = 100 ∧
    nonlinearity (coordFunc sboxAppendixB 5) = 108 ∧
    nonlinearity (coordFunc sboxAppendixB 6) = 102 ∧
    nonlinearity (coordFunc sboxAppendixB 7) = 106 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 0 56
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 1 36
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 2 44
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 3 48
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 4 56
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 5 40
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 6 52
      (Eq.refl true) (Eq.refl true)]
    norm_num
  · rw [sboxAppendixB_eq, coord_nonlinearity_eq sboxAppendixBTree sboxAppendixBTree_lt 7 44
      (Eq.refl true) (Eq.refl true)]
    norm_num

/-- Mean coordinate nonlinearity of Appendix B is `209 / 2 = 104.5`. -/
theorem sboxAppendixB_meanNonlinearity : sboxMeanNonlinearity sboxAppendixB = 209 / 2 := by
  rcases sboxAppendixB_coord_nonlinearities with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  rw [sboxMeanNonlinearity_eq, Fin.sum_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  norm_num

/-! ### Exact SAC and BIC-SAC Verification for Optimized Sbox-3 (Sections 4.2 & 4.3) -/

private theorem sbox3_sacWord0 :
    sbox3Tree.halfSumSacWord 0 = 4628649576956313148 := Eq.refl _
private theorem sbox3_sacWord1 :
    sbox3Tree.halfSumSacWord 1 = 4342103643928412744 := Eq.refl _
private theorem sbox3_sacWord2 :
    sbox3Tree.halfSumSacWord 2 = 4339845238722674752 := Eq.refl _
private theorem sbox3_sacWord3 :
    sbox3Tree.halfSumSacWord 3 = 4916884351154275388 := Eq.refl _
private theorem sbox3_sacWord4 :
    sbox3Tree.halfSumSacWord 4 = 5062114418184830532 := Eq.refl _
private theorem sbox3_sacWord5 :
    sbox3Tree.halfSumSacWord 5 = 4628645153207631932 := Eq.refl _
private theorem sbox3_sacWord6 :
    sbox3Tree.halfSumSacWord 6 = 4486229775782003264 := Eq.refl _
private theorem sbox3_sacWord7 :
    sbox3Tree.halfSumSacWord 7 = 4195741037038552128 := Eq.refl _

private def sacRowSumOfWord (W : ℕ) : ℕ :=
  2 * ((W / 256 ^ 0) % 256) + 2 * ((W / 256 ^ 1) % 256) +
  2 * ((W / 256 ^ 2) % 256) + 2 * ((W / 256 ^ 3) % 256) +
  2 * ((W / 256 ^ 4) % 256) + 2 * ((W / 256 ^ 5) % 256) +
  2 * ((W / 256 ^ 6) % 256) + 2 * ((W / 256 ^ 7) % 256)

private def sacRowOffOfWord (W : ℕ) : ℕ :=
  ((128 : ℤ) - ((2 * ((W / 256 ^ 0) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 1) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 2) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 3) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 4) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 5) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 6) % 256) : ℕ) : ℤ)).natAbs +
  ((128 : ℤ) - ((2 * ((W / 256 ^ 7) % 256) : ℕ) : ℤ)).natAbs

/-- **Section 4.2 (`paper.md:237`)**: the exact mean SAC dependence entry of Optimized Sbox-3
(Table 1c) is `1027 / 2048 = 0.50146484375` (reported as `0.501465` to 6 decimal places). -/
theorem sbox3_sacMean : sacMean sbox3 = 1027 / 2048 := by
  rw [sacMean_eq_sum_sacCount]
  have hrow (r : Fin 8) :
      ∑ w : Fin 8, sacCount sbox3 r w = sacRowSumOfWord (sbox3Tree.halfSumSacWord r.val) := by
    rw [Fin.sum_univ_eight]
    simp only [sbox3_eq, BitTree.sacCount_eq_two_mul_halfSacDigit sbox3Tree sbox3Tree_lt,
      sacRowSumOfWord]
    rfl
  have hsum : ∑ r : Fin 8, ∑ w : Fin 8, sacCount sbox3 r w = 8216 := by
    simp_rw [hrow, Fin.sum_univ_eight]
    change sacRowSumOfWord (sbox3Tree.halfSumSacWord 0) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 1) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 2) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 3) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 4) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 5) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 6) +
      sacRowSumOfWord (sbox3Tree.halfSumSacWord 7) = 8216
    rw [sbox3_sacWord0, sbox3_sacWord1, sbox3_sacWord2, sbox3_sacWord3,
      sbox3_sacWord4, sbox3_sacWord5, sbox3_sacWord6, sbox3_sacWord7]
    rfl
  rw [hsum]
  norm_num

/-- `sbox3_sacMean` agrees with the paper's printed value `0.501465` to within `10⁻⁶`. -/
theorem sbox3_sacMean_approx : |sacMean sbox3 - 501465 / 1000000| < 1 / 1000000 := by
  rw [sbox3_sacMean]
  norm_num

/-- **Section 4.2, Eq. (3) (`paper.md:240`)**: the exact mean absolute SAC offset `S(g)` of
Optimized Sbox-3 (Table 1c) is `59 / 2048 = 0.02880859375`. -/
theorem sbox3_sacOffset : sacOffset sbox3 = 59 / 2048 := by
  rw [sacOffset_eq_sum_sacCount (by omega)]
  have hrow (r : Fin 8) :
      ∑ w : Fin 8, ((2 ^ (8 - 1) : ℤ) - (sacCount sbox3 r w : ℤ)).natAbs =
        sacRowOffOfWord (sbox3Tree.halfSumSacWord r.val) := by
    rw [Fin.sum_univ_eight]
    simp only [sbox3_eq, BitTree.sacCount_eq_two_mul_halfSacDigit sbox3Tree sbox3Tree_lt,
      sacRowOffOfWord]
    rfl
  have hsum :
      ∑ r : Fin 8, ∑ w : Fin 8, ((2 ^ (8 - 1) : ℤ) - (sacCount sbox3 r w : ℤ)).natAbs = 472 := by
    simp_rw [hrow, Fin.sum_univ_eight]
    change sacRowOffOfWord (sbox3Tree.halfSumSacWord 0) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 1) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 2) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 3) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 4) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 5) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 6) +
      sacRowOffOfWord (sbox3Tree.halfSumSacWord 7) = 472
    rw [sbox3_sacWord0, sbox3_sacWord1, sbox3_sacWord2, sbox3_sacWord3,
      sbox3_sacWord4, sbox3_sacWord5, sbox3_sacWord6, sbox3_sacWord7]
    rfl
  rw [hsum]
  norm_num

private theorem sbox3_bicHalfSum :
    sbox3Tree.halfSumBicWeight 0 + sbox3Tree.halfSumBicWeight 1 +
    sbox3Tree.halfSumBicWeight 2 + sbox3Tree.halfSumBicWeight 3 +
    sbox3Tree.halfSumBicWeight 4 + sbox3Tree.halfSumBicWeight 5 +
    sbox3Tree.halfSumBicWeight 6 + sbox3Tree.halfSumBicWeight 7 = 14318 :=
  Eq.refl 14318

/-- **Section 4.3 (`paper.md:266`)**: the exact average BIC-SAC score of Optimized Sbox-3
(Table 1c) is `7159 / 14336 ≈ 0.4993722` (matching the paper's reported `0.49937`). -/
theorem sbox3_bicSacMean : bicSacMean sbox3 = 7159 / 14336 := by
  rw [bicSacMean_eq_sum_bicSacCount]
  have hcard : #(Finset.univ.filter fun p : Fin 8 × Fin 8 ↦ p.1 < p.2) = 28 := by decide
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 ↦ p.1 < p.2),
        ∑ r : Fin 8, bicSacCount sbox3 r p.1 p.2 = 28636 := by
    rw [Finset.sum_comm]
    simp_rw [sbox3_eq, BitTree.sum_bicSacCount_eq_two_mul_halfSumBicWeight sbox3Tree sbox3Tree_lt]
    rw [← Finset.mul_sum, Fin.sum_univ_eight]
    change 2 * (sbox3Tree.halfSumBicWeight 0 + sbox3Tree.halfSumBicWeight 1 +
      sbox3Tree.halfSumBicWeight 2 + sbox3Tree.halfSumBicWeight 3 +
      sbox3Tree.halfSumBicWeight 4 + sbox3Tree.halfSumBicWeight 5 +
      sbox3Tree.halfSumBicWeight 6 + sbox3Tree.halfSumBicWeight 7) = 28636
    rw [sbox3_bicHalfSum]
  rw [hsum, hcard]
  norm_num

/-- `sbox3_bicSacMean` agrees with the paper's printed `0.49937` to within `3 × 10⁻⁶`. -/
theorem sbox3_bicSacMean_approx : |bicSacMean sbox3 - 49937 / 100000| < 3 / 1000000 := by
  rw [sbox3_bicSacMean]
  norm_num

/-! ### Chunk Dispatch Helpers for Exhaustive Byte Verification -/

/-- Prove a property for all `255` nonzero bytes from `16` range-check chunks. -/
theorem forall_nonzero_byte_of_16_chunks {P : ℕ → Prop} (f : ℕ → Bool)
    (hf : ∀ k : ℕ, 1 ≤ k → k < 256 → f k = true → P k)
    (h0 : BitTree.checkRange f 1 15 = true)
    (h1 : BitTree.checkRange f 16 16 = true)
    (h2 : BitTree.checkRange f 32 16 = true)
    (h3 : BitTree.checkRange f 48 16 = true)
    (h4 : BitTree.checkRange f 64 16 = true)
    (h5 : BitTree.checkRange f 80 16 = true)
    (h6 : BitTree.checkRange f 96 16 = true)
    (h7 : BitTree.checkRange f 112 16 = true)
    (h8 : BitTree.checkRange f 128 16 = true)
    (h9 : BitTree.checkRange f 144 16 = true)
    (h10 : BitTree.checkRange f 160 16 = true)
    (h11 : BitTree.checkRange f 176 16 = true)
    (h12 : BitTree.checkRange f 192 16 = true)
    (h13 : BitTree.checkRange f 208 16 = true)
    (h14 : BitTree.checkRange f 224 16 = true)
    (h15 : BitTree.checkRange f 240 16 = true) :
    ∀ b : Byte, b ≠ 0 → P b.val := by
  intro b hb
  have hpos : 1 ≤ b.val := by
    by_contra h0b
    have : b.val = 0 := by omega
    exact hb (Fin.ext this)
  have hlt := b.isLt
  apply hf b.val hpos hlt
  match hq : b.val / 16 with
  | 0 => exact (BitTree.checkRange_eq_true_iff f 1 15).mp h0 b.val hpos (by omega)
  | 1 => exact (BitTree.checkRange_eq_true_iff f 16 16).mp h1 b.val (by omega) (by omega)
  | 2 => exact (BitTree.checkRange_eq_true_iff f 32 16).mp h2 b.val (by omega) (by omega)
  | 3 => exact (BitTree.checkRange_eq_true_iff f 48 16).mp h3 b.val (by omega) (by omega)
  | 4 => exact (BitTree.checkRange_eq_true_iff f 64 16).mp h4 b.val (by omega) (by omega)
  | 5 => exact (BitTree.checkRange_eq_true_iff f 80 16).mp h5 b.val (by omega) (by omega)
  | 6 => exact (BitTree.checkRange_eq_true_iff f 96 16).mp h6 b.val (by omega) (by omega)
  | 7 => exact (BitTree.checkRange_eq_true_iff f 112 16).mp h7 b.val (by omega) (by omega)
  | 8 => exact (BitTree.checkRange_eq_true_iff f 128 16).mp h8 b.val (by omega) (by omega)
  | 9 => exact (BitTree.checkRange_eq_true_iff f 144 16).mp h9 b.val (by omega) (by omega)
  | 10 => exact (BitTree.checkRange_eq_true_iff f 160 16).mp h10 b.val (by omega) (by omega)
  | 11 => exact (BitTree.checkRange_eq_true_iff f 176 16).mp h11 b.val (by omega) (by omega)
  | 12 => exact (BitTree.checkRange_eq_true_iff f 192 16).mp h12 b.val (by omega) (by omega)
  | 13 => exact (BitTree.checkRange_eq_true_iff f 208 16).mp h13 b.val (by omega) (by omega)
  | 14 => exact (BitTree.checkRange_eq_true_iff f 224 16).mp h14 b.val (by omega) (by omega)
  | 15 => exact (BitTree.checkRange_eq_true_iff f 240 16).mp h15 b.val (by omega) (by omega)
  | _ + 16 => omega

/-- Combine two adjacent `BitTree.checkRange` proofs into a single range proof. -/
theorem checkRange_append {f : ℕ → Bool} {lo len₁ len₂ : ℕ}
    (h1 : BitTree.checkRange f lo len₁ = true)
    (h2 : BitTree.checkRange f (lo + len₁) len₂ = true) :
    BitTree.checkRange f lo (len₁ + len₂) = true := by
  rw [BitTree.checkRange_eq_true_iff] at h1 h2 ⊢
  intro k hk1 hk2
  by_cases hlt : k < lo + len₁
  · exact h1 k hk1 hlt
  · exact h2 k (by omega) (by omega)

/-! ### Concrete 16-Round RGB SPN Instantiation with Optimized Sbox-3 (Section 4.6) -/

/-- **Section 4.6 End-to-End Instantiation & Non-Vacuity Witness**: instantiating the 16-round RGB
SPN image encryption algorithm with the verified Optimized Sbox-3 (`sbox3Perm`), wire-level
bit-permutation P-boxes (`spnBitPermuteEquiv`), and arbitrary round subkeys yields a genuine
bijection on `RGBFrame pixels`. -/
theorem sbox3_rgbSpn16_bijective {pixels : ℕ}
    (wirePerms : Fin 3 → Fin 16 → Equiv.Perm (Fin pixels × Fin 8))
    (subkeys : Fin 3 → Fin 16 → SPNState pixels (BitString 8)) :
    Function.Bijective
      (rgbSpn16Encrypt (fun _ _ ↦ sbox3Perm)
        (fun ch i ↦ spnBitPermuteEquiv (wirePerms ch i)) subkeys) :=
  rgbSpn16Encrypt_bijective _ _ _

end Papers.arxiv_2206_09424
