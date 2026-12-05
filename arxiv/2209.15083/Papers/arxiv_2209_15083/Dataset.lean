module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Livia A. Stone, Doron Zeilberger, "The
   Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers, and
   was cited 2473.23 times", arXiv:2209.15083 (v1), https://arxiv.org/abs/2209.15083. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Dataset and Appendices I--III of Deceased AMS Fellows

Encodes the complete dataset of $145$ AMS Fellows who passed away before August 2022 as
tabulated in Appendices I, II, and III of Livia A. Stone and Doron Zeilberger,
*The Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers,
and was cited 2473.23 times* (`arXiv:2209.15083v1`), together with mechanical verification of
cohort counts, birth/death consistency, and the publication and citation rankings.

## Main declarations

- `Papers.«arxiv-2209.15083».FellowRecord`: record of name, birth year, death year, age at
  death, MathSciNet publication count, and MathSciNet citation count.
- `Papers.«arxiv-2209.15083».amsFellowList`, `Papers.«arxiv-2209.15083».amsFellow`: the
  $145$ deceased AMS Fellows in Appendix I order.
- `Papers.«arxiv-2209.15083».fellowAge`, `Papers.«arxiv-2209.15083».fellowPublications`,
  `Papers.«arxiv-2209.15083».fellowCitations` and their real-valued casts.
- `Papers.«arxiv-2209.15083».app2IndexList`, `Papers.«arxiv-2209.15083».app3IndexList`: the
  publication and citation rankings of Appendices II and III.

## Source correspondence

From `main.tex` (`arXiv:2209.15083v1`):

- Appendix I (lines 207--724): `FellowRecord`, `amsFellowList`, `amsFellow`,
  `amsFellowList_length`, `amsFellow_age_antitone`, `amsFellow_birth_death_consistent`.
- Appendix II (lines 727--1024): `app2IndexList`, `app2IndexList_valid`,
  `app2IndexList_publications_sorted`.
- Appendix III (lines 1027--1323): `app3IndexList`, `app3IndexList_valid`,
  `app3IndexList_citations_sorted`.
-/

@[expose] public section

namespace Papers.arxiv_2209_15083

/-- Biographical and bibliometric record for a deceased AMS Fellow in `arXiv:2209.15083v1`. -/
@[ext]
structure FellowRecord where
  /-- Full name as listed in Appendix I. -/
  name : String
  /-- Year of birth. -/
  birthYear : ℕ
  /-- Year of death. -/
  deathYear : ℕ
  /-- Age at death in years. -/
  age : ℕ
  /-- Number of publications in MathSciNet (viewed August 2022). -/
  publications : ℕ
  /-- Number of citations in MathSciNet (viewed August 2022). -/
  citations : ℕ
  deriving DecidableEq, Repr

/-- First $50$ fellow records. -/
def fellowChunkA : List FellowRecord := [
  ⟨"Maurice H. Heins", 1915, 2015, 100, 93, 401⟩,
  ⟨"Lee Lorch", 1915, 2014, 99, 86, 272⟩,
  ⟨"Komaravolu Chandrasekharan", 1920, 2017, 97, 75, 778⟩,
  ⟨"Isadore M. Singer", 1924, 2021, 97, 96, 5215⟩,
  ⟨"Jane Cronin Scanlon", 1922, 2018, 96, 66, 206⟩,
  ⟨"Bjarni Jonsson", 1920, 2016, 96, 90, 1632⟩,
  ⟨"Richard D. Schafer", 1918, 2014, 96, 46, 712⟩,
  ⟨"Edgar H. Brown", 1926, 2021, 95, 58, 586⟩,
  ⟨"Donald A.S. Fraser", 1925, 2020, 95, 182, 400⟩,
  ⟨"Louis Nirenberg", 1925, 2020, 95, 175, 17621⟩,
  ⟨"Lida K. Barrett", 1927, 2021, 94, 5, 2⟩,
  ⟨"Cathleen Synge Morawetz", 1923, 2017, 94, 82, 1295⟩,
  ⟨"John T. Tate", 1925, 2019, 94, 95, 5626⟩,
  ⟨"John H. Walter", 1927, 2021, 94, 27, 214⟩,
  ⟨"Tom M. Apostol", 1923, 2016, 93, 87, 2886⟩,
  ⟨"Arthur Herbert Copeland", 1926, 2019, 93, 19, 41⟩,
  ⟨"Richard V. Kadison", 1925, 2018, 93, 105, 3633⟩,
  ⟨"Joseph B. Keller", 1923, 2016, 93, 321, 3655⟩,
  ⟨"John C. Moore", 1923, 2016, 93, 37, 1254⟩,
  ⟨"Murray Rosenblatt", 1926, 2019, 93, 178, 2128⟩,
  ⟨"Lloyd Stowell Shapley", 1923, 2016, 93, 70, 4107⟩,
  ⟨"Guido Weiss", 1928, 2021, 93, 114, 8722⟩,
  ⟨"Edward Fadell", 1926, 2018, 92, 59, 1065⟩,
  ⟨"Walter Noll", 1925, 2017, 92, 59, 1601⟩,
  ⟨"Herman Rubin", 1926, 2018, 92, 99, 498⟩,
  ⟨"Harvey Cohn", 1923, 2014, 91, 118, 664⟩,
  ⟨"Jean-Pierre Kahane", 1926, 2017, 91, 288, 2639⟩,
  ⟨"Arthur P. Mattuck", 1930, 2021, 91, 17, 152⟩,
  ⟨"Isaac Namioka", 1928, 2019, 91, 57, 1183⟩,
  ⟨"Howard Osborn", 1928, 2019, 91, 36, 52⟩,
  ⟨"Maurice Sion", 1927, 2018, 91, 39, 525⟩,
  ⟨"Steve Armentrout", 1930, 2020, 90, 37, 145⟩,
  ⟨"Sir Michael Atiyah", 1929, 2019, 90, 269, 12281⟩,
  ⟨"Manfredo P. doCarmo", 1928, 2018, 90, 110, 3685⟩,
  ⟨"Eugene B. Dynkin", 1924, 2014, 90, 222, 2851⟩,
  ⟨"Felix E. Browder", 1927, 2016, 89, 200, 4743⟩,
  ⟨"Jim Douglas, Jr.", 1927, 2016, 89, 180, 5937⟩,
  ⟨"Branko Grunbaum", 1929, 2018, 89, 271, 3814⟩,
  ⟨"Junichi Igusa", 1924, 2013, 89, 89, 1610⟩,
  ⟨"Bertram Kostant", 1928, 2017, 89, 114, 4367⟩,
  ⟨"Wilhelmus Luxemburg", 1929, 2018, 89, 111, 1107⟩,
  ⟨"Sibe Mardešic", 1927, 2016, 89, 159, 1130⟩,
  ⟨"Albert Nijenhuis", 1926, 2015, 89, 61, 1054⟩,
  ⟨"Vera Pless", 1931, 2020, 89, 101, 2248⟩,
  ⟨"Mary Ellen Rudin", 1924, 2013, 89, 87, 791⟩,
  ⟨"Victor L. Shapiro", 1924, 2013, 89, 99, 239⟩,
  ⟨"Hans Weinberger", 1928, 2017, 89, 115, 6664⟩,
  ⟨"Harold Widom", 1932, 2021, 89, 167, 4066⟩,
  ⟨"William Bade", 1924, 2012, 88, 35, 426⟩,
  ⟨"Richard L. Bishop", 1931, 2019, 88, 49, 1173⟩
]

/-- Middle $50$ fellow records. -/
def fellowChunkB : List FellowRecord := [
  ⟨"Solomon Feferman", 1928, 2016, 88, 29, 1146⟩,
  ⟨"Ronald K. Getoor", 1929, 2017, 88, 106, 1850⟩,
  ⟨"Heini Halberstam", 1926, 2014, 88, 81, 1086⟩,
  ⟨"James M. Kister", 1930, 2018, 88, 19, 142⟩,
  ⟨"Carole B. Lacampagne", 1933, 2021, 88, 11, 12⟩,
  ⟨"Ernest A. Michael", 1925, 2013, 88, 102, 2845⟩,
  ⟨"Conjeeveram Srirangachari Seshadri", 1932, 2020, 88, 69, 1726⟩,
  ⟨"Elliott Ward Cheney, Jr.", 1929, 2016, 87, 105, 1642⟩,
  ⟨"Robert Ellis", 1926, 2013, 87, 41, 978⟩,
  ⟨"John Hempel", 1935, 2022, 87, 31, 1211⟩,
  ⟨"John F. Nash, Jr.", 1928, 2015, 87, 29, 3185⟩,
  ⟨"Robert R. Phelps", 1926, 2013, 87, 71, 2519⟩,
  ⟨"Elias M. Stein", 1931, 2018, 87, 237, 27492⟩,
  ⟨"Richard Askey", 1933, 2019, 86, 163, 4802⟩,
  ⟨"Donald L. Burkholder", 1927, 2013, 86, 57, 2165⟩,
  ⟨"Pierre E. Conner, Jr.", 1932, 2018, 86, 71, 1118⟩,
  ⟨"Louis Howard", 1929, 2015, 86, 42, 275⟩,
  ⟨"Rudolf Kalman", 1930, 2016, 86, 66, 1826⟩,
  ⟨"Ray Kunze", 1928, 2014, 86, 46, 452⟩,
  ⟨"Roy Adler", 1931, 2016, 85, 47, 1231⟩,
  ⟨"Peter Duren", 1935, 2020, 85, 126, 4490⟩,
  ⟨"Ronald Graham", 1935, 2020, 85, 363, 7500⟩,
  ⟨"Andras Hajnal", 1931, 2016, 85, 164, 2116⟩,
  ⟨"Harry Kesten", 1931, 2016, 85, 193, 4772⟩,
  ⟨"Donald Babbitt", 1936, 2020, 84, 31, 161⟩,
  ⟨"Robert J. Blattner", 1931, 2015, 84, 23, 336⟩,
  ⟨"Harold M. Edwards", 1936, 2020, 84, 46, 542⟩,
  ⟨"Edward G. Effros", 1935, 2019, 84, 82, 3484⟩,
  ⟨"Paul Fife", 1930, 2014, 84, 118, 3509⟩,
  ⟨"Solomon Golomb", 1932, 2016, 84, 146, 1497⟩,
  ⟨"Jacques Jean-Pierre Neveu", 1932, 2016, 84, 74, 1172⟩,
  ⟨"Robert T. Seeley", 1932, 2016, 84, 53, 1510⟩,
  ⟨"Henry Wente", 1936, 2020, 84, 34, 526⟩,
  ⟨"JMichael Boardman", 1938, 2021, 83, 26, 781⟩,
  ⟨"W. Wistar Comfort", 1933, 2016, 83, 153, 1746⟩,
  ⟨"Richard Pollack", 1935, 2018, 83, 81, 1658⟩,
  ⟨"Charles J. Stone", 1936, 2019, 83, 79, 2604⟩,
  ⟨"Joseph F. Traub", 1932, 2015, 83, 78, 1509⟩,
  ⟨"Alphonse T. Vasquez", 1938, 2021, 83, 27, 133⟩,
  ⟨"Shreeram Abhyankar", 1930, 2012, 82, 190, 2111⟩,
  ⟨"Richard M. Dudley", 1938, 2020, 82, 138, 2776⟩,
  ⟨"Clifford John Earle, Jr.", 1935, 2017, 82, 84, 1507⟩,
  ⟨"Mark Mahowald", 1931, 2013, 82, 164, 1281⟩,
  ⟨"Edward Nelson", 1932, 2014, 82, 64, 2035⟩,
  ⟨"Joel A. Smoller", 1935, 2017, 82, 181, 4096⟩,
  ⟨"Veeravalli S. Varadarajan", 1937, 2019, 82, 149, 2336⟩,
  ⟨"Kenneth I. Appel", 1932, 2013, 81, 31, 873⟩,
  ⟨"Gilbert Baumslag", 1933, 2014, 81, 166, 1937⟩,
  ⟨"Samuel Gitler", 1933, 2014, 81, 67, 560⟩,
  ⟨"Lars Hormander", 1931, 2012, 81, 159, 15121⟩
]

/-- Final $45$ fellow records. -/
def fellowChunkC : List FellowRecord := [
  ⟨"Aderemi Oluyomi Kuku", 1941, 2022, 81, 39, 121⟩,
  ⟨"Ronald G. Douglas", 1938, 2018, 80, 168, 3732⟩,
  ⟨"Robert M. Miura", 1938, 2018, 80, 49, 1370⟩,
  ⟨"Paul J. Sally, Jr.", 1933, 2013, 80, 37, 281⟩,
  ⟨"Charles C. Sims", 1937, 2017, 80, 33, 503⟩,
  ⟨"Myles Tierney", 1937, 2017, 80, 23, 428⟩,
  ⟨"Alan Baker", 1939, 2018, 79, 65, 1596⟩,
  ⟨"Elwyn Berlekamp", 1940, 2019, 79, 70, 1550⟩,
  ⟨"Aldridge Bousfield", 1941, 2020, 79, 48, 2563⟩,
  ⟨"Kenneth I. Gross", 1938, 2017, 79, 34, 181⟩,
  ⟨"Lesley M. Sibner", 1934, 2013, 79, 29, 157⟩,
  ⟨"Joyce R. McLaughlin", 1939, 2017, 78, 61, 914⟩,
  ⟨"George R. Sell", 1937, 2015, 78, 132, 4068⟩,
  ⟨"Robert Strichartz", 1943, 2021, 78, 189, 4633⟩,
  ⟨"William A. Veech", 1938, 2016, 78, 66, 1891⟩,
  ⟨"David Cantor", 1935, 2012, 77, 45, 451⟩,
  ⟨"Lawrence Shepp", 1936, 2013, 77, 175, 2137⟩,
  ⟨"Frederick R. Cohen", 1946, 2022, 76, 136, 1781⟩,
  ⟨"Vladimir F. Demyanov", 1938, 2014, 76, 183, 1309⟩,
  ⟨"Peter M. Gruber", 1941, 2017, 76, 107, 1867⟩,
  ⟨"Thomas M. Liggett", 1944, 2020, 76, 106, 3918⟩,
  ⟨"Paul Chernoff", 1942, 2017, 75, 42, 658⟩,
  ⟨"Samuel M. Rankin, III", 1945, 2020, 75, 25, 145⟩,
  ⟨"Clarence W. Wilkerson, Jr.", 1944, 2019, 75, 47, 749⟩,
  ⟨"Colin J. Bushnell", 1947, 2021, 74, 77, 1624⟩,
  ⟨"Anatole Katok", 1944, 2018, 74, 122, 6030⟩,
  ⟨"Lynn Arthur Steen", 1941, 2015, 74, 18, 341⟩,
  ⟨"Jan C. Willems", 1939, 2013, 74, 186, 2677⟩,
  ⟨"Georgia Benkart", 1949, 2022, 73, 133, 1692⟩,
  ⟨"Oscar E. Lanford, III", 1940, 2013, 73, 50, 734⟩,
  ⟨"Andrew J. Majda", 1949, 2021, 72, 323, 11987⟩,
  ⟨"Steven M. Zucker", 1949, 2019, 70, 55, 756⟩,
  ⟨"Vaughan F. R. Jones", 1952, 2020, 68, 117, 3924⟩,
  ⟨"Walter Craig", 1953, 2019, 66, 84, 2084⟩,
  ⟨"Stephen A. Mitchell", 1951, 2017, 66, 39, 366⟩,
  ⟨"Edward Odell", 1947, 2013, 66, 92, 1337⟩,
  ⟨"Jonathan Michael Borwein", 1951, 2016, 65, 453, 9810⟩,
  ⟨"David Goss", 1952, 2017, 65, 46, 882⟩,
  ⟨"Lynne H. Walling", 1958, 2021, 63, 40, 101⟩,
  ⟨"Andrei V. Zelevinsky", 1953, 2013, 60, 113, 8482⟩,
  ⟨"Tim D. Cochran", 1955, 2014, 59, 57, 1265⟩,
  ⟨"John Roe", 1959, 2018, 59, 48, 2116⟩,
  ⟨"Nikolai Chernov", 1956, 2014, 58, 111, 1859⟩,
  ⟨"Robin Thomas", 1962, 2020, 58, 122, 2898⟩,
  ⟨"Thomas Nevins", 1972, 2020, 48, 24, 173⟩
]

/-- The complete list of $145$ deceased AMS Fellows in Appendix I order. -/
def amsFellowList : List FellowRecord := fellowChunkA ++ (fellowChunkB ++ fellowChunkC)

/-- First $50$ biographical/bibliometric numeric tuples. -/
def statsChunkA : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1915, 2015, 100, 93, 401), (1915, 2014, 99, 86, 272), (1920, 2017, 97, 75, 778),
  (1924, 2021, 97, 96, 5215), (1922, 2018, 96, 66, 206), (1920, 2016, 96, 90, 1632),
  (1918, 2014, 96, 46, 712), (1926, 2021, 95, 58, 586), (1925, 2020, 95, 182, 400),
  (1925, 2020, 95, 175, 17621), (1927, 2021, 94, 5, 2), (1923, 2017, 94, 82, 1295),
  (1925, 2019, 94, 95, 5626), (1927, 2021, 94, 27, 214), (1923, 2016, 93, 87, 2886),
  (1926, 2019, 93, 19, 41), (1925, 2018, 93, 105, 3633), (1923, 2016, 93, 321, 3655),
  (1923, 2016, 93, 37, 1254), (1926, 2019, 93, 178, 2128), (1923, 2016, 93, 70, 4107),
  (1928, 2021, 93, 114, 8722), (1926, 2018, 92, 59, 1065), (1925, 2017, 92, 59, 1601),
  (1926, 2018, 92, 99, 498), (1923, 2014, 91, 118, 664), (1926, 2017, 91, 288, 2639),
  (1930, 2021, 91, 17, 152), (1928, 2019, 91, 57, 1183), (1928, 2019, 91, 36, 52),
  (1927, 2018, 91, 39, 525), (1930, 2020, 90, 37, 145), (1929, 2019, 90, 269, 12281),
  (1928, 2018, 90, 110, 3685), (1924, 2014, 90, 222, 2851), (1927, 2016, 89, 200, 4743),
  (1927, 2016, 89, 180, 5937), (1929, 2018, 89, 271, 3814), (1924, 2013, 89, 89, 1610),
  (1928, 2017, 89, 114, 4367), (1929, 2018, 89, 111, 1107), (1927, 2016, 89, 159, 1130),
  (1926, 2015, 89, 61, 1054), (1931, 2020, 89, 101, 2248), (1924, 2013, 89, 87, 791),
  (1924, 2013, 89, 99, 239), (1928, 2017, 89, 115, 6664), (1932, 2021, 89, 167, 4066),
  (1924, 2012, 88, 35, 426), (1931, 2019, 88, 49, 1173)
]

/-- Middle $50$ biographical/bibliometric numeric tuples. -/
def statsChunkB : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1928, 2016, 88, 29, 1146), (1929, 2017, 88, 106, 1850), (1926, 2014, 88, 81, 1086),
  (1930, 2018, 88, 19, 142), (1933, 2021, 88, 11, 12), (1925, 2013, 88, 102, 2845),
  (1932, 2020, 88, 69, 1726), (1929, 2016, 87, 105, 1642), (1926, 2013, 87, 41, 978),
  (1935, 2022, 87, 31, 1211), (1928, 2015, 87, 29, 3185), (1926, 2013, 87, 71, 2519),
  (1931, 2018, 87, 237, 27492), (1933, 2019, 86, 163, 4802), (1927, 2013, 86, 57, 2165),
  (1932, 2018, 86, 71, 1118), (1929, 2015, 86, 42, 275), (1930, 2016, 86, 66, 1826),
  (1928, 2014, 86, 46, 452), (1931, 2016, 85, 47, 1231), (1935, 2020, 85, 126, 4490),
  (1935, 2020, 85, 363, 7500), (1931, 2016, 85, 164, 2116), (1931, 2016, 85, 193, 4772),
  (1936, 2020, 84, 31, 161), (1931, 2015, 84, 23, 336), (1936, 2020, 84, 46, 542),
  (1935, 2019, 84, 82, 3484), (1930, 2014, 84, 118, 3509), (1932, 2016, 84, 146, 1497),
  (1932, 2016, 84, 74, 1172), (1932, 2016, 84, 53, 1510), (1936, 2020, 84, 34, 526),
  (1938, 2021, 83, 26, 781), (1933, 2016, 83, 153, 1746), (1935, 2018, 83, 81, 1658),
  (1936, 2019, 83, 79, 2604), (1932, 2015, 83, 78, 1509), (1938, 2021, 83, 27, 133),
  (1930, 2012, 82, 190, 2111), (1938, 2020, 82, 138, 2776), (1935, 2017, 82, 84, 1507),
  (1931, 2013, 82, 164, 1281), (1932, 2014, 82, 64, 2035), (1935, 2017, 82, 181, 4096),
  (1937, 2019, 82, 149, 2336), (1932, 2013, 81, 31, 873), (1933, 2014, 81, 166, 1937),
  (1933, 2014, 81, 67, 560), (1931, 2012, 81, 159, 15121)
]

/-- Final $45$ biographical/bibliometric numeric tuples. -/
def statsChunkC : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (1941, 2022, 81, 39, 121), (1938, 2018, 80, 168, 3732), (1938, 2018, 80, 49, 1370),
  (1933, 2013, 80, 37, 281), (1937, 2017, 80, 33, 503), (1937, 2017, 80, 23, 428),
  (1939, 2018, 79, 65, 1596), (1940, 2019, 79, 70, 1550), (1941, 2020, 79, 48, 2563),
  (1938, 2017, 79, 34, 181), (1934, 2013, 79, 29, 157), (1939, 2017, 78, 61, 914),
  (1937, 2015, 78, 132, 4068), (1943, 2021, 78, 189, 4633), (1938, 2016, 78, 66, 1891),
  (1935, 2012, 77, 45, 451), (1936, 2013, 77, 175, 2137), (1946, 2022, 76, 136, 1781),
  (1938, 2014, 76, 183, 1309), (1941, 2017, 76, 107, 1867), (1944, 2020, 76, 106, 3918),
  (1942, 2017, 75, 42, 658), (1945, 2020, 75, 25, 145), (1944, 2019, 75, 47, 749),
  (1947, 2021, 74, 77, 1624), (1944, 2018, 74, 122, 6030), (1941, 2015, 74, 18, 341),
  (1939, 2013, 74, 186, 2677), (1949, 2022, 73, 133, 1692), (1940, 2013, 73, 50, 734),
  (1949, 2021, 72, 323, 11987), (1949, 2019, 70, 55, 756), (1952, 2020, 68, 117, 3924),
  (1953, 2019, 66, 84, 2084), (1951, 2017, 66, 39, 366), (1947, 2013, 66, 92, 1337),
  (1951, 2016, 65, 453, 9810), (1952, 2017, 65, 46, 882), (1958, 2021, 63, 40, 101),
  (1953, 2013, 60, 113, 8482), (1955, 2014, 59, 57, 1265), (1959, 2018, 59, 48, 2116),
  (1956, 2014, 58, 111, 1859), (1962, 2020, 58, 122, 2898), (1972, 2020, 48, 24, 173)
]

/-- Pure natural-number `(birthYear, deathYear, age, publications, citations)` tuples for the
$145$ deceased AMS Fellows in Appendix I order. -/
def amsFellowStatsList : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  statsChunkA ++ (statsChunkB ++ statsChunkC)

private theorem statsChunkA_length : statsChunkA.length = 50 := by decide
private theorem statsChunkB_length : statsChunkB.length = 50 := by decide
private theorem statsChunkC_length : statsChunkC.length = 45 := by decide

/-- Length of `amsFellowStatsList` is $145$. -/
theorem amsFellowStatsList_length : amsFellowStatsList.length = 145 := by
  simp [amsFellowStatsList, statsChunkA_length, statsChunkB_length, statsChunkC_length]

private theorem fellowChunkA_map :
    fellowChunkA.map (fun r ↦ (r.birthYear, r.deathYear, r.age, r.publications, r.citations)) =
      statsChunkA := rfl
private theorem fellowChunkB_map :
    fellowChunkB.map (fun r ↦ (r.birthYear, r.deathYear, r.age, r.publications, r.citations)) =
      statsChunkB := rfl
private theorem fellowChunkC_map :
    fellowChunkC.map (fun r ↦ (r.birthYear, r.deathYear, r.age, r.publications, r.citations)) =
      statsChunkC := rfl

private theorem amsFellowList_map_stats :
    amsFellowList.map (fun r ↦ (r.birthYear, r.deathYear, r.age, r.publications, r.citations)) =
      amsFellowStatsList := by
  simp only [amsFellowList, amsFellowStatsList, List.map_append, fellowChunkA_map,
    fellowChunkB_map, fellowChunkC_map]

/-- There are exactly $145$ deceased AMS Fellows in the dataset. -/
theorem amsFellowList_length : amsFellowList.length = 145 := by
  rw [← List.length_map (fun r : FellowRecord ↦
    (r.birthYear, r.deathYear, r.age, r.publications, r.citations)),
    amsFellowList_map_stats, amsFellowStatsList_length]

/-- Indexed access to the $i$-th deceased AMS Fellow ($i : \mathrm{Fin}\,145$). -/
def amsFellow (i : Fin 145) : FellowRecord :=
  amsFellowList[i.1]'(i.2.trans_eq amsFellowList_length.symm)

/-- Indexed access to the $i$-th numeric tuple ($i : \mathrm{Fin}\,145$). -/
def amsFellowStats (i : Fin 145) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  amsFellowStatsList[i.1]'(i.2.trans_eq amsFellowStatsList_length.symm)

private lemma amsFellow_stats_eq (i : Fin 145) :
    ((amsFellow i).birthYear, (amsFellow i).deathYear, (amsFellow i).age,
      (amsFellow i).publications, (amsFellow i).citations) = amsFellowStats i := by
  simp [amsFellow, amsFellowStats, ← amsFellowList_map_stats]

/-- Age at death of the $i$-th deceased AMS Fellow. -/
def fellowAge (i : Fin 145) : ℕ := (amsFellowStats i).2.2.1

/-- MathSciNet publication count of the $i$-th deceased AMS Fellow. -/
def fellowPublications (i : Fin 145) : ℕ := (amsFellowStats i).2.2.2.1

/-- MathSciNet citation count of the $i$-th deceased AMS Fellow. -/
def fellowCitations (i : Fin 145) : ℕ := (amsFellowStats i).2.2.2.2

/-- `fellowAge i` agrees with `(amsFellow i).age`. -/
lemma fellowAge_eq (i : Fin 145) : fellowAge i = (amsFellow i).age := by
  have h := congr_arg (fun t ↦ t.2.2.1) (amsFellow_stats_eq i)
  exact h.symm

/-- `fellowPublications i` agrees with `(amsFellow i).publications`. -/
lemma fellowPublications_eq (i : Fin 145) :
    fellowPublications i = (amsFellow i).publications := by
  have h := congr_arg (fun t ↦ t.2.2.2.1) (amsFellow_stats_eq i)
  exact h.symm

/-- `fellowCitations i` agrees with `(amsFellow i).citations`. -/
lemma fellowCitations_eq (i : Fin 145) : fellowCitations i = (amsFellow i).citations := by
  have h := congr_arg (fun t ↦ t.2.2.2.2) (amsFellow_stats_eq i)
  exact h.symm

/-- Real-valued age at death of the $i$-th deceased AMS Fellow. -/
noncomputable def fellowAgeReal (i : Fin 145) : ℝ := (fellowAge i : ℝ)

/-- Real-valued publication count of the $i$-th deceased AMS Fellow. -/
noncomputable def fellowPublicationsReal (i : Fin 145) : ℝ := (fellowPublications i : ℝ)

/-- Real-valued citation count of the $i$-th deceased AMS Fellow. -/
noncomputable def fellowCitationsReal (i : Fin 145) : ℝ := (fellowCitations i : ℝ)

private def isAntitoneAux : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => decide (x ≤ prev) && isAntitoneAux x xs

private def isAntitone : List ℕ → Bool
  | [] => true
  | x :: xs => isAntitoneAux x xs

private lemma pairwise_ge_of_isAntitoneAux {prev : ℕ} {l : List ℕ}
    (h : isAntitoneAux prev l = true) :
    (∀ x ∈ l, x ≤ prev) ∧ l.Pairwise (· ≥ ·) := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [isAntitoneAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hxp, hxs⟩ := h
    obtain ⟨hall, hpair⟩ := ih hxs
    refine ⟨?_, List.pairwise_cons.mpr ⟨hall, hpair⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxp
    · exact (hall y hy').trans hxp

private lemma pairwise_ge_of_isAntitone {l : List ℕ} (h : isAntitone l = true) :
    l.Pairwise (· ≥ ·) := by
  cases l with
  | nil => simp
  | cons x xs =>
    obtain ⟨hall, hpair⟩ := pairwise_ge_of_isAntitoneAux h
    exact List.pairwise_cons.mpr ⟨hall, hpair⟩

/-- Appendix I lists the $145$ fellows in non-increasing order of age at death. -/
theorem amsFellow_age_antitone : ∀ i j : Fin 145, i ≤ j → fellowAge j ≤ fellowAge i := by
  have hbool : isAntitone (amsFellowStatsList.map fun t ↦ t.2.2.1) = true := by decide
  have hpair := pairwise_ge_of_isAntitone hbool
  rw [List.pairwise_iff_getElem] at hpair
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h := hpair i.1 j.1 (by simp [amsFellowStatsList_length])
      (by simp [amsFellowStatsList_length]) hlt
    simpa [fellowAge, amsFellowStats] using h

private def allBool {α : Type*} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBool p xs

private lemma forall_of_allBool {α : Type*} {p : α → Bool} {l : List α}
    (h : allBool p l = true) : ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [allBool, Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact ih h.2 y hy'

/-- Every record has `deathYear - birthYear` equal to `age` or `age + 1`. -/
theorem amsFellow_birth_death_consistent :
    ∀ i : Fin 145,
      (amsFellow i).deathYear - (amsFellow i).birthYear = (amsFellow i).age ∨
        (amsFellow i).deathYear - (amsFellow i).birthYear = (amsFellow i).age + 1 := by
  have hall : allBool (fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
      decide (t.2.1 - t.1 = t.2.2.1 ∨ t.2.1 - t.1 = t.2.2.1 + 1)) amsFellowStatsList = true := by
    decide
  have hforall := forall_of_allBool hall
  intro i
  have hi := hforall (amsFellowStats i) (List.getElem_mem _)
  have hst := amsFellow_stats_eq i
  have h1 : (amsFellow i).birthYear = (amsFellowStats i).1 := congr_arg Prod.fst hst
  have h2 : (amsFellow i).deathYear = (amsFellowStats i).2.1 :=
    congr_arg (fun t ↦ t.2.1) hst
  have h3 : (amsFellow i).age = (amsFellowStats i).2.2.1 :=
    congr_arg (fun t ↦ t.2.2.1) hst
  rw [h1, h2, h3]
  exact decide_eq_true_eq.mp hi

private def countPAux {α : Type*} (p : α → Bool) : List α → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => countPAux p xs (if p x then acc + 1 else acc)

private lemma countPAux_eq {α : Type*} (p : α → Bool) (l : List α) (acc : ℕ) :
    countPAux p l acc = l.countP p + acc := by
  induction l generalizing acc with
  | nil => simp [countPAux]
  | cons x xs ih =>
    simp only [countPAux, List.countP_cons, ih]
    split <;> omega

/-- Cohort sizes by age at death as enumerated in Appendix I. -/
theorem amsFellow_age_cohort_counts :
    (amsFellowList.countP (fun r ↦ r.age == 100) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 99) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 97) = 2) ∧
    (amsFellowList.countP (fun r ↦ r.age == 96) = 3) ∧
    (amsFellowList.countP (fun r ↦ r.age == 95) = 3) ∧
    (amsFellowList.countP (fun r ↦ r.age == 94) = 4) ∧
    (amsFellowList.countP (fun r ↦ r.age == 93) = 8) ∧
    (amsFellowList.countP (fun r ↦ r.age == 92) = 3) ∧
    (amsFellowList.countP (fun r ↦ r.age == 91) = 6) ∧
    (amsFellowList.countP (fun r ↦ r.age == 90) = 4) ∧
    (amsFellowList.countP (fun r ↦ r.age == 89) = 13) ∧
    (amsFellowList.countP (fun r ↦ r.age == 88) = 9) ∧
    (amsFellowList.countP (fun r ↦ r.age == 87) = 6) ∧
    (amsFellowList.countP (fun r ↦ r.age == 86) = 6) ∧
    (amsFellowList.countP (fun r ↦ r.age == 85) = 5) ∧
    (amsFellowList.countP (fun r ↦ r.age == 84) = 9) ∧
    (amsFellowList.countP (fun r ↦ r.age == 83) = 6) ∧
    (amsFellowList.countP (fun r ↦ r.age == 82) = 7) ∧
    (amsFellowList.countP (fun r ↦ r.age == 81) = 5) ∧
    (amsFellowList.countP (fun r ↦ r.age == 80) = 5) ∧
    (amsFellowList.countP (fun r ↦ r.age == 79) = 5) ∧
    (amsFellowList.countP (fun r ↦ r.age == 78) = 4) ∧
    (amsFellowList.countP (fun r ↦ r.age == 77) = 2) ∧
    (amsFellowList.countP (fun r ↦ r.age == 76) = 4) ∧
    (amsFellowList.countP (fun r ↦ r.age == 75) = 3) ∧
    (amsFellowList.countP (fun r ↦ r.age == 74) = 4) ∧
    (amsFellowList.countP (fun r ↦ r.age == 73) = 2) ∧
    (amsFellowList.countP (fun r ↦ r.age == 72) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 70) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 68) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 66) = 3) ∧
    (amsFellowList.countP (fun r ↦ r.age == 65) = 2) ∧
    (amsFellowList.countP (fun r ↦ r.age == 63) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 60) = 1) ∧
    (amsFellowList.countP (fun r ↦ r.age == 59) = 2) ∧
    (amsFellowList.countP (fun r ↦ r.age == 58) = 2) ∧
    (amsFellowList.countP (fun r ↦ r.age == 48) = 1) := by
  have hmap : ∀ k : ℕ, amsFellowList.countP (fun r ↦ r.age == k) =
      countPAux (fun t ↦ t.2.2.1 == k) amsFellowStatsList 0 := fun k ↦ by
    rw [countPAux_eq, Nat.add_zero]; rfl
  simp only [hmap]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide, by decide⟩

/-- First $50$ Appendix II indices. -/
def app2ChunkA : List ℕ := [
  136, 71, 130, 17, 26, 37, 32, 62, 34, 35, 73, 89, 113, 127, 118,
  8, 94, 36, 19, 116, 9, 101, 47, 97, 92, 72, 63, 41, 99, 84,
  95, 79, 90, 117, 128, 112, 70, 143, 125, 78, 25, 132, 46, 21, 39,
  139, 40, 142, 33, 119
]

/-- Middle $50$ Appendix II indices. -/
def app2ChunkB : List ℕ := [
  120, 51, 16, 57, 55, 43, 45, 24, 3, 12, 0, 135, 5, 38, 44,
  14, 1, 91, 133, 11, 77, 85, 52, 86, 87, 124, 2, 80, 61, 65,
  20, 107, 56, 98, 114, 67, 4, 106, 93, 42, 111, 23, 22, 7, 28,
  140, 64, 131, 81, 129
]

/-- Final $45$ Appendix II indices. -/
def app2ChunkC : List ℕ := [
  102, 49, 141, 108, 123, 69, 6, 68, 137, 76, 115, 66, 121, 58, 138,
  30, 134, 100, 103, 18, 31, 29, 48, 82, 109, 104, 59, 74, 96, 110,
  60, 50, 13, 88, 83, 122, 144, 105, 75, 53, 15, 126, 27, 54, 10
]

/-- Appendix I indices ($0..144$) ordered by decreasing publications (Appendix II). -/
def app2IndexList : List ℕ := app2ChunkA ++ (app2ChunkB ++ app2ChunkC)

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private lemma insertNat_perm (x : ℕ) (l : List ℕ) : (insertNat x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertNat]
  | cons y ys ih =>
    simp only [insertNat]
    split
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap x y ys)

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private lemma sortNat_perm (l : List ℕ) : (sortNat l).Perm l := by
  induction l with
  | nil => exact List.Perm.nil
  | cons x xs ih => exact (insertNat_perm x (sortNat xs)).trans (ih.cons x)

private def isStrictIncAux : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => decide (prev < x) && isStrictIncAux x xs

private def isStrictInc : List ℕ → Bool
  | [] => true
  | x :: xs => isStrictIncAux x xs

private lemma nodup_of_isStrictIncAux {prev : ℕ} {l : List ℕ}
    (h : isStrictIncAux prev l = true) :
    (∀ x ∈ l, prev < x) ∧ l.Nodup := by
  induction l generalizing prev with
  | nil => simp
  | cons x xs ih =>
    simp only [isStrictIncAux, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpx, hxs⟩ := h
    obtain ⟨hall, hnodup⟩ := ih hxs
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hx ↦ Nat.lt_irrefl x (hall x hx), hnodup⟩⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hpx
    · exact hpx.trans (hall y hy')

private lemma nodup_of_isStrictInc {l : List ℕ} (h : isStrictInc l = true) : l.Nodup := by
  cases l with
  | nil => simp
  | cons x xs =>
    obtain ⟨hall, hnodup⟩ := nodup_of_isStrictIncAux h
    exact List.nodup_cons.mpr ⟨fun hx ↦ Nat.lt_irrefl x (hall x hx), hnodup⟩

private lemma nodup_of_sortNat_strictInc (l : List ℕ)
    (h : isStrictInc (sortNat l) = true) : l.Nodup := by
  exact ((sortNat_perm l).nodup_iff).mp (nodup_of_isStrictInc h)

private theorem app2ChunkA_len : app2ChunkA.length = 50 := by decide
private theorem app2ChunkB_len : app2ChunkB.length = 50 := by decide
private theorem app2ChunkC_len : app2ChunkC.length = 45 := by decide

/-- Appendix II contains all $145$ fellow indices in `0..144` without duplicates. -/
theorem app2IndexList_valid :
    app2IndexList.length = 145 ∧ app2IndexList.Nodup ∧ ∀ i ∈ app2IndexList, i < 145 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [app2IndexList, app2ChunkA_len, app2ChunkB_len, app2ChunkC_len]
  · exact nodup_of_sortNat_strictInc app2IndexList (by decide)
  · intro i hi
    have hall : allBool (fun k ↦ decide (k < 145)) app2IndexList = true := by decide
    exact decide_eq_true_eq.mp (forall_of_allBool hall i hi)

/-- Appendix II ranks fellows in non-increasing order of publication count. -/
theorem app2IndexList_publications_sorted :
    (app2IndexList.map (fun idx ↦ amsFellowStatsList[idx]!.2.2.2.1)).Pairwise (· ≥ ·) := by
  exact pairwise_ge_of_isAntitone (by decide)

/-- First $50$ Appendix III indices. -/
def app3ChunkA : List ℕ := [
  62, 9, 99, 32, 130, 136, 21, 139, 71, 46, 125, 36, 12, 3, 63,
  73, 35, 113, 70, 39, 20, 94, 112, 47, 132, 120, 37, 101, 33, 17,
  16, 78, 77, 60, 143, 14, 34, 55, 90, 127, 26, 86, 108, 61, 95,
  43, 64, 116, 19, 141
]

/-- Middle $50$ Appendix III indices. -/
def app3ChunkB : List ℕ := [
  72, 89, 133, 93, 97, 114, 119, 142, 51, 67, 117, 84, 56, 128, 85,
  57, 5, 124, 38, 23, 106, 107, 81, 87, 91, 79, 102, 135, 118, 11,
  92, 140, 18, 69, 59, 28, 49, 80, 50, 41, 65, 40, 52, 22, 42,
  58, 111, 137, 96, 44
]

/-- Final $45$ Appendix III indices. -/
def app3ChunkC : List ℕ := [
  83, 2, 131, 123, 129, 6, 25, 121, 7, 98, 76, 82, 30, 104, 24,
  68, 115, 105, 48, 0, 8, 134, 126, 75, 103, 66, 1, 45, 13, 4,
  109, 144, 74, 110, 27, 122, 31, 53, 88, 100, 138, 29, 15, 54, 10
]

/-- Appendix I indices ($0..144$) ordered by decreasing citations (Appendix III). -/
def app3IndexList : List ℕ := app3ChunkA ++ (app3ChunkB ++ app3ChunkC)

private theorem app3ChunkA_len : app3ChunkA.length = 50 := by decide
private theorem app3ChunkB_len : app3ChunkB.length = 50 := by decide
private theorem app3ChunkC_len : app3ChunkC.length = 45 := by decide

/-- Appendix III contains all $145$ fellow indices in `0..144` without duplicates. -/
theorem app3IndexList_valid :
    app3IndexList.length = 145 ∧ app3IndexList.Nodup ∧ ∀ i ∈ app3IndexList, i < 145 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [app3IndexList, app3ChunkA_len, app3ChunkB_len, app3ChunkC_len]
  · exact nodup_of_sortNat_strictInc app3IndexList (by decide)
  · intro i hi
    have hall : allBool (fun k ↦ decide (k < 145)) app3IndexList = true := by decide
    exact decide_eq_true_eq.mp (forall_of_allBool hall i hi)

/-- Appendix III ranks fellows in non-increasing order of citation count. -/
theorem app3IndexList_citations_sorted :
    (app3IndexList.map (fun idx ↦ amsFellowStatsList[idx]!.2.2.2.2)).Pairwise (· ≥ ·) := by
  exact pairwise_ge_of_isAntitone (by decide)

end Papers.arxiv_2209_15083
