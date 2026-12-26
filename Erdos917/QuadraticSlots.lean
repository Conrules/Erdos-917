import Erdos917.RadixProduct

/-!
# Slots for the quadratic system

There are seventeen linear variables. The marks below have distinct
unordered pair sums. A table of nine-bit digits decodes a sum into
a pair (i,j) recorded as 17*i+j. All 289 ordered pairs are checked.
The remaining seven slots store auxiliary quantities directly.
-/

namespace Erdos917.Slots
open Radix

def mark (i : ℕ) : ℕ := [0,5,7,17,52,56,67,80,81,100,122,138,159,165,168,191,199].getD i 0

def table : ℕ :=
  5608373856088563271045744453364958880436969352247480257724620282756768281961209035451672536509254542607495972893888605273326701709293518371432601030847037105537501079206752731260917999050598667145647247610353657994386942671421974775294142972382517141134863436308871041922939018623844045098789220339107142961347834815215520701637586808447030229927563490802974696653276548945974210289418679434084563223310667409343366446061616064606911958802615097952539757999723101585151365287386387005096857796626890226812689780537755014516668921430002381459054158081328737148780754252166069420757020299631809797517959866984230144542787154612570951242464101639962911579623708460214730104216112133737839631246382754647695550900670060809554380989249601061277607411204575396968179306664524179971623571759980772735571765914502491793194960774493939673007889407930574244008642849466329627786954914211333470656362180309158909624052359182033253744342590153372138924886658734829235993228854585072812431751413874696996196233605493939090445804544333508246933989274346502266731066536870521512902277202205212672

def readPair (k : ℕ) : ℕ := table / (512^k) % 512

set_option maxHeartbeats 2000000 in
theorem marks_check : ∀ i j : Fin 17,
    mark i + mark j < 399 ∧
    (readPair (mark i + mark j) / 17 = i.val ∧ readPair (mark i + mark j) % 17 = j.val ∨
     readPair (mark i + mark j) / 17 = j.val ∧ readPair (mark i + mark j) % 17 = i.val) := by
  decide +kernel

theorem sum_lt : ∀ i < 17, ∀ j < 17, mark i + mark j < 406 := by
  intro i hi j hj
  exact lt_trans (marks_check ⟨i,hi⟩ ⟨j,hj⟩).1 (by decide)

structure Values where
  x : ℕ → ℝ
  aux : ℕ → ℝ

noncomputable def Values.y (v : Values) (k : ℕ) : ℝ :=
  if k < 399 then v.x (readPair k / 17) * v.x (readPair k % 17)
  else v.aux (k-399)

theorem Values.matches (v : Values) : ∀ i < 17, ∀ j < 17, v.y (mark i + mark j) = v.x i * v.x j := by
  intro i hi j hj
  obtain ⟨low,eq⟩ := marks_check ⟨i,hi⟩ ⟨j,hj⟩
  change mark i + mark j < 399 at low
  rw [y,if_pos low]
  rcases eq with p | p
  · rw [p.1,p.2]
  rw [p.1,p.2,mul_comm]

theorem Values.aux_eq (v : Values) (i : ℕ) : v.y (399+i) = v.aux i := by
  rw [y,if_neg (by omega),Nat.add_sub_cancel_left]

def Values.Bounded (v : Values) : Prop :=
  (∀ i, 0 ≤ v.x i ∧ v.x i ≤ v.x 0) ∧
  (∀ i < 7, 0 ≤ v.aux i ∧ v.aux i ≤ v.x 0 * v.x 0)

theorem Values.bounds {v : Values} (h : v.Bounded) :
    ∀ i < 406, 0 ≤ v.y i ∧ v.y i ≤ v.x 0 * v.x 0 := by
  intro i hi
  rw [y]
  split
  · exact ⟨mul_nonneg (h.1 _).1 (h.1 _).1,
      mul_le_mul (h.1 _).2 (h.1 _).2 (h.1 _).1 (h.1 0).1⟩
  exact h.2 _ (by omega)

end Erdos917.Slots
