import Erdos917.WitnessTest

/-!
# Two tests drawing on a single reserve after matching
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c x y : V}
    {A T X D P : Finset V} {p : V → V} {α β d k t h L H r : ℝ}

open Accounts

set_option maxHeartbeats 1400000 in
theorem ShoreData.private_tests {m i q : ℕ} {R B C H' : ℝ}
    (s : ShoreData G F a (shore F a b c) m i q) (t : AnchorTriple F a b c)
    (crit : EdgeCritical G 5) (scr : Screened G F) (cap : CenterLimit G F R)
    (floor : ∀ x ∈ shore F a b c, cost F 4 a ≤ cost F 4 x)
    (floorB : ∀ x ∈ shore F b c a, cost F 4 b ≤ cost F 4 x)
    (floorC : ∀ x ∈ shore F c a b, cost F 4 c ≤ cost F 4 x)
    (allow : r = pairPrice F a b c ∨ r = pairPrice F a c b)
    (lowB : ∀ x ∈ singleView F b c a, B ≤ cost F 4 x)
    (lowC : ∀ x ∈ singleView F c a b, C ≤ cost F 4 x)
    (billB : extraCost F (singleView F b c a) B ≤ H)
    (billC : extraCost F (singleView F c a b) C ≤ H') :
    let A := shore F a b c
    let D := shore F c a b
    let W := shore F b c a
    let X := singleView F b c a
    let Y := singleView F c a b
    let y := (A.card:ℝ)-q
    let n := (Fintype.card V:ℝ)+2
    ∃ h k l l' : ℝ,
      h+k ≤ y-m ∧ y-m ≤ h+k+((missesThree F a b c).card+5:ℝ) ∧
      0 ≤ l ∧ 0 ≤ l' ∧ l+l' ≤ extraCost F A (cost F 4 a)-m*r ∧
      PrivateTest n R (cost F 4 a) (cost F 4 b) (cost F 4 c) B X.card D.card y
        (extraCost F D (cost F 4 c)) (holes F A D) (holes F A X) l H h ∧
      PrivateTest n R (cost F 4 a) (cost F 4 c) (cost F 4 b) C Y.card W.card y
        (extraCost F W (cost F 4 b)) (holes F A W) (holes F A Y) l' H' k := by
  intro A D W X Y y n
  have price (x) (hx : x ∈ A) (z) (hz : z ∈ A) (xz : G.Adj x z) :
      r ≤ (cost F 4 x-cost F 4 a)+(cost F 4 z-cost F 4 a) := by
    obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
    obtain ⟨bz,cz⟩ := ((mem_shore F).mp hz).2.2
    rcases allow with rfl|rfl
    · unfold pairPrice
      linarith only [marked_cost crit scr.toCoupled scr.le t.bc bx cx bz cz xz]
    unfold pairPrice
    linarith only [marked_cost crit scr.toCoupled scr.le t.bc.symm cx bx cz bz xz]
  obtain ⟨T,E,J,p,v,w,first,second,cover,sz,eq,costs⟩ :=
    s.split_batches t crit scr.toCoupled scr.le floor price
  have pos (S) (sub : S ⊆ A) : 0 ≤ extraCost F S (cost F 4 a) :=
    sum_nonneg fun x hx => sub_nonneg.mpr (floor x (sub hx))
  refine ⟨E.card,J.card,_,_,sz,cover,pos _ (v.sub.trans v.targets.sub),
    pos _ (w.sub.trans w.targets.sub),costs,?_,?_⟩
  · apply v.test crit scr.toCoupled scr.le cap (eq.imp_right And.left)
      (fun x hx => ((mem_shore F).mp hx).2.2.1) (fun x hx => (mem_singleView.mp hx).1)
      (fun x hx => ((mem_shore F).mp hx).2.2.2) floorC floor lowB _ _ le_rfl billB first
    · simp only [Finset.disjoint_left,mem_shore]
      tauto
    simp only [Finset.disjoint_left,mem_shore,mem_singleView]
    tauto
  apply w.test crit scr.toCoupled scr.le cap (eq.imp_right And.right)
    (fun x hx => ((mem_shore F).mp hx).2.2.2) (fun x hx => (mem_singleView.mp hx).1)
    (fun x hx => ((mem_shore F).mp hx).2.2.1) floorB floor lowC _ _ le_rfl billC second
  · simp only [Finset.disjoint_left,mem_shore]
    tauto
  simp only [Finset.disjoint_left,mem_shore,mem_singleView]
  tauto

end Erdos917
