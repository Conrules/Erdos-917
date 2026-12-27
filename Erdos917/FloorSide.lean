import Erdos917.FloorBudget

/-!
# The bounds on one shore at a common floor
-/

namespace Erdos917.Accounts
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {p j : ℝ} {m i q : ℕ}

noncomputable def atPrice (s : Side) (discount : ℝ) : Side :=
  {s with D := s.D + s.y*(s.c-discount)}

theorem price_eq (F : SimpleGraph V) (a b c : V) (m i q : ℕ) (p : ℝ) :
    (atPrice (side F a b c m i q) p).D = extraCost F (shore F a b c) p := by
  simp only [atPrice,side,extraCost_eq]
  ring

theorem priced_cross {s t : Side} {n w : ℝ} (h : Cross s t n w) (p : ℝ) :
    Cross (atPrice s p) (atPrice t p) n w := ⟨h.non,h.cap,h.forward,h.reverse⟩

theorem floor_mark (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (s : ShoreData G F a (shore F a b c) m i q)
    (hp : ∀ z, p ≤ cost F 4 z) (hj : j = cost F 4 b ∨ j = cost F 4 c) :
    (m : ℝ) * (2*(Fintype.card V+2 : ℝ) -
      (cost F 4 a + cost F 4 b + cost F 4 c) + cost F 4 a - 2*p - j) ≤
      extraCost F (shore F a b c) p := by
  obtain ⟨I,hI,size,_⟩ := s.reports
  obtain ⟨g,binary⟩ := (shore_anchors t.ab t.ac t.bc).binary crit scr.le scr.toCoupled.narrow
  obtain ⟨f,matchI⟩ := hI.matching binary
  apply matchI.extra size (fun x _ => hp x)
  intro x hx y hy xy
  obtain ⟨bx,cx⟩ := ((mem_shore F).mp hx).2.2
  obtain ⟨by',cy⟩ := ((mem_shore F).mp hy).2.2
  rcases hj with rfl | rfl
  · linarith only [marked_cost crit scr.toCoupled scr.le t.bc bx cx by' cy xy]
  linarith only [marked_cost crit scr.toCoupled scr.le t.bc.symm cx bx cy by' xy]

theorem floor_side (t : AnchorTriple F a b c) (crit : EdgeCritical G 5)
    (scr : Screened G F) (s : ShoreData G F a (shore F a b c) m i q)
    (low : totalCost F 4 < 0.3949*(Fintype.card V : ℝ)^2)
    (eq : p = thresholdCost ((Fintype.card V : ℝ)+2) (cost F 4 a + cost F 4 b + cost F 4 c))
    (hp : ∀ z, p ≤ cost F 4 z) (hj : j = cost F 4 b ∨ j = cost F 4 c) :
    UniformSide (atPrice (side F a b c m i q) p) (Fintype.card V+2 : ℝ)
      (cost F 4 a+cost F 4 b+cost F 4 c) (common3 F a b c).card
      ((missesThree F a b c).card+5 : ℝ) (between F a b c) (between F c a b) j := by
  refine ⟨?_,?_,cost_pos F (by norm_num) a,Nat.cast_nonneg m,Nat.cast_le.mpr s.cover,
    Nat.cast_le.mpr s.rank,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [atPrice,side]
    linarith only [t.shore_size]
  · exact add_le_add (Nat.cast_le.mpr (triple_le_pair F a b c)) le_rfl
  · simp only [atPrice,side]
    exact_mod_cast s.size
  · simp only [atPrice,side,cost]
    exact_mod_cast s.lower
  · rw [price_eq]
    exact sum_nonneg fun x _ => sub_nonneg.mpr (hp x)
  · rw [price_eq]
    exact floor_cap t scr low eq hp _
  · rw [← eq]
    exact floor_link t scr low hp
  · rw [price_eq,← eq]
    exact floor_mark t crit scr s hp hj
  rw [← eq]
  simp only [atPrice,side,between]
  rw [holes_reverse F (shore F c a b),shore_swap F a c b]
  linarith only [s.joint_estimate t crit scr.toCoupled.narrow scr.le]

end Erdos917.Accounts