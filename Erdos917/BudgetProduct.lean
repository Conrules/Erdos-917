import Erdos917.BudgetTrim

/-!
# A family of missing-pair estimates at all degree thresholds from half to full
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B S T P Q : Finset V} {d r i j : ℕ}

/-- At rate r/d a witness on the first side needs to be counted only
up to degree (2ri+d-2)/d. Both thresholds change during the induction.
The sets of probes P and Q can be kept fixed. -/
theorem product (rate : r ≤ d) (half : d ≤ 2*r) (cut : Cuts G a b A B)
    (l : Supply G a A S P d r i) (m : Supply G b B T Q d r j) :
    r * (i * j) ≤ d * holes G A B := by
  induction i generalizing A S B T j with
  | zero => simp
  | succ i ih =>
    induction j generalizing B T with
    | zero => simp
    | succ j jh =>
      by_cases la : Light G A B d r (i+1)
      · by_cases lb : Light G B A d r (j+1)
        · have t := (rank cut l m la lb).trans (holes_mono (le_refl G) l.sub m.sub)
          exact Nat.mul_le_mul rate t
        · unfold Light at lb
          push Not at lb
          obtain ⟨x,hx,big⟩ := lb
          have s := ih (cut.sub (erase_subset x A) (Subset.refl B)) (l.erase half x) m
          rw [Nat.succ_mul,Nat.mul_add,← erase_row G B hx,Nat.mul_add d]
          exact Nat.add_le_add s big
      · unfold Light at la
        push Not at la
        obtain ⟨y,hy,big⟩ := la
        have s := jh (cut.sub (Subset.refl A) (erase_subset y B)) (m.erase half y)
        rw [Nat.mul_succ,Nat.mul_add,← erase_col G A hy,Nat.mul_add d]
        exact Nat.add_le_add s big

theorem anchor_product (crit : EdgeCritical G 5) (h : Anchors G a b c A B)
    (rate : r ≤ d) (half : d ≤ 2*r)
    (l : Supply G a A S P d r i) (m : Supply G b B T Q d r j)
    (le : F ≤ G) : r * (i * j) ≤ d * holes F A B :=
  (product rate half (of_anchors h crit) l m).trans
    (Nat.mul_le_mul_left d (holes_mono le (Subset.refl A) (Subset.refl B)))

theorem full_rate (crit : EdgeCritical G 5) (h : Anchors G a b c A B)
    (l : Supply G a A S P 1 1 i) (m : Supply G b B T Q 1 1 j)
    (le : F ≤ G) : i * j ≤ holes F A B := by
  simpa using anchor_product crit h (le_refl _) (by decide) l m le

theorem half_rate (crit : EdgeCritical G 5) (h : Anchors G a b c A B)
    (l : Supply G a A S P 2 1 i) (m : Supply G b B T Q 2 1 j)
    (le : F ≤ G) : i * j ≤ 2 * holes F A B := by
  simpa using anchor_product crit h (by decide) (by decide) l m le

end Erdos917.Budget
