import Erdos917.BudgetMarked
import Erdos917.BudgetPeak

/-!
# Adding the charged pairs to the product of the two residual dimensions
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

theorem CoverSupply.charged (cut : Cuts G a b A B)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (la : Light G A B d r i) (lb : Light G B A d r j)
    (Z : Finset (V × V))
    (ok : ∀ e ∈ Z, e.1 ∈ A ∧ e.2 ∈ B ∧ Charge G G a b U W f g e.1 e.2) :
    (i - (A \ U).card) * (j - (B \ W).card) + Z.card ≤ holes G A B := by
  let E (x : (S : Set V)) (y : (T : Set V)) := (x.val,y.val) ∈ Z
  have det := marked (E := E) (m := tag P S f) (n := tag Q T g)
    (CoverSupply.point cut l m la lb) (by
      intro x y hxy
      rcases (ok _ hxy).2.2.2 (l.sub x.property) (m.sub y.property) with left|right
      · exact Or.inl (l.drop rate la m.side x y left)
      · obtain ⟨w,hy,hw,off⟩ := m.drop rate lb l.side y x right
        exact Or.inr ⟨w,hy,hw,fun v hv e => off v hv (SimpleGraph.Adj.symm e)⟩)
  have coe (D : Finset V) : Fintype.card (↑D : Set V) = D.card := Fintype.card_coe D
  rw [coe S,coe T,Fintype.card_coe,Fintype.card_coe] at det
  have raw := outside_count G l.side m.side Z
    (fun e he => ⟨(ok e he).1,(ok e he).2.1,(ok e he).2.2.1⟩)
  refine (Nat.add_le_add_right (le_trans ?_ det) _).trans raw
  have ca := l.count
  have cb := m.count
  apply Nat.mul_le_mul <;> omega

theorem CoverSupply.bills (cut : Cuts G a b A B)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (la : Light G A B d r i) (lb : Light G B A d r j)
    (ha : CoverMatch G A U f) (hb : CoverMatch G B W g) :
    (i - (A \ U).card) * (j - (B \ W).card) +
      ((A \ U).card * (quiet G B A).card +
       (B \ W).card * (freeQuiet G A B U f).card) ≤ holes G A B := by
  obtain ⟨Z,cnt,ok⟩ := ha.charges hb l.miss m.miss
  rw [← cnt]
  exact CoverSupply.charged cut l m rate la lb Z ok

theorem CoverSupply.light (cut : Cuts G a b A B)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (rate : r ≤ d) (la : Light G A B d r i) (lb : Light G B A d r j)
    (ha : CoverMatch G A U f) (hb : CoverMatch G B W g)
    (free : i - (A \ U).card ≤ (freeQuiet G A B U f).card)
    (rest : j ≤ (quiet G B A).card) :
    i * j ≤ holes G A B := by
  have a := Nat.mul_le_mul_left (A \ U).card rest
  have b := Nat.mul_le_mul_left (B \ W).card free
  have ai := Nat.sub_add_cancel l.floor
  have bj := Nat.sub_add_cancel m.floor
  apply le_trans _ (CoverSupply.bills cut l m rate la lb ha hb)
  apply le_trans _ (Nat.add_le_add_left (Nat.add_le_add a b) _)
  apply le_of_eq
  calc
    _ = (i - (A \ U).card + (A \ U).card) * j := by rw [ai]
    _ = (i - (A \ U).card) * (j - (B \ W).card + (B \ W).card) +
        (A \ U).card * j := by rw [bj,Nat.add_mul]
    _ = _ := by ring

end Erdos917.Budget
