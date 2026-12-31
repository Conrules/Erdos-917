import Erdos917.BudgetWindowPoint

/-!
# Separate missing pairs and rank on the independent sets
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q C : Finset V} {d r i j : ℕ} {f g : V → V}

theorem CoverSupply.window_charged (cut : Cuts G a b A B)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (hd : 0 < d) (rate : r ≤ d) (half : d ≤ 2*r)
    (more : (A \ U).card < i) (most : (B \ W).card < j)
    (la : Window G A U W d r i) (lb : Window G B W U d r j)
    (Z : Finset (V × V))
    (ok : ∀ e ∈ Z, e.1 ∈ A ∧ e.2 ∈ B ∧ Charge G G a b U W f g e.1 e.2) :
    (i - (A \ U).card) * (j - (B \ W).card) + Z.card ≤ holes G A B := by
  let E (x : (S : Set V)) (y : (T : Set V)) := (x.val,y.val) ∈ Z
  have det := marked (E := E) (m := tag P S f) (n := tag Q T g)
    (CoverSupply.window_point cut l m hd rate half most la lb) (by
      intro x y hxy
      rcases (ok _ hxy).2.2.2 (l.sub x.property) (m.sub y.property) with left|right
      · exact Or.inl (l.window_drop hd rate half more la m.sub x y left)
      · obtain ⟨w,hy,hw,off⟩ := m.window_drop hd rate half most lb l.sub y x right
        exact Or.inr ⟨w,hy,hw,fun v hv e => off v hv (SimpleGraph.Adj.symm e)⟩)
  have coe (D : Finset V) : Fintype.card (↑D : Set V) = D.card := Fintype.card_coe D
  rw [coe S,coe T,Fintype.card_coe,Fintype.card_coe] at det
  have raw := outside_count G l.side m.side Z
    (fun e he => ⟨(ok e he).1,(ok e he).2.1,(ok e he).2.2.1⟩)
  refine (Nat.add_le_add_right (le_trans ?_ det) _).trans raw
  have ca := l.count
  have cb := m.count
  apply Nat.mul_le_mul <;> omega

end Erdos917.Budget
