import Erdos917.BudgetSpokePoint

/-!
# The cost of all vertices in a common triangle neighborhood
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {D Y : Finset V}

theorem CoverSupply.spoke_rank (l : CoverSupply G a A U S P d r i)
    (an : Anchors G a b c A D) (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (light : Light G A D d 1 (allowanceAt d r (A \ U).card i))
    (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y) :
    (i - (A \ U).card) * (D.card - 1) + (A \ U).card * D.card ≤ holes G A D := by
  let R := (A \ U) ×ˢ D
  let pick (z : V × V) := (billed G f z.1 z.2,z.2)
  let Z := R.image pick
  let E (x : (S : Set V)) (y : (D : Set V)) := (x.val,y.val) ∈ Z
  have eq : Z.card = (A \ U).card * D.card :=
    (card_image_iff.mpr (h.bill_inj D)).trans (card_product _ _)
  have det := marked (E := E) (m := tag P S f) (n := fun _ _ => False)
    (l.spoke_point an all crit light) (by
      intro x y mark
      obtain ⟨⟨p,v⟩,m,e⟩ := mem_image.mp mark
      have ev : v = y.val := congrArg Prod.snd e
      subst v
      exact .inl (l.spoke_drop h quiet x y (mem_product.mp m).1 (congrArg Prod.fst e)))
  have coe (R' : Finset V) : Fintype.card (↑R' : Set V) = R'.card := Fintype.card_coe R'
  rw [coe S,coe D,Fintype.card_coe,Fintype.card_coe,card_singleton] at det
  have info (z : V × V) (hz : z ∈ Z) : z.1 ∈ A ∧ z.2 ∈ D ∧ ¬G.Adj z.1 z.2 := by
    obtain ⟨⟨p,y⟩,mem,rfl⟩ := mem_image.mp hz
    obtain ⟨pk,yd⟩ := mem_product.mp mem
    exact ⟨(h.endpoint pk (billed_endpoint G f _ _)).1,yd,bill_missing h quiet pk yd⟩
  have raw := outside_count G l.side (Subset.refl D) Z info
  rw [← eq]
  refine (Nat.add_le_add_right (le_trans ?_ det) _).trans raw
  have ca := l.count
  exact Nat.mul_le_mul_right _ (by omega)

theorem spoke_arithmetic {k t n : ℕ} (floor : k ≤ i)
    (raw : (i-k)*(t-1)+k*t ≤ n) : i*t ≤ n+(i-k) := by
  have eq := Nat.sub_add_cancel floor
  rcases t with _|t
  · simp
  · rw [Nat.add_sub_cancel] at raw
    have ev : i*(t+1) = (i-k)*t+k*(t+1)+(i-k) := by
      calc
        _ = (i-k+k)*(t+1) := by rw [eq]
        _ = _ := by ring
    rw [ev]
    exact Nat.add_le_add_right raw _

theorem CoverSupply.spoke_cost (l : CoverSupply G a A U S P d r i)
    (an : Anchors G a b c A D) (all : ∀ y ∈ D, G.Adj b y) (crit : EdgeCritical G 5)
    (light : Light G A D d 1 (allowanceAt d r (A \ U).card i))
    (h : CoverMatch G A U f) (quiet : ∀ y ∈ D, ¬SeesEdge G A y) :
    i * D.card ≤ holes G A D + (i - (A \ U).card) :=
  spoke_arithmetic l.floor (l.spoke_rank an all crit light h quiet)

end Erdos917.Budget
