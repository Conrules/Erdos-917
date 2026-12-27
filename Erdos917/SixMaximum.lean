import Erdos917.JoinCritical
import Erdos917.ConstructionCount

/-!
# Lower bounds at both parities for the six-critical extremal number

We count the edges of two almost equal odd cycles joined completely.
For odd orders we start five vertices earlier and attach a five-clique.
The strict vertex condition holds throughout, including for odd orders.
-/

namespace Erdos917
open SimpleGraph

/-- The extremal number on exactly n vertices, with both criticality conditions. -/
noncomputable def sixMaximum (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧ G.edgeSet.ncard = m}

theorem le_sixMaximum {n : ℕ} {G : SimpleGraph (Fin n)} (h : StrictCritical G 6) :
    G.edgeSet.ncard ≤ sixMaximum n := by
  apply le_csSup _ (show G.edgeSet.ncard ∈ {m : ℕ | ∃ H : SimpleGraph (Fin n),
    StrictCritical H 6 ∧ H.edgeSet.ncard = m} from ⟨G,h,rfl⟩)
  refine ⟨Nat.card (Sym2 (Fin n)),?_⟩
  rintro m ⟨H,_,rfl⟩
  exact Set.ncard_le_card _

namespace Construction

theorem both_orders {n a b : ℕ} (ha : Odd (a+3)) (hb : Odd (b+3)) (sz : a+3+(b+3) = n) :
    (∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧
      G.edgeSet.ncard = (a+3)*(b+3) + n) ∧
    (∃ G : SimpleGraph (Fin (n+5)), StrictCritical G 6 ∧
      G.edgeSet.ncard = (a+3)*(b+3) + n + 14) := by
  let K := acrossJoin (cycleGraph (a+3)) (cycleGraph (b+3))
  have size : Fintype.card (Fin (a+3) ⊕ Fin (b+3)) = n := by simpa using sz
  have crit : EdgeCritical K 5 := join_critical (odd_cycle ha) (odd_cycle hb) cycle_live cycle_live
  have count : (arcs K).card = 2 * ((a+3)*(b+3) + n) := by
    unfold K
    rw [join_arcs,cycle_arcs,cycle_arcs,Fintype.card_fin,Fintype.card_fin,← sz]
    ring
  have xy : K.Adj (.inl 0) (.inr 0) := trivial
  refine ⟨realize size crit join_live count,?_⟩
  refine realize ?_ (attach_critical crit xy) (attach_live _ _ join_live) ?_
  · rw [Fintype.card_sum,size,Fintype.card_fin]
  rw [attach_count xy,count]
  ring

theorem balanced {n : ℕ} (large : 6 ≤ n) (par : n%2 = 0) :
    ∃ m : ℕ, n^2 + 4*n ≤ 4*m + 4 ∧
      (∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧ G.edgeSet.ncard = m) ∧
      (∃ G : SimpleGraph (Fin (n+5)), StrictCritical G 6 ∧ G.edgeSet.ncard = m+14) := by
  let a := 2*((n-6)/4)
  let b := n-6-a
  have ha : Odd (a+3) := ⟨(n-6)/4+1,by unfold a; omega⟩
  have hb : Odd (b+3) := ⟨b/2+1,by unfold b a; omega⟩
  have size : a+3+(b+3) = n := by unfold b a; omega
  refine ⟨_,?_,both_orders ha hb size⟩
  have close : a = b ∨ a+2 = b := by unfold b a; omega
  rw [← size]
  rcases close with h|h
  · rw [h]
    nlinarith
  rw [← h]
  nlinarith

end Construction

theorem even_lower {n : ℕ} (large : 6 ≤ n) (par : n%2 = 0) :
    n^2 + 4*n ≤ 4 * sixMaximum n + 4 := by
  obtain ⟨m,bound,⟨G,g,count⟩,_⟩ := Construction.balanced large par
  have h := le_sixMaximum g
  omega

theorem odd_lower {n : ℕ} (large : 11 ≤ n) (par : n%2 = 1) :
    n^2 + 57 ≤ 4 * sixMaximum n + 6*n := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5,by omega⟩
  obtain ⟨m,bound,_,⟨G,g,count⟩⟩ := Construction.balanced (n:=k) (by omega) (by omega)
  have h := le_sixMaximum g
  nlinarith

theorem maximum_lower {n : ℕ} (large : 11 ≤ n) :
    n^2 + 57 ≤ 4 * sixMaximum n + 6*n := by
  by_cases par : n%2 = 0
  · have h := even_lower (by omega : 6 ≤ n) par
    omega
  exact odd_lower large (by omega)

theorem maximum_attained {n : ℕ} (large : 11 ≤ n) :
    ∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧ G.edgeSet.ncard = sixMaximum n := by
  apply Nat.sSup_mem (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), StrictCritical G 6 ∧ G.edgeSet.ncard = m})
  · by_cases par : n%2 = 0
    · obtain ⟨m,_,e,_⟩ := Construction.balanced (by omega : 6 ≤ n) par
      exact ⟨m,e⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = k+5 := ⟨n-5,by omega⟩
    obtain ⟨m,_,_,e⟩ := Construction.balanced (n:=k) (by omega) (by omega)
    exact ⟨m+14,e⟩
  refine ⟨Nat.card (Sym2 (Fin n)),?_⟩
  rintro m ⟨H,_,rfl⟩
  exact Set.ncard_le_card _

end Erdos917