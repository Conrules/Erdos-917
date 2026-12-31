import Erdos917.BudgetCover

/-!
# Degree bounds for probes that recover missing positions
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}

theorem CoverSupply.point (cut : Cuts G a b A B)
    (l : CoverSupply G a A U S P d r i) (m : CoverSupply G b B W T Q d r j)
    (la : Light G A B d r i) (lb : Light G B A d r j)
    (x : (↑S : Set V)) (y : (↑T : Set V)) (edge : across G S T x y) :
    Test (across G S T) (views G S P) (views G T Q) x y := by
  have hx := l.side x.property
  have hy := m.side y.property
  obtain ⟨p,q,ap,bq,br⟩ := cut _ hx _ hy edge
  have xp := br.1.2.1.symm
  have yq := br.1.2.2.2.1.symm
  have lp := l.small ap x.property xp
  have lq := m.small bq y.property yq
  have g := guard_of_bridge br
  by_cases hp : Low G A p d r i
  · by_cases hq : Low G B q d r j
    · exact .inl (restrict_bridge l.side m.side (lp hp) (lq hq) br)
    · have only := g.swap.only lb hx hq
      refine .inr (.inl ⟨⟨p,lp hp⟩,xp,?_⟩)
      intro u hu ne e
      have uy : G.Adj u.val y.val := e
      exact only _ (l.side u.property) hu (fun k => ne (Subtype.ext k)) uy.symm
  · have only := g.only la hy hp
    have hq := only_low lb hx only
    refine .inr (.inr ⟨⟨q,lq hq⟩,yq,?_⟩)
    intro v hv ne e
    exact only _ (m.side v.property) hv (fun k => ne (Subtype.ext k)) e


theorem recover_degree (off : ∀ u ∈ U, G.Adj u p → ¬G.Adj u y) :
    degreeOn G A p ≤ lackIn G A y + (A \ U).card := by
  let M := A.filter fun t => ¬G.Adj y t
  have sub : (A.filter fun z => G.Adj z p) ⊆ M ∪ (A \ U) := by
    intro z hz
    obtain ⟨za,zp⟩ := mem_filter.mp hz
    by_cases zu : z ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨za,fun e => off z zu zp e.symm⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨za,zu⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem peak_test {e k t : ℕ} (rate : r ≤ d) (hk : k ≤ i) (small : d*t < r*i)
    (upper : e ≤ t+k) :
    d*e+2 ≤ 2*1*allowanceAt d r k i+d := by
  have med := Nat.mul_le_mul_left r hk
  have dec : d*k = r*k + (d-r)*k := by rw [← Nat.add_mul,Nat.add_sub_of_le rate]
  have est := Nat.mul_le_mul_left d upper
  rw [Nat.mul_add] at est
  have pos : 0 < d := by
    have h : 0 < r*i := Nat.lt_of_le_of_lt (Nat.zero_le _) small
    exact lt_of_lt_of_le (Nat.pos_of_mul_pos_right h) rate
  unfold allowanceAt
  omega

def tag (P S : Finset V) (f : V → V) (p : P) (x : (↑S : Set V)) : Prop :=
  x.val = f p.val

theorem CoverSupply.drop (l : CoverSupply G a A U S P d r i)
    (rate : r ≤ d) (la : Light G A B d r i) (sub : T ⊆ B)
    (x : (↑S : Set V)) (y : (↑T : Set V))
    (h : RecoverAt G G a U f x.val y.val) :
    CanDrop (across G S T) (views G S P) (tag P S f) x y := by
  obtain ⟨p,no,eq,xp,off⟩ := h
  have low : Low G A p d 1 (allowanceAt d r (A \ U).card i) :=
    peak_test rate l.floor (la _ (sub y.property)) (recover_degree off)
  have pp := l.cover p no ⟨_,x.property,xp⟩ (Or.inr low)
  refine ⟨⟨p,pp⟩,xp,?_,fun u hu => off _ (l.sub u.property) hu⟩
  intro u _
  change u.val = f p ↔ u = x
  rw [eq,Subtype.val_injective.eq_iff]

end Erdos917.Budget
