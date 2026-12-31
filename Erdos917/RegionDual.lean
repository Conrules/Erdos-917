import Erdos917.RegionMaximal
import Erdos917.RegionChoice

/-!
# An edge with many common neighbors cannot have a compatible triangle on the other side
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

/-- A triangle on an edge inside T, with its third point in A, gives
one diamond as soon as a compatible common neighbor in T is chosen. -/
theorem Cut.no_diamond (h : Cut G U A T L r b d)
    (xm : x ∈ A) (vm : v ∈ T) (ym : y ∈ T) (zm : z ∈ T)
    (ok : Compatible L {v,x,y,z}) (xy : G.Adj x y) (xz : G.Adj x z)
    (vy : G.Adj v y) (vz : G.Adj v z) (yz : G.Adj y z) : False := by
  have size : ({v,x,y,z} : Finset V).card ≤ 4 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    simp
  have sub : ({v,x,y,z} : Finset V) ⊆ U := by
    exact insert_subset (h.rest vm) (insert_subset (h.row xm) (insert_subset (h.rest ym)
      (singleton_subset_iff.mpr (h.rest zm))))
  have room : ({v,x,y,z} : Finset V).card*b < (nbr G A v).card := by
    have := Nat.mul_le_mul_right b size
    have := h.zone.small
    have := h.dense vm
    omega
  obtain ⟨u,um,ok'⟩ := h.zone.more sub ok ((nbr_sub _ _ _).trans h.row) room
  obtain ⟨ua,uv⟩ := mem_nbr.mp um
  have core := insert_subset (h.row ua) sub
  have cap : ({u,v,x,y,z} : Finset V).card ≤ 5 := (card_insert_le _ _).trans (by omega)
  have many := h.shared (h.row xm) (h.row ua) (h.best.sparse x xm) (h.best.sparse u ua)
  obtain ⟨a,am,w,wm,aw,clean⟩ := h.zone.extra_edge h.best core ok' cap
    ((meet_sub _ _ _ _).trans h.rest) many
  have all := insert_subset (h.rest (mem_meet.mp wm).1)
    (insert_subset (h.rest (mem_meet.mp am).1) core)
  have seven : ({w,a,u,v,x,y,z} : Finset V).card ≤ 7 := by
    have := card_insert_le w ({a,u,v,x,y,z} : Finset V)
    have := card_insert_le a ({u,v,x,y,z} : Finset V)
    omega
  obtain ⟨_,ax,au⟩ := mem_meet.mp am
  obtain ⟨_,wx,wu⟩ := mem_meet.mp wm
  refine h.zone.no_spindle all clean seven (x := x) (a := a) (a' := w)
    (e := y) (e' := z) ?_ ?_ uv
  · exact ⟨by simp,by simp,by simp,by simp,ax.symm,wx.symm,au.symm,wu.symm,aw⟩
  · exact ⟨by simp,by simp,by simp,by simp,xy,xz,vy,vz,yz⟩

theorem Cut.no_dual (h : Cut G U A T L r b d)
    (xm : x ∈ A) (ym : y ∈ T) (zm : z ∈ T)
    (ok : Compatible L {x,y,z}) (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) : (meet G T y z).card ≤ 3*b := by
  by_contra! high
  have size : ({x,y,z} : Finset V).card ≤ 3 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    simp
  have sub : ({x,y,z} : Finset V) ⊆ U := insert_subset (h.row xm)
    (insert_subset (h.rest ym) (singleton_subset_iff.mpr (h.rest zm)))
  obtain ⟨v,vm,ok'⟩ := h.zone.more sub ok ((meet_sub G T y z).trans h.rest)
    ((Nat.mul_le_mul_right b size).trans_lt high)
  obtain ⟨vt,vy,vz⟩ := mem_meet.mp vm
  exact h.no_diamond xm vt ym zm ok' xy xz vy vz yz

theorem Zone.two (h : Zone G U L r b d) (xm : x ∈ U) (ym : y ∈ U)
    (pair : L x y) : Compatible L {x,y} := by
  have one : Compatible L {y} := by
    intro z m v n
    rw [mem_singleton.mp m,mem_singleton.mp n]
    exact h.refl y ym
  exact h.add one xm (fun z m => by rw [mem_singleton.mp m]; exact h.symm _ _ pair)

theorem Cut.either (h : Cut G U A T L r b d) (ym : y ∈ T) (zm : z ∈ T)
    (pair : L y z) (yz : G.Adj y z) (high : 3*b < (meet G T y z).card) :
    (meet G A y z).card ≤ 2*b := by
  by_contra! large
  have size : ({y,z} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have sub : ({y,z} : Finset V) ⊆ U := insert_subset (h.rest ym)
    (singleton_subset_iff.mpr (h.rest zm))
  have ok := h.zone.two (h.rest ym) (h.rest zm) pair
  obtain ⟨x,xm,yes⟩ := h.zone.more sub ok ((meet_sub G A y z).trans h.row)
    ((Nat.mul_le_mul_right b size).trans_lt large)
  obtain ⟨xa,xy,xz⟩ := mem_meet.mp xm
  exact high.not_ge (h.no_dual xa ym zm yes xy xz yz)

end Erdos917.Region
