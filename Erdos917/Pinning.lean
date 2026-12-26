import Erdos917.Bridge
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Four neighbors which single out a point

Consider a proper five-coloring off the pair `x,y`. Choose neighbors
of `x` in three different colors other than the color of `y`. A
neighbor in the last color is private to `x` in the common neighborhood
of those three vertices and `y`. The color classes used for sampling
are taken in the original graph.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {D : V → V → Prop}
  {x y : V} {f : V → Fin 5} {k : ℕ}

/-- Common neighborhood of the target's other endpoint and a triple. -/
def commonFour (G : SimpleGraph V) (y : V) (t : V × V × V) (u : V) : Prop :=
  G.Adj u y ∧ G.Adj u t.1 ∧ G.Adj u t.2.1 ∧ G.Adj u t.2.2

/-- A surviving incidence singles out `x` in the original common
neighborhood. -/
def pin (G : SimpleGraph V) (D : V → V → Prop) (x y : V) (t : V × V × V) : Prop :=
  commonFour G y t x ∧ ∃ p, D x p ∧ ∀ z, commonFour G y t z → G.Adj z p → z = x

/-- All four non-conflict colors occur at surviving neighbors. -/
def Full (D : V → V → Prop) (x y : V) (f : V → Fin 5) : Prop :=
  ∀ d, d ≠ f x → ∃ p, D x p ∧ p ≠ y ∧ f p = d

private theorem private_fifth (h : ProperOff G x y f) (same : f x = f y)
    (t : V × V × V) (p : V)
    (all : ∀ a, a ∈ ({f x, f t.1, f t.2.1, f t.2.2, f p} : Finset (Fin 5))) :
    ∀ z, commonFour G y t z → G.Adj z p → z = x := by
  intro z hz adj
  by_contra ne
  have ok {t : V} (a : G.Adj z t) := h.validAt ⟨ne,hz.1.ne⟩ a
  have h0 := ok hz.1
  rw [← same] at h0
  have h1 := ok hz.2.1
  have h2 := ok hz.2.2.1
  have h3 := ok hz.2.2.2
  have h4 := ok adj
  have hz' := all (f z)
  simp [h0,h1,h2,h3,h4] at hz'

variable [Fintype V]

noncomputable def shade (G : SimpleGraph V) (x : V) (f : V → Fin 5) (a : Fin 5) :
    Finset V := univ.filter fun z => G.Adj x z ∧ f z = a

/-- Colors other than the endpoint color seen at least `k` times. -/
noncomputable def heavy (G : SimpleGraph V) (x : V) (f : V → Fin 5) (k : ℕ) :
    Finset (Fin 5) := univ.filter fun a => a ≠ f x ∧ k ≤ (shade G x f a).card

/-- An oriented edge is exceptional when one deletion coloring exhibits
three frequent colors and all four surviving colors. -/
def Exceptional (G : SimpleGraph V) (D : V → V → Prop) (k : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ f : V → Fin 5, ProperOff G x y f ∧
    2 < (heavy G x f k).card ∧ Full D x y f

theorem Exceptional.pins (crit : EdgeCritical G 5) (e : Exceptional G D k x y) :
    k ^ 3 ≤ (univ.filter (pin G D x y)).card := by
  obtain ⟨edge,g,h,large,full⟩ := e
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp large
  obtain ⟨ax,ka⟩ := (mem_filter.mp ha).2
  obtain ⟨bx,kb⟩ := (mem_filter.mp hb).2
  obtain ⟨cx,kc⟩ := (mem_filter.mp hc).2
  let used : Finset (Fin 5) := {g x,a,b,c}
  have size : used.card = 4 := by
    simp [used,card_insert_of_notMem,ax.symm,bx.symm,cx.symm,ab,ac,bc]
  obtain ⟨d,_,miss⟩ := exists_mem_notMem_of_card_lt_card (s := used) (t := univ)
    (by rw [size,card_univ,Fintype.card_fin]; decide)
  have dx : d ≠ g x := fun he => miss (mem_insert.mpr (.inl he))
  obtain ⟨p,dp,_,gp⟩ := full d dx
  have total : insert d used = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_insert_of_notMem miss,size,card_univ,Fintype.card_fin])
  let B := shade G x g a ×ˢ (shade G x g b ×ˢ shade G x g c)
  have le : k ^ 3 ≤ B.card := by
    unfold B
    rw [card_product,card_product,show k ^ 3 = k * (k*k) by ring]
    exact Nat.mul_le_mul ka (Nat.mul_le_mul kb kc)
  apply le.trans
  apply card_le_card
  rintro ⟨u,v,w⟩ hvw
  obtain ⟨hu,rest⟩ := mem_product.mp hvw
  obtain ⟨hv,hw⟩ := mem_product.mp rest
  obtain ⟨xu,gu⟩ := (mem_filter.mp hu).2
  obtain ⟨xv,gv⟩ := (mem_filter.mp hv).2
  obtain ⟨xw,gw⟩ := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _,⟨edge,xu,xv,xw⟩,p,dp,?_⟩
  apply private_fifth h (h.conflict crit.obstructed)
  intro z
  have hz : z ∈ insert d used := total.symm ▸ mem_univ z
  simp only [used,mem_insert,mem_singleton] at hz
  simp only [gu,gv,gw,gp,mem_insert,mem_singleton]
  tauto

end Erdos917
