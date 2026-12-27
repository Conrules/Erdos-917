import Erdos917.EdgePinCount
import Erdos917.Matching

/-!
# Two private neighbors from a single deletion coloring

Fix an edge vy and a common neighbor a. For a different common
neighbor x, delete xy and block the color of a at x. Every other
common neighbor z meeting this blocker forces y to have a private
neighbor in the common neighborhood of v,a,x,z. No adjacency of
a and z is assumed.
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z v a : V}

def Together (G : SimpleGraph V) (v a x z y : V) : Prop :=
  G.Adj y v ∧ G.Adj y a ∧ G.Adj y x ∧ G.Adj y z

def Sole (G : SimpleGraph V) (v a x z y : V) : Prop :=
  Together G v a x z y ∧ ∃ q, G.Adj y q ∧
    ∀ u, Together G v a x z u → G.Adj u q → u = y

def Compare (G : SimpleGraph V) (v a y x z : V) : Prop :=
  x = z ∨ Sole G v a x z y

theorem compare_symm (h : Compare G v a y x z) : Compare G v a y z x := by
  rcases h with eq | ⟨⟨b,c,d,e⟩,q,hq,one⟩
  · exact Or.inl eq.symm
  exact Or.inr ⟨⟨b,c,e,d⟩,q,hq,fun u t => one u ⟨t.1,t.2.1,t.2.2.2,t.2.2.1⟩⟩

theorem sole_of_colors (crit : EdgeCritical G 5)
    (touch : Together G v a x z y) {f : V → Fin 5} (ok : ProperOff G x y f)
    (xv : f x ≠ f v) (xa : f x ≠ f a) (xz : f x ≠ f z)
    (va : f v ≠ f a) (vz : f v ≠ f z) (az : f a ≠ f z) :
    Sole G v a x z y := by
  let colors : Finset (Fin 5) := {f x,f v,f a,f z}
  have size : colors.card = 4 := by simp [colors,xv,xa,xz,va,vz,az]
  obtain ⟨d,_,miss⟩ := exists_mem_notMem_of_card_lt_card (s := colors) (t := univ)
    (by rw [size,card_univ,Fintype.card_fin]; decide)
  have no : d ≠ f x ∧ d ≠ f v ∧ d ≠ f a ∧ d ≠ f z := by
    simpa [colors] using miss
  obtain ⟨q,yq,col⟩ := ok.flip.blocker crit.obstructed d
  refine ⟨touch,q,yq,?_⟩
  intro u hu adj
  by_contra ne
  have off := fun {w : V} (e : G.Adj u w) => ok.validAt ⟨hu.2.2.1.ne,ne⟩ e
  have eq := four_colors xv xa xz va vz az (off hu.2.2.1) (off hu.1) (off hu.2.1)
    (off hu.2.2.2) no.1 no.2.1 no.2.2.1 no.2.2.2
  exact off adj (eq.trans col.symm)

variable [Fintype V]

theorem common_blocker (crit : EdgeCritical G 5) (vy : G.Adj v y)
    (ha : a ∈ link G v y) (hx : x ∈ (link G v y).erase a) :
    ∃ p, G.Adj x p ∧ ∀ z ∈ (link G v y).erase a, G.Adj z p → Compare G v a y x z := by
  obtain ⟨va,ya⟩ := mem_link.mp ha
  obtain ⟨xa,t⟩ := mem_erase.mp hx
  obtain ⟨vx,yx⟩ := mem_link.mp t
  obtain ⟨f,ok⟩ := colorable_delete_iff.mp (crit.erase yx.symm)
  obtain ⟨p,xp,fp⟩ := ok.blocker crit.obstructed (f a)
  refine ⟨p,xp,?_⟩
  intro z hz zp
  by_cases xz : x = z
  · exact Or.inl xz
  obtain ⟨vz,yz⟩ := mem_link.mp (mem_erase.mp hz).2
  have vf := fun {w : V} (e : G.Adj v w) => ok.validAt ⟨vx.ne,vy.ne⟩ e
  have zf := fun {w : V} (e : G.Adj z w) => ok.validAt ⟨Ne.symm xz,yz.ne.symm⟩ e
  have eq := ok.conflict crit.obstructed
  refine Or.inr (sole_of_colors crit ⟨vy.symm,ya,yx,yz⟩ ok (vf vx).symm ?_ ?_
    (vf va) (vf vz) ?_)
  · rw [eq]
    exact (ok.validAt ⟨Ne.symm xa,ya.ne.symm⟩ ya.symm).symm
  · rw [eq]
    exact (zf yz.symm).symm
  rw [← fp]
  exact (zf zp).symm

end Erdos917.Rooted
