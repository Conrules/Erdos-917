import Erdos917.OutsidePrivate

/-!
# The private relation forced by a bridge with one unrestricted witness
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y B : Finset V} {x y z p q : V}

def Cert (G : SimpleGraph V) (X Y : Finset V) (p q x y : V) : Prop :=
  Bridge (traceGraph G X Y p q) x y

theorem Cert.flip (b : Cert G X Y p q x y) : Cert G Y X q p y x := by
  obtain ⟨⟨hx,px,hy,qy,xy⟩,L,R,hl,hr,cut⟩ := b
  refine ⟨⟨hy,qy,hx,px,xy.symm⟩,fun v => ¬ R v,fun u => ¬ L u,hr,not_not.mpr hl,?_⟩
  rintro v u ⟨yv,qv,xu,pu,vu⟩ ne
  exact not_congr (cut (u:=u) (v:=v) ⟨xu,pu,yv,qv,vu.symm⟩ ne.symm).symm

def Left (G : SimpleGraph V) (X Y B : Finset V) (x y : V) : Prop :=
  ∃ p ∉ B, ∃ q, Cert G X Y p q x y

def SolePair (G : SimpleGraph V) (Y : Finset V) (x z y : V) : Prop :=
  y ∈ Y ∧ G.Adj x y ∧ G.Adj z y ∧
    ∃ q, G.Adj y q ∧ ∀ u ∈ Y, G.Adj x u → G.Adj z u → G.Adj u q → u = y

def Related (G : SimpleGraph V) (Y : Finset V) (y x z : V) : Prop :=
  x = z ∨ SolePair G Y x z y

theorem related_flip (b : Related G Y y x z) : Related G Y y z x := by
  rcases b with rfl | ⟨mem,s,t,q,yq,one⟩
  · exact Or.inl rfl
  exact .inr ⟨mem,t,s,q,yq,fun u hu zu xu => one u hu xu zu⟩

theorem no_rectangle (b : Cert G X Y p q x y)
    (hz : z ∈ X) (zy : G.Adj z y) (zp : G.Adj z p) : Related G Y y x z := by
  by_cases xz : x = z
  · exact .inl xz
  obtain ⟨hx,px,hy,qy,xy⟩ := b.1
  refine .inr ⟨hy,xy,zy,q,qy.symm,?_⟩
  intro u hu xu zu uq
  by_contra uy
  exact Bridge.noRectangle b (Ne.symm xz) uy ⟨hx,px,hu,uq.symm,xu⟩
    ⟨hz,zp.symm,hu,uq.symm,zu⟩ ⟨hz,zp.symm,hy,qy,zy⟩

noncomputable def targets (G : SimpleGraph V) (X Y B : Finset V) (y : V) :=
  X.filter fun x => Left G X Y B x y

theorem targets_square {m : ℕ} (lim : Limit G B X m) (Y : Finset V) (y : V) :
    ((targets G X Y B y).card : ℝ)^2 ≤
      m*volume (Related G Y y) (targets G X Y B y) := by
  apply square_bound (fun _ => .inl rfl) (fun b => related_flip b)
  intro T sub ind
  refine lim T (sub.trans (filter_subset _ _)) ?_
  intro x hx
  obtain ⟨_,p,out,q,b⟩ := mem_filter.mp (sub hx)
  refine ⟨p,out,b.1.2.1.symm,?_⟩
  intro z hz zp
  obtain ⟨mem,_,_,_,other⟩ := mem_filter.mp (sub hz)
  exact (ind x hx z hz (no_rectangle b mem other.1.2.2.2.2 zp)).symm

end Erdos917.Avoiding
