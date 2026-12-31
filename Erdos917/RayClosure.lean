import Erdos917.RayStar

/-!
# Counting the new blocked colors as vertices are forced
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

/-- Vertices on which another normalized deletion can be tested. -/
def Usable (F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (X : Finset V) : Prop :=
  ∀ z ∈ X, F.Adj (v k) z ∧ z ∉ Set.range v

/-- A noncentral anchor color counted at p when already blocked by D. -/
noncomputable def occupied (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (f : V → Fin 5) (D : Finset V) (p : V) :=
  (available G v k p).filter fun i => ∃ z ∈ D, G.Adj p z ∧ f z = i.castSucc

theorem occupied_mono (s : D ⊆ S) :
    occupied G v k f D p ⊆ occupied G v k f S p := by
  intro i m
  obtain ⟨a,z,zd,e,h⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨a,z,s zd,e,h⟩

/-- All normalized deletions at unused targets agree with f on D. -/
def Pinned (G : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (f : V → Fin 5) (X D : Finset V) : Prop :=
  ∀ y ∈ X \ D, ∀ g, Paint G v k y g → ∀ z ∈ D, g z = f z

theorem Paint.unused (h : Paint G v k x g) (out : x ∉ Set.range v) (ne : i ≠ k)
    (eq : g p = i.castSucc) (pin : ∀ z ∈ D, g z = f z) (sub : D ⊆ X)
    (use : Usable F v k X) (xd : x ∉ D) :
    i ∈ available G v k p \ occupied G v k f D p := by
  refine mem_sdiff.mpr ⟨h.free out ne eq,?_⟩
  intro bad
  obtain ⟨_,z,zd,pz,zi⟩ := mem_filter.mp bad
  have zx : z ≠ x := fun e => xd (e ▸ zd)
  have zk := (use z (sub zd)).1.ne'
  exact h.proper.validAt ⟨zk,zx⟩ pz.symm ((pin z zd).trans (zi.trans eq.symm))

theorem Pinned.extend (h : Pinned G v k f X D)
    (s : Star G F v k) (use : Usable F v k X) (sub : D ⊆ X) (xm : x ∈ X)
    (forced : ∀ i ∈ available G v k x \ occupied G v k f D x, f x = i.castSucc) :
    Pinned G v k f X (insert x D) := by
  intro y ym g paint z zm
  obtain ⟨my,ny⟩ := mem_sdiff.mp ym
  have yd : y ∉ D := fun m => ny (mem_insert_of_mem m)
  have old := h y (mem_sdiff.mpr ⟨my,yd⟩) g paint
  rcases mem_insert.mp zm with rfl|m
  · obtain ⟨e,out⟩ := use _ my
    have ne : z ≠ y := fun eq => ny (mem_insert.mpr (Or.inl eq.symm))
    obtain ⟨i,nk,gi⟩ := s.palette e out paint (use _ xm).1 ne
    exact gi.trans (forced _ (paint.unused out nk gi old sub use yd)).symm
  · exact old _ m

/-- For the deletion at x itself the endpoint must be blocked from
using f x. Its blocker gives a slot which was not occupied before. -/
theorem Pinned.new_slot (h : Pinned G v k f X D)
    (s : Star G F v k) (use : Usable F v k X) (sub : D ⊆ X)
    (xm : x ∈ X \ D) (ne : i ≠ k) (eq : f x = i.castSucc) :
    ∃ p, occupied G v k f D p ⊂ occupied G v k f (insert x D) p := by
  obtain ⟨xx,xd⟩ := mem_sdiff.mp xm
  obtain ⟨ed,out⟩ := use x xx
  obtain ⟨g,hg⟩ := s.paint ed out
  obtain ⟨p,xp,pg⟩ := hg.proper.flip.blocker s.crit.obstructed i.castSucc
  have fresh := hg.unused out ne pg (h _ xm g hg) sub use xd
  obtain ⟨m,n⟩ := mem_sdiff.mp fresh
  refine ⟨p,occupied_mono (subset_insert _ _),fun sub' => n (sub' (mem_filter.mpr ?_))⟩
  exact ⟨m,x,mem_insert_self _ _,xp.symm,eq⟩

end Erdos917.Ray
