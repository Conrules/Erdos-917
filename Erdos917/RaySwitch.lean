import Erdos917.RayMoves
import Erdos917.RayTransfer

/-!
# A distinct color change for each deleted spoke
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)}

variable [Fintype V]

/-- At a test vertex any change to a main color is recorded.
Elsewhere only blockers of the reference color of the target are recorded. -/
noncomputable def changes (G : SimpleGraph V) (k : Fin 4) (f : V → Fin 5)
    (X : Finset V) (σ : V → V → Fin 5) (x : V) : Finset (V × Fin 4) :=
  (X ∪ (outNbr G x)) ×ˢ (univ.erase k) |>.filter fun t =>
    σ x t.1 = t.2.castSucc ∧ f t.1 ≠ t.2.castSucc ∧
    (t.1 ∈ X ∨ f x = t.2.castSucc)

theorem mem_changes :
    (p,i) ∈ changes G k f X σ x ↔
    i ≠ k ∧ σ x p = i.castSucc ∧ f p ≠ i.castSucc ∧
      (p ∈ X ∨ G.Adj x p ∧ f x = i.castSucc) := by
  simp only [changes,mem_filter,mem_product,mem_union,mem_outNbr,mem_erase,mem_univ]
  tauto

theorem Star.response (s : Star G F v k) (h : Paint G v k u f)
    (use : Usable F v k X) (ux : u ∉ X) (main : ∀ z ∈ X, Main f k z)
    (rows : ∀ x ∈ X, Paint G v k x (σ x)) :
    Response X (changes G k f X σ) Prod.fst := by
  constructor
  intro x hx
  obtain ⟨i,ne,fi⟩ := main x hx
  obtain ⟨p,xp,pi⟩ := (rows x hx).proper.flip.blocker s.crit.obstructed i.castSucc
  have fp : f p ≠ i.castSucc := fun e =>
    h.proper.validAt ⟨(use _ hx).1.ne',fun eq => ux (eq ▸ hx)⟩ xp (fi.trans e.symm)
  refine ⟨(p,i),mem_changes.mpr ⟨ne,pi,fp,Or.inr ⟨xp,fi⟩⟩,?_⟩
  intro y hy yx qm
  have eq := (mem_changes.mp qm).2.1
  obtain ⟨ey,oy⟩ := use _ hy
  obtain ⟨j,nj,r⟩ := s.palette ey oy (rows y hy) (use _ hx).1 (Ne.symm yx)
  have diff : f x ≠ j.castSucc := fun e =>
    (rows y hy).proper.validAt ⟨(use _ hx).1.ne',Ne.symm yx⟩ xp
      (r.trans (e.symm.trans (fi.trans eq.symm)))
  exact ⟨(x,j),mem_changes.mpr ⟨nj,r,diff,Or.inl hx⟩,rfl⟩

theorem Star.select_changes (s : Star G F v k) (h : Paint G v k u f)
    (use : Usable F v k X) (ux : u ∉ X) (main : ∀ z ∈ X, Main f k z)
    (rows : ∀ x ∈ X, Paint G v k x (σ x)) :
    ∃ g : V → V × Fin 4, Set.InjOn g (↑X : Set V) ∧
      ∀ x ∈ X, g x ∈ changes G k f X σ x :=
  (s.response h use ux main rows).select fun x => (x,k)

end Erdos917.Ray
