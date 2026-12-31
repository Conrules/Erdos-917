import Erdos917.RayBarred

/-!
# Colors forced in all other deletions and their repeated contacts
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)}

/-- Except at its own deletion a retained neighbor always has color i. -/
def FixedAt (G F : SimpleGraph V) (v : Fin 4 → V) (k i : Fin 4) (y : V) : Prop :=
  F.Adj (v k) y ∧ ∀ x, F.Adj (v k) x → x ∉ Set.range v → y ≠ x →
    ∀ f, Paint G v k x f → f y = i.castSucc

theorem Star.force_list (s : Star G F v k) (t : Permitted G F v k T)
    (ey : F.Adj (v k) y) (only : ∀ j ∈ T y, j = i) : FixedAt G F v k i y := by
  refine ⟨ey,?_⟩
  intro x e o n f h
  obtain ⟨j,ne,eq⟩ := s.palette e o h ey n
  rw [← only _ (t x e o f h y j ne eq)]
  exact eq

theorem available_permitted (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) :
    Permitted G F v k (available G v k) := by
  intro x _ o _ h _ _ n e
  exact h.free o n e

theorem Star.force_spoke (s : Star G F v k) (ey : F.Adj (v k) y)
    (sees : ∀ j, j ≠ i → G.Adj (v j) y) : FixedAt G F v k i y := by
  refine s.force_list (available_permitted _ _ _ _) ey ?_
  intro j m
  by_contra n
  exact mem_labels.mp (mem_erase.mp m).2 (sees j n)

theorem Pocket.always (b : Pocket G F v k i Y) (s : Star G F v k) (m : y ∈ Y) :
    FixedAt G F v k i y := s.force_spoke (b.test _ m).1 (b.sees _ m)

def Twice (G : SimpleGraph V) (E : V → Prop) (p : V) : Prop :=
  ∃ y z, y ≠ z ∧ E y ∧ E z ∧ G.Adj p y ∧ G.Adj p z

theorem Twice.avoid {E : V → Prop} (h : Twice G E p) (x : V) :
    ∃ y, E y ∧ G.Adj p y ∧ y ≠ x := by
  obtain ⟨y,z,n,m,r,e,t⟩ := h
  by_cases eq : y = x
  · exact ⟨z,r,t,eq ▸ n.symm⟩
  exact ⟨y,m,e,eq⟩

noncomputable def echoes (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) (p : V) :=
  (available G v k p).filter fun i => Twice G (FixedAt G F v k i) p

theorem echoes_barred (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) :
    Barred G F v k (echoes G F v k) := by
  refine ⟨fun _ => filter_subset _ _,?_⟩
  intro x e o g h p i m eq
  obtain ⟨y,r,py,n⟩ := (mem_filter.mp m).2.avoid x
  exact h.proper.validAt ⟨r.1.ne',n⟩ py.symm ((r.2 _ e o n g h).trans eq.symm)

/-- This supplies an additional set of forced colors after one round
of removing repeated contacts. The definition of FixedAt has no depth limit. -/
theorem Star.force_remaining (s : Star G F v k) (ey : F.Adj (v k) y)
    (only : ∀ j ∈ available G v k y \ echoes G F v k y, j = i) :
    FixedAt G F v k i y :=
  s.force_list (echoes_barred G F v k).lists ey only

end Erdos917.Ray
