import Erdos917.Collision
import Erdos917.HeavyRows

/-!
# Different omitted colors at opposite endpoints

Retain the one-center property everywhere. If neither endpoint
has a bipartite retained neighborhood, the two missing colors can
always be chosen distinct in the same deletion coloring.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {x y : V}

def Omits (F : SimpleGraph V) (x y : V) (f : V → Fin 5) (d : Fin 5) : Prop :=
  d ≠ f x ∧ ∀ p, F.Adj x p → p ≠ y → f p ≠ d

structure Coupled (G F : SimpleGraph V) : Prop where
  narrow : Narrow G F
  different : ∀ x y, F.Adj x y → ¬TwoOn G (F.neighborSet x) → ¬TwoOn G (F.neighborSet y) →
    ∀ f, ProperOff G x y f →
      ∃ i j, i ≠ j ∧ Omits F x y f i ∧ Omits F y x f j

variable [Fintype V] {k : ℕ} {B : Finset (V × V)}

structure CleanRows (G F : SimpleGraph V) (B : Finset (V × V)) (k : ℕ) : Prop where
  le : F ≤ G
  thin : ∀ x, Thin G k x → TwoOn G (F.neighborSet x)
  unmarked : ∀ x y, F.Adj x y → (x,y) ∉ B
  light : ∀ x y, F.Adj x y → x ∉ overmarked B k
  normal : ∀ x y, F.Adj x y →
    (x,y) ∉ exceptions G (fun u v => G.Adj u v ∧ (u,v) ∉ B) k
  separate : ∀ x y, F.Adj x y → ¬Collision G k x y

theorem CleanRows.omit (r : CleanRows G F B k) (crit : EdgeCritical G 5)
    (edge : F.Adj x y) (high : ¬TwoOn G (F.neighborSet x))
    {f : V → Fin 5} (h : ProperOff G x y f) :
    ∃ i, Omits F x y f i ∧ heavy G x f k = univ \ ({i,f x} : Finset (Fin 5)) ∧
      2 < (heavy G x f k).card := by
  have many : 2 < (heavy G x f k).card := lt_of_not_ge fun small =>
    high (r.thin x ⟨y,f,r.le edge,h,small⟩)
  have miss : ¬Full (fun u v => G.Adj u v ∧ (u,v) ∉ B) x y f := fun full =>
    r.normal x y edge (mem_filter.mpr ⟨mem_univ _,r.le edge,f,h,many,full⟩)
  unfold Full at miss
  push Not at miss
  obtain ⟨i,ne,avoid⟩ := miss
  refine ⟨i,⟨ne,?_⟩,heavy_exact B (r.light x y edge) (h.conflict crit.obstructed)
    many ne avoid,many⟩
  intro p ep
  exact avoid p ⟨r.le ep,r.unmarked _ _ ep⟩

theorem CleanRows.coupled (r : CleanRows G F B k) (crit : EdgeCritical G 5) :
    Coupled G F := by
  constructor
  · intro x
    by_cases low : TwoOn G (F.neighborSet x)
    · exact Or.inl low
    right
    intro y edge f h full
    obtain ⟨i,⟨ne,no⟩,_⟩ := r.omit crit edge low h
    obtain ⟨p,xp,py,eq⟩ := full i ne
    exact no p xp py eq
  intro x y edge hx hy f h
  obtain ⟨i,xi,ex,big⟩ := r.omit crit edge hx h
  obtain ⟨j,yj,ey,_⟩ := r.omit crit edge.symm hy h.flip
  refine ⟨i,j,?_,xi,yj⟩
  rintro rfl
  have eq : heavy G x f k = heavy G y f k := by
    rw [ex,ey,h.conflict crit.obstructed]
  exact r.separate x y edge ⟨r.le edge,f,h,by rwa [← eq,inter_self]⟩

end Erdos917
