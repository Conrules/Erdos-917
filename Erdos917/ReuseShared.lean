import Erdos917.DrawResidual

/-!
# A sample sharing a single witness at each retained row
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


/-- All columns admitting this left witness. The right witness is free to vary. -/
noncomputable def columns (G : SimpleGraph V) (X Y : Finset V) (x p : V) :=
  Y.filter fun y => ∃ q, Cert G X Y p q x y

/-- The first draw is distinguished. A tuple can have several common witnesses. -/
noncomputable def rows (G : SimpleGraph V) (X Y : Finset V)
    (P : V → V → Prop) (y : V) (f : I → V) :=
  X.filter fun x => ∃ p, ¬ P p x ∧ y ∈ columns G X Y x p ∧ ∀ i, f i ∈ columns G X Y x p

noncomputable def pool (G : SimpleGraph V) (Y : Finset V) (x z : V) :=
  Y.filter (SolePair G Y x z)

def Linked (G : SimpleGraph V) (Y : Finset V) (y : V) (f : I → V) (x z : V) : Prop :=
  x = z ∨ (y ∈ pool G Y x z ∧ ∀ i, f i ∈ pool G Y x z)

theorem reverse_pool {x z y : V} (h : y ∈ pool G Y x z) : y ∈ pool G Y z x := by
  obtain ⟨hy,hy',xy,zy,q,yq,one⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hy,hy',zy,xy,q,yq,fun u hu zu xu => one u hu xu zu⟩

theorem linked_symm {x z y : V} {f : I → V} (h : Linked G Y y f x z) :
    Linked G Y y f z x := by
  rcases h with eq | ⟨one,more⟩
  · exact .inl eq.symm
  exact .inr ⟨reverse_pool one,fun i => reverse_pool (more i)⟩

theorem force_pool {x z y p r : V} (ne : x ≠ z) (hz : z ∈ X) (zp : G.Adj z p)
    (one : y ∈ columns G X Y x p) (two : y ∈ columns G X Y z r) :
    y ∈ pool G Y x z := by
  obtain ⟨hy,q,h⟩ := mem_filter.mp one
  obtain ⟨_,_,b⟩ := mem_filter.mp two
  exact mem_filter.mpr ⟨hy,(no_rectangle h hz b.1.2.2.2.2 zp).resolve_left ne⟩

theorem shared_square (left : Residual G X P m) (Y : Finset V) (y : V) (f : I → V) :
    ((rows G X Y P y f).card : ℝ)^2 ≤
      m*volume (Linked G Y y f) (rows G X Y P y f) := by
  apply square_bound (fun _ => .inl rfl) (fun h => linked_symm h)
  intro T sub ind
  refine left T (sub.trans (filter_subset _ _)) ?_
  intro x hx
  obtain ⟨_,p,off,first,all⟩ := mem_filter.mp (sub hx)
  obtain ⟨_,_,c⟩ := mem_filter.mp first
  refine ⟨p,off,c.1.2.1.symm,?_⟩
  intro z hz zp
  obtain ⟨mem,r,_,one,more⟩ := mem_filter.mp (sub hz)
  apply Eq.symm
  apply ind x hx z hz
  by_cases eq : x = z
  · exact .inl eq
  exact .inr ⟨force_pool eq mem zp first one,fun i => force_pool eq mem zp (all i) (more i)⟩

end Erdos917.Reuse
