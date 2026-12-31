import Erdos917.ProfilePartition
import Erdos917.CrossingAbundance
import Erdos917.RouteSampling

/-!
# Counting all edges in an available rectangle of a graph
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open SimpleGraph Profile Crossing Rooted EdgeRows

variable {V : Type*} {G F : SimpleGraph V} {X Y S T : Finset V}
  {x y : V} {k t m : ℕ} {δ ε : ℝ}

theorem edge_sum (G : SimpleGraph V) (X Y : Finset V) :
    (∑ y : Y, ((adjCols G X Y y).card:ℝ)) = Avoiding.count X Y G.Adj := by
  rw [Avoiding.count_flip]
  unfold Avoiding.count
  have val (y : V) : (∑ x ∈ X, if G.Adj x y then (1:ℝ) else 0) =
      ((near G X y).card:ℝ) := by
    rw [sum_boole,count_near]
  simp_rw [val]
  exact sum_attach Y (fun v => ((near G X v).card:ℝ))

variable [Fintype V]

noncomputable def actors (G : SimpleGraph V) (X : Finset V) :=
  univ.filter fun p => ∃ x ∈ X, G.Adj p x

theorem available_cuts (h : Available G X Y) (y : Y) (x : X)
    (xy : x ∈ adjCols G X Y y) :
    ∃ (i : actors G X) (j : actors G Y), ∃ L R,
      Cut (adjCols G X Y) (adjCols G X (actors G X) i) (adjCols G Y (actors G Y) j)
        y x L R := by
  obtain ⟨p,q,⟨_,px,_,qy,_⟩,L,R,l,r,ok⟩ :=
    h x.val x.property y.val y.property (near_iff.mp xy)
  let i : actors G X := ⟨p,mem_filter.mpr ⟨mem_univ _,x.val,x.property,px⟩⟩
  let j : actors G Y := ⟨q,mem_filter.mpr ⟨mem_univ _,y.val,y.property,qy⟩⟩
  refine ⟨i,j,fun v => L v.val,fun w => R w.val,
    near_iff.mpr px.symm,near_iff.mpr qy.symm,xy,l,r,?_⟩
  intro v hv w hw vw ne
  exact ok (u := v.val) (v := w.val)
    ⟨v.property,(near_iff.mp hv).symm,w.property,(near_iff.mp hw).symm,near_iff.mp vw⟩
    (ne.imp (fun h e => h (Subtype.ext e)) (fun h e => h (Subtype.ext e)))

/-- The laws need only be specified for actual nonempty traces on X. -/
def Affordable (G : SimpleGraph V) (X Y : Finset V) (k : ℕ) (d : ℝ) : Prop :=
  ∃ (a : actors G X → X → ℝ) (t m : ℕ), 1 ≤ t ∧
    (∀ i, Law (adjCols G X (actors G X) i) (a i)) ∧
    PrivateBound (fun j => (adjCols G Y (actors G Y) j : Set Y)) m ∧
    (m:ℝ) ≤ d*Fintype.card V ∧
    (∑ i, sampleCharge (adjCols G X Y) (adjCols G Y (actors G Y)) (a i) k t) ≤
      d*(Fintype.card V:ℝ)^2


end Erdos917.ColumnElim
