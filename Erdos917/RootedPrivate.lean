import Erdos917.RootedSquare
import Erdos917.RootedPins

/-!
# The two local private-set bounds

Both bounds concern traces of neighborhoods in the original graph.
The first uses subsets of a single common neighborhood. The second
uses subsets of a possibly smaller common neighborhood, with a
separate numerical bound.
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {H T U : Finset V}
    {v a x y z : V} {m k : ℕ}

noncomputable def within (G : SimpleGraph V) (H : Finset V) (y : V) :=
  H.filter (G.Adj y)

@[simp] theorem mem_within : x ∈ within G H y ↔ x ∈ H ∧ G.Adj y x := mem_filter

def TraceBound (G : SimpleGraph V) (H : Finset V) (m : ℕ) : Prop :=
  ∀ T ⊆ H, Private (traces G id id) T → T.card ≤ m

theorem trace_of_matching (crit : EdgeCritical G 5) (h : MatchingBound G m) (H : Finset V) :
    TraceBound G H (30*m) := by
  intro T _ priv
  exact h.privateBound crit.colorable id id T priv

theorem TraceBound.mono (h : TraceBound G H m) (s : U ⊆ H) : TraceBound G U m :=
  fun T sub => h T (sub.trans s)

theorem sole_bound (h : TraceBound G (within G U a) k) (v x z : V) :
    (U.filter (Sole G v a x z)).card ≤ k := by
  apply h
  · intro y hy
    obtain ⟨hu,t,_⟩ := mem_filter.mp hy
    exact mem_within.mpr ⟨hu,t.2.1.symm⟩
  intro y hy
  obtain ⟨_,_,p,yp,only⟩ := mem_filter.mp hy
  exact ⟨p,yp,fun u hu => only u (mem_filter.mp hu).2.1⟩

variable [Fintype V]

theorem separated_private (crit : EdgeCritical G 5) (sub : H ⊆ outNbr G v)
    (vy : G.Adj v y) (ha : a ∈ within G H y)
    (inc : T ⊆ (within G H y).erase a) (ind : Separated (Compare G v a y) T) :
    Private (traces G id id) T := by
  have inside : within G H y ⊆ link G v y := by
    intro w hw
    obtain ⟨h,hit⟩ := mem_within.mp hw
    exact mem_link.mpr ⟨(mem_outNbr G).mp (sub h),hit⟩
  have s : T ⊆ (link G v y).erase a := inc.trans (erase_subset_erase _ inside)
  intro x hx
  obtain ⟨p,xp,other⟩ := common_blocker crit vy (inside ha) (s hx)
  exact ⟨p,xp,fun z hz zp => (ind x hx z hz (other z (s hz) zp)).symm⟩

theorem local_square (crit : EdgeCritical G 5) (sub : H ⊆ outNbr G v)
    (vy : G.Adj v y) (ha : a ∈ within G H y) (h : TraceBound G (within G H y) m) :
    (((within G H y).card : ℝ)-1)^2 ≤
      m * volume (Compare G v a y) ((within G H y).erase a) := by
  have size : (((within G H y).erase a).card : ℝ) = ((within G H y).card : ℝ)-1 := by
    rw [card_erase_of_mem ha,Nat.cast_sub (card_pos.mpr ⟨_,ha⟩),Nat.cast_one]
  rw [← size]
  exact square_bound (R := Compare G v a y) (fun _ => Or.inl rfl) (fun e => compare_symm e) m _
    (fun T inc ind => h T (inc.trans (erase_subset _ _))
      (separated_private crit sub vy ha inc ind))

end Erdos917.Rooted
