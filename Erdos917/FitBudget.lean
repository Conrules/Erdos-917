import Erdos917.FitCount
import Erdos917.FitResidual
import Erdos917.LinkWindow

/-!
# A hybrid bound using linear representations and private selections
-/

namespace Erdos917.TraceFit
open Finset SimpleGraph Submodule Module
open scoped Classical

open Avoiding EdgeRows Rooted

variable {V : Type*} {G : SimpleGraph V} {X Y S T : Finset V}
  {P Q : V → V → Prop} {t m k r s : ℕ} {δ : ℝ}


/-- Each link chooses a family of incidences paid for by rank.
The other incidences only pay for private selections. -/
def Budget (G : SimpleGraph V) (X : Finset V) (t m k : ℕ) : Prop :=
  ∃ S P, Trimmed X S t ∧ Fits G S P t ∧ Residual G S P m ∧ TraceBound G S k

theorem from_window (h : Window G X t m k) : Budget G X t m k := by
  obtain ⟨D,B,trim,small,h⟩ := h
  exact ⟨D,fun p _ => p ∈ B,trim,of_list B D G small,h.off,h.all⟩

theorem from_fit (h : Fits G X (fun _ _ => True) t) : Budget G X t 0 X.card := by
  refine ⟨X,fun _ _ => True,⟨Subset.refl _,by simp⟩,h,?_,fun _ inc _ => card_le_card inc⟩
  intro S _ priv
  have empty : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨p,bad,_⟩ := priv x hx
    exact bad trivial
  simp [empty]

def Cheap (G : SimpleGraph V) (X Y : Finset V) (t : ℕ) (w : ℝ) : Prop :=
  ∃ m k r s, Budget G X t m k ∧ Budget G Y t r s ∧
    (m:ℝ)*(1+s) ≤ w ∧ (r:ℝ)*(1+k) ≤ w

theorem Cheap.flip (h : Cheap G X Y t δ) : Cheap G Y X t δ := by
  obtain ⟨m,k,r,s,l,u,fit,ok⟩ := h
  exact ⟨r,s,m,k,u,l,ok,fit⟩

theorem cheap_of_pair (h : LightPair G X Y t δ) : Cheap G X Y t δ := by
  obtain ⟨m,k,r,s,l,u,fit,ok⟩ := h
  exact ⟨m,k,r,s,from_window l,from_window u,fit,ok⟩

theorem cheap_of_fits (l : Fits G X (fun _ _ => True) t)
    (r : Fits G Y (fun _ _ => True) t) (pos : 0 ≤ δ) : Cheap G X Y t δ :=
  ⟨_,_,_,_,from_fit l,from_fit r,by simpa using pos,by simpa using pos⟩

end Erdos917.TraceFit
