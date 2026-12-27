import Erdos917.RootedPairBound

/-!
# The least private set bound after arbitrary deletions from a link
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {S R : Finset V} {t m : ℕ}

def Trimmed (S R : Finset V) (t : ℕ) : Prop := R ⊆ S ∧ (S \ R).card ≤ t

theorem trim_exists (G : SimpleGraph V) (S : Finset V) (t : ℕ) :
    ∃ k, ∃ R : Finset V, Trimmed S R t ∧ width G R = k :=
  ⟨width G S,S,⟨Subset.refl S,by simp⟩,rfl⟩

noncomputable def trimmed (G : SimpleGraph V) (S : Finset V) (t : ℕ) : Finset V :=
  Classical.choose (Nat.find_spec (trim_exists G S t))

theorem trim_spec (G : SimpleGraph V) (S : Finset V) (t : ℕ) :
    Trimmed S (trimmed G S t) t :=
  (Classical.choose_spec (Nat.find_spec (trim_exists G S t))).1

theorem trim_min (G : SimpleGraph V) (h : Trimmed S R t) :
    width G (trimmed G S t) ≤ width G R := by
  have eq : width G (trimmed G S t) = Nat.find (trim_exists G S t) :=
    (Classical.choose_spec (Nat.find_spec (trim_exists G S t))).2
  rw [eq]
  exact Nat.find_min' (trim_exists G S t) ⟨R,h,rfl⟩

theorem scale_mono (G : SimpleGraph V) (h : R ⊆ S) :
    scale G R ≤ scale G S :=
  add_le_add_left (Nat.cast_le.mpr (width_mono G h)) _

theorem trim_scale (G : SimpleGraph V) (h : Trimmed S R t) :
    scale G (trimmed G S t) ≤ scale G R :=
  add_le_add_left (Nat.cast_le.mpr (trim_min G h)) _

def Fragile (G : SimpleGraph V) (S : Finset V) (t m : ℕ) : Prop :=
  ∃ R : Finset V, Trimmed S R t ∧ ∀ i, Anchored G R i → i ≤ m

theorem fragile_scale [Fintype V] {F : SimpleGraph V} {v a : V}
    (crit : EdgeCritical G 5) (le : F ≤ G) (va : F.Adj v a)
    (h : Fragile G (link F v a) t m) :
    scale G (trimmed G (link F v a) t) ≤ 12*(m:ℝ)+3 := by
  obtain ⟨R,ok,bound⟩ := h
  obtain ⟨T,sub,p,eq⟩ := width_attained G R
  have seen (z : V) (hz : z ∈ R) : G.Adj v z ∧ G.Adj a z := by
    obtain ⟨v',a'⟩ := mem_link.mp (ok.1 hz)
    exact ⟨le v',le a'⟩
  obtain ⟨k,hk,b⟩ := from_private crit (le va) seen sub p
  have lim := bound _ hk
  have cast : (width G R : ℝ) ≤ 12*(m:ℝ)+1 := by
    exact_mod_cast (show width G R ≤ 12*m+1 by omega)
  apply (trim_scale G ok).trans
  unfold scale
  linarith only [cast]

end Erdos917.Rooted
