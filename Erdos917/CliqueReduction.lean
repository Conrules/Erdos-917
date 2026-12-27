import Erdos917.Concentrate

/-!
# A weighted edge inequality reduces to cliques

The support of the new weighting is contained in the original
set, the total mass stays fixed, and the score can only increase.
-/

namespace Erdos917.Concentration
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} (F : SimpleGraph V) (c : V → ℝ)

def Complete (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → F.Adj x y

variable {S : Finset V} {w : V → ℝ}

theorem smaller (fail : ¬Complete F S) (non : ∀ x ∈ S, 0 ≤ w x) :
    ∃ T : Finset V, T ⊂ S ∧ ∃ u : V → ℝ, (∀ x ∈ T, 0 ≤ u x) ∧
      (∑ x ∈ T, u x) = ∑ x ∈ S, w x ∧ score F c S w ≤ score F c T u := by
  unfold Complete at fail
  push Not at fail
  obtain ⟨x,hx,y,hy,ne,no⟩ := fail
  let R := (S.erase x).erase y
  have fx : x ∉ R := fun h => notMem_erase _ _ (mem_of_mem_erase h)
  have fy : y ∉ R := notMem_erase _ _
  have eq : insert x (insert y R) = S := by
    rw [show insert y R = S.erase x from insert_erase (mem_erase.mpr ⟨ne.symm,hy⟩),
      insert_erase hx]
  have sub (a b : V) (f : b ∉ R) (h : a ≠ b) :
      insert a R ⊂ insert a (insert b R) := by
    refine ⟨insert_subset_insert a (subset_insert _ _),fun bad => ?_⟩
    have mem := bad (show b ∈ insert a (insert b R) by simp)
    exact f ((mem_insert.mp mem).resolve_left h.symm)
  rw [← eq] at non ⊢
  rcases le_total (row F R w y-c y) (row F R w x-c x) with cmp | cmp
  · exact ⟨_,sub x y fy ne,merge F c fx fy ne no non cmp⟩
  rw [insert_comm] at non ⊢
  exact ⟨_,sub y x fx ne.symm,merge F c fy fx ne.symm (fun a => no a.symm) non cmp⟩

theorem on_clique (non : ∀ x ∈ S, 0 ≤ w x) :
    ∃ T : Finset V, T ⊆ S ∧ Complete F T ∧ ∃ u : V → ℝ,
      (∀ x ∈ T, 0 ≤ u x) ∧ (∑ x ∈ T, u x) = ∑ x ∈ S, w x ∧
      score F c S w ≤ score F c T u := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases yes : Complete F S
    · exact ⟨S,Subset.refl _,yes,w,non,rfl,le_rfl⟩
    obtain ⟨R,sub,v,hv,mass,up⟩ := smaller F c yes non
    obtain ⟨T,inside,good,u,hu,total,val⟩ := ih R sub hv
    exact ⟨T,inside.trans sub.1,good,u,hu,total.trans mass,up.trans val⟩

end Erdos917.Concentration