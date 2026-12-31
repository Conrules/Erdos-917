import Erdos917.BudgetRate
import Erdos917.BudgetTight

/-!
# Removing one vertex while keeping a matching of the new cover
-/

namespace Erdos917.Budget
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b c x y p q : V}
    {A B U W S T P Q : Finset V} {d r i j : ℕ} {f g : V → V}
    {C : Finset V}

theorem CoverSupply.erase (l : CoverSupply G a A U S P d r (i+1))
    (more : (A \ U).card < i+1) (half : d ≤ 2*r)
    (h : CoverMatch G (A.erase x) (U.erase x) g) :
    CoverSupply G a (A.erase x) (U.erase x) (S.erase x) P d r i := by
  have key : (A.erase x \ U.erase x).card ≤ (A \ U).card := by
    rw [erase_cover]
    exact card_le_card (erase_subset _ _)
  refine ⟨fun z m => l.miss z (mem_erase.mp m).2,h.stable,?_,by omega,?_,?_⟩
  · intro z hz
    obtain ⟨ne,m⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨ne,l.sub m⟩
  · have c := l.count
    rw [erase_cover]
    by_cases e : x ∈ A \ U
    · have n : x ∉ S := fun m => (mem_sdiff.mp e).2 (l.sub m)
      rw [erase_eq_of_notMem n]
      have k := card_loss (A \ U) x
      omega
    · rw [erase_eq_of_notMem e]
      have t := card_loss S x
      omega
  · rintro p ap ⟨u,hu,up⟩ hx
    apply l.cover p ap ⟨u,(mem_erase.mp hu).2,up⟩
    rcases hx with m|low
    · exact .inl (mem_erase.mp m).2
    exact .inr (Low.restore (erase_degree G A p x) (single_rate half key) low)

end Erdos917.Budget
