import Erdos917.BudgetPad

/-!
# A Hall condition for changes witnessed by other changes
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} {X Y : Finset V} {T : V → Finset C} {site : C → V}

/-- A chosen entry of each row has a special property. Every other row
using that entry must also contain an entry at the site of the first row. -/
structure Response (X : Finset V) (T : V → Finset C) (site : C → V) : Prop where
  lead : ∀ x ∈ X, ∃ q ∈ T x, ∀ y ∈ X, y ≠ x → q ∈ T y →
    ∃ w ∈ T y, site w = x

theorem Response.restrict (h : Response X T site) (sub : Y ⊆ X) :
    Response Y T site := by
  constructor
  intro x hx
  obtain ⟨q,m,t⟩ := h.lead _ (sub hx)
  exact ⟨q,m,fun y n => t y (sub n)⟩

variable [DecidableEq C]

theorem Response.bound (h : Response X T site) :
    X.card ≤ (X.biUnion T).card := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases sub : X ⊆ (X.biUnion T).image site
    · exact (card_le_card sub).trans card_image_le
    obtain ⟨x,hx,absent⟩ := not_subset.mp sub
    obtain ⟨q,m,t⟩ := h.lead _ hx
    have nq : q ∉ (X.erase x).biUnion T := by
      intro e
      obtain ⟨y,n,r⟩ := mem_biUnion.mp e
      obtain ⟨ne,ym⟩ := mem_erase.mp n
      obtain ⟨w,wm,eq⟩ := t y ym ne r
      exact absent (mem_image.mpr ⟨w,mem_biUnion.mpr ⟨y,ym,wm⟩,eq⟩)
    have incl : insert q ((X.erase x).biUnion T) ⊆ X.biUnion T := by
      intro w ww
      rcases mem_insert.mp ww with rfl|r
      · exact mem_biUnion.mpr ⟨x,hx,m⟩
      obtain ⟨y,n,s⟩ := mem_biUnion.mp r
      exact mem_biUnion.mpr ⟨y,(mem_erase.mp n).2,s⟩
    have c := card_le_card incl
    rw [card_insert_of_notMem nq] at c
    have small := ih _ (erase_ssubset hx) (h.restrict (erase_subset _ _))
    have eq := card_erase_add_one hx
    omega

theorem Response.select (h : Response X T site) (dflt : V → C) :
    ∃ g : V → C, Set.InjOn g (↑X : Set V) ∧ ∀ x ∈ X, g x ∈ T x :=
  Budget.choose_injective X T dflt fun _ sub => (h.restrict sub).bound

end Erdos917.Ray
