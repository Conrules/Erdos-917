import Erdos917.RegionFree

/-!
# A lower bound on the maximum size from a principal pair
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

variable {P : Finset (Fin 5)}

theorem tally_filter (S : Finset V) (p : V → Prop) [DecidablePred p] :
    tally S p = (S.filter p).card := by
  unfold tally
  congr 1
  ext z
  simp

theorem tint_loss (p : Tints G x f r P) (sub : B ⊆ nbr G U x) :
    tally B (fun z => f z ∉ P) ≤ r := by
  let E := (near G U x).filter fun v => f v.val ∉ P
  rw [tally_filter]
  refine le_trans ?_ (p.rare U)
  apply le_trans _ (card_image_le (s := E) (f := fun z : U => z.val))
  apply card_le_card
  intro z m
  obtain ⟨zb,miss⟩ := mem_filter.mp m
  obtain ⟨zu,adj⟩ := mem_nbr.mp (sub zb)
  exact mem_image.mpr ⟨⟨z,zu⟩,mem_filter.mpr ⟨near_iff.mpr adj,miss⟩,rfl⟩

noncomputable def colored (f : V → Fin 5) (B : Finset V) (j : Fin 5) :=
  B.filter fun z => f z = j

theorem Dye.free_color (p : Dye G x y r f) (B : Finset V) {j : Fin 5} (ne : j ≠ 4) :
    FreePart G (colored f B j) := by
  intro u um v vm uv
  have h := (mem_filter.mp um).2
  have l := (mem_filter.mp vm).2
  exact p.diff uv (h.symm ▸ ne) (h.trans l.symm)

theorem Dye.two (p : Dye G x y r f) (U : Finset V) :
    (nbr G U x).card ≤ (colored f (nbr G U x) 1).card +
      (colored f (nbr G U x) 2).card + r := by
  let B := nbr G U x
  have z := tally_split B (fun v => f v ∈ ({1,2} : Finset (Fin 5)))
  rw [← z]
  apply Nat.add_le_add _ (tint_loss p.left (Subset.refl _))
  unfold colored
  rw [← tally_filter,← tally_filter]
  exact tally_cover (S := B) (p := fun v => f v ∈ ({1,2}:Finset (Fin 5))) (q := fun v => f v = 1) (a := fun v => f v = 2)
    (fun _ _ h => by simpa only [mem_insert,mem_singleton] using h)

theorem Largest.half (p : Largest G U A d) (h : Zone G U L r b d)
    (n : U.Nonempty) : U.card + 18*d ≤ 4*A.card := by
  obtain ⟨x,xm⟩ := n
  obtain ⟨y,f,col⟩ := h.color xm
  have sub (j : Fin 5) : colored f (nbr G U x) j ⊆ U :=
    (filter_subset _ _).trans (nbr_sub _ _ _)
  have := p.free (sub 1) (col.free_color _ (by decide))
  have := p.free (sub 2) (col.free_color _ (by decide))
  have := h.deep x xm
  have := col.two U
  have := h.rare
  have := h.small
  omega

end Erdos917.Region
