import Erdos917.ProfileNeighbors

/-!
# Controlling paths of length three with one prescribed final edge
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}

theorem hits_pair (G : SimpleGraph V) (C : Finset V) (y u : V) :
    (near G C y ∩ near G C u).card = (hits G (hits G C y) u).card := by
  apply card_bij (fun v _ => v.val)
  · intro v h
    obtain ⟨m,n⟩ := mem_inter.mp h
    exact hits_iff.mpr ⟨hits_iff.mpr ⟨v.property,near_iff.mp m⟩,near_iff.mp n⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro v h
    obtain ⟨m,n⟩ := hits_iff.mp h
    obtain ⟨vc,vy⟩ := hits_iff.mp m
    exact ⟨⟨v,vc⟩,mem_inter.mpr ⟨near_iff.mpr vy,near_iff.mpr n⟩,rfl⟩

theorem Guard.path_failure (g : Guard G A B C O R q β r d p a)
    (ym : y ∈ hits G B p ∩ hits G B a) (zm : z ∈ hits G C p)
    (uz : G.Adj u z) (close : Linked G C r y u)
    (xm : x ∈ (hits G A y ∩ hits G A z) ∩ hits G A u) :
    Fails G r {p,a,u,z} x y := by
  obtain ⟨yp,ya⟩ := mem_inter.mp ym
  obtain ⟨xz',xu⟩ := mem_inter.mp xm
  obtain ⟨xy,xz⟩ := mem_inter.mp xz'
  have e := (hits_iff.mp xy).2
  refine ⟨e,?_⟩
  rintro ⟨f,col,fixed⟩
  have c := g.parts.in_view g.crit (hits_sub xy) (hits_sub yp) col
  have hp := c.fixed_two g.row g.edge (hits_iff.mp ya).2.symm (hits_iff.mp yp).2.symm
    (fixed a (by simp)) (fixed p (by simp))
  have hz := c.fixed_one hp (hits_iff.mp zm).2 (hits_iff.mp xz).2.symm (fixed z (by simp))
  have hu := ((fixed u (by simp)).1 (hits_iff.mp xu).2.symm).resolve_right
    (c.avoids_linked close)
  exact c.no_other (by rw [c.conflict]; decide) uz hz hu

noncomputable def starts (G : SimpleGraph V) (B : Finset V) (p a : V) :=
  hits G B p ∩ hits G B a

noncomputable def longStarts (G : SimpleGraph V) (B C : Finset V) (r : ℕ) (p a u : V) :=
  (starts G B p a).filter fun y => Linked G C r y u

theorem Guard.long_starts (g : Guard G A B C O R q β r d p a)
    (zm : z ∈ hits G C p) (uB : u ∈ B) (uz : G.Adj u z) :
    (longStarts G B C r p a u).card*r ≤ d := by
  let D := longStarts G B C r p a u
  let L := ({p,a,u,z} : Finset V)
  have many (y : V) (hy : y ∈ D) : r ≤ tally A (fun x => Fails G r L x y) := by
    obtain ⟨ym,close⟩ := mem_filter.mp hy
    apply le_trans (g.common_three (mem_inter.mp ym).1 zm uB).le
    apply card_le_card
    intro x xm
    have xa := hits_sub (mem_inter.mp (mem_inter.mp xm).1).1
    exact mem_filter.mpr ⟨xa,g.path_failure ym zm uz close xm⟩
  have sub : D ⊆ B ∪ C :=
    fun _ hy => mem_union_left _ (hits_sub (mem_inter.mp (mem_filter.mp hy).1).1)
  have hi := g.ready.columns (g.kept_four uB (hits_sub zm)) (four_size _ _ _ _)
  apply le_trans _ hi
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum many).trans (sum_le_sum_of_subset sub)

end Erdos917.Profile
