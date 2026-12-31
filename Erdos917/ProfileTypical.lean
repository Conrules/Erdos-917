import Erdos917.ProfileRename

/-!
# Normalizing the coloring after deletion of a regular edge
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}
  {F : B → A → V → Fin 5}
  {a₀ q θ β w : ℝ}
  {P Q : Finset (Fin 5)} {k : ℕ} {i j d l : Fin 5}

theorem Parts.view (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (h : ProperOff G a.val b.val f) (hx : f a.val = 4)
    (t : Tints G a.val f r {1,2}) (s : Tints G b.val f r {0,2}) :
    View G A B C r a.val b.val f := by
  have same := (h.conflict crit.obstructed).symm
  have avoid (v : A) : f v.val ≠ 1 ∧ f v.val ≠ 2 := by
    simpa only [mem_insert,mem_singleton,not_or] using (p.all_avoid t h same v).2
  have zero : ((near G A b.val).filter (fun z => f z.val ≠ 0)).card ≤ r := by
    apply le_trans _ (s.rare A)
    apply card_le_card
    intro z hz
    obtain ⟨mem,ne⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem,by simp [ne,(avoid z).2]⟩
  refine ⟨h,hx,fun v hv => avoid ⟨v,hv⟩,zero,?_,?_⟩
  · simpa only [mem_insert,mem_singleton,not_or] using t.rare B
  · apply le_trans _ (s.rare C)
    apply card_le_card
    intro z hz
    obtain ⟨mem,ne⟩ := mem_filter.mp hz
    have many : Fintype.card A + r < (near G A b.val).card+(near G A z.val).card := by
      rw [Fintype.card_coe]
      have lt : (A.card:ℝ)+r < ((near G A b.val).card:ℝ)+(near G A z.val).card := by
        linarith only [p.base_degree b,p.flip.base_degree z,Nat.cast_nonneg (α := ℝ) r]
      exact_mod_cast lt
    obtain ⟨u,hu,_,ok⟩ := shared (R := fun u : A => f u.val ≠ 0) zero many
    have u0 := not_not.mp ok
    have hu4 : f u.val ≠ f a.val := by rw [u0,hx]; decide
    have z0 : f z.val ≠ 0 := fun e =>
      different h _ _ (near_iff.mp hu) hu4 same (u0.trans e.symm)
    exact mem_filter.mpr ⟨mem,by simp [z0,ne]⟩

theorem Parts.regular_view [Fintype V] (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (edge : G.Adj a.val b.val)
    (bound : 5*k+1 ≤ r) (ok : ¬ Exceptional G G.Adj k a.val b.val)
    (rev : ¬ Exceptional G G.Adj k b.val a.val) :
    ∃ f, View G A B C r a.val b.val f := by
  obtain ⟨f,h⟩ := colorable_delete_iff.mp (crit.erase edge)
  obtain ⟨F,proper,hx,t,s⟩ := p.orient
    (regular_tints crit edge h ok bound)
    (regular_tints crit edge.symm h.flip rev bound) h (h.conflict crit.obstructed).symm
  exact ⟨F,p.view crit proper hx t s⟩

end Erdos917.Profile
