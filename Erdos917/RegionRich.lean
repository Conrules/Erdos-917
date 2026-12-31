import Erdos917.RegionRows

/-!
# Many principal edges at either endpoint of a deletion
-/

namespace Erdos917.Region
open Finset
open scoped Classical

open SimpleGraph Profile

variable {V : Type*} {G : SimpleGraph V} {U S T A B C W : Finset V}
  {x y z u v w : V} {r b c d k : ℕ} {f : V → Fin 5} {L : V → V → Prop}

variable {P Q : Finset (Fin 5)}

noncomputable def paint (G : SimpleGraph V) (S : Finset V) (x : V)
    (f : V → Fin 5) (P : Finset (Fin 5)) :=
  (nbr G S x).filter fun z => f z ∈ P

theorem mem_paint : z ∈ paint G S x f P ↔ (z ∈ S ∧ G.Adj z x) ∧ f z ∈ P := by
  rw [paint,mem_filter,mem_nbr]

theorem paint_sub (G : SimpleGraph V) (S : Finset V) (x : V)
    (f : V → Fin 5) (P : Finset (Fin 5)) : paint G S x f P ⊆ S :=
  fun _ m => (mem_paint.mp m).1.1

theorem paint_size (p : Tints G x f r P) (S : Finset V) :
    (nbr G S x).card ≤ (paint G S x f P).card + r := by
  have le := tint_loss p (U := S) (Subset.refl _)
  have cnt := tally_split (nbr G S x) (fun z => f z ∈ P)
  rw [tally_filter] at cnt
  unfold paint
  exact cnt.symm.le.trans (Nat.add_le_add_left le _)

theorem Deep.paint (h : Deep G S d) (p : Tints G x f r P)
    (xm : x ∈ S) (small : r ≤ d) : d ≤ (Region.paint G S x f P).card := by
  have := h.many xm
  have := paint_size p S
  omega

theorem Deep.paint_degree (h : Deep G S d) (p : Tints G x f r P)
    (xm : x ∈ S) (small : r ≤ d) (zm : z ∈ S) :
    d ≤ (nbr G (Region.paint G S x f P) z).card := by
  have := trim_nbr G z (paint_sub G S x f P)
  have := h x xm
  have := h z zm
  have := paint_size p S
  omega

theorem Deep.two_colors (h : Deep G S d) (p : Tints G x f r P)
    (xm : x ∈ S) (small : r ≤ d) (dp : 0 < d)
    (proper : ProperOff G x y f) (same : f y = f x) : P.card = 2 := by
  obtain ⟨a,am⟩ := card_pos.mp (dp.trans_le (h.paint p xm small))
  obtain ⟨z,zm⟩ := card_pos.mp (dp.trans_le
    (h.paint_degree p xm small (paint_sub _ _ _ _ _ am)))
  obtain ⟨zp,za⟩ := mem_nbr.mp zm
  have ap := (mem_paint.mp am).2
  have az := (mem_paint.mp zp).2
  have ne := different proper z a za (fun e => p.avoid (e ▸ az)) same
  rw [pair_of_two az ap ne p.size]
  simp [ne]

theorem Deep.overlap (h : Deep G S d) (p : Tints G x f r P)
    (q : Tints G y f r Q) (xm : x ∈ S) (ym : y ∈ S)
    (small : r ≤ d) (dp : 0 < d) : ∃ i, i ∈ P ∧ i ∈ Q := by
  have a := intersect_count (paint_sub G S x f P) (paint_sub G S y f Q)
  have := paint_size p S
  have := paint_size q S
  have := h x xm
  have := h y ym
  obtain ⟨z,m⟩ := card_pos.mp (show 0 < (Region.paint G S x f P ∩
    Region.paint G S y f Q).card by omega)
  obtain ⟨zx,zy⟩ := mem_inter.mp m
  exact ⟨f z,(mem_paint.mp zx).2,(mem_paint.mp zy).2⟩

end Erdos917.Region
