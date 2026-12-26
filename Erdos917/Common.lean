import Erdos917.Narrow
import Mathlib.Tactic.Push

/-!
# Two colors on a common neighborhood

For every edge of a narrow spanning subgraph, the common neighborhood
is independent in the original graph or has a two-color restriction
after every deletion from one fixed endpoint into it.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {a b : V} {S T : Set V}

/-- In a list of size at most two there is only one alternative to
a fixed entry. -/
theorem same_alternative {P : Finset (Fin 5)} {x y z : Fin 5} (small : P.card ≤ 2)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y) (hxz : x ≠ z) : y = z := by
  by_contra ne
  exact small.not_gt (two_lt_card_iff.mpr ⟨x,y,z,hx,hy,hz,hxy,hxz,ne⟩)

theorem TwoOn.link_independent (h : TwoOn G S) (hb : b ∈ S) :
    ∀ u ∈ S, G.Adj b u → ∀ v ∈ S, G.Adj b v → ¬G.Adj u v := by
  obtain ⟨f,P,small,mem,proper⟩ := h
  intro u hu bu v hv bv edge
  exact proper u hu v hv edge (same_alternative small (mem b hb) (mem u hu) (mem v hv)
    (proper b hb u hu bu) (proper b hb v hv bv))

/-- At a fixed center, each deletion has its own allowed pair of colors
on the remaining members of `S`. -/
structure TwoOff (G : SimpleGraph V) (a : V) (S : Set V) : Prop where
  neighbors : ∀ x ∈ S, G.Adj a x
  deletion : ∀ x ∈ S, ∃ (f : V → Fin 5) (P : Finset (Fin 5)),
    ProperOff G a x f ∧ P.card ≤ 2 ∧ ∀ y ∈ S, y ≠ x → f y ∈ P

theorem TwoOff.mono (h : TwoOff G a S) (le : T ⊆ S) : TwoOff G a T := by
  refine ⟨fun x hx => h.neighbors x (le hx),?_⟩
  intro x hx
  obtain ⟨f,P,hf,hp,mem⟩ := h.deletion x (le hx)
  exact ⟨f,P,hf,hp,fun y hy => mem y (le hy)⟩

theorem TwoOff.erase (h : TwoOff G a S) {x : V} (hx : x ∈ S) :
    TwoOn G {u | u ∈ S ∧ u ≠ x} := by
  obtain ⟨f,P,hf,hp,mem⟩ := h.deletion x hx
  exact ⟨f,P,hp,fun u hu => mem u hu.1 hu.2,
    fun u hu _ _ e => hf.validAt ⟨(h.neighbors u hu.1).ne.symm,hu.2⟩ e⟩

/-- Common neighborhood in a specified spanning subgraph. -/
def common (F : SimpleGraph V) (a b : V) : Set V := {u | F.Adj a u ∧ F.Adj b u}

theorem Narrow.common (h : Narrow G F) (crit : EdgeCritical G 5) (le : F ≤ G) (edge : F.Adj a b) :
    (∀ u ∈ Erdos917.common F a b, ∀ v ∈ Erdos917.common F a b, ¬G.Adj u v) ∨
      TwoOff G a (Erdos917.common F a b) := by
  rcases h a with low | high
  · exact Or.inl fun _ hu _ hv => low.link_independent edge _ hu.1 (le hu.2) _ hv.1 (le hv.2)
  right
  refine ⟨fun _ hx => le hx.1,?_⟩
  intro x hx
  have ax := hx.1
  have bx := hx.2
  have hab : G.Adj a b := le edge
  have ok : b ≠ a ∧ b ≠ x := ⟨edge.ne.symm,bx.ne⟩
  have missingColor (f : V → Fin 5) (hf : ProperOff G a x f) :
      ∃ d, d ≠ f a ∧ ∀ p, F.Adj a p → p ≠ x → f p ≠ d := by
    have miss := high x ax f hf
    unfold Full at miss
    push Not at miss
    exact miss
  obtain ⟨f,hf⟩ := colorable_delete_iff.mp (crit.erase (le ax))
  obtain ⟨d,da,avoid⟩ := missingColor f hf
  have ba := hf.validAt ok hab.symm
  have bd := avoid _ edge bx.ne
  let K : Finset (Fin 5) := {d,f a,f b}
  have size : K.card = 3 := card_triple_eq_three_iff.mpr ⟨da,bd.symm,ba.symm⟩
  refine ⟨f, univ \ K, hf, ?_,?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), size, card_univ,Fintype.card_fin]
  intro y hy ne
  have ya := hf.validAt ⟨hy.1.ne.symm,ne⟩ (le hy.1).symm
  have yb := (hf.validAt ok (le hy.2)).symm
  exact mem_sdiff.mpr ⟨mem_univ _,by simp [K,ya,yb,avoid _ hy.1 ne]⟩

end Erdos917
