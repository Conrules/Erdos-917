import Erdos917.LinkSelection

/-!
# A mixed product in terms of the induced matching numbers anchored at two links
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {X Y B : Finset V}
  {v a b : V} {t m k r s : ℕ} {w : ℝ}

/-- The same set B is forbidden at both ends for the first bound.
For the second bound, only the designated endpoint must avoid B. -/
def Blocked (G : SimpleGraph V) (S : Finset V) (t m k : ℕ) : Prop :=
  ∃ B : Finset V, B.card ≤ t ∧ Cap (without G B) S m ∧ Cap G (S \ B) k

theorem Cap.mono (h : Cap G X m) (sub : Y ⊆ X) : Cap G Y m :=
  fun i ⟨f,g,ind,mem⟩ => h i ⟨f,g,ind,fun j => sub (mem j)⟩

theorem Blocked.window [Fintype V] (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) (h : Blocked G (link F v a) t m k) :
    Window G (link F v a) t (13*m) (13*k) := by
  obtain ⟨B,few,l,r⟩ := h
  let S := link F v a \ B
  have s : S ⊆ link F v a := sdiff_subset
  have trim : Trimmed (link F v a) S t := by
    refine ⟨s,le_trans (card_le_card ?_) few⟩
    intro y hy
    obtain ⟨mem,no⟩ := mem_sdiff.mp hy
    exact of_not_not fun out => no (mem_sdiff.mpr ⟨mem,out⟩)
  have seen : ∀ z ∈ S, G.Adj v z ∧ G.Adj a z := by
    intro z hz
    obtain ⟨u,d⟩ := mem_link.mp (s hz)
    exact ⟨le u,le d⟩
  have off : ∀ z ∈ S, z ∉ B := fun _ hz => (mem_sdiff.mp hz).2
  exact ⟨S,B,trim,few,cap_limit crit (le va) seen off (l.mono s),
    cap_all crit (le va) seen r⟩

theorem product_price (h : 169*(m:ℝ)*(1+s) ≤ w) :
    ((↑(13*m)):ℝ)*(1+↑(13*s)) ≤ w := by
  push_cast
  linarith only [h,Nat.cast_nonneg (α:=ℝ) m]

theorem mixed_large [Fintype V] (crit : EdgeCritical G 5) (le : F ≤ G)
    (va : F.Adj v a) (vb : F.Adj v b)
    (big : ¬ LightPair G (link F v a) (link F v b) t w)
    (left : Blocked G (link F v a) t m k) (right : Blocked G (link F v b) t r s) :
    w < 169*(m:ℝ)*(1+s) ∨ w < 169*(r:ℝ)*(1+k) := by
  by_contra! bad
  exact big ⟨_,_,_,_,left.window crit le va,right.window crit le vb,
    product_price bad.1,product_price bad.2⟩

end Erdos917.Avoiding
