import Erdos917.EdgePackSchedule

/-!
# A dense six-critical graph forces bounded-load induced matchings
-/

namespace Erdos917.EdgePack
open SimpleGraph Finset
open scoped Classical

open Avoiding TraceFit Rooted EdgeRows Reuse

variable {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {A : V → V → Prop} {Z : Finset (V × V)} {m k t : ℕ}


variable [Fintype V] {F : SimpleGraph V} {ε δ u : ℝ} {h : ℕ}

/-- For all sufficiently large orders at a given density, find a single
triangle for which the same two links work for all schedules. -/
theorem forced [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (he : 0 < ε) (eq : δ = (ε/18)^3/18)
    (size : 1 < 3*δ*Fintype.card V) (room : (h:ℝ) ≤ δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card) :
    ∃ v a b, F.Adj v a ∧ F.Adj a b ∧ F.Adj b v ∧
      Two (fun H => Robust G H m h (δ*Fintype.card V*u))
        (link F v a) (link F a b) (link F b v) := by
  have hp := sc.npos
  have lo := Crossing.surviving_many crit le he
    (show 3*δ = (ε/18)^3/6 by rw [eq]; ring) size
    (show (h:ℝ) ≤ 3*δ*Fintype.card V by linarith only [size,room]) dense
  obtain ⟨v,a,b,va,ab,bv,r⟩ := Crossing.resistant_triangle
    ((show 0 < ε*(Fintype.card V:ℝ)^3 by positivity).trans_le lo)
  exact ⟨v,a,b,va,ab,bv,two_links crit le mb sc room r⟩

/-- An explicit finite consequence if only one repeated link is needed. -/
theorem repeated [DecidableRel F.Adj] {d l : ℕ} (crit : EdgeCritical G 5) (le : F ≤ G)
    (mb : MatchingBound G k) (sc : Scale (Fintype.card V) δ u m k t)
    (he : 0 < ε) (eq : δ = (ε/18)^3/18)
    (size : 1 < 3*δ*Fintype.card V) (room : (h:ℝ) ≤ δ*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V:ℝ)^2 ≤ F.edgeFinset.card)
    (dp : 0 < d) (deg : 2*(m+1)*l ≤ h*d)
    (mass : 2*((2*(m+1)*l:ℕ):ℝ) ≤ δ*Fintype.card V*u) :
    ∃ v a, F.Adj v a ∧ ∃ S, Schedule G m (List.replicate l (link F v a)) S ∧
      ∀ x, loadAt S x ≤ d := by
  obtain ⟨v,a,b,va,ab,bv,r⟩ := forced crit le mb sc he eq size room dense
  have pick : ∃ x y, F.Adj x y ∧ Robust G (link F x y) m h (δ*Fintype.card V*u) := by
    rcases r with p|p|p
    · exact ⟨v,a,va,p.1⟩
    · exact ⟨a,b,ab,p.1⟩
    exact ⟨b,v,bv,p.1⟩
  obtain ⟨x,y,e,q⟩ := pick
  refine ⟨x,y,e,schedule _ (m:=m) (h:=h) (R:=δ*Fintype.card V*u) ?_ dp ?_ ?_⟩
  · intro H mem
    have eq' := (List.mem_replicate.mp mem).2
    exact eq'.symm ▸ q
  · simpa only [List.length_replicate] using deg
  simpa only [List.length_replicate] using mass

end Erdos917.EdgePack
