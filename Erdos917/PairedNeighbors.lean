import Erdos917.RestShore
import Erdos917.TriangleRate

/-!
# Paying once for a common neighbor of both endpoints of a matched edge
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {A I : Finset V} {f : V → V}
    {w t : ℝ} {e : V → ℝ} {z : V}

theorem CoverMatch.paired_neighbors (s : CoverMatch G A I f)
    (non : ∀ x ∈ A, 0 ≤ e x)
    (pay : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → w ≤ e x + e y)
    (one : ∀ x ∈ A, F.Adj z x → t ≤ e x)
    (two : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → F.Adj z x → F.Adj z y → w+t ≤ e x + e y)
    (pos : 0 ≤ t) :
    ((A \ I).card:ℝ)*w + (((A.filter (F.Adj z)).card:ℝ) - (A \ I).card)*t ≤
      ∑ x ∈ A, e x := by
  let b (x : V) := e x - edgeEntry F z x*t
  have nn (x) (hx : x ∈ A) : 0 ≤ b x := by
    unfold b edgeEntry
    split
    · next adj => linarith only [one x hx adj]
    simpa using non x hx
  have pp (x) (hx : x ∈ A \ I) : 0 ≤ pairSlack b f (w-t) x := by
    have ha := (mem_sdiff.mp hx).1
    have hy := s.stable.sub (s.mate x hx)
    have xy := s.edge x hx
    have base := pay _ ha _ hy xy
    unfold pairSlack b edgeEntry
    by_cases xz : F.Adj z x <;> by_cases yz : F.Adj z (f x) <;>
      simp only [xz,yz,if_true,if_false] <;> try linarith only [base,pos]
    linarith only [two _ ha _ hy xy xz yz]
  have bound := add_nonneg (sum_nonneg pp)
    (sum_nonneg (s:=I \ (A \ I).image f) fun _ hx => nn _ (s.stable.sub (mem_sdiff.mp hx).1))
  rw [s.slack_sum] at bound
  unfold b at bound
  rw [sum_sub_distrib,← sum_mul,edgeEntry_sum] at bound
  linarith only [bound]

end Erdos917
