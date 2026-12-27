import Erdos917.OutsideCuts

/-!
# A quarter bound after excluding both endpoints from the exceptional set
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B H : Finset V} {m k : ℕ} {v : V} {δ p : ℝ}

theorem profile_cut (crit : EdgeCritical G 5) (profile : Profile G B H m k)
    (pos : 0 < δ) (fit : (m:ℝ)*(1+k) ≤ δ^2*Fintype.card V)
    (sub : H ⊆ outNbr G v) (cap : ∀ u, (outNbr G u).card ≤ H.card+B.card)
    (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 3*(B.card:ℝ)+2 < p^3*Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    let h := (H.card:ℝ)
    (G.edgeFinset.card:ℝ)+(h-n/2)^2 ≤ (1/4+3*p)*n^2+B.card*n/2 ∧
    edits G H (univ \ H)+3*(G.edgeFinset.card:ℝ)+3*(h-n/2)^2 ≤
      (3/4+12*p)*n^2+2*(B.card:ℝ)*n := by
  dsimp only
  have bound := root_bound crit profile pos fit sub hp gap
  let R := univ \ H
  have dis : Disjoint H R := disjoint_left.mpr fun _ h s => (mem_sdiff.mp s).2 h
  have full : H ∪ R = univ := union_sdiff_of_subset (subset_univ _)
  have ave := degreeSum_le (F:=G) (H:=H) (B:=R) (t:=B.card)
    (fun u _ => by exact_mod_cast cap u)
  obtain ⟨e,ed⟩ := cut_estimates dis full ave
  have ar : ((arcs G).card:ℝ) = 2*(G.edgeFinset.card:ℝ) := by exact_mod_cast arcs_edges G
  have l : (R.card:ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
  have lb := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) B.card)
  have eq : (H.card:ℝ)*R.card =
      (Fintype.card V:ℝ)^2/4-((H.card:ℝ)-(Fintype.card V:ℝ)/2)^2 := by
    rw [← parts_size dis full]
    ring
  constructor
  · linarith only [e,ar,bound,lb,eq]
  unfold R at ed lb eq
  linarith only [ed,ar,bound,lb,eq]

theorem matching_cut [Nonempty V] (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (pos : 0 < δ)
    (fit : (↑(30*m):ℝ)*(1+↑(30*k)) ≤ δ^2*Fintype.card V)
    (hp : 0 < p)
    (gap : 2*δ*Fintype.card V + 3*(B.card:ℝ)+2 < p^3*Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    ∃ v : V,
      let H := outNbr G v \ B
      let h := (H.card:ℝ)
      (G.edgeFinset.card:ℝ)+(h-n/2)^2 ≤ (1/4+3*p)*n^2+B.card*n/2 ∧
      edits G H (univ \ H)+3*(G.edgeFinset.card:ℝ)+3*(h-n/2)^2 ≤
        (3/4+12*p)*n^2+2*(B.card:ℝ)*n := by
  obtain ⟨v,_,best⟩ := exists_max_image univ (fun u => (outNbr G u).card) univ_nonempty
  let H := outNbr G v \ B
  have cap (u : V) : (outNbr G u).card ≤ H.card+B.card := by
    apply (best u (mem_univ u)).trans
    have sub : outNbr G v ⊆ H ∪ B := by
      intro x hx
      by_cases b : x ∈ B
      · exact mem_union_right _ b
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,b⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have profile := matching_profile crit low high (X:=H) (fun _ hx => (mem_sdiff.mp hx).2)
  exact ⟨v,profile_cut crit profile pos fit (v:=v) sdiff_subset cap hp gap⟩

end Erdos917.Avoiding
