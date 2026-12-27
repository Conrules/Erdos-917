import Erdos917.RootedPersistent

/-!
# A pair of common neighborhoods after arbitrary one-sided exclusions
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {ε : ℝ} {t m : ℕ}

theorem required_pair [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < ε) (np : 0 < Fintype.card V)
    (budget : (t:ℝ) ≤ ε*Fintype.card V/4)
    (fit : (12*(m:ℝ)+3)^2 ≤ (ε/2)^3*Fintype.card V)
    (dense : (1/4+ε)*(Fintype.card V : ℝ)^2 ≤ F.edgeFinset.card) :
    ∃ v a y, F.Adj v a ∧ F.Adj a y ∧ F.Adj y v ∧
      Persistent G (link F v a) t m ∧ Persistent G (link F a y) t m := by
  have ep : 0 < (F.edgeFinset.card : ℝ) := lt_of_lt_of_le (by positivity) dense
  have p := lt_of_lt_of_le (show 0 < 2*ε*Fintype.card V*F.edgeFinset.card by positivity) (robust_abundant crit le pos np budget dense)
  unfold triangleSum at p
  obtain ⟨v,_,pv⟩ := some_pos p
  obtain ⟨a,ha,pa⟩ := some_pos pv
  obtain ⟨y,hy,py⟩ := some_pos pa
  obtain ⟨vy,ay⟩ := mem_link.mp hy
  have va := (mem_outNbr F).mp ha
  have good : Strong G F t ((ε/2)^3*Fintype.card V) v a y := by
    by_contra bad
    rw [strongCount,if_neg bad] at py
    exact lt_irrefl _ py
  rcases persistent_pair crit le va ay vy.symm fit good with h | h | h
  · exact ⟨v,a,y,va,ay,vy.symm,h⟩
  · exact ⟨a,y,v,ay,vy.symm,va,h⟩
  exact ⟨y,v,a,vy.symm,va,ay,h⟩

/-- At least two links of each triangle have a small matching bound
after independently removing at most t possible designated endpoints. -/
def TrimPairBound (G F : SimpleGraph V) (t m : ℕ) : Prop :=
  ∀ v a y, F.Adj v a → F.Adj a y → F.Adj y v →
    Fragile G (link F v a) t m ∨ Fragile G (link F a y) t m

omit [Fintype V] in
theorem not_persistent {S : Finset V} (f : Fragile G S t m) :
    ¬ Persistent G S t m := by
  rintro h
  obtain ⟨R,tr,b⟩ := f
  obtain ⟨i,hi,p⟩ := h (S \ R) tr.2
  have eq : S \ (S \ R) = R := by
    ext x
    simp only [mem_sdiff]
    have inc := fun hx : x ∈ R => tr.1 hx
    tauto
  rw [eq] at p
  exact not_le.mpr hi (b i p)

theorem trimmed_upper [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < ε) (np : 0 < Fintype.card V)
    (budget : (t:ℝ) ≤ ε*Fintype.card V/4)
    (fit : (12*(m:ℝ)+3)^2 ≤ (ε/2)^3*Fintype.card V) (pairs : TrimPairBound G F t m) :
    (F.edgeFinset.card : ℝ) < (1/4+ε)*(Fintype.card V : ℝ)^2 := by
  by_contra! dense
  obtain ⟨v,a,y,va,ay,yv,h,k⟩ := required_pair crit le pos np budget fit dense
  exact (pairs v a y va ay yv).elim (fun s => not_persistent s h) (fun s => not_persistent s k)

end Erdos917.Rooted
