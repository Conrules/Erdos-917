import Erdos917.ProfileCritical
import Erdos917.ProfileTypical
import Erdos917.ProfileBudget

/-!
# Removing the deletion coloring hypotheses from the finite size theorem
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

variable [Fintype V] {δ : ℝ}

theorem Parts.retained (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (bound : 5*k+1 ≤ r) (seen : B → Prop) :
    ∃ F, Palette G A B C r seen (retain G A B k) F := by
  have chooseColor (b : B) (a : A) :
      ∃ f, a ∈ retain G A B k b → View G A B C r a.val b.val f := by
    by_cases ok : a ∈ retain G A B k b
    · obtain ⟨edge,fwd,rev⟩ := mem_filter.mp ok
      obtain ⟨f,h⟩ := p.regular_view crit (near_iff.mp edge) bound fwd rev
      exact ⟨f,fun _ => h⟩
    exact ⟨fun _ => 0,fun ha => (ok ha).elim⟩
  choose F hF using chooseColor
  exact ⟨F,retain_sub,fun b _ a ha => hF b a ha⟩

theorem Parts.automatic (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (bound : 5*k+1 ≤ r)
    (few : ((exceptions G G.Adj k).card:ℝ) ≤ δ*(Fintype.card V)^2)
    (test : charge A.card (Fintype.card V) g μ δ r ≤ (A.card:ℝ)^2*q^2*(1/6710886400))
    (seen : B → Prop) :
    Typical G A B C q r μ g seen := by
  obtain ⟨F,pal⟩ := p.retained crit bound seen
  apply p.control pal
  unfold charge at test
  unfold lossAt
  linarith only [test,few,missed_orientations G A B k]

/-- A finite bound with numerical error terms only. -/
theorem numeric_79 (crit : EdgeCritical G 5)
    (p : Parts G A B C O q θ r) (half : θ ≤ 1/2)
    (partition : A.card+B.card+C.card+O.card = Fintype.card V)
    (low : MatchingBound G μ) (hg : 1 ≤ g)
    (hd : 0 < δ) (hk : δ * Fintype.card V ≤ k) (bound : 5*k+1 ≤ r)
    (hb : 30*(μ:ℝ) ≤ δ ^ 4 * Fintype.card V)
    (test : charge A.card (Fintype.card V) g μ δ r ≤ (A.card:ℝ)^2*q^2*(1/6710886400)) :
    100*(A.card+B.card+C.card) < 79*Fintype.card V := by
  have few := matching_exceptions crit low hd hk hb
  exact whole_79 crit p half partition low hg (p.automatic crit bound few test _)
    (p.flip.automatic crit bound few test _)

end Erdos917.Profile
