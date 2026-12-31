import Erdos917.RayMatch
import Erdos917.RayPrivate

/-!
# The common-neighbor test and a second matching at a retained center
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}

variable [Fintype V]

/-- A second center yields one private edge per vertex with only one
missing anchor. This gives the correction in the common-neighbor test. -/
theorem Star.common (s : Star G F v k) (t : Star G F v i) (b : Pocket G F v i k Y)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) (many : 3 ≤ Y.card) :
    2*Fintype.card V + Y.card ≤
      2*lack F (v k) + (∑ j ∈ univ.erase k, lack G (v j)) + 5 +
        (commonMiss G F (v k) u).card := by
  obtain ⟨p,m⟩ := b.family t many
  have h := s.match_miss ed out m
  rwa [Fintype.card_coe] at h

theorem Star.common_all (s : Star G F v k) (t : Star G F v i) (b : Pocket G F v i k Y)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) :
    2*Fintype.card V + Y.card ≤
      2*lack F (v k) + (∑ j ∈ univ.erase k, lack G (v j)) + 7 +
        (commonMiss G F (v k) u).card := by
  by_cases many : 3 ≤ Y.card
  · have h := s.common t b ed out many
    omega
  · have h := s.base
    omega

variable {ι : Type*} [Fintype ι] {L M : ι → V}

/-- A pair of neighbors of a may be matched by an edge of G outside
F. Each third vertex y making a triangle with this pair in N_F(a)
must pay for all the disjoint edges through the neighborhood of u. -/
theorem shared_price (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (au : F.Adj a u) (ap : F.Adj a p) (ax : F.Adj a x)
    (px : G.Adj p x) (pu : ¬G.Adj p u) (up : u ≠ p)
    (ay : F.Adj a y) (py : G.Adj p y) (xy : G.Adj x y)
    (m : Family G F a L M)
    (left : ∀ j, G.Adj (L j) u) (right : ∀ j, G.Adj (M j) u) :
    2*Fintype.card V + Fintype.card ι ≤
      2*lack F a + (lack G p + lack G x + lack G y) + 5 := by
  have s := star_of_triangle crit nar le ap ax ay px py xy
  have out : u ∉ Set.range (fourAt a p x y) := by
    rintro ⟨j,eq⟩
    fin_cases j
    · exact au.ne eq
    · exact up eq.symm
    · exact pu ((show x = u from eq) ▸ px)
    · exact pu ((show y = u from eq) ▸ py)
  have h := s.matched au out m left right
  rw [other_lacks] at h
  exact h

theorem shared_sum (crit : EdgeCritical G 5) (nar : Narrow G F) (le : F ≤ G)
    (au : F.Adj a u) (ap : F.Adj a p) (ax : F.Adj a x)
    (px : G.Adj p x) (pu : ¬G.Adj p u) (up : u ≠ p)
    (common : ∀ y ∈ Y, F.Adj a y ∧ G.Adj p y ∧ G.Adj x y)
    (m : Family G F a L M)
    (left : ∀ j, G.Adj (L j) u) (right : ∀ j, G.Adj (M j) u) :
    Y.card*(2*Fintype.card V + Fintype.card ι) ≤
      Y.card*(2*lack F a + lack G p + lack G x + 5) + ∑ y ∈ Y, lack G y := by
  have sc (t : ℕ) : Y.card*t = ∑ _ ∈ Y, t := by simp
  rw [sc,sc,← sum_add_distrib]
  apply sum_le_sum
  intro y ym
  obtain ⟨ay,py,xy⟩ := common _ ym
  have t := shared_price crit nar le au ap ax px pu up ay py xy m left right
  omega

end Erdos917.Ray
