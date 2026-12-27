import Erdos917.OutsidePrivate

/-!
# Separate private set bounds in the whole graph and away from exceptional vertices
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B X S : Finset V} {m k : ℕ}

structure Profile (G : SimpleGraph V) (B X : Finset V) (m k : ℕ) : Prop where
  off : Limit G B X m
  all : TraceBound G X k

theorem Profile.mono (h : Profile G B X m k) (sub : S ⊆ X) : Profile G B S m k :=
  ⟨h.off.mono sub,h.all.mono sub⟩

theorem Limit.profile (h : Limit G B X m) : Profile G B X m (m+B.card) :=
  ⟨h,h.full⟩

theorem matching_profile (crit : EdgeCritical G 5) (low : MatchingBound (without G B) m)
    (high : MatchingBound G k) (off : ∀ x ∈ X, x ∉ B) :
    Profile G B X (30*m) (30*k) :=
  ⟨of_matching crit low off,trace_of_matching crit high _⟩

end Erdos917.Avoiding
