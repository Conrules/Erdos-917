import Erdos917.ProfileGeometry
import Erdos917.ProfileTest
import Erdos917.ProfileCore

/-!
# From a family of deletion colorings to the required moment tests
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

/-- Exceptional edges may be omitted. Their cost and the number of
exceptions in a neighborhood are measured separately. -/
def Typical (G : SimpleGraph V) (A B C : Finset V) (q : ℝ)
    (r μ g : ℕ) (seen : B → Prop) : Prop :=
  ∃ (T : B → Finset A) (F : B → A → V → Fin 5),
    Palette G A B C r seen T F ∧
    (C.card:ℝ)*lossAt G μ g T + 2*B.card*((A.card:ℝ)*r) ≤
      (A.card:ℝ)^3*q^2*(1/6710886400) ∧
    lossAt G μ g T ≤ (A.card:ℝ)^2*q*(1/6710886400)

theorem Parts.shore (p : Parts G A B C O q β r)
    (crit : EdgeCritical G 5) (low : MatchingBound G μ) (hg : 1 ≤ g)
    (outside : (O.card:ℝ) ≤ w*A.card)
    (left : θ ≤ β) (right : θ ≤ 1-β)
    (vis : ∀ b, seen b → q*relative G A q b.val ≤ θ)
    (typ : Typical G A B C q r μ g seen) :
    Shore (adjCols G A B) (adjCols G C B) A.card q β w
      (fun b => relative G A q b.val) seen := by
  have design := p.layout left right vis
  obtain ⟨T,colors,pal,fee1,fee2⟩ := typ
  refine ⟨?_,?_,?_,fun b => p.deficit b.val,?_,?_,?_⟩
  · rw [Fintype.card_coe]
  · rw [Fintype.card_coe,p.side]
  · rw [Fintype.card_coe,p.other]
  · intro b
    exact (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans (p.degree b).le
  · refine ⟨fun z => lossAt G μ g (keep G seen colors T z),
      design.center pal crit low hg outside (by rw [p.other,mul_comm]),?_⟩
    exact (pal.total_error μ g).trans fee1
  · exact ⟨_,design.outside pal crit low hg outside,fee2⟩

end Erdos917.Profile
