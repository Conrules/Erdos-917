import Erdos917.ProfileWitness
import Erdos917.GradeSubsets

/-!
# Taking the traces of eligible columns in the original graph
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph ColumnElim

variable {V : Type*} {G : SimpleGraph V} {A B C O : Finset V} {x y : V}
  {f : V → Fin 5} {r μ g : ℕ}
  {seen large : B → Prop} {b : B} {a : A}
  {E : B → Prop} {R : Finset V} {M : B → Finset A}

noncomputable def adjCols (G : SimpleGraph V) (A B : Finset V) : B → Finset A :=
  fun b => near G A b.val

noncomputable def filtered (G : SimpleGraph V) (B R : Finset V)
    (E : B → Prop) (s : R) : Finset B := (near G B s.val).filter E

theorem restricted_private (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (B R : Finset V) (E : B → Prop) :
    PrivateBound (fun s => (filtered G B R E s : Set B)) (30*μ) := by
  intro T priv
  apply low.privateBound crit.colorable (Subtype.val : B → V) (Subtype.val : R → V) T
  intro b hb
  obtain ⟨s,bs,only⟩ := priv b hb
  refine ⟨s,near_iff.mp (mem_filter.mp bs).1,?_⟩
  intro y hy ys
  obtain ⟨r,yr,_⟩ := priv y hy
  exact only y hy (mem_filter.mpr ⟨near_iff.mpr ys,(mem_filter.mp yr).2⟩)

theorem adj_private (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (A O : Finset V) :
    PrivateBound (fun p => (adjCols G A O p : Set A)) (30*μ) := by
  intro T priv
  apply low.privateBound crit.colorable (Subtype.val : A → V) (Subtype.val : O → V) T
  intro a ha
  obtain ⟨p,ap,only⟩ := priv a ha
  exact ⟨p,near_iff.mp ap,fun y hy yp => only y hy (near_iff.mpr yp)⟩

def Certified (G : SimpleGraph V) (A B O R : Finset V) (E : B → Prop)
    (b : B) (a : A) : Prop :=
  ∃ i j L Z, Cut (adjCols G A B) (adjCols G A O i) (filtered G B R E j) b a L Z

theorem certified_test (crit : EdgeCritical G 5) (low : MatchingBound G μ)
    (sub : ∀ y, M y ⊆ adjCols G A B y)
    (cert : ∀ b, E b → ∀ a ∈ M b, Certified G A B O R E b a) :
    Subtest M E O.card R.card (30*μ) (30*μ) := by
  have s := subtest_of_cuts cert sub (adj_private crit low A O)
    (restricted_private crit low B R E)
  rwa [Fintype.card_coe,Fintype.card_coe] at s

end Erdos917.Profile
