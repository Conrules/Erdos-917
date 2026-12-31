import Erdos917.ProfileRare
import Erdos917.ProfileCross

/-!
# An edge in every common neighborhood of two rows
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

/-- A common allowance for the rare colors on every subset. -/
structure Tints (G : SimpleGraph V) (x : V) (f : V → Fin 5)
    (r : ℕ) (P : Finset (Fin 5)) : Prop where
  size : P.card ≤ 2
  avoid : f x ∉ P
  rare : ∀ T : Finset V, ((near G T x).filter fun u => f u.val ∉ P).card ≤ r

theorem regular_tints [Fintype V] (crit : EdgeCritical G 5)
    (xy : G.Adj x y) (h : ProperOff G x y f)
    (ok : ¬ Exceptional G G.Adj k x y) (bound : 5*k+1 ≤ r) :
    Tints G x f r (heavy G x f k) :=
  ⟨light_of_regular crit xy h ok,fun he => (mem_filter.mp he).2.1 rfl,few_other h bound⟩

noncomputable def commonTints (G : SimpleGraph V) (T : Finset V)
    (x u : V) (f : V → Fin 5) (P : Finset (Fin 5)) :=
  (near G T x).filter (fun v => f v.val ∈ P) ∩ near G T u

theorem Tints.common_count (t : Tints G x f r P) (T : Finset V) (u : V) :
    ((near G T x).card:ℝ)+(near G T u).card ≤
      (T.card:ℝ)+(commonTints G T x u f P).card+r := by
  have h := filter_meet (T := near G T u) (p := fun v => f v.val ∈ P) (t.rare T)
  rw [Fintype.card_coe] at h
  unfold commonTints
  exact_mod_cast h

theorem Parts.common_edge (p : Parts G A B C O q β r)
    (t : Tints G a.val f r P) (u : A) :
    ∃ b : B, ∃ c : C, G.Adj b.val u.val ∧ G.Adj c.val u.val ∧
      f b.val ∈ P ∧ f c.val ∈ P ∧ G.Adj b.val c.val := by
  have sum : (A.card:ℝ) < ((commonTints G B a.val u.val f P).card:ℝ) +
      (commonTints G C a.val u.val f P).card := by
    linarith only [t.common_count B u.val,t.common_count C u.val,
      p.rows a,p.rows u,p.side,p.other]
  obtain ⟨b,hb,c,hc,bc⟩ := p.join_edge (T := commonTints G B a.val u.val f P)
    (U := commonTints G C a.val u.val f P) (by exact_mod_cast sum)
  obtain ⟨bb,bu⟩ := mem_inter.mp hb
  obtain ⟨cc,cu⟩ := mem_inter.mp hc
  exact ⟨b,c,near_iff.mp bu,near_iff.mp cu,(mem_filter.mp bb).2,(mem_filter.mp cc).2,bc⟩

end Erdos917.Profile
