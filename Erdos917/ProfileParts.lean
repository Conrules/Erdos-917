import Erdos917.ProfileTrace

/-!
# Three independent sets with explicit internal degree margins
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

/-- The missing degree relative to q times the first part size. -/
noncomputable def relative (G : SimpleGraph V) (A : Finset V) (q : ℝ) (b : V) :=
  (1-((near G A b).card:ℝ)/A.card)/q

def high (G : SimpleGraph V) (A B : Finset V) (q β : ℝ) (b : B) :=
  β < q*(1+relative G A q b.val)

def bright (G : SimpleGraph V) (A B : Finset V) (q θ : ℝ) (b : B) :=
  q*relative G A q b.val ≤ θ

/-- A, B, C are independent in G. Each of the three lower degree
bounds counts neighbors in the other two parts. -/
structure Parts (G : SimpleGraph V) (A B C O : Finset V) (q β : ℝ) (r : ℕ) : Prop where
  pos : 0 < (A.card:ℝ)
  q0 : 0 < q
  le : q ≤ β
  far : q+β ≤ 1
  side : (B.card:ℝ) = A.card*(1+q-β)
  other : (C.card:ℝ) = A.card*(q+β)
  distinct : ∀ v ∈ B ∪ C, v ∉ A
  left : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v
  middle : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v
  right : ∀ u ∈ C, ∀ v ∈ C, ¬ G.Adj u v
  cover : ∀ v, v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ O
  rows : ∀ a : A, A.card*(1+q)+r <
    ((near G B a.val).card:ℝ)+(near G C a.val).card
  columns : ∀ b : B, A.card*(1+q)+r <
    ((near G A b.val).card:ℝ)+(near G C b.val).card
  centers : ∀ c : C, A.card*(1+q)+r <
    ((near G A c.val).card:ℝ)+(near G B c.val).card

theorem Parts.flip (p : Parts G A B C O q β r) : Parts G A C B O q (1-β) r := by
  refine ⟨p.pos,p.q0,by linarith only [p.far],by linarith only [p.le],
    by linarith only [p.other],by linarith only [p.side],?_,p.left,p.right,p.middle,?_,
    ?_,p.centers,p.columns⟩
  · rw [union_comm]
    exact p.distinct
  · intro v
    rcases p.cover v with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · intro a
    rw [add_comm (↑(near G C a.val).card : ℝ)]
    exact p.rows a

theorem near_upper (G : SimpleGraph V) (A : Finset V) (b : V) :
    ((near G A b).card:ℝ) ≤ A.card := by
  exact_mod_cast (card_le_univ (near G A b)).trans (Fintype.card_coe A).le

theorem Parts.deficit (p : Parts G A B C O q β r) (v : V) :
    ((near G A v).card:ℝ) = A.card*(1-q*relative G A q v) := by
  unfold relative
  have ha := p.pos
  have hq := p.q0
  field_simp
  ring

theorem Parts.degree (p : Parts G A B C O q β r) (b : B) :
    A.card*q*(1+relative G A q b.val)+r < ((near G C b.val).card:ℝ) := by
  linarith only [p.columns b,p.deficit b.val]

theorem Parts.base_degree (p : Parts G A B C O q β r) (b : B) :
    (A.card:ℝ)*(1-β) + r < (near G A b.val).card := by
  linarith only [p.columns b,near_upper G C b.val,p.other]

end Erdos917.Profile
