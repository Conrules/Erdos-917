import Erdos917.ProfileParts

/-!
# A degree hypothesis on a three-colorable induced subgraph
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
  {S : Finset V} {η δ γ : ℝ} {n : ℕ}

def HighInside (G : SimpleGraph V) (S : Finset V) (η : ℝ) : Prop :=
  ∀ x ∈ S, (1/2+η)*S.card ≤ ((S.filter fun v => G.Adj v x).card:ℝ)

def Three (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ f : V → Fin 3, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v

def FreePart (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v

structure Division (G : SimpleGraph V) (S A B C : Finset V) : Prop where
  cover : ∀ v, v ∈ S ↔ v ∈ A ∨ v ∈ B ∨ v ∈ C
  total : A.card+B.card+C.card = S.card
  separate : ∀ v ∈ B ∪ C, v ∉ A
  left : FreePart G A
  middle : FreePart G B
  right : FreePart G C
  ab : B.card ≤ A.card
  bc : C.card ≤ B.card

theorem count_near (G : SimpleGraph V) (A : Finset V) (x : V) :
    (A.filter fun u => G.Adj u x).card = (near G A x).card := by
  apply Eq.symm
  apply card_bij (fun u _ => u.val)
  · intro u hu
    exact mem_filter.mpr ⟨u.property,near_iff.mp hu⟩
  · intro u _ v _ h
    exact Subtype.ext h
  · intro u hu
    obtain ⟨ua,adj⟩ := mem_filter.mp hu
    exact ⟨⟨u,ua⟩,near_iff.mpr adj,rfl⟩

theorem HighInside.two (h : HighInside G S η) (u : A) (free : FreePart G A)
    (cover : ∀ v, v ∈ S ↔ v ∈ A ∨ v ∈ B ∨ v ∈ C) :
    (1/2+η)*S.card ≤ ((near G B u.val).card:ℝ)+(near G C u.val).card := by
  refine (h u.val ((cover _).mpr (.inl u.property))).trans ?_
  rw [← count_near,← count_near]
  norm_cast
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  obtain ⟨m,adj⟩ := mem_filter.mp hv
  rcases (cover v).mp m with va|vb|vc
  · exact (free v va u.val u.property adj).elim
  · exact mem_union_left _ (mem_filter.mpr ⟨vb,adj⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨vc,adj⟩)

theorem Division.second_cover (d : Division G S A B C) (v : V) :
    v ∈ S ↔ v ∈ B ∨ v ∈ A ∨ v ∈ C := by
  rw [d.cover]
  tauto

theorem Division.third_cover (d : Division G S A B C) (v : V) :
    v ∈ S ↔ v ∈ C ∨ v ∈ A ∨ v ∈ B := by
  rw [d.cover]
  tauto

theorem Division.largest (d : Division G S A B C) :
    (S.card:ℝ) ≤ 3*A.card ∧ (A.card:ℝ) ≤ S.card := by
  have a := d.ab
  have b := d.bc
  have c := d.total
  constructor <;> norm_cast <;> omega

end Erdos917.Profile
