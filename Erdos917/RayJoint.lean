import Erdos917.RaySpare

/-!
# Simultaneous deductions for the three anchor colors and the exterior
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)} {Z : Finset V}

variable [Fintype V]

theorem Contacts.joint (r : Contacts G F (v k) u Y Z)
    (s : Star G F v k) (t : Star G F v i) (b : Pocket G F v i k Y)
    (h : Paint G v k u f) (ed : F.Adj (v k) u) (out : u ∉ Set.range v)
    (rep : ∀ z ∈ Z, Twice G (fun y => y ∈ Y) z) (many : 3 ≤ Y.card) :
    Y.card + Z.card ≤ (exterior F v k f ∪ commonMiss G F (v k) u).card := by
  obtain ⟨p,m,away⟩ := b.avoiding t many rep
  let W := exterior F v k f ∪ commonMiss G F (v k) u
  have cover : ∀ y : Y, y.val ∈ W \ Z ∨ p y ∈ W \ Z := by
    intro y
    rcases s.cover_miss h ed (m.left y) (m.right y) (m.edge y) with a|a
    · exact Or.inl (mem_sdiff.mpr ⟨a,(away y).1⟩)
    · exact Or.inr (mem_sdiff.mpr ⟨a,(away y).2⟩)
  have a := m.cover _ cover
  rw [Fintype.card_coe] at a
  exact (Nat.add_le_add_right a _).trans_eq
    (card_sdiff_add_card_eq_card (r.covered b s h ed out))

theorem Contacts.with_loss (r : Contacts G F (v k) u Y Z)
    (s : Star G F v k) (t : Star G F v i) (b : Pocket G F v i k Y)
    (h : Paint G v k u f) (ed : F.Adj (v k) u) (out : u ∉ Set.range v)
    (rep : ∀ z ∈ Z, Twice G (fun y => y ∈ Y) z) :
    Y.card + Z.card ≤ (exterior F v k f).card + (commonMiss G F (v k) u).card + 2 := by
  by_cases many : 3 ≤ Y.card
  · exact ((r.joint s t b h ed out rep many).trans (card_union_le _ _)).trans
      (Nat.le_add_right _ _)
  · have a := (card_le_card (r.covered b s h ed out)).trans (card_union_le _ _)
    omega

/-- The two corrections are additive. Each vertex may contribute
at more than one missing anchor. -/
theorem Star.joint_cost (s : Star G F v k) (t : Star G F v i)
    (b : Pocket G F v i k Y) (ed : F.Adj (v k) u) (out : u ∉ Set.range v)
    (bad : Barred G F v k T) (r : Contacts G F (v k) u Y Z)
    (rep : ∀ z ∈ Z, Twice G (fun y => y ∈ Y) z) :
    2*Fintype.card V + Y.card + Z.card + (∑ z, (T z).card) ≤
      2*lack F (v k) + (∑ j ∈ univ.erase k, lack G (v j)) + 7 +
        (commonMiss G F (v k) u).card := by
  obtain ⟨f,h⟩ := s.paint ed out
  have a := r.with_loss s t b h ed out rep
  have c := s.barred_cost h ed out bad
  omega

theorem Star.repeat_cost (s : Star G F v k) (t : Star G F v i)
    (b : Pocket G F v i k Y) (ed : F.Adj (v k) u) (out : u ∉ Set.range v)
    (r : Contacts G F (v k) u Y Z) (rep : ∀ z ∈ Z, Twice G (fun y => y ∈ Y) z) :
    2*Fintype.card V + Y.card + Z.card + (∑ z, (echoes G F v k z).card) ≤
      2*lack F (v k) + (∑ j ∈ univ.erase k, lack G (v j)) + 7 +
        (commonMiss G F (v k) u).card :=
  s.joint_cost t b ed out (echoes_barred _ _ _ _) r rep

end Erdos917.Ray
