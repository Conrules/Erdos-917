import Erdos917.RayListCost

/-!
# A deduction for every excluded color in a retained neighborhood
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)}

/-- Every entry is missing its anchor and is excluded from all
normalized deletions at eligible targets. -/
structure Barred (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (T : V → Finset (Fin 4)) : Prop where
  sub : ∀ z, T z ⊆ available G v k z
  avoid : ∀ x, F.Adj (v k) x → x ∉ Set.range v → ∀ g, Paint G v k x g →
    ∀ z, ∀ i ∈ T z, g z ≠ i.castSucc

theorem Barred.lists (b : Barred G F v k T) :
    Permitted G F v k (fun z => available G v k z \ T z) := by
  intro x e o g h z i n eq
  exact mem_sdiff.mpr ⟨h.free o n eq,fun m => b.avoid x e o g h z i m eq⟩

variable [Fintype V]

theorem Barred.total (b : Barred G F v k T) :
    (∑ z, (available G v k z \ T z).card) + (∑ z, (T z).card) =
    ∑ i ∈ univ.erase k, lack G (v i) := by
  rw [← sum_add_distrib,← available_total]
  exact sum_congr rfl fun z _ => card_sdiff_add_card_eq_card (b.sub z)

theorem Star.barred_cost (s : Star G F v k) (h : Paint G v k u f)
    (ed : F.Adj (v k) u) (out : u ∉ Set.range v) (b : Barred G F v k T) :
    2*Fintype.card V + (exterior F v k f).card + (∑ z, (T z).card) ≤
      2*lack F (v k) + (∑ i ∈ univ.erase k, lack G (v i)) + 5 := by
  rw [← b.total]
  have a := s.list_cost h ed out b.lists
  omega

theorem Star.barred_match {ι : Type*} [Fintype ι] {L M : ι → V}
    (s : Star G F v k) (ed : F.Adj (v k) u) (out : u ∉ Set.range v)
    (b : Barred G F v k T) (m : Family G F (v k) L M)
    (left : ∀ j, G.Adj (L j) u) (right : ∀ j, G.Adj (M j) u) :
    2*Fintype.card V + Fintype.card ι + (∑ z, (T z).card) ≤
      2*lack F (v k) + (∑ i ∈ univ.erase k, lack G (v i)) + 5 := by
  obtain ⟨f,h⟩ := s.paint ed out
  have t := m.cover (exterior F v k f)
    (fun i => s.cover h ed (m.left i) (m.right i) (m.edge i) (left i) (right i))
  exact (Nat.add_le_add_right (Nat.add_le_add_left t _) _).trans (s.barred_cost h ed out b)

end Erdos917.Ray
