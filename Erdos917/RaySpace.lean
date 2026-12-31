import Erdos917.RaySwitch

/-!
# Counting only colors that occur in the chosen deletions
-/

namespace Erdos917.Ray
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {x y z p q u a b c d : V} {i j k l : Fin 4} {f g : V → Fin 5}
    {D X Y R W H S P : Finset V}
    {σ : V → V → Fin 5} {T : V → Finset (Fin 4)}

/-- Every noncentral anchor color actually used by this coloring lies
in the prescribed list at its vertex. -/
def Supported (T : V → Finset (Fin 4)) (k : Fin 4) (f : V → Fin 5) : Prop :=
  ∀ z i, i ≠ k → f z = i.castSucc → i ∈ T z

def Permitted (G F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4)
    (T : V → Finset (Fin 4)) : Prop :=
  ∀ x, F.Adj (v k) x → x ∉ Set.range v → ∀ g, Paint G v k x g → Supported T k g

variable [Fintype V]

noncomputable def space (T : V → Finset (Fin 4)) :=
  (univ : Finset (V × Fin 4)).filter fun q => q.2 ∈ T q.1

theorem mem_space : (z,i) ∈ space T ↔ i ∈ T z := by simp [space]

theorem card_space (T : V → Finset (Fin 4)) :
    (space T).card = ∑ z, (T z).card := by
  simp only [space,card_filter,← univ_product_univ,sum_product]
  apply sum_congr rfl
  intro z _
  rw [← card_filter,filter_mem_eq_inter,univ_inter]

theorem Star.color_space (s : Star G F v k) (h : Paint G v k u f)
    (use : Usable F v k X) (ux : u ∉ X)
    (inside : X ⊆ Y) (main : ∀ z ∈ Y, Main f k z)
    (rows : ∀ x ∈ X, Paint G v k x (σ x))
    (base : Supported T k f) (valid : ∀ x ∈ X, Supported T k (σ x)) :
    Y.card + X.card ≤ ∑ z, (T z).card := by
  let B := (space T).filter fun q => f q.1 = q.2.castSucc
  let D := X.biUnion (changes G k f X σ)
  have by' : Y ⊆ B.image Prod.fst := by
    intro z hz
    obtain ⟨i,n,e⟩ := main z hz
    exact mem_image.mpr ⟨(z,i),mem_filter.mpr ⟨mem_space.mpr (base z i n e),e⟩,rfl⟩
  have b := (card_le_card by').trans card_image_le
  have d : X.card ≤ D.card :=
    (s.response h use ux (fun z m => main z (inside m)) rows).bound
  have sep : Disjoint B D := by
    apply Finset.disjoint_left.mpr
    rintro ⟨p,i⟩ m n
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp n
    exact (mem_changes.mp e).2.2.1 (mem_filter.mp m).2
  have sub : D ⊆ space T := by
    rintro ⟨p,i⟩ n
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp n
    obtain ⟨ne,eq,_⟩ := mem_changes.mp e
    exact mem_space.mpr (valid x hx p i ne eq)
  rw [← card_space]
  apply (Nat.add_le_add b d).trans
  rw [← card_union_of_disjoint sep]
  exact card_le_card (union_subset (filter_subset _ _) sub)

end Erdos917.Ray
