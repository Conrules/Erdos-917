import Erdos917.ColumnFragments

/-!
# At most one row meets both sides of a separating cut
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  {S T : Finset Y}

noncomputable def hitRows (M : Y → Finset X) (U : Finset X) (S : Finset Y) :=
  S.biUnion fun w => M w ∩ U

theorem hitRows_sub (M : Y → Finset X) (U : Finset X) (S : Finset Y) :
    hitRows M U S ⊆ U := biUnion_subset.mpr fun _ _ => inter_subset_right

theorem hitRows_mono (M : Y → Finset X) (U : Finset X) (sub : S ⊆ T) :
    hitRows M U S ⊆ hitRows M U T := by
  intro x hx
  obtain ⟨w,hw,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨w,sub hw,h⟩

theorem hitRows_one (M : Y → Finset X) (U : Finset X) (hy : y ∈ S) :
    M y ∩ U ⊆ hitRows M U S :=
  fun _ h => mem_biUnion.mpr ⟨y,hy,h⟩

theorem Cut.hit_side (c : Cut N U Q y x L R) (mn : ∀ w, M w ⊆ N w)
    (sq : S ⊆ Q) :
    hitRows M U (S.filter R) ∩ hitRows M U (S.filter fun w => ¬R w) ⊆ {x} := by
  intro v hv
  apply mem_singleton.mpr
  by_contra ne
  obtain ⟨l,r⟩ := mem_inter.mp hv
  obtain ⟨a,ma,va⟩ := mem_biUnion.mp l
  obtain ⟨b,mb,vb⟩ := mem_biUnion.mp r
  obtain ⟨ha,ra⟩ := mem_filter.mp ma
  obtain ⟨hb,rb⟩ := mem_filter.mp mb
  obtain ⟨am,vu⟩ := mem_inter.mp va
  have la := c.agree v vu a (sq ha) (mn a am) (.inl ne)
  have lb := c.agree v vu b (sq hb) (mn b (mem_inter.mp vb).1) (.inl ne)
  exact rb (lb.mp (la.mpr ra))

theorem Cut.hit_sum (c : Cut N U Q y x L R) (mn : ∀ w, M w ⊆ N w)
    (sq : S ⊆ Q) :
    (hitRows M U (S.filter R)).card + (hitRows M U (S.filter fun w => ¬ R w)).card ≤
      (hitRows M U S).card + 1 := by
  rw [← card_union_add_card_inter]
  have eq : hitRows M U (S.filter R) ∪ hitRows M U (S.filter fun w => ¬R w) =
      hitRows M U S := by
    unfold hitRows
    rw [← union_biUnion,filter_union_filter_not_eq]
  rw [eq]
  exact Nat.add_le_add_left (by simpa only [card_singleton] using card_le_card (c.hit_side mn sq)) _

theorem cutClass_split (large : 1 < (S.image (cutClass N U Q)).card) :
    ∃ y x L R, Cut N U Q y x L R ∧ (∃ a ∈ S, R a) ∧ (∃ b ∈ S, ¬R b) := by
  obtain ⟨a,ma,b,mb,ne⟩ := one_lt_card.mp large
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ma
  obtain ⟨w,hw,rfl⟩ := mem_image.mp mb
  have no : ¬Together N U Q v w := fun h => ne h.class_eq
  unfold Together at no
  push Not at no
  obtain ⟨y,x,L,R,c,diff⟩ := no
  refine ⟨y,x,L,R,c,?_⟩
  rcases diff with ⟨rv,nw⟩|⟨nv,rw⟩
  · exact ⟨⟨v,hv,rv⟩,w,hw,nw⟩
  exact ⟨⟨w,hw,rw⟩,v,hv,nv⟩

end Erdos917.ColumnElim