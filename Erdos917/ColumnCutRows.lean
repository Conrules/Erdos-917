import Erdos917.ColumnCutSplit

/-!
# The number of rows required by a family of distinct cut classes
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

variable {X Y I J : Type*} {N A M W : Y → Finset X} {U : Finset X}
  {P : I → Finset X} {Q : Finset Y} {D : J → Finset Y}
  {i : I} {j : J} {y : Y} {x : X} {L : X → Prop} {R : Y → Prop}
  {h k m n : ℕ}
  {S T : Finset Y}

theorem cutClass_rows (mn : ∀ w, M w ⊆ N w)
    (sq : S ⊆ Q) (pos : S.Nonempty)
    (big : ∀ y ∈ S, k+1 ≤ (M y ∩ U).card) :
    k*(S.image (cutClass N U Q)).card+1 ≤ (hitRows M U S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : (S.image (cutClass N U Q)).card ≤ 1
    · obtain ⟨a,ha⟩ := pos
      have h := Nat.mul_le_mul_left k small
      rw [mul_one] at h
      exact (Nat.add_le_add_right h 1).trans ((big a ha).trans (card_le_card (hitRows_one M U ha)))
    obtain ⟨y,x,L,R,c,⟨a,ha,ra⟩,⟨b,hb,rb⟩⟩ := cutClass_split (lt_of_not_ge small)
    let V := S.filter R
    let Z := S.filter (fun w => ¬R w)
    have vs : V ⊂ S := filter_ssubset.mpr ⟨b,hb,rb⟩
    have zs : Z ⊂ S := filter_ssubset.mpr ⟨a,ha,not_not.mpr ra⟩
    have l := ih V vs (vs.1.trans sq) ⟨a,mem_filter.mpr ⟨ha,ra⟩⟩
      (fun w hw => big w (vs.1 hw))
    have r := ih Z zs (zs.1.trans sq) ⟨b,mem_filter.mpr ⟨hb,rb⟩⟩
      (fun w hw => big w (zs.1 hw))
    have union : V ∪ Z = S := filter_union_filter_not_eq _ _
    have bound : (S.image (cutClass N U Q)).card ≤
        (V.image (cutClass N U Q)).card + (Z.image (cutClass N U Q)).card := by
      rw [← union,image_union]
      exact card_union_le _ _
    have h := Nat.mul_le_mul_left k bound
    rw [Nat.mul_add] at h
    have cap : (hitRows M U V).card+(hitRows M U Z).card ≤ (hitRows M U S).card+1 :=
      c.hit_sum mn sq
    omega

theorem fragments_use (mn : ∀ w, M w ⊆ N w)
    (high : ∀ y ∈ Q, (A y ∩ U).Nonempty → k+1 ≤ (M y ∩ U).card) :
    k*fragments N A U Q ≤ (hitRows M U Q).card-(k+1) := by
  let S := Q.filter fun w => (A w ∩ U).Nonempty
  let T := S.image (cutClass N U Q)
  have same : activeColors A U Q (cutClass N U Q) = T := by
    ext w
    simp only [activeColors,T,S,mem_image]
  rw [fragments,same]
  by_cases pos : S.Nonempty
  · have sq : S ⊆ Q := filter_subset _ _
    have bound : k*T.card+1 ≤ (hitRows M U Q).card :=
      (cutClass_rows mn sq pos (fun y hy => high y (sq hy) (mem_filter.mp hy).2)).trans
        (card_le_card (hitRows_mono M U sq))
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  have empty : S = ∅ := not_nonempty_iff_eq_empty.mp pos
  simp [T,empty]

end Erdos917.ColumnElim
