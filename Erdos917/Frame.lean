import Erdos917.Forced

/-!
# Deletions at a four-clique with retained centers

A center is an anchor whose three edges to the other anchors
survived the trimming step. A four-clique of the original graph
with five retained edges has two such centers. The sixth edge
need not survive.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G F : SimpleGraph V} {v : Fin 4 → V}
    {i j k : Fin 4} {x y : V} {f : V → Fin 5}

def Center (F : SimpleGraph V) (v : Fin 4 → V) (k : Fin 4) : Prop :=
  ∀ j, k ≠ j → F.Adj (v k) (v j)

structure FourFrame (G F : SimpleGraph V) (v : Fin 4 → V) : Prop where
  clique : ∀ i j, i ≠ j → G.Adj (v i) (v j)
  choose : ∀ i, ∃ k, k ≠ i ∧ Center F v k

theorem FourFrame.inj (r : FourFrame G F v) : Function.Injective v :=
  fun i j eq => by_contra fun ne => (r.clique i j ne).ne eq

theorem frame_of_two (clique : ∀ i j, i ≠ j → G.Adj (v i) (v j))
    (hi : Center F v i) (hj : Center F v j) (ne : i ≠ j) : FourFrame G F v := by
  refine ⟨clique,fun u => ?_⟩
  by_cases h : i = u
  · exact ⟨j,by subst u; exact ne.symm,hj⟩
  exact ⟨i,h,hi⟩

theorem FourFrame.not_two (r : FourFrame G F v) (hk : Center F v k) :
    ¬TwoOn G (F.neighborSet (v k)) := by
  intro low
  have big : 2 < (univ.erase k).card := by simp
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  exact low.link_independent (hk a (mem_erase.mp ha).1.symm)
    _ (hk b (mem_erase.mp hb).1.symm) (r.clique a b ab)
    _ (hk c (mem_erase.mp hc).1.symm) (r.clique a c ac) (r.clique b c bc)

theorem FourFrame.anchor_colors (r : FourFrame G F v)
    (hx : x ∉ Set.range v) (hf : ProperOff G (v k) x f) :
    Function.Injective (f ∘ v) := by
  intro a b eq
  by_contra ne
  have ok (j) : v j ≠ x := fun h => hx ⟨j,h⟩
  by_cases e : a = k
  · subst a
    exact hf.validAt ⟨fun h => ne (r.inj h.symm),ok b⟩ (r.clique b k (Ne.symm ne)) eq.symm
  exact hf.validAt ⟨fun h => e (r.inj h),ok a⟩ (r.clique a b ne) eq

/-- Every surviving neighbor other than the deleted target uses a
color represented on another anchor. -/
theorem FourFrame.palette (r : FourFrame G F v) (nar : Narrow G F) (le : F ≤ G)
    (hk : Center F v k) (hx : x ∉ Set.range v)
    (edge : F.Adj (v k) x) (hf : ProperOff G (v k) x f)
    (hy : F.Adj (v k) y) (ne : y ≠ x) :
    ∃ j, k ≠ j ∧ f y = f (v j) := by
  have miss := (nar (v k)).resolve_left (r.not_two hk) x edge f hf
  unfold Full at miss
  push Not at miss
  obtain ⟨d,dk,avoid⟩ := miss
  let S := univ.image (f ∘ v)
  have size : S.card = 4 := by
    unfold S
    rw [card_image_of_injective _ (r.anchor_colors hx hf)]
    simp
  have off : d ∉ S := by
    intro h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    by_cases e : k = j
    · subst j
      exact dk eq.symm
    exact avoid _ (hk j e) (fun h' => hx ⟨j,h'⟩) eq
  have all : insert d S = univ := eq_univ_of_card _ (by rw [card_insert_of_notMem off,size]; simp)
  have mem : f y ∈ S :=
    (mem_insert.mp (show f y ∈ insert d S by rw [all]; exact mem_univ _)).resolve_left
      (avoid y hy ne)
  obtain ⟨j,_,eq⟩ := mem_image.mp mem
  refine ⟨j,?_,eq.symm⟩
  rintro rfl
  exact hf.validAt ⟨hy.ne.symm,ne⟩ (le hy.symm) eq.symm

/-- Every nonexceptional vertex hitting the three required anchors
must take the color of the remaining anchor. -/
theorem FourFrame.fixed (r : FourFrame G F v) (nar : Narrow G F) (le : F ≤ G)
    (hk : Center F v k) (hx : x ∉ Set.range v)
    (edge : F.Adj (v k) x) (hf : ProperOff G (v k) x f) (ki : k ≠ i)
    (sees : ∀ j, j ≠ i → F.Adj (v j) y) (ne : y ≠ x) : f y = f (v i) := by
  obtain ⟨j,_,eq⟩ := r.palette nar le hk hx edge hf (sees k ki) ne
  have e : j = i := by
    by_contra h
    exact hf.validAt ⟨(sees k ki).ne.symm,ne⟩ (le (sees j h).symm) eq
  exact e ▸ eq

end Erdos917
