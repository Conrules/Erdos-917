import Erdos917.ProfileSpine

/-!
# Parity and visits along the fixed part of the path
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Spine.shore (a : Spine G B C y b ℓ w)
    (s : Parts G A B C O q β r) (hi : i ≤ ℓ) :
    (i%2 = 0 ∧ w i ∈ B) ∨ (i%2 = 1 ∧ w i ∈ C) := by
  induction i with
  | zero => exact .inl ⟨rfl, a.first.symm ▸ a.beginB⟩
  | succ i ih =>
    have e := a.step i hi
    rcases ih (by omega) with ⟨hi',hb⟩|⟨hi',hc⟩
    · exact .inr ⟨by omega,(mem_union.mp (a.inside (i+1))).resolve_left
        (fun h => s.middle _ hb _ h e)⟩
    · exact .inl ⟨by omega,(mem_union.mp (a.inside (i+1))).resolve_right
        (fun h => s.right _ hc _ h e)⟩

theorem Spine.even (a : Spine G B C y b ℓ w)
    (s : Parts G A B C O q β r) : ℓ%2 = 0 := by
  rcases a.shore s (le_refl ℓ) with ⟨h,_⟩|⟨_,h⟩
  · exact h
  · rw [a.last] at h
    exact (disjoint_left.mp s.shore_disjoint a.endB h).elim

theorem Spine.hit_parity (a : Spine G B C y b ℓ w)
    (s : Parts G A B C O q β r) (ut : u ∈ B ∪ C)
    (hi : i ≤ ℓ) (hu : G.Adj u (w i)) : i%2 = if u ∈ B then 1 else 0 := by
  split_ifs with h
  · exact ((a.shore s hi).resolve_left (fun t => s.middle _ h _ t.2 hu)).1
  · exact ((a.shore s hi).resolve_right
      (fun t => s.right _ ((mem_union.mp ut).resolve_left h) _ t.2 hu)).1

theorem Spine.visits (a : Spine G B C y b ℓ w)
    (s : Parts G A B C O q β r) (ut : u ∈ B ∪ C) :
    ((range (ℓ+1)).filter fun i => G.Adj u (w i)).card ≤ 2 := by
  by_contra! many
  obtain ⟨i,im,j,jm,k,km,ij,ik,jk⟩ := two_lt_card.mp many
  simp only [mem_filter,mem_range,Nat.lt_succ_iff] at im jm km
  have gap := a.shortcut u ut
  have := gap i j jm.1 im.2 jm.2
  have := gap i k km.1 im.2 km.2
  have := gap j i im.1 jm.2 im.2
  have := gap j k km.1 jm.2 km.2
  have := gap k i im.1 km.2 im.2
  have := gap k j jm.1 km.2 jm.2
  have := a.hit_parity s ut im.1 im.2
  have := a.hit_parity s ut jm.1 jm.2
  have := a.hit_parity s ut km.1 km.2
  omega


theorem Spine.one_late (a : Spine G B C y b ℓ w) (s : Parts G A B C O q β r)
    (ub : u ∈ B) (late : ¬Earlier G (B ∪ C) y ℓ u) :
    ((range (ℓ+1)).filter fun i => G.Adj u (w i)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i im j jm
  simp only [mem_filter,mem_range,Nat.lt_succ_iff] at im jm
  have x : ¬ i+1 < ℓ := fun h => late (a.near i h u ub im.2)
  have q₁ : i ≠ ℓ := by
    rintro rfl
    exact s.middle _ ub _ (a.last.symm ▸ a.endB) im.2
  have y' : ¬ j+1 < ℓ := fun h => late (a.near j h u ub jm.2)
  have q₂ : j ≠ ℓ := by
    rintro rfl
    exact s.middle _ ub _ (a.last.symm ▸ a.endB) jm.2
  omega

end Erdos917.Profile
