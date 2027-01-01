import Erdos917.ProfileSpine

/-!
# Constructing a short path with many possible final edges
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

theorem Reaches.add (e : Reaches G T y b ℓ) (ut : u ∈ T) (bu : G.Adj b u) :
    Reaches G T y u (ℓ+1) := by
  obtain ⟨hy,hb,a,rfl⟩ := e
  have adj : (G.induce (T : Set V)).Adj ⟨b,hb⟩ ⟨u,ut⟩ := bu
  exact ⟨hy,ut,a.append (Walk.cons adj Walk.nil),by simp⟩

theorem ShorePath.reaches (a : ShorePath G B C y z ℓ w) :
    Reaches G (B ∪ C) y z ℓ := by
  have every : ∀ i ≤ ℓ, Reaches G (B ∪ C) y (w i) i := by
    intro i hi
    induction i with
    | zero =>
      rw [a.first]
      have yt := mem_union_left C a.beginB
      exact ⟨yt,yt,Walk.nil,rfl⟩
    | succ i ih => exact (ih (by omega)).add (a.inside _) (a.step i hi)
  simpa only [a.last] using every ℓ le_rfl

theorem Parts.rich_terminal (s : Parts G A B C O q β r) (sub : W ⊆ C)
    (mass : A.card*q < (W.card:ℝ))
    (cost : (B.card:ℝ)*n ≤ (A.card*q)^2) :
    ∃ b ∈ B, n < (hits G W b).card := by
  by_contra! low
  have upper : between G B W ≤ (B.card:ℝ)*n := by
    have e := sum_le_sum (s := B) (fun b bm =>
      show ((hits G W b).card:ℝ) ≤ n from Nat.cast_le.mpr (low b bm))
    rwa [sum_const,nsmul_eq_mul] at e
  have lower : (W.card:ℝ)*(A.card*q) ≤ between G W B := by
    have e := sum_le_sum (s := W) (fun z zm =>
      show A.card*q ≤ ((hits G B z).card:ℝ) from
        (le_add_of_nonneg_right (Nat.cast_nonneg r)).trans (s.flip.BC_degree (sub zm)).le)
    rwa [sum_const,nsmul_eq_mul] at e
  rw [between_swap] at lower
  rw [sq] at cost
  exact (mul_lt_mul_of_pos_right mass (mul_pos s.pos s.q0)).not_ge
    (lower.trans (upper.trans cost))

theorem Parts.start_spine (s : Parts G A B C O q β r)
    (small : vacancies G B C ≤ (A.card:ℝ)^2*q)
    (budget : 2*((B ∪ C).card:ℝ) ≤ k*(A.card*q))
    (pos : 1 ≤ h) (cost : (B.card:ℝ)*↑(2*r*h^k) ≤ (A.card*q)^2)
    (yb : y ∈ B) (sub : W ⊆ C) (mass : A.card*q < (W.card:ℝ)) :
    ∃ i ≤ k, ∃ u w, Spine G B C y u i w ∧ Terminal G B C W y u i r h := by
  obtain ⟨b,bb,big⟩ := s.rich_terminal sub mass cost
  obtain ⟨z,zm⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨zw,zb⟩ := hits_iff.mp zm
  obtain ⟨ℓ,w,a⟩ := (s.joined small yb (sub zw)).shortest yb (sub zw)
  have len : ℓ+1 ≤ k := by have := a.test_size s budget; omega
  have e := a.reaches.add (mem_union_left C bb) zb
  have many := lt_of_le_of_lt (Nat.mul_le_mul_left (2*r) (Nat.pow_le_pow_right pos len)) big
  obtain ⟨i,il,u,w,hit⟩ := e.descend yb bb pos many
  exact ⟨i,il.trans len,u,w,hit⟩

end Erdos917.Profile
