import Erdos917.ProfileIncidence
import Erdos917.RegionBook

/-!
# Testing fixed vertices before choosing the three independent parts
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d : ℕ} {q θ β δ E : ℝ}
  {F : V → V → V → Fin 5} {f : V → Fin 5}

/-- Both principal color rules, including when a tested point happens
to coincide with an endpoint. -/
def Follows (G : SimpleGraph V) (x y : V) (f : V → Fin 5) (z : V) : Prop :=
  (G.Adj z x → f z = 1 ∨ f z = 2) ∧ (G.Adj z y → f z = 0 ∨ f z = 2)

def lostTest (G : SimpleGraph V) (r : ℕ) (F : V → V → V → Fin 5)
    (z : V) (e : V × V) : Prop :=
  Dye G e.1 e.2 r (F e.1 e.2) ∧ ¬Follows G e.1 e.2 (F e.1 e.2) z

def Stable (G : SimpleGraph V) (R : Finset V) (r s : ℕ) (F : V → V → V → Fin 5)
    [Fintype V] : Prop :=
  ∀ z ∈ R, tally univ (lostTest G r F z) ≤ s

theorem lost_row (G : SimpleGraph V) (r : ℕ) (F : V → V → V → Fin 5)
    (S : Finset V) (e : V × V) :
    tally S (fun z => lostTest G r F z e) ≤ 2*r+2 := by
  let f := F e.1 e.2
  by_cases h : Dye G e.1 e.2 r f
  · have a : tally S (fun z => z = e.1 ∨ z = e.2) ≤ 2 := by
      rw [tally_filter]
      apply le_trans _ (show ({e.1,e.2} : Finset V).card ≤ 2 from
        (card_insert_le _ _).trans (by simp))
      apply card_le_card
      intro z m
      simpa only [mem_insert,mem_singleton] using (mem_filter.mp m).2
    apply le_trans _ (Nat.add_le_add (h.few S) a)
    apply tally_cover
    intro z _ miss
    by_cases o : z = e.1 ∨ z = e.2
    · exact .inr o
    · exact .inl fun t => miss.2 (t (fun m => o (.inl m)) (fun m => o (.inr m)))
  · suffices a : (S.filter fun z => lostTest G r F z e) = ∅ by
      rw [tally_filter,a,card_empty]
      exact Nat.zero_le _
    exact eq_empty_of_forall_notMem fun z hz => h (mem_filter.mp hz).2.1

variable [Fintype V]

theorem stable_exists (G : SimpleGraph V) (r s : ℕ) (F : V → V → V → Fin 5) :
    ∃ R : Finset V, Stable G R r s F ∧
      (Fintype.card V - R.card) * (s+1) ≤ Fintype.card V^2*(2*r+2) := by
  let R := univ.filter fun z : V => tally univ (lostTest G r F z) ≤ s
  let D := (univ : Finset V) \ R
  refine ⟨R,fun z hz => (mem_filter.mp hz).2,?_⟩
  have eq : D.card = Fintype.card V - R.card := by
    rw [show D = univ \ R from rfl,card_sdiff_of_subset (subset_univ R),card_univ]
  rw [← eq]
  have low (z : V) (hz : z ∈ D) : s+1 ≤ tally univ (lostTest G r F z) := by
    exact lt_of_not_ge fun ok => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,ok⟩)
  calc
    _ = ∑ _ ∈ D, (s+1) := by simp
    _ ≤ ∑ z ∈ D, tally univ (lostTest G r F z) := sum_le_sum low
    _ = ∑ e : V × V, tally D (fun z => lostTest G r F z e) := tally_flip _ _ _
    _ ≤ ∑ _ : V × V, (2*r+2) := sum_le_sum fun e _ => lost_row G r F D e
    _ = _ := by simp [pow_two]

end Erdos917.Profile
