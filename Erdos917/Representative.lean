import Erdos917.Holes

/-!
# Keeping one representative and only the witness sets that miss it

In the kernel calculation, set one designated row and its nonneighbor
columns to zero. If a left witness contains the designated row, a
second nonzero entry of the target row would close a four-cycle.
The other left witnesses are counted explicitly.
-/

namespace Erdos917.Representative
open Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y]
    {H : X → Y → Prop} {P : I → Set X} {Q : J → Set Y}
    {s x : X} {y : Y}

theorem one_entry (h : Certified H P Q x y) (w : X → Y → ℚ)
    (rows : ∀ u j, ∑ v ∈ univ.filter (· ∈ Q j), w u v = 0)
    (cols : ∀ i, s ∉ P i → ∀ v, ∑ u ∈ univ.filter (· ∈ P i), w u v = 0)
    (off : ∀ u v, ¬ H u v → w u v = 0)
    (row : ∀ v, w s v = 0) (bad : ∀ v, ¬ H s v → ∀ u, w u v = 0) :
    w x y = 0 := by
  by_cases same : s = x
  · exact same ▸ row y
  by_cases hit : H s y
  · obtain ⟨i,j,bridge⟩ := h
    by_cases mem : s ∈ P i
    · have total := rows x j
      rw [sum_eq_single_of_mem y (mem_filter.mpr ⟨mem_univ _,bridge.1.2.1⟩)] at total
      · exact total
      intro v hv ne
      by_cases a : H x v
      · by_cases b : H s v
        · have incl := (mem_filter.mp hv).2
          exact False.elim (bridge.noRectangle same ne
            ⟨bridge.1.1,incl,a⟩ ⟨mem,incl,b⟩ ⟨mem,bridge.1.2.1,hit⟩)
        exact bad v b x
      exact off x _ a
    exact bridge.zero_flow w (fun u => rows u j) (cols i mem) off
  exact bad y hit x

theorem singleton_sum {Z : Type*} [Fintype Z] (f : Z → ℚ) (z : Z) :
    (∑ u ∈ univ.filter (· ∈ ({z} : Set Z)), f u) = f z := by
  rw [show univ.filter (· ∈ ({z} : Set Z)) = {z} by ext; simp, sum_singleton]

variable [Fintype I] [Fintype J]

theorem product (cert : ∀ x y, H x y → Certified H P Q x y) (s : X) :
    (Fintype.card X - (Fintype.card {i : I // s ∉ P i}+1)) *
      (Fintype.card Y - (Fintype.card J + Fintype.card {v : Y // ¬ H s v})) ≤
        missing H := by
  let L : Option {i : I // s ∉ P i} → Set X
    | none => {s}
    | some i => P i.val
  let R : J ⊕ {v : Y // ¬ H s v} → Set Y
    | .inl j => Q j
    | .inr v => {v.val}
  have left := probeKer.lower L (fun _ _ => 1)
  have right := probeKer.lower R (fun _ _ => 1)
  rw [Fintype.card_option] at left
  rw [Fintype.card_sum] at right
  apply (Nat.mul_le_mul left right).trans
  apply probe_product
  intro w rows cols off x y
  simp only [one_mul] at rows cols
  by_cases edge : H x y
  · refine one_entry (s := s) (cert x y edge) w
      (fun u j => rows u (.inl j)) (fun i hi v => cols (some ⟨i,hi⟩) v) off ?_ ?_
    · intro v
      rw [← singleton_sum (fun u => w u v) s]
      exact cols none v
    intro v hv u
    rw [← singleton_sum (w u) v]
    exact rows u (.inr ⟨v,hv⟩)
  exact off _ _ edge

end Erdos917.Representative
