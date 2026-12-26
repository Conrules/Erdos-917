import Erdos917.Multiplicity

/-!
# A finite sampling bound for bridges

Use one of `k` representatives in each row. For any fixed target, at
most one index on each shore collides with its corresponding endpoint.
Summing over both indices gives the bound below, even if different rows
list the same representatives.
-/

namespace Erdos917
open Finset
open scoped Classical

variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {k : ℕ}

/-- The same certificate can be used for all choices of sample indices. -/
def Certified (H : X → Y → Prop) (P : I → Set X) (Q : J → Set Y) (x : X) (y : Y) : Prop :=
  ∃ i j, Bridge (box H (P i) (Q j)) x y

omit [Fintype X] in
theorem collision_le_one (f : Fin k → X) (hf : Function.Injective f) (x : X) :
    (∑ t, if f t = x then 1 else 0) ≤ 1 := by
  rw [sum_boole, Nat.cast_id]
  exact card_le_one.mpr fun _ ht _ hu =>
    hf ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)

omit [Fintype X] [Fintype Y] in
private theorem hits_both (f : Fin k → X) (g : Fin k → Y)
    (hf : Function.Injective f) (hg : Function.Injective g) (x : X) (y : Y) :
    (∑ t, ∑ u, ((if f t = x then 1 else 0) + (if g u = y then 1 else 0))) ≤ 2 * k := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  rw [two_mul]
  exact Nat.add_le_add (by simpa using Nat.mul_le_mul_left k (collision_le_one f hf x))
    (by simpa using Nat.mul_le_mul_left k (collision_le_one g hg y))

theorem sampledBridges (H : X → Y → Prop) (P : I → Set X) (Q : J → Set Y)
    (a : Fin k → I → X) (b : Fin k → J → Y)
    (ha : ∀ t i, a t i ∈ P i) (hb : ∀ u j, b u j ∈ Q j)
    (injA : ∀ i, Function.Injective fun t => a t i)
    (injB : ∀ j, Function.Injective fun u => b u j)
    (T : Finset (X × Y)) (ht : ∀ e ∈ T, Certified H P Q e.1 e.2) :
    k * k * (T.card + missing H) ≤
      (∑ x, ∑ y, (k + hits a x) * (k + hits b y) * gap H x y) + 2 * k * T.card := by
  have cert (e : T) := ht e.val e.property
  unfold Certified at cert
  choose i j hij using cert
  let ok (t u : Fin k) (e : T) := a t (i e) ≠ e.val.1 ∧ b u (j e) ≠ e.val.2
  let pay (t u : Fin k) (e : T) := (if a t (i e) = e.val.1 then 1 else 0) +
      (if b u (j e) = e.val.2 then 1 else 0)
  let m (t u : Fin k) := missing (fun x y => H (augment (a t) x) (augment (b u) y))
  have each (t u : Fin k) : T.card + missing H ≤ m t u + ∑ e, pay t u e := by
    let S := univ.filter (ok t u)
    let R := S.image (fun e : T => e.val)
    have avoid : ∀ e ∈ R, ∃ p q, a t p ≠ e.1 ∧ b u q ≠ e.2 ∧
        Bridge (box H (P p) (Q q)) e.1 e.2 := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      exact ⟨i d,j d,(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,hij d⟩
    have rle := bridgeCount H P Q _ _ (ha t) (hb u) R avoid
    have card : R.card = S.card := card_image_of_injective _ Subtype.val_injective
    have cost : T.card ≤ S.card + ∑ e, pay t u e := by
      calc
        T.card = ∑ _e : T, (1 : ℕ) := by simp
        _ ≤ ∑ e : T, ((if ok t u e then 1 else 0) + pay t u e) := by
          apply sum_le_sum
          intro e _
          unfold ok pay
          by_cases ha' : a t (i e) = e.val.1 <;>
            by_cases hb' : b u (j e) = e.val.2 <;> simp [ha', hb']
        _ = _ := by rw [sum_add_distrib, sum_boole, Nat.cast_id]
    unfold m
    rw [missing_augment]
    omega
  have total := sum_le_sum (s := univ) fun t _ => sum_le_sum (s := univ) fun u _ => each t u
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  have extra : (∑ t, ∑ u, ∑ e, pay t u e) ≤ 2 * k * T.card := by
    calc
      _ = ∑ e, ∑ t, ∑ u, pay t u e := by
        rw [sum_comm (f := fun e t => ∑ u, pay t u e)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ _e : T, 2 * k :=
        sum_le_sum fun e _ => hits_both _ _ (injA (i e)) (injB (j e)) _ _
      _ = _ := by simp [mul_comm]
  rw [mul_assoc, mul_add, mul_add, ← sum_missing_augment H a b]
  exact total.trans (Nat.add_le_add_left extra _)

end Erdos917
