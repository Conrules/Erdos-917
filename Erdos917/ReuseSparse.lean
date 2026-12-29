import Erdos917.ReuseCharge
import Erdos917.FitSplit

/-!
# Combining low rank with sparse exceptions at each vertex
-/

namespace Erdos917.Reuse
open SimpleGraph Finset
open scoped Classical

open Draw Avoiding TraceFit EdgeRows Rooted

variable {V I : Type*} {G : SimpleGraph V} {X Y : Finset V}
  {P : V → V → Prop} {m k t : ℕ} {D : ℝ}


theorem trace_residual (h : TraceBound G X m) (P : V → V → Prop) :
    Residual G X P m := by
  intro S sub priv
  apply h S sub
  intro x hx
  obtain ⟨p,_,good,unique⟩ := priv x hx
  exact ⟨p,good,unique⟩

variable [Fintype V]

/-- Only incidences in the graph are counted as exceptions. -/
noncomputable def missed (G : SimpleGraph V) (P : V → V → Prop) (x : V) :=
  univ.filter fun p => G.Adj p x ∧ ¬ P p x

theorem missed_routes (G : SimpleGraph V) (X Y : Finset V) (P : V → V → Prop) :
    Routes G X Y P (missed G P) := by
  intro x _ y hy h
  obtain ⟨p,off,q,b⟩ := h
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,b.1.2.1,off⟩,off,?_⟩
  exact show y ∈ columns G X Y x p from by
    unfold columns
    simp only [mem_filter]
    exact ⟨hy,q,b⟩

omit [Fintype V] in
theorem cost_mono {B : Finset V} (sub : X ⊆ B) (S : V → Finset V) : cost X S ≤ cost B S :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)

theorem cost_union (dis : Disjoint X Y) (S : V → Finset V) :
    cost X S + cost Y S ≤ cost univ S := by
  unfold cost
  rw [← sum_union dis]
  exact cost_mono (subset_univ _) S

theorem budget {S : V → Finset V} (route : Routes G X Y P S)
    (left : Residual G X P m) (right : TraceBound G Y k) (pos : 0 < D) (t : ℕ) :
    Avoiding.count X Y (Remaining G X Y P) * D^t ≤
      cost X S * D * D^t + m*(Fintype.card V:ℝ)^(t+1) +
        (Fintype.card V:ℝ)^2*(k:ℝ)^(t+1) := by
  have le := mul_le_mul_of_nonneg_right (charge route pos.le) (pow_nonneg pos.le t)
  linarith only [le,frequent_global left right pos t]

theorem combine {Q : V → V → Prop} {R S : V → Finset V} {l r a b : ℕ}
    (cover : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → ∃ p q, Cert G X Y p q x y)
    (fitL : Fits G X P a) (fitR : Fits G Y Q b)
    (rl : Routes G X Y P R) (rr : Routes G Y X Q S)
    (mx : Residual G X P m) (my : Residual G Y Q l)
    (kx : TraceBound G X k) (ky : TraceBound G Y r) (pos : 0 < D) (t : ℕ) :
    Avoiding.count X Y G.Adj * D^t ≤
      (((a:ℝ)+b)*Fintype.card V+(cost X R+cost Y S)*D)*D^t +
        ((m:ℝ)+l)*(Fintype.card V:ℝ)^(t+1) +
        (Fintype.card V:ℝ)^2*((k:ℝ)^(t+1)+(r:ℝ)^(t+1)) := by
  have low := mul_le_mul_of_nonneg_right (split_cost G X Y P Q cover) (pow_nonneg pos.le t)
  have rank : ((pairs G X Y P Q).card:ℝ) ≤ ((a:ℝ)+b)*Fintype.card V := by
    exact_mod_cast pairs_bound fitL fitR
  linarith only [low,budget rl mx ky pos t,budget rr my kx pos t,
    mul_le_mul_of_nonneg_right rank (pow_nonneg pos.le t)]

end Erdos917.Reuse
