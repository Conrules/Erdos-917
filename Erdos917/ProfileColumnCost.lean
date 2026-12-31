import Erdos917.ProfileRowMass

/-!
# A reversal count conditional on adjacency to a specified column
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L P Q X Y X₀ Y₀ : Finset V} {u v x y z p a b : V}
  {r k h s n d α μ : ℕ} {q θ β δ E τ η : ℝ}
  {w : V} {F : V → V → V → Fin 5} {f : V → Fin 5}
  {Ω : ℝ} {κ ν : ℕ}
  {D H X₁ Y₁ : Finset V} {i j : Fin 5} {M m l t g : ℝ}
  {T : Finset (V × V)} {K : Finset V} {ω : V × V → ℝ} {ϕ : V → ℝ}
  {Z : V → Finset V} {L₀ : V → Prop}

theorem Ballots.joint_loss (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X)
    (pr : p ∈ R) (wr : w ∈ R) (ww : w ∈ W) (pw : G.Adj p w) (pv : G.Adj p v)
    (η : ℝ) :
    ((heavyRows G A F T ω η v ∩ hits G A w ∩ hits G A p).card : ℝ)*η ≤ 2*δ := by
  let H := heavyRows G A F T ω η v ∩ hits G A w ∩ hits G A p
  let fail (u : V) (t : V × V) := ¬ Follows G t.1 t.2 (F t.1 t.2) u
  have inc : H ⊆ A := inter_subset_right.trans hits_sub
  have cap (u : V) (um : u ∈ R) : (∑ x ∈ H, rowMass T ω (fail u) x) ≤ δ :=
    (row_mass_cap b.rectangle b.pos (fail u) inc).trans (b.loss _ um)
  have bound (x : V) (m : x ∈ H) :
      η ≤ rowMass T ω (fail p) x + rowMass T ω (fail w) x := by
    obtain ⟨j,px⟩ := mem_inter.mp m
    obtain ⟨fr,wx⟩ := mem_inter.mp j
    refine (mem_filter.mp fr).2.trans (b.row_cover x ?_)
    intro t tm eq h
    by_contra! no
    obtain ⟨ax,yw⟩ := mem_product.mp (b.rectangle tm)
    exact e.incompatible ax (sub yw) (sub ww) (b.color _ tm) pw pv h.2
      (eq.symm ▸ (hits_iff.mp px).2.symm) (eq.symm ▸ (hits_iff.mp wx).2.symm)
      (not_not.mp no.1) (not_not.mp no.2)
  have val := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at val
  rw [two_mul]
  exact val.trans (add_le_add (cap p pr) (cap w wr))

theorem Ballots.column_price (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X)
    (pr : p ∈ R) (wr : w ∈ R) (ww : w ∈ W) (pw : G.Adj p w) (pv : G.Adj p v)
    (hp : 0 < η) :
    columnFrequency G A F T ω η w v ≤ (A.card:ℝ)-(hits G A p).card+2*δ/η := by
  let J := heavyRows G A F T ω η v ∩ hits G A w
  have inc : J ⊆ A := inter_subset_right.trans hits_sub
  have val := (le_div_iff₀ hp).mpr (b.joint_loss e sub pr wr ww pw pv η)
  have eq : ((J \ hits G A p).card:ℝ) + (J ∩ hits G A p).card = J.card :=
    by exact_mod_cast card_sdiff_add_card_inter J (hits G A p)
  have sz : ((J \ hits G A p).card:ℝ) ≤ A.card-(hits G A p).card := by
    rw [←Nat.cast_sub (card_le_card hits_sub),←card_sdiff_of_subset hits_sub]
    exact Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff inc (Subset.refl _)))
  change (J.card:ℝ) ≤ _
  rw [←eq]
  exact add_le_add sz val

end Erdos917.Profile
