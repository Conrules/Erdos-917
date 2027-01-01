import Erdos917.ProfileSpineColumn
import Erdos917.ProfileSpineCharge
import Erdos917.ProfileSpineShore

/-!
# The three incidence sums for a variable last point
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

open SimpleGraph Region

variable {V : Type*} {G : SimpleGraph V}
  {A B C O U W R L T : Finset V} {u v x y z p b : V}
  {r k d i j ℓ t h n : ℕ} {q β : ℝ} {w : ℕ → V} {f : V → Fin 5}

noncomputable def along (G : SimpleGraph V) (U : Finset V) (ℓ : ℕ) (w : ℕ → V) : ℝ :=
  ∑ i ∈ range (ℓ+1), ((hits G U (w i)).card:ℝ)

theorem Spine.A_sum (a : Spine G B C y b ℓ w)
    (s : Probe G A B C O R q β r d) (ok : WideReady G A (B ∪ C) R r k)
    (pr : p ∈ R) (yp : G.Adj y p) (zp : G.Adj z p) (zb : G.Adj z b) (zc : z ∈ C)
    (high : A.card*(1-β) ≤ ((hits G A p).card:ℝ)) (cap : ℓ+3 ≤ k)
    (lost : tally A (fun x => Fails G r (fixedList w ℓ p) x z) ≤ t) :
    along G A ℓ w + (hits G A z).card + (hits G A p).card ≤
      ((ℓ:ℝ)+1)*A.card + ((ℓ:ℝ)+2)*r + t := by
  have count := charge_omission_sum (show 1 ≤ ℓ+1 by omega) G A (extendLine w ℓ z) p
    (fun x => Fails G r (fixedList w ℓ p) x z)
    (fun _ xm => a.full_row s yp zp zb zc high xm)
  rw [extended_sum] at count
  have few := sum_le_sum (s := range (ℓ+1+1)) fun _ hi =>
    a.few_rows s ok pr yp zp zb zc cap (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_const,card_range,smul_eq_mul] at few
  have upper := count.trans (Nat.add_le_add (Nat.add_le_add_left few _) lost)
  unfold along
  exact_mod_cast upper

theorem Spine.degree_lower (a : Spine G B C y b ℓ w)
    (s : Parts G A B C O q β r) (zc : z ∈ C) :
    ((ℓ:ℝ)+2)*(A.card*(1+q)+r) <
      along G A ℓ w + along G B ℓ w + along G C ℓ w +
        (hits G A z).card + (hits G B z).card := by
  have each (i : ℕ) (_ : i ∈ range (ℓ+1)) :
      A.card*(1+q)+r < ((hits G A (w i)).card:ℝ) +
        (((hits G B (w i)).card:ℝ)+(hits G C (w i)).card) := by
    have h := s.deg_T (a.inside i)
    rwa [parts_union s,Nat.cast_add] at h
  have e := sum_lt_sum_of_nonempty
    (show (range (ℓ+1)).Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos ℓ)⟩) each
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    sum_add_distrib,sum_add_distrib] at e
  unfold along
  linarith only [e,s.flip.deg_B zc]

theorem Spine.T_sum (a : Spine G B C y b ℓ w) (e : Terminal G B C W y b ℓ r h)
    (s : Parts G A B C O q β r) (wc : W ⊆ C) (narrow : W.card ≤ h*t)
    (few : (hits G (before G B C y ℓ) z).card ≤ t) :
    along G B ℓ w + along G C ℓ w + (hits G B z).card + W.card ≤
      2*A.card*(1+2*q) + ((ℓ:ℝ)+1)*t := by
  have l : along G B ℓ w + (hits G B z).card ≤ 2*(B.card:ℝ)+t := by
    unfold along
    exact_mod_cast a.B_sum s few
  have m : along G C ℓ w + W.card ≤ 2*(C.card:ℝ)+(ℓ:ℝ)*t := by
    unfold along
    exact_mod_cast a.C_sum e s wc narrow
  linarith only [l,m,s.side,s.other]

theorem Spine.at_least_two (a : Spine G B C y b ℓ w)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (yp : G.Adj y p) (zm : z ∈ hits G C p) (zb : G.Adj z b)
    (high : A.card*(1-β) ≤ ((hits G A p).card:ℝ)) : 2 ≤ ℓ := by
  by_contra! short
  have same : y = b := by
    have zero : ℓ = 0 := by have := a.even s.parts; omega
    rw [← a.first,← a.last,zero]
  have yz : G.Adj y z := same.symm ▸ zb.symm
  have upper : ((hits G A p ∩ hits G A z).card:ℝ) ≤ r :=
    Nat.cast_le.mpr (s.triangle pr (hits_iff.mpr ⟨a.beginB,yp⟩) zm yz)
  have inter := meet_size (B := A) (U := hits G A p) (W := hits G A z) hits_sub hits_sub
  linarith only [inter,upper,s.parts.flip.BA_degree (hits_sub zm),high]

end Erdos917.Profile
