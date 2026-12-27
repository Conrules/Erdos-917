import Erdos917.RepresentativeBound

/-!
# Averaging the representative inequality over a shore
-/

namespace Erdos917.Representative
open SimpleGraph Finset
open scoped Classical

theorem row_algebra {h q A d M : ℕ} (raw : (h-A)*(q-d) ≤ M) :
    h*q ≤ M + A*q + h*d := by
  have ha : h ≤ h-A+A := by omega
  have qd : q ≤ q-d+d := by omega
  have l := Nat.mul_le_mul_right q ha
  have r := Nat.mul_le_mul_left (h-A) qd
  have e := Nat.mul_le_mul_right d (Nat.sub_le h A)
  rw [add_mul] at l
  rw [mul_add] at r
  omega

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {a b c : V}
    {A U W : Finset V} {q : ℕ}

theorem aggregate (an : Anchors G a b c U W) (crit : EdgeCritical G 5)
    (le : F ≤ G) (sub : U ⊆ A) (mw : ∀ y ∈ W, ¬ F.Adj b y)
    (iu : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) (iw : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y)
    (rank : q ≤ 2*W.card-lack F b) :
    U.card^2*q ≤ 2*U.card*holes F U W +
      (U.card*((A \ U).card+1)+holes F A (absent F a \ A))*q := by
  let E := absent F a \ A
  have per (s) (hs : s ∈ U) :
      U.card*q ≤ holes F U W + ((A \ U).card+1+lackIn F E s)*q + U.card*lackIn F W s := by
    have h := anchor_product an crit le A mw iu iw s hs
    apply row_algebra
    rw [show (A \ U).card+1+lackIn F E s = (A \ U).card+lackIn F E s+1 by omega]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right rank _)) h
  have full := sum_le_sum per
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at full
  have ext := holes_mono (F := F) le_rfl sub (Subset.refl E)
  unfold holes at ext ⊢
  unfold holes at full
  calc
    _ ≤ 2*U.card*(∑ s ∈ U, lackIn F W s)+
        (U.card*((A \ U).card+1)+(∑ s ∈ U, lackIn F E s))*q := by
      convert full using 1 <;> first | rfl | ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right q (Nat.add_le_add_left ext _)) _

end Erdos917.Representative
