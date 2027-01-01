import Erdos917.ColumnTwin
import Erdos917.ColumnSquareLog

/-!
# A necessary two-sided conflict pattern in the square-log range
-/

namespace Erdos917.ColumnElim
open Finset Module Submodule
open scoped Classical

open Real Filter Variation Avoiding Rooted TraceFit SimpleGraph
variable {A : ∀ n : ℕ, SimpleGraph (Fin n)}
  {D : ∀ n : ℕ, Finset (Fin n)} {m : ℕ → ℕ} {ε L η : ℝ}
variable {n : ℕ}

noncomputable def window (ε : ℝ) := (ε/18)^3/6

noncomputable def spanFactor (ε : ℝ) := max 1 (3/window ε)

def Pattern (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (m : ℕ) (ε η : ℝ) : Prop :=
  ∃ U ⊆ univ \ B, ∃ W ⊆ univ \ B,
    Twin G U W B (30*m) (window ε) (spanFactor ε) (√(n:ℝ)) (exp (η*log n))

theorem twin_limit (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (few : ∀ θ : ℝ, 0 < θ → ∀ᶠ n in atTop, ((D n).card:ℝ) ≤ θ*n)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (D n)) (m n))
    (small : SquareLog m) (he : 0 < ε) (hp : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (1/4+ε)*(n:ℝ)^2 ≤ ((A n).edgeSet.ncard:ℝ) →
      Pattern (A n) (D n) (m n) ε η := by
  let δ := window ε
  let L := spanFactor ε
  have pos : 0 < δ := by unfold δ window; positivity
  have hL : 1 ≤ L := le_max_left _ _
  have wide : 3 ≤ L*δ := (div_le_iff₀ pos).mp (le_max_right _ _)
  obtain ⟨k,hk⟩ := exists_nat_gt (8/δ)
  have big := ((div_lt_iff₀ pos).mp hk).le
  have kp : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  obtain ⟨N,hn⟩ := exists_nat_gt (1/δ)
  filter_upwards [crit,low,few δ pos,few (δ/(8*((k:ℝ)+2))) (by positivity),
    small.sublinear (δ/8) (by positivity),small.scale hL hp,
    eventually_ge_atTop N,eventually_ge_atTop 1] with n c h b a ms test huge nz
  intro dense
  have size : 1 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp (hn.trans_le (Nat.cast_le.mpr huge))
  have extra : 2*((k:ℝ)+2)*(D n).card + 30*m n + 30*m n ≤ δ/2*n := by
    have le := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*((k:ℝ)+2) by positivity)
    have eq : 2*((k:ℝ)+2)*(δ/(8*((k:ℝ)+2))*n) = δ/4*n := by
      have pn : (k:ℝ)+2 ≠ 0 := by positivity
      field_simp
      ring
    rw [eq] at le
    linarith only [ms,le]
  have hk' : 1 ≤ rootWidth m n :=
    (Real.one_le_sqrt.mpr (by exact_mod_cast nz : (1:ℝ) ≤ n)).trans (le_max_left _ _)
  obtain ⟨U,l,W,r,z⟩ := forced_centers (E:=exp (η*log n)) c h le_rfl he (δ:=δ) rfl (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) kp big (by rwa [Fintype.card_fin]) hL wide hk'
    (le_max_right _ _) (by rw [Fintype.card_fin]; exact width_low m n)
    (by rw [Fintype.card_fin]; exact test.1) (le_max_left _ _)
    (by rw [Fintype.card_fin]; exact test.2)
    (by rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin])
  refine ⟨U,?_,W,?_,z⟩
  · intro x hx
    simpa only [Finset.mem_sdiff] using l hx
  intro x hx
  simpa only [Finset.mem_sdiff] using r hx

theorem upper_of_absent (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (few : ∀ θ : ℝ, 0 < θ → ∀ᶠ n in atTop, ((D n).card:ℝ) ≤ θ*n)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (D n)) (m n))
    (small : SquareLog m) (he : 0 < ε) (hp : 0 < η)
    (absent : ∀ᶠ n in atTop, ¬Pattern (A n) (D n) (m n) ε η) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  filter_upwards [twin_limit crit few low small he hp,absent] with n h a
  exact lt_of_not_ge fun e => a (h e)

end Erdos917.ColumnElim
