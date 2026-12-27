import Erdos917.OutsideCut

/-!
# A product of matching bounds before and after removing vertices
-/

namespace Erdos917.Avoiding
open Finset SimpleGraph EdgeRows Rooted
open scoped Classical

variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {B : Finset V} {m k : ℕ} {ε : ℝ}

theorem finite_upper (crit : EdgeCritical G 5)
    (low : MatchingBound (without G B) m) (high : MatchingBound G k)
    (pos : 0 < ε) {δ : ℝ} (dp : 0 < δ) (eq : δ = (ε/4)^3/8)
    (size : 2 < δ*Fintype.card V)
    (few : (B.card:ℝ) ≤ δ*Fintype.card V)
    (allow : (B.card:ℝ) ≤ ε/4*Fintype.card V)
    (small : (m:ℝ)*(1+k) ≤ δ^2/900*Fintype.card V) :
    (G.edgeFinset.card:ℝ) < (1/4+ε)*(Fintype.card V:ℝ)^2 := by
  have gap : 2*δ*Fintype.card V+3*(B.card:ℝ)+2 < (ε/4)^3*Fintype.card V := by
    linarith only [size,few,congrArg (fun x : ℝ => x*Fintype.card V) eq]
  have fit : (↑(30*m):ℝ)*(1+↑(30*k)) ≤ δ^2*Fintype.card V := by
    push_cast
    linarith only [small,Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨v,ed,_⟩ := matching_cut crit low high dp fit (by positivity) gap
  have np : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have err := mul_le_mul_of_nonneg_right allow np.le
  have main := (le_add_of_nonneg_right (sq_nonneg _)).trans ed
  linarith only [main,err,mul_pos pos (pow_pos np 2)]

open Filter

theorem small_product {A : ∀ n : ℕ, SimpleGraph (Fin n)} {b : ∀ n : ℕ, Finset (Fin n)}
    {r s : ℕ → ℕ} (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (low : ∀ᶠ n in atTop, MatchingBound (without (A n) (b n)) (r n))
    (high : ∀ᶠ n in atTop, MatchingBound (A n) (s n))
    (few : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((b n).card:ℝ) ≤ η*n)
    (small : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, (r n:ℝ)*(1+s n) ≤ η*n)
    (pos : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard:ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  let δ := (ε/4)^3/8
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hn⟩ := exists_nat_gt (2/δ)
  filter_upwards [crit,low,high,few δ dp,few (ε/4) (by positivity),
    small (δ^2/900) (by positivity),eventually_ge_atTop N,eventually_gt_atTop 0]
    with n c l h t u a big nz
  let : Nonempty (Fin n) := ⟨⟨0,nz⟩⟩
  have size : 2 < δ*n := by
    rw [mul_comm]
    exact (div_lt_iff₀ dp).mp (hn.trans_le (Nat.cast_le.mpr big))
  have lim := finite_upper c l h pos dp rfl (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at lim

end Erdos917.Avoiding
