import Erdos917.RootedTriple

/-!
# It suffices to rule out two large link matchings in each triangle
-/

namespace Erdos917.Rooted
open Finset SimpleGraph EdgeRows
open scoped Classical

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {m : ℕ} {ε : ℝ}

/-- The two matchings can overlap. Only one endpoint of each edge of a
matching needs to be in its specified common neighborhood. -/
def PairBound (G F : SimpleGraph V) (m : ℕ) : Prop :=
  ∀ v a y, F.Adj v a → F.Adj a y → F.Adj y v →
    ∀ i j, Anchored G (link F v a) i → Anchored G (link F a y) j → i ≤ m ∨ j ≤ m

theorem pair_upper [DecidableRel F.Adj] (crit : EdgeCritical G 5) (le : F ≤ G)
    (pos : 0 < ε) (np : 0 < Fintype.card V)
    (fit : (12*(m:ℝ)+3)^2 ≤ ε^3*Fintype.card V) (pairs : PairBound G F m) :
    (F.edgeFinset.card : ℝ) < (1/4+ε)*(Fintype.card V : ℝ)^2 := by
  by_contra! dense
  obtain ⟨v,a,y,va,ay,yv,h⟩ := required_triangle crit le pos np dense
  obtain ⟨i,j,k,hi,hj,hk,ij,jk,ki⟩ := three_matchings crit le va ay yv h
  have ab := pairs v a y va ay yv i j hi hj
  have bc := pairs a y v ay yv va j k hj hk
  have ca := pairs y v a yv va ay k i hk hi
  have u := one_large fit ij
  have t := one_large fit jk
  have r := one_large fit ki
  omega

open Filter

theorem small_pairs {A : ∀ n : ℕ, SimpleGraph (Fin n)} {p : ℕ → ℕ}
    (crit : ∀ᶠ n in atTop, EdgeCritical (A n) 5)
    (pairs : ∀ᶠ n in atTop, PairBound (A n) (A n) (p n))
    (small : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (p n : ℝ)^2 ≤ δ*n)
    (pos : 0 < ε) :
    ∀ᶠ n in atTop, ((A n).edgeSet.ncard : ℝ) < (1/4+ε)*(n:ℝ)^2 := by
  obtain ⟨N,hn⟩ := exists_nat_gt (36/ε^3)
  filter_upwards [crit,pairs,small (ε^3/576) (by positivity),
    eventually_ge_atTop N,eventually_gt_atTop 0] with n c b h big nz
  have e : 36 < n*ε^3 :=
    (div_lt_iff₀ (by positivity : 0 < ε^3)).mp (hn.trans_le (Nat.cast_le.mpr big))
  have np : 0 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have fit : (12*(p n:ℝ)+3)^2 ≤ ε^3*Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    linarith only [h,e,sq_nonneg (12*(p n:ℝ)-3)]
  have lim := pair_upper c le_rfl pos np fit b
  rwa [edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_fin] at lim

end Erdos917.Rooted
