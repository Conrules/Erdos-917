import Erdos917.ProfileScale

/-!
# Choosing all error parameters from one degree margin
-/

namespace Erdos917.Profile
open Finset
open scoped Classical

/-- A choice uniform over the graph and the sizes of the three parts. -/
structure Tune (η : ℝ) (n μ g k : ℕ) (δ : ℝ) : Prop where
  n1 : 1 ≤ (n:ℝ)
  g1 : 1 ≤ g
  pos : 0 < δ
  enough : 2 ≤ δ*n
  small : 8/(g:ℝ) ≤ δ
  pay : 464*δ ≤ η^2*(1/6710886400)
  lower : δ*n ≤ k
  upper : 5*(k:ℝ)+1 ≤ 11*δ*n
  margin : 88*δ ≤ η
  first : 30*(μ:ℝ) ≤ δ^4*n
  second : (8*(g:ℝ)^3+8*(g+1))*(30*μ) ≤ δ*n

theorem tune_aux {η δ : ℝ} {n g μ : ℕ}
    (npos : 1 ≤ (n:ℝ)) (positive : 0 < δ) (big : 2 ≤ δ*n)
    (cut : 88*δ ≤ η) (pay : 464*δ ≤ η^2*(1/6710886400))
    (ge : 1 ≤ g) (small : 8/(g:ℝ) ≤ δ)
    (f : 30*(μ:ℝ) ≤ δ^4*n)
    (s : (8*(g:ℝ)^3+8*(g+1))*(30*μ) ≤ δ*n) :
    ∃ k, Tune η n μ g k δ := by
  let k := ⌈δ*n⌉₊
  have kl : δ*n ≤ k := Nat.le_ceil _
  have ku : (k:ℝ) < δ*n+1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨k,npos,ge,positive,big,small,pay,kl,by linarith only [ku,big],cut,f,s⟩

theorem parameters {η : ℝ} (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n μ : ℕ, N ≤ n → (μ:ℝ) ≤ γ*n →
      ∃ (g k : ℕ) (δ : ℝ), Tune η n μ g k δ := by
  let δ := min (η/88) (η^2*(1/6710886400)/464)
  have d0 : 0 < δ := by unfold δ; positivity
  have cut : 88*δ ≤ η := by linarith only [show δ ≤ η/88 from min_le_left _ _]
  have pay : 464*δ ≤ η^2*(1/6710886400) := by
    linarith only [show δ ≤ η^2*(1/6710886400)/464 from min_le_right _ _]
  obtain ⟨g,hg⟩ := exists_nat_gt (8/δ)
  have g0 : 0 < (g:ℝ) := lt_trans (by positivity) hg
  have g1 : 1 ≤ g := Nat.one_le_of_lt (by exact_mod_cast g0)
  have small : 8/(g:ℝ) ≤ δ := by
    rw [div_le_iff₀ g0,mul_comm]
    exact ((div_lt_iff₀ d0).mp hg).le
  let w := 8*(g:ℝ)^3+8*(g+1)
  have w0 : 0 < w := by unfold w; positivity
  let γ := min (δ^4/30) (δ/(30*w))
  have pos : 0 < γ := by unfold γ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2/δ)
  refine ⟨γ,pos,max 1 N,?_⟩
  intro n μ hn hm
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (max_le_iff.mp hn).1
  have dn : 2 ≤ δ*n := by
    rw [mul_comm,← div_le_iff₀ d0]
    exact hN.le.trans (Nat.cast_le.mpr (max_le_iff.mp hn).2)
  have f : 30*(μ:ℝ) ≤ δ^4*n := by
    have l : γ ≤ δ^4/30 := min_le_left _ _
    linarith only [hm,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg n)]
  have s : w*(30*μ) ≤ δ*n := by
    have l : γ*(30*w) ≤ δ := (le_div_iff₀ (by positivity : 0 < 30*w)).mp
      (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left hm w0.le,
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg n)]
  obtain ⟨k,t⟩ := tune_aux n1 d0 dn cut pay g1 small f s
  exact ⟨g,k,δ,t⟩

end Erdos917.Profile
