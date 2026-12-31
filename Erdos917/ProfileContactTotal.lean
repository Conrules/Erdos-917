import Erdos917.ProfileContactRows

/-!
# A uniform bound on the reversals left by a contact plan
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
  {J D₁ D₂ : Finset V} {d₀ : V → ℕ}

theorem Ballots.kept_single (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ e ∈ T, ω e ≤ ϕ e.2) (hp : 0 < η) (dd : 0 ≤ δ)
    (U : Finset V) (Z : V → Finset V) (v : V) :
    votes T ω (keptAt G A U R F T ω η Z v) ≤ 2*δ/η := by
  have scale : 2*δ/η*(∑ w ∈ W, ϕ w) ≤ 2*δ/η :=
    mul_le_of_le_one_right (by positivity) unit
  rw [Finset.mul_sum] at scale
  refine (b.kept_cost pos cap η U Z v).trans ((sum_le_sum ?_).trans scale)
  intro w wm
  split
  · rename_i vk
    exact mul_le_mul_of_nonneg_right (b.kept_bound e sub wr hp wm vk) (pos _ wm)
  exact mul_nonneg (by positivity) (pos _ wm)

theorem Ballots.plan_reversals (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (adj : ∀ a ∈ T, G.Adj a.1 a.2)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (unit : (∑ w ∈ W, ϕ w) ≤ 1)
    (cap : ∀ a ∈ T, ω a ≤ ϕ a.2) (hp : 0 < η) (dd : 0 ≤ δ)
    (U : Finset V) (Z : V → Finset V) :
    (∑ a ∈ T, ((reversedSet G F (U \ leaveOut G A U R Z a) a).card:ℝ)*ω a) ≤
      U.card*(A.card*η + 2*δ/η) := by
  let P (v : V) (a : V × V) := v ∉ leaveOut G A U R Z a ∧ reversedAt G F v a
  have bound (v : V) (vu : v ∈ U) : votes T ω (P v) ≤ A.card*η + 2*δ/η := by
    have rare := b.light_cost η v
    rw [max_eq_left hp.le] at rare
    refine (votes_cover b.pos ?_).trans (add_le_add rare (b.kept_single e sub wr pos unit cap hp dd U Z v))
    intro a am h
    by_cases z : a.1 ∈ heavyRows G A F T ω η v
    · have out : a.1 ∉ Z a.2 := fun m => h.1 (by simpa [leaveOut,m] using vu)
      have vk : v ∈ kept G A U R Z a.2 := by
        by_contra no
        exact h.1 (by simpa [leaveOut,out] using mem_sdiff.mpr ⟨vu,no⟩)
      exact .inr ⟨vk,mem_sdiff.mpr ⟨mem_inter.mpr ⟨z,hits_iff.mpr
        ⟨(mem_product.mp (b.rectangle am)).1,adj a am⟩⟩,out⟩⟩
    exact .inl ⟨h.2,z⟩
  have raw := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul,votes_fubini] at raw
  apply le_trans _ raw
  apply le_of_eq
  refine sum_congr rfl fun a _ => congrArg (fun S : Finset V => (S.card:ℝ)*ω a) ?_
  ext v
  simp only [P,reversedSet,mem_filter,mem_sdiff,and_assoc]

end Erdos917.Profile
