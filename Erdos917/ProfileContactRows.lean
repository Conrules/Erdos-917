import Erdos917.ProfileContactPlan
import Erdos917.ProfileColumnSum

/-!
# Heavy reversals outside the selected exceptional rows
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

noncomputable def keptRows (G : SimpleGraph V) (A : Finset V)
    (F : V → V → V → Fin 5) (T : Finset (V × V)) (ω : V × V → ℝ)
    (η : ℝ) (Z : V → Finset V) (w v : V) :=
  (heavyRows G A F T ω η v ∩ hits G A w) \ Z w

def keptAt (G : SimpleGraph V) (A U R : Finset V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (η : ℝ)
    (Z : V → Finset V) (v : V) (e : V × V) : Prop :=
  v ∈ kept G A U R Z e.2 ∧ e.1 ∈ keptRows G A F T ω η Z e.2 v

theorem Ballots.kept_bound (b : Ballots G A W R r F T ω δ)
    (e : Anchors G A X Y r) (sub : W ⊆ X) (wr : W ⊆ R)
    (hp : 0 < η) (ww : w ∈ W) (vk : v ∈ kept G A U R Z w) :
    ((keptRows G A F T ω η Z w v).card:ℝ) ≤ 2*δ/η := by
  obtain ⟨_,p,pm,pv,inc⟩ := mem_filter.mp vk
  obtain ⟨pr,pw⟩ := hits_iff.mp pm
  have raw := (le_div_iff₀ hp).mpr (b.joint_loss e sub pr (wr ww) ww pw pv η)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) raw
  intro x m
  obtain ⟨h,no⟩ := mem_sdiff.mp m
  refine mem_inter.mpr ⟨h,?_⟩
  by_contra miss
  exact no (inc (mem_sdiff.mpr ⟨hits_sub (mem_inter.mp h).2,miss⟩))

theorem kept_mass (G : SimpleGraph V) (A U R : Finset V) (F : V → V → V → Fin 5)
    (T : Finset (V × V)) (ω : V × V → ℝ) (η : ℝ) (Z : V → Finset V) (v w : V)
    (ϕ : V → ℝ) :
    (∑ x ∈ A, if keptAt G A U R F T ω η Z v (x,w) then ϕ w else 0) =
      if v ∈ kept G A U R Z w then ((keptRows G A F T ω η Z w v).card:ℝ)*ϕ w else 0 := by
  by_cases h : v ∈ kept G A U R Z w
  · simp only [keptAt,h,true_and,if_true]
    have sub : keptRows G A F T ω η Z w v ⊆ A :=
      sdiff_subset.trans (inter_subset_right.trans hits_sub)
    rw [←sum_filter,show (A.filter fun x => x ∈ keptRows G A F T ω η Z w v) =
      keptRows G A F T ω η Z w v by
        ext x
        exact mem_filter.trans ⟨fun m => m.2,fun m => ⟨sub m,m⟩⟩,sum_const,nsmul_eq_mul]
  simp [keptAt,h]

theorem Ballots.kept_cost (b : Ballots G A W R r F T ω δ)
    (pos : ∀ w ∈ W, 0 ≤ ϕ w) (cap : ∀ e ∈ T, ω e ≤ ϕ e.2)
    (η : ℝ) (U : Finset V) (Z : V → Finset V) (v : V) :
    votes T ω (keptAt G A U R F T ω η Z v) ≤
      ∑ w ∈ W, if v ∈ kept G A U R Z w then ((keptRows G A F T ω η Z w v).card:ℝ) * ϕ w else 0 := by
  let h := keptAt G A U R F T ω η Z v
  have raw : votes T ω h ≤ (∑ e ∈ A ×ˢ W, if h e then ϕ e.2 else 0) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg b.rectangle
      (fun e m _ => ite_nonneg (pos _ (mem_product.mp m).2) le_rfl))
    apply sum_le_sum
    intro e m
    split
    · exact cap _ m
    exact le_rfl
  rw [sum_product,sum_comm] at raw
  exact raw.trans_eq (sum_congr rfl fun w _ => kept_mass G A U R F T ω η Z v w ϕ)

end Erdos917.Profile
