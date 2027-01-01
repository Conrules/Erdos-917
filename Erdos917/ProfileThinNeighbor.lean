import Erdos917.ProfileTwoSides

/-!
# A column with few accepted neighbors forced by a single contact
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
  {c₁ c₂ c₃ : V → V} {e : V × V} {ρ ξ ℓ γ : ℝ}

theorem TwoSides.thin_neighbor (alt : TwoSides G A X Y r) (yc : Y ⊆ C)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (zm : z ∈ hits G Y p)
    (high : A.card*q < ((hits G B p).card:ℝ)) :
    ∃ u ∈ hits G B p, ((hits G Y u).card:ℝ) ≤ r := by
  obtain ⟨aa,ap⟩ := hits_iff.mp am
  obtain ⟨zy,zp⟩ := hits_iff.mp zm
  have zc := yc zy
  have sub : ({p,a,z,z} : Finset V) ⊆ R := by
    simp [insert_subset_iff,pr,s.keepA aa,s.swap.in_B zc]
  have many := s.parts.hit_many aa hits_sub high
  obtain ⟨u,um,x,xm,f,c,test⟩ := s.test_B.sample_col sub (four_size _ _ _ _) s.small
    (inter_subset_right.trans hits_sub) many (fun u => hits G A u ∩ hits G A z)
    (fun u hu => ⟨inter_subset_left,s.parts.common_A (hits_sub (mem_inter.mp hu).2) zc⟩)
  obtain ⟨up,ua⟩ := mem_inter.mp um
  obtain ⟨xu,xz⟩ := mem_inter.mp xm
  have ax := hits_sub xu
  have v := s.parts.in_view s.crit ax (hits_sub ua) c
  have hp := v.fixed_two aa ap.symm (hits_iff.mp ua).2.symm (hits_iff.mp up).2.symm
    (test a (by simp)) (test p (by simp))
  have hz := v.fixed_one hp zp (hits_iff.mp xz).2.symm (test z (by simp))
  have none := (alt.order ax c).resolve_left (fun t => t.2 _ zy hz)
  refine ⟨u,up,?_⟩
  by_contra! many'
  obtain ⟨w,wm,eq⟩ := v.sees_third yc many'
  exact none.2 _ wm eq

theorem TwoSides.thin_cost (alt : TwoSides G A X (C \ Q) r) (qc : Q ⊆ C)
    (s : Probe G A B C O R q β r d) (pr : p ∈ R)
    (am : a ∈ hits G A p) (zm : z ∈ hits G (C \ Q) p)
    (high : A.card*q < ((hits G B p).card:ℝ))
    (big : 2*(A.card:ℝ)*q < ((hits G B p).card:ℝ)+(hits G C p).card) :
    A.card*q+((hits G Q p).card:ℝ) < Q.card := by
  obtain ⟨u,up,thin⟩ := alt.thin_neighbor sdiff_subset s pr am zm high
  have full : A.card*q < ((hits G Q u).card:ℝ) := by
    linarith only [thin,hits_partition G u qc,s.parts.BC_degree (hits_sub up)]
  have e : hits G Q p ∩ hits G Q u = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w m
    obtain ⟨hp,hu⟩ := mem_inter.mp m
    exact s.no_pair pr am big up (hits_mono qc hp) (hits_iff.mp hu).2.symm
  have h := meet_size (B := Q) (U := hits G Q p) (W := hits G Q u) hits_sub hits_sub
  rw [e,card_empty,Nat.cast_zero] at h
  linarith only [h,full]

end Erdos917.Profile
