import Erdos917.SamplePair
import Erdos917.NarrowTrim

/-!
# Counting edges with three common frequent colors

An edge with three common frequent colors gives at least k^6 samples.
For each fixed sample, the bridge bound is at most twice the order
of the graph. Counting only the increasing orientations suffices.
-/

namespace Erdos917
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V} {k : ℕ}

def Collision (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ f : V → Fin 5, ProperOff G x y f ∧
    2 < (heavy G x f k ∩ heavy G y f k).card

theorem Collision.flip (c : Collision G k x y) : Collision G k y x := by
  obtain ⟨e,f,h,big⟩ := c
  exact ⟨e.symm,f,h.flip,by rwa [inter_comm]⟩

noncomputable def collisions (G : SimpleGraph V) (k : ℕ) :=
  univ.filter fun e : V × V => earlier e.1 e.2 ∧ Collision G k e.1 e.2

theorem Collision.samples (c : Collision G k x y) (crit : EdgeCritical G 5)
    (ord : earlier x y) :
    k^6 ≤ (univ.filter fun s : SixSamples V => Bridge (sampleRelation G s) x y).card := by
  obtain ⟨edge,f,h,big⟩ := c
  obtain ⟨i,j,l,hi,hj,hl,ij,il,jl⟩ := two_lt_card_iff.mp big
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨ja,jb⟩ := mem_inter.mp hj
  obtain ⟨la,lb⟩ := mem_inter.mp hl
  have both := Nat.mul_le_mul (colorSamples_card ia ja la) (colorSamples_card ib jb lb)
  rw [← card_product,← pow_add] at both
  refine both.trans (card_le_card ?_)
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,h.sample_bridge (h.conflict crit.obstructed) edge ord
    (mem_filter.mp ia).2.1 (mem_filter.mp ja).2.1 (mem_filter.mp la).2.1 ij il jl hs⟩

theorem count_collisions (crit : EdgeCritical G 5) (k : ℕ) :
    k^6 * (collisions G k).card ≤ 2 * Fintype.card V ^ 7 := by
  let T := collisions G k
  let P (e : V × V) (s : SixSamples V) := Bridge (sampleRelation G s) e.1 e.2
  have count (s : SixSamples V) :
      (T.filter fun e => P e s).card ≤ Fintype.card V + Fintype.card V :=
    fixed_bridges (H := sampleRelation G s) _ (fun _ h => (mem_filter.mp h).2)
  have eq : (∑ e ∈ T, (univ.filter (P e)).card) =
      ∑ s : SixSamples V, (T.filter fun e => P e s).card := by
    simp only [card_filter]
    rw [sum_comm]
  calc
    _ = ∑ _e ∈ T, k^6 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ e ∈ T, (univ.filter (P e)).card := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨ord,c⟩ := (mem_filter.mp he).2
      exact c.samples crit ord
    _ = _ := eq
    _ ≤ ∑ _s : SixSamples V, (Fintype.card V + Fintype.card V) :=
      sum_le_sum fun s _ => count s
    _ = _ := by simp only [sum_const,card_univ,smul_eq_mul,SixSamples,Fintype.card_prod]; ring

theorem few_collisions (crit : EdgeCritical G 5) {δ : ℝ} (hd : 0 < δ)
    (hk : δ * Fintype.card V ≤ k) (big : 2 ≤ δ^7 * Fintype.card V) :
    ((collisions G k).card : ℝ) ≤ δ * Fintype.card V ^ 2 := by
  let n : ℝ := Fintype.card V
  have pos : 0 < n := by
    by_contra! bad
    have no := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hd.le 7) bad
    unfold n at no
    linarith only [no,big]
  have h : (k : ℝ)^6 * (collisions G k).card ≤ 2*n^7 := by
    unfold n
    exact_mod_cast count_collisions crit k
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (δ*n)^6)
  calc
    _ ≤ (k : ℝ)^6 * (collisions G k).card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk 6) (Nat.cast_nonneg _)
    _ ≤ (δ^7*n)*n^7 := h.trans (mul_le_mul_of_nonneg_right big (by positivity))
    _ = _ := by unfold n; ring

end Erdos917
