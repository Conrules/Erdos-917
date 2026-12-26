import Erdos917.PinCount
import Erdos917.Narrow

/-!
# A common spanning subgraph for all deletion maps

Remove both directions of each marked pair. The resulting spanning
subgraph satisfies the neighborhood alternatives simultaneously at all
centers and for every coloring after a retained edge deletion.
-/

namespace Erdos917
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Suppress an edge if either orientation was marked. -/
def suppress (G : SimpleGraph V) (R : Finset (V × V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x,y) ∉ R ∧ (y,x) ∉ R
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem suppress_le (G : SimpleGraph V) (R : Finset (V × V)) : suppress G R ≤ G :=
  fun _ _ h => h.1

variable [Fintype V]

/-- Oriented edges on the fixed ambient vertex type. -/
noncomputable def arcs (G : SimpleGraph V) : Finset (V × V) :=
  univ.filter fun e => G.Adj e.1 e.2

@[simp] theorem mem_arcs {x y : V} : (x,y) ∈ arcs G ↔ G.Adj x y := by simp [arcs]

theorem arcs_suppress (G : SimpleGraph V) (R : Finset (V × V)) :
    (arcs G).card ≤ (arcs (suppress G R)).card + 2 * R.card := by
  have ss : arcs G ⊆ arcs (suppress G R) ∪ (R ∪ R.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    by_cases xy : (x,y) ∈ R
    · exact mem_union_right _ (mem_union_left _ xy)
    by_cases yx : (y,x) ∈ R
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(y,x),yx,rfl⟩))
    exact mem_union_left _ (mem_arcs.mpr ⟨mem_arcs.mp h,xy,yx⟩)
  rw [two_mul]
  exact (card_le_card ss).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))

private theorem encodeCuts (C : V → Finset V) {w : ℕ} (h : ∀ x, (C x).card ≤ w) :
    ∃ P : Finset (V × V), P.card ≤ Fintype.card V * w ∧
      ∀ x y, y ∈ C x → (x,y) ∈ P := by
  let f (x : V) := (C x).image fun y => (x,y)
  refine ⟨univ.biUnion f,?_,fun x y hy =>
    mem_biUnion.mpr ⟨x,mem_univ _,mem_image.mpr ⟨y,hy,rfl⟩⟩⟩
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _x : V, w := sum_le_sum fun x _ => card_image_le.trans (h x)
    _ = _ := by simp

/-- Finite loss accounting for the packing, exceptional targets and
the cuts at thin vertices. -/
theorem narrowFromBudget (G : SimpleGraph V) (B : Finset (V × V)) (k : ℕ) :
    let D := fun x y => G.Adj x y ∧ (x,y) ∉ B
    ∃ F : SimpleGraph V, F ≤ G ∧ Narrow G F ∧
      (arcs G).card ≤ (arcs F).card +
        2 * (B.card + (exceptions G D k).card + Fintype.card V * (5*k+1)) := by
  intro D
  obtain ⟨C,size,cut⟩ := vertexCuts G k
  obtain ⟨P,ps,mem⟩ := encodeCuts C size
  let E := exceptions G D k
  let R := (B ∪ E) ∪ P
  let F := suppress G R
  have fresh {x y : V} (e : F.Adj x y) : D x y ∧ (x,y) ∉ E ∧ y ∉ C x :=
    ⟨⟨e.1,fun h => e.2.1 (mem_union_left _ (mem_union_left _ h))⟩,
      fun h => e.2.1 (mem_union_left _ (mem_union_right _ h)),
      fun h => e.2.1 (mem_union_right _ (mem x y h))⟩
  refine ⟨F,suppress_le _ _,?_,?_⟩
  · intro x
    by_cases ht : Thin G k x
    · left
      apply (cut x ht).mono
      intro u hu
      have edge : F.Adj x u := hu
      exact ⟨edge.1,(fresh edge).2.2⟩
    right
    intro y e f hf full
    have large : 2 < (heavy G x f k).card :=
      lt_of_not_ge fun small => ht ⟨y,f,e.1,hf,small⟩
    have all : Full D x y f := by
      intro d hd
      obtain ⟨p,hp,ne,eq⟩ := full d hd
      exact ⟨p,(fresh hp).1,ne,eq⟩
    exact (fresh e).2.1 (mem_filter.mpr ⟨mem_univ _,e.1,f,hf,large,all⟩)
  · have cost : R.card ≤ B.card + E.card + Fintype.card V * (5*k+1) :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) ps)
    exact (arcs_suppress G R).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 cost) _)

/-- A uniform spanning-subgraph theorem for six-critical graphs.
The loss is measured in ordered pairs. No upper bound on induced
matching size is assumed. -/
theorem narrowApproximation {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V], N ≤ Fintype.card V →
      ∀ {G : SimpleGraph V}, EdgeCritical G 5 →
        ∃ F : SimpleGraph V, F ≤ G ∧ Narrow G F ∧
          ((arcs G).card : ℝ) ≤ (arcs F).card + ε * Fintype.card V ^ 2 := by
  let δ := ε / 26
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,budget⟩ := trimPrivate (by positivity : 0 < min δ (δ^4))
  obtain ⟨L,large⟩ := exists_nat_gt (1/δ)
  refine ⟨max N L,?_⟩
  intro V _ hn G crit
  let n : ℝ := Fintype.card V
  have pos : 0 ≤ n := Nat.cast_nonneg _
  have big : 1 < δ * n := by
    rw [mul_comm, ← div_lt_iff₀ hd]
    exact large.trans_le (Nat.cast_le.mpr (le_trans (le_max_right N L) hn))
  let k := ⌈δ * n⌉₊
  have low : δ * n ≤ k := Nat.le_ceil _
  have high : (k : ℝ) < δ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨B,hb,priv⟩ := budget (le_trans (le_max_left N L) hn) G.Adj
  let D (x y : V) := G.Adj x y ∧ (x,y) ∉ B
  have small : (B.card : ℝ) ≤ δ * n ^ 2 :=
    hb.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have cap : (B.card : ℝ) ≤ δ ^ 4 * n ^ 2 :=
    hb.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have exc := fewExceptions crit (show PrivateBudget G D B.card from priv) hd low cap
  obtain ⟨F,le,ok,count⟩ := narrowFromBudget G B k
  refine ⟨F,le,ok,?_⟩
  have count' : ((arcs G).card : ℝ) ≤ (arcs F).card +
      2 * ((B.card : ℝ) + (exceptions G D k).card + n * (5 * (k : ℝ) + 1)) := by
    unfold n D
    exact_mod_cast count
  have cuts : n * (5 * (k : ℝ) + 1) ≤ 11 * δ * n ^ 2 := by
    have rel : 5 * (k : ℝ) + 1 ≤ 11 * δ * n := by linarith only [high,big]
    exact (mul_le_mul_of_nonneg_left rel pos).trans_eq (by ring)
  change ((exceptions G D k).card : ℝ) ≤ δ * n ^ 2 at exc
  change ((arcs G).card : ℝ) ≤ (arcs F).card + ε * n ^ 2
  unfold δ at small exc cuts
  linarith only [count',small,exc,cuts]

end Erdos917
